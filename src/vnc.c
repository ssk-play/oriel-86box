/*
 * 86Box    A hypervisor and IBM PC system emulator that specializes in
 *          running old operating systems and software designed for IBM
 *          PC systems and compatibles from 1981 through fairly recent
 *          system designs based on the PCI bus.
 *
 *          This file is part of the 86Box distribution.
 *
 *          Implement the VNC remote renderer with LibVNCServer.
 *
 * Authors: Fred N. van Kempen, <decwiz@yahoo.com>
 *          Based on raw code by RichardG, <richardg867@gmail.com>
 *
 *          Copyright 2017-2019 Fred N. van Kempen.
 */
#include <stdarg.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>
#include <rfb/rfb.h>
#ifndef _WIN32
#    include <pthread.h>
#    include <sys/socket.h>
#    include <sys/stat.h>
#    include <sys/un.h>
#    include <unistd.h>
#    include <fcntl.h>
#    include <sys/mman.h>
#else
#    include <windows.h>
#endif
#include <stdatomic.h>
#define HAVE_STDARG_H
#include <86box/86box.h>
#include <86box/device.h>
#include <86box/video.h>
#include <86box/keyboard.h>
#include <86box/mouse.h>
#include <86box/plat.h>
#include <86box/runctl.h>

/* Oriel runs 86Box without a window: the screen goes into shared memory ($ORIEL_FRAME_FILE) and, on Unix,
   over VNC on a socket of its own ($ORIEL_VNC_SOCKET). */
int
oriel_headless(void)
{
    return getenv("ORIEL_VNC_SOCKET") != NULL || getenv("ORIEL_FRAME_FILE") != NULL;
}
#include <86box/ui.h>
#include <86box/indicator.h>
#include <86box/vnc.h>
#include <86box/version.h>

#define VNC_MIN_X 320
#define VNC_MAX_X 2048
#define VNC_MIN_Y 200
#define VNC_MAX_Y 2048

static rfbScreenInfoPtr rfb = NULL;
static int              clients;
static int              updatingSize;
static int              allowedX;
static int              allowedY;
static int              ptr_x;
static int              ptr_y;
static int              ptr_but;

#ifdef ENABLE_VNC_LOG
int vnc_do_log = ENABLE_VNC_LOG;

static void
vnc_log(const char *fmt, ...)
{
    va_list ap;

    if (vnc_do_log) {
        va_start(ap, fmt);
        pclog_ex(fmt, ap);
        va_end(ap);
    }
}
#else
#    define vnc_log(fmt, ...)
#endif

static void
vnc_kbdevent(rfbBool down, rfbKeySym k, rfbClientPtr cl)
{
    (void) cl;

    /* Handle it through the lookup tables. */
    vnc_kbinput(down ? 1 : 0, (int) k);
}

static void
vnc_ptrevent(int but, int x, int y, rfbClientPtr cl)
{
    int dx;
    int dy;
    int b;

    b = 0x00;
    if (but & 0x01)
        b |= 0x01;
    if (but & 0x02)
        b |= 0x04;
    if (but & 0x04)
        b |= 0x02;
    mouse_set_buttons_ex(b);
    ptr_but = but;

    dx = (x - ptr_x) / 0.96; /* TODO: Figure out the correct scale factor for X and Y. */
    dy = (y - ptr_y) / 0.96;

    /* VNC uses absolute positions within the window, no deltas. */
    mouse_scale(dx, dy);

    ptr_x = x;
    ptr_y = y;

    mouse_x_abs = (double)ptr_x / (double)allowedX;
    mouse_y_abs = (double)ptr_y / (double)allowedY;

    if (mouse_x_abs > 1.0) mouse_x_abs = 1.0;
    if (mouse_y_abs > 1.0) mouse_y_abs = 1.0;
    if (mouse_x_abs < 0.0) mouse_x_abs = 0.0;
    if (mouse_y_abs < 0.0) mouse_y_abs = 0.0;

    rfbDefaultPtrAddEvent(but, x, y, cl);
}

static void
vnc_clientgone(UNUSED(rfbClientPtr cl))
{
    vnc_log("VNC: client disconnected: %s\n", cl->host);

    if (clients > 0)
        clients--;
    if (clients == 0) {
        /* No more clients, pause the emulator. */
        vnc_log("VNC: no clients, pausing..\n");

        /* Disable the mouse. */
#if 0
        plat_mouse_capture(0);
#endif

        /* Oriel: the machine runs whether or not anyone looks at it. */
        if (!oriel_headless())
            runctl_pause(RUN_PAUSE_REMOTE);
    }
}

static enum rfbNewClientAction
vnc_newclient(rfbClientPtr cl)
{
    /* Hook the ClientGone function so we know when they're gone. */
    cl->clientGoneHook = vnc_clientgone;

    vnc_log("VNC: new client: %s\n", cl->host);
    if (++clients == 1) {
        /* Reset the mouse. */
        ptr_x   = allowedX / 2;
        ptr_y   = allowedY / 2;
        mouse_clear_coords();
        mouse_clear_buttons();

        /* We now have clients, un-pause the emulator if needed. */
        vnc_log("VNC: unpausing..\n");

        /* Enable the mouse. */
#if 0
        plat_mouse_capture(1);
#endif

        runctl_resume(RUN_PAUSE_REMOTE);
    }

    /* For now, we always accept clients. */
    return RFB_CLIENT_ACCEPT;
}

static void
vnc_display(rfbClientPtr cl)
{
    /* Avoid race condition between resize and update. */
    if (!updatingSize && cl->newFBSizePending) {
        updatingSize = 1;
    } else if (updatingSize && !cl->newFBSizePending) {
        updatingSize = 0;

        allowedX = rfb->width;
        allowedY = rfb->height;
    }
}

/* Oriel: the screen also goes into shared memory ($ORIEL_FRAME_FILE), where Oriel's GPU reads it with
   no copy and no VNC encoding. Three pictures take turns, so the one Oriel reads is never being
   written; a picture the same as the last one is not published at all.

   Layout (little endian): a 16 KB header, then the slots, each VNC_MAX_X * 4 bytes per row.
     0 magic 'ORF1'   4 bytes per row   8 slots   12 first slot's offset   16 bytes per slot
    20 latest slot (written before seq)   24 seq, +1 per published picture (0: none yet)
    32 width and height of each slot's picture, 8 bytes per slot
    64 floppy drives whose motor is on, a bit each   68 hard disk accesses so far (both for the drive
       lights, written with every picture whether or not it is new) */
#    define FRAME_SLOTS  3
#    define FRAME_HEADER 16384
#    define FRAME_STRIDE (VNC_MAX_X * 4)
#    define FRAME_SLOT   ((size_t) FRAME_STRIDE * VNC_MAX_Y)

typedef struct {
    uint32_t          magic;
    uint32_t          stride;
    uint32_t          slots;
    uint32_t          slot_offset;
    uint32_t          slot_size;
    _Atomic uint32_t  latest;
    _Atomic uint32_t  seq;
    uint32_t          reserved;
    uint32_t          size[FRAME_SLOTS][2];
    uint32_t          reserved2[2];
    _Atomic uint32_t  floppy_motors;
    _Atomic uint32_t  hdd_accesses;
} frame_header_t;

static frame_header_t *frame = NULL;

static uint8_t *
frame_slot(uint32_t slot)
{
    return (uint8_t *) frame + FRAME_HEADER + slot * FRAME_SLOT;
}

static void
frame_publish(int x, int y, int w, int h)
{
    atomic_store_explicit(&frame->floppy_motors, indicator_floppy_motors(), memory_order_relaxed);
    atomic_store_explicit(&frame->hdd_accesses, indicator_hdd_accesses(), memory_order_relaxed);

    uint32_t latest = atomic_load_explicit(&frame->latest, memory_order_relaxed);
    int      same   = atomic_load_explicit(&frame->seq, memory_order_relaxed) != 0
        && frame->size[latest][0] == (uint32_t) w && frame->size[latest][1] == (uint32_t) h;

    for (int row = 0; same && row < h; ++row)
        same = memcmp(frame_slot(latest) + row * FRAME_STRIDE, &(buffer32->line[y + row][x]), w * 4) == 0;
    if (same)
        return;

    uint32_t next = (latest + 1) % FRAME_SLOTS;
    for (int row = 0; row < h; ++row)
        memcpy(frame_slot(next) + row * FRAME_STRIDE, &(buffer32->line[y + row][x]), w * 4);
    frame->size[next][0] = w;
    frame->size[next][1] = h;
    atomic_store_explicit(&frame->latest, next, memory_order_release);
    atomic_fetch_add_explicit(&frame->seq, 1, memory_order_release);
}

#ifdef _WIN32
/* The file is mapped and left open by name only: the header's magic, written last, says it is ready. */
static void
frame_start(const char *path)
{
    size_t  length = FRAME_HEADER + FRAME_SLOTS * FRAME_SLOT;
    wchar_t name[1024];

    if (!MultiByteToWideChar(CP_UTF8, 0, path, -1, name, 1024))
        return;
    HANDLE file = CreateFileW(name, GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                              NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (file == INVALID_HANDLE_VALUE)
        return;
    HANDLE mapping = CreateFileMappingW(file, NULL, PAGE_READWRITE, (DWORD) ((uint64_t) length >> 32), (DWORD) length, NULL);
    CloseHandle(file);
    if (mapping == NULL)
        return;
    void *memory = MapViewOfFile(mapping, FILE_MAP_ALL_ACCESS, 0, 0, length);
    CloseHandle(mapping);
    if (memory == NULL)
        return;
    frame_header_t *header = memory;
    header->stride      = FRAME_STRIDE;
    header->slots       = FRAME_SLOTS;
    header->slot_offset = FRAME_HEADER;
    header->slot_size   = (uint32_t) FRAME_SLOT;
    atomic_thread_fence(memory_order_release);
    header->magic = 0x3146524F; /* 'ORF1' */
    frame         = header;
}
#else
/* Made under another name and renamed when ready: whoever sees the file sees its header filled in. */
static void
frame_start(const char *path)
{
    char   temporary[1024];
    size_t length = FRAME_HEADER + FRAME_SLOTS * FRAME_SLOT;

    snprintf(temporary, sizeof(temporary), "%s.new", path);
    int file = open(temporary, O_RDWR | O_CREAT | O_TRUNC, 0600);
    if (file < 0)
        return;
    void *memory = MAP_FAILED;
    if (ftruncate(file, (off_t) length) == 0)
        memory = mmap(NULL, length, PROT_READ | PROT_WRITE, MAP_SHARED, file, 0);
    close(file);
    if (memory == MAP_FAILED) {
        unlink(temporary);
        return;
    }
    frame_header_t *header = memory;
    header->magic       = 0x3146524F; /* 'ORF1' */
    header->stride      = FRAME_STRIDE;
    header->slots       = FRAME_SLOTS;
    header->slot_offset = FRAME_HEADER;
    header->slot_size   = (uint32_t) FRAME_SLOT;
    if (rename(temporary, path) != 0) {
        munmap(memory, length);
        unlink(temporary);
        return;
    }
    frame = header;
}
#endif

static void
vnc_blit(int x, int y, int w, int h, int monitor_index)
{
    if (monitor_index || (x < 0) || (y < 0) || (w < VNC_MIN_X) || (h < VNC_MIN_Y) || (w > VNC_MAX_X) || (h > VNC_MAX_Y) || (buffer32 == NULL)) {
        video_blit_complete_monitor(monitor_index);
        return;
    }

    if (frame != NULL) {
        frame_publish(x, y, w, h);
        if (clients == 0) {
            video_blit_complete_monitor(monitor_index);
            return;
        }
    }

    for (int row = 0; row < h; ++row)
        video_copy(&(((uint8_t *) rfb->frameBuffer)[row * 2048 * sizeof(uint32_t)]), &(buffer32->line[y + row][x]), w * sizeof(uint32_t));

    if (screenshots)
        video_screenshot((uint32_t *) rfb->frameBuffer, 0, 0, VNC_MAX_X);

    video_blit_complete_monitor(monitor_index);

    if (!updatingSize)
        rfbMarkRectAsModified(rfb, 0, 0, allowedX, allowedY);
}

#ifndef _WIN32
/* Oriel: clients reach the screen through a UNIX socket ($ORIEL_VNC_SOCKET, owner only) instead of a
   TCP port: each connection accepted there is handed to the VNC server as a new client. */
static void *
vnc_unix_listen(void *arg)
{
    int listener = (int) (intptr_t) arg;

    for (;;) {
        int client = accept(listener, NULL, NULL);
        if (client < 0)
            continue;
        rfbClientPtr cl = rfbNewClient(rfb, client);
        if (cl != NULL)
            rfbStartOnHoldClient(cl);
    }
    return NULL;
}

static int
vnc_unix_start(const char *path)
{
    struct sockaddr_un addr;
    pthread_t          thread;
    int                listener = socket(AF_UNIX, SOCK_STREAM, 0);

    if (listener < 0 || strlen(path) >= sizeof(addr.sun_path))
        return 0;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    strcpy(addr.sun_path, path);
    unlink(path);
    mode_t mask = umask(0077);
    int    bound = bind(listener, (struct sockaddr *) &addr, sizeof(addr));
    umask(mask);
    if (bound < 0 || listen(listener, 4) < 0) {
        close(listener);
        return 0;
    }
    pthread_create(&thread, NULL, vnc_unix_listen, (void *) (intptr_t) listener);
    pthread_detach(thread);
    return 1;
}
#endif

/* Initialize VNC for operation. */
int
vnc_init(UNUSED(void *arg))
{
    static char    title[1536];
    rfbPixelFormat rpf = {
        /*
         * Screen format:
         *  32bpp; 32 depth;
         *  little endian;
         *  true color;
         *  max 255 R/G/B;
         *  red shift 16; green shift 8; blue shift 0;
         *  padding
         */
        32, 32, 0, 1, 255, 255, 255, 16, 8, 0, 0, 0
    };

    if (!oriel_headless())
        runctl_pause(RUN_PAUSE_REMOTE);
    cgapal_rebuild_monitor(0);

    if (rfb == NULL) {
        snprintf(title, sizeof(title), "%s - " EMU_NAME " " EMU_VERSION_FULL, vm_name);
        updatingSize = 0;
        allowedX     = scrnsz_x;
        allowedY     = scrnsz_y;

        rfb              = rfbGetScreen(0, NULL, VNC_MAX_X, VNC_MAX_Y, 8, 3, 4);
        rfb->desktopName = title;
        rfb->frameBuffer = (char *) calloc(VNC_MAX_X * VNC_MAX_Y, 4);

        rfb->serverFormat  = rpf;
        rfb->alwaysShared  = TRUE;
        rfb->displayHook   = vnc_display;
        rfb->ptrAddEvent   = vnc_ptrevent;
        rfb->kbdAddEvent   = vnc_kbdevent;
        rfb->newClientHook = vnc_newclient;

        /* Set up our current resolution. */
        rfb->width  = allowedX;
        rfb->height = allowedY;

        const char *unix_path = getenv("ORIEL_VNC_SOCKET");
        if (oriel_headless()) {
            /* No TCP port at all. */
            rfb->autoPort = FALSE;
            rfb->port     = 0;
            rfb->ipv6port = 0;
        }

        rfbInitServer(rfb);

        rfbRunEventLoop(rfb, -1, TRUE);
#ifndef _WIN32
        if (unix_path != NULL && !vnc_unix_start(unix_path))
            vnc_log("VNC: could not listen on %s\n", unix_path);
#else
        (void) unix_path;
#endif
        const char *frame_path = getenv("ORIEL_FRAME_FILE");
        if (frame_path != NULL)
            frame_start(frame_path);
    }

    /* Set up our BLIT handlers. */
    video_setblit(vnc_blit);

    clients = 0;

    vnc_log("VNC: init complete.\n");

    return 1;
}

void
vnc_close(void)
{
    video_setblit(NULL);

    if (rfb != NULL) {
        free(rfb->frameBuffer);

        rfbScreenCleanup(rfb);

        rfb = NULL;
    }

    /* With the VNC renderer gone, nothing waits for a client any more.
       Done after the cleanup, whose client-gone hooks pause again. */
    runctl_resume(RUN_PAUSE_REMOTE);
}

void
vnc_resize(int x, int y)
{
    rfbClientIteratorPtr iterator;
    rfbClientPtr         cl;

    if (rfb == NULL)
        return;

    /* TightVNC doesn't like certain sizes.. */
    if ((x < VNC_MIN_X) || (x > VNC_MAX_X) || (y < VNC_MIN_Y) || (y > VNC_MAX_Y)) {
        vnc_log("VNC: invalid resoltion %dx%d requested!\n", x, y);
        return;
    }

    if ((x != rfb->width || y != rfb->height) && x > 160 && y > 0) {
        vnc_log("VNC: updating resolution: %dx%d\n", x, y);

        allowedX = (rfb->width < x) ? rfb->width : x;
        allowedY = (rfb->width < y) ? rfb->width : y;

        rfb->width  = x;
        rfb->height = y;

        iterator = rfbGetClientIterator(rfb);
        while ((cl = rfbClientIteratorNext(iterator)) != NULL) {
            LOCK(cl->updateMutex);
            cl->newFBSizePending = 1;
            UNLOCK(cl->updateMutex);
        }
    }
}

/* Tell them to pause if we have no clients. */
int
vnc_pause(void)
{
    return ((clients > 0) ? 0 : 1);
}

void
vnc_take_screenshot(UNUSED(char *fn))
{
    vnc_log("VNC: take_screenshot\n");
}
