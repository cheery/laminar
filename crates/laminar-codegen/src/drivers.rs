//! Optional matching ISO C99 (`MockDeterministic`) and POSIX.1-2008 (`PosixOs`)
//! OS host driver helper generators (`specs/018-bitwise-and-monitored-c99-ffi.md` §3.4).
//!
//! Emits `lam_ext_host_*` definitions strictly reusing the `lam_ret_ext_host_*_t`
//! return structs emitted by `emit_extern_prototypes` (zero duplicate ISO C99
//! `typedef`s under §6.7) and using `lam_alloc_handle`, `lam_close_handle_void`,
//! `lam_alloc_buf_from_words`, `lam_freeze_buf`, and `lam_bytes_empty` so every
//! driver passes `--monitored-ffi` Layer-2 and Layer-3 audits cleanly.

use std::collections::BTreeSet;

use crate::CodegenExtern;

/// Canonical extern name for monotonic nanosecond clock reads.
pub const HOST_CLOCK_NOW_NS: &str = "host_clock_now_ns";
/// Canonical extern name for deadline timer arming.
pub const HOST_TIMER_ARM: &str = "host_timer_arm";
/// Canonical extern name for deadline timer readiness polling.
pub const HOST_TIMER_IS_READY: &str = "host_timer_is_ready";
/// Canonical extern name for deadline timer cancellation.
pub const HOST_TIMER_CANCEL: &str = "host_timer_cancel";
/// Canonical extern name for loopback socket binding (`127.0.0.1`).
pub const HOST_SOCK_BIND_LOOPBACK: &str = "host_sock_bind_loopback";
/// Canonical extern name for loopback socket local port inspection.
pub const HOST_SOCK_LOCAL_PORT: &str = "host_sock_local_port";
/// Canonical extern name for loopback socket datagram transmission.
pub const HOST_SOCK_SEND_TO: &str = "host_sock_send_to";
/// Canonical extern name for non-blocking loopback socket datagram reception.
pub const HOST_SOCK_RECV: &str = "host_sock_recv";
/// Canonical extern name for loopback socket closure.
pub const HOST_SOCK_CLOSE: &str = "host_sock_close";

/// Target backend mode for generated C99 OS host driver implementations
/// (`specs/018-bitwise-and-monitored-c99-ffi.md` §3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum C99DriverMode {
    /// Strictly portable ISO C99 (`-std=c99 -Wall -Wextra -Werror -pedantic -O2`),
    /// zero POSIX headers: deterministic virtual clock, timer table, and in-memory
    /// loopback datagram queue matching Rust `virtual_*` drivers.
    MockDeterministic,
    /// POSIX.1-2008 C99 (`-std=c99 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -pedantic -O2`):
    /// `clock_gettime(CLOCK_MONOTONIC, ...)` and non-blocking `AF_INET` `SOCK_DGRAM`
    /// sockets bound strictly to `INADDR_LOOPBACK` (`127.0.0.1`).
    PosixOs,
}

#[derive(Clone, Copy, Debug, Default)]
struct ActiveDrivers {
    clock_now: bool,
    timer_arm: bool,
    timer_is_ready: bool,
    timer_cancel: bool,
    sock_bind: bool,
    sock_local_port: bool,
    sock_send_to: bool,
    sock_recv: bool,
    sock_close: bool,
}

impl ActiveDrivers {
    fn from_externs(externs: &[CodegenExtern]) -> Self {
        let mut active = Self::default();
        for ext in externs {
            match ext.name.as_str() {
                HOST_CLOCK_NOW_NS => active.clock_now = true,
                HOST_TIMER_ARM => active.timer_arm = true,
                HOST_TIMER_IS_READY => active.timer_is_ready = true,
                HOST_TIMER_CANCEL => active.timer_cancel = true,
                HOST_SOCK_BIND_LOOPBACK => active.sock_bind = true,
                HOST_SOCK_LOCAL_PORT => active.sock_local_port = true,
                HOST_SOCK_SEND_TO => active.sock_send_to = true,
                HOST_SOCK_RECV => active.sock_recv = true,
                HOST_SOCK_CLOSE => active.sock_close = true,
                _ => {}
            }
        }
        active
    }

    const fn any_timer(self) -> bool {
        self.timer_arm || self.timer_is_ready || self.timer_cancel
    }

    const fn any_clock_or_timer(self) -> bool {
        self.clock_now || self.any_timer()
    }

    const fn any_sock(self) -> bool {
        self.sock_bind
            || self.sock_local_port
            || self.sock_send_to
            || self.sock_recv
            || self.sock_close
    }

    const fn any(self) -> bool {
        self.any_clock_or_timer() || self.any_sock()
    }
}

/// Emits ISO C99 `lam_ext_host_*` function definitions strictly for the subset of
/// canonical OS driver externs present in `externs` (zero duplicate `typedef`s,
/// zero `-Wunused-function` warnings in single-TU compilation).
pub fn emit_c99_driver_impl(externs: &[CodegenExtern], mode: C99DriverMode) -> String {
    let active = ActiveDrivers::from_externs(externs);
    if !active.any() {
        return String::new();
    }

    let mut out = String::with_capacity(4096);
    match mode {
        C99DriverMode::MockDeterministic => {
            out.push_str(
                "/* Laminar ISO C99 OS Host Drivers — MockDeterministic mode (`specs/018` §3.4) */\n",
            );
        }
        C99DriverMode::PosixOs => {
            out.push_str(
                "/* Laminar POSIX.1-2008 C99 OS Host Drivers — PosixOs mode (`specs/018` §3.4) */\n",
            );
            emit_posix_includes(&mut out, active.any_clock_or_timer(), active.any_sock());
        }
    }

    emit_driver_trap_helper(&mut out);

    if active.any_clock_or_timer() {
        match mode {
            C99DriverMode::MockDeterministic => emit_mock_clock_support(&mut out),
            C99DriverMode::PosixOs => emit_posix_clock_support(&mut out),
        }
    }
    if active.any_timer() {
        emit_timer_table_support(&mut out);
    }
    if active.any_sock() {
        match mode {
            C99DriverMode::MockDeterministic => emit_mock_sock_support(&mut out),
            C99DriverMode::PosixOs => emit_posix_sock_support(&mut out),
        }
    }

    let mut emitted: BTreeSet<&str> = BTreeSet::new();
    for ext in externs {
        if !emitted.insert(ext.name.as_str()) {
            continue;
        }
        match ext.name.as_str() {
            HOST_CLOCK_NOW_NS => emit_fn_clock_now_ns(&mut out, mode),
            HOST_TIMER_ARM => emit_fn_timer_arm(&mut out, mode),
            HOST_TIMER_IS_READY => emit_fn_timer_is_ready(&mut out, mode),
            HOST_TIMER_CANCEL => emit_fn_timer_cancel(&mut out),
            HOST_SOCK_BIND_LOOPBACK => emit_fn_sock_bind(&mut out, mode),
            HOST_SOCK_LOCAL_PORT => emit_fn_sock_local_port(&mut out, mode),
            HOST_SOCK_SEND_TO => emit_fn_sock_send_to(&mut out, mode),
            HOST_SOCK_RECV => emit_fn_sock_recv(&mut out, mode),
            HOST_SOCK_CLOSE => emit_fn_sock_close(&mut out, mode),
            _ => {}
        }
    }

    out
}

/// Emits a reusable standalone C99 header template guarded by `#ifndef LAMINAR_OS_DRIVERS_H`
/// and per-function `#ifdef LAMINAR_EXT_<NAME>` macros for multi-TU C host builds.
pub fn emit_c99_driver_header(mode: C99DriverMode) -> String {
    let mut out = String::with_capacity(8192);
    out.push_str("#ifndef LAMINAR_OS_DRIVERS_H\n");
    out.push_str("#define LAMINAR_OS_DRIVERS_H\n\n");
    match mode {
        C99DriverMode::MockDeterministic => {
            out.push_str(
                "/* Reusable Laminar ISO C99 OS Host Driver Header — MockDeterministic (`specs/018` §3.4) */\n",
            );
        }
        C99DriverMode::PosixOs => {
            out.push_str(
                "/* Reusable Laminar POSIX.1-2008 C99 OS Host Driver Header — PosixOs (`specs/018` §3.4) */\n",
            );
            emit_posix_includes(&mut out, true, true);
        }
    }

    out.push_str(
        r#"#ifdef LAMINAR_EXT_ALL
#ifndef LAMINAR_EXT_HOST_CLOCK_NOW_NS
#define LAMINAR_EXT_HOST_CLOCK_NOW_NS 1
#endif
#ifndef LAMINAR_EXT_HOST_TIMER_ARM
#define LAMINAR_EXT_HOST_TIMER_ARM 1
#endif
#ifndef LAMINAR_EXT_HOST_TIMER_IS_READY
#define LAMINAR_EXT_HOST_TIMER_IS_READY 1
#endif
#ifndef LAMINAR_EXT_HOST_TIMER_CANCEL
#define LAMINAR_EXT_HOST_TIMER_CANCEL 1
#endif
#ifndef LAMINAR_EXT_HOST_SOCK_BIND_LOOPBACK
#define LAMINAR_EXT_HOST_SOCK_BIND_LOOPBACK 1
#endif
#ifndef LAMINAR_EXT_HOST_SOCK_LOCAL_PORT
#define LAMINAR_EXT_HOST_SOCK_LOCAL_PORT 1
#endif
#ifndef LAMINAR_EXT_HOST_SOCK_SEND_TO
#define LAMINAR_EXT_HOST_SOCK_SEND_TO 1
#endif
#ifndef LAMINAR_EXT_HOST_SOCK_RECV
#define LAMINAR_EXT_HOST_SOCK_RECV 1
#endif
#ifndef LAMINAR_EXT_HOST_SOCK_CLOSE
#define LAMINAR_EXT_HOST_SOCK_CLOSE 1
#endif
#endif /* LAMINAR_EXT_ALL */

"#,
    );

    emit_driver_trap_helper(&mut out);

    // Clock / Timer shared support
    out.push_str(
        "#if defined(LAMINAR_EXT_HOST_CLOCK_NOW_NS) || defined(LAMINAR_EXT_HOST_TIMER_ARM) || defined(LAMINAR_EXT_HOST_TIMER_IS_READY) || defined(LAMINAR_EXT_HOST_TIMER_CANCEL)\n",
    );
    match mode {
        C99DriverMode::MockDeterministic => emit_mock_clock_support(&mut out),
        C99DriverMode::PosixOs => emit_posix_clock_support(&mut out),
    }
    out.push_str("#endif\n\n");

    // Timer table support
    out.push_str(
        "#if defined(LAMINAR_EXT_HOST_TIMER_ARM) || defined(LAMINAR_EXT_HOST_TIMER_IS_READY) || defined(LAMINAR_EXT_HOST_TIMER_CANCEL)\n",
    );
    emit_timer_table_support(&mut out);
    out.push_str("#endif\n\n");

    // Socket support
    out.push_str(
        "#if defined(LAMINAR_EXT_HOST_SOCK_BIND_LOOPBACK) || defined(LAMINAR_EXT_HOST_SOCK_LOCAL_PORT) || defined(LAMINAR_EXT_HOST_SOCK_SEND_TO) || defined(LAMINAR_EXT_HOST_SOCK_RECV) || defined(LAMINAR_EXT_HOST_SOCK_CLOSE)\n",
    );
    match mode {
        C99DriverMode::MockDeterministic => emit_mock_sock_support(&mut out),
        C99DriverMode::PosixOs => emit_posix_sock_support(&mut out),
    }
    out.push_str("#endif\n\n");

    out.push_str("#ifdef LAMINAR_EXT_HOST_CLOCK_NOW_NS\n");
    emit_fn_clock_now_ns(&mut out, mode);
    out.push_str("#endif\n\n");

    out.push_str("#ifdef LAMINAR_EXT_HOST_TIMER_ARM\n");
    emit_fn_timer_arm(&mut out, mode);
    out.push_str("#endif\n\n");

    out.push_str("#ifdef LAMINAR_EXT_HOST_TIMER_IS_READY\n");
    emit_fn_timer_is_ready(&mut out, mode);
    out.push_str("#endif\n\n");

    out.push_str("#ifdef LAMINAR_EXT_HOST_TIMER_CANCEL\n");
    emit_fn_timer_cancel(&mut out);
    out.push_str("#endif\n\n");

    out.push_str("#ifdef LAMINAR_EXT_HOST_SOCK_BIND_LOOPBACK\n");
    emit_fn_sock_bind(&mut out, mode);
    out.push_str("#endif\n\n");

    out.push_str("#ifdef LAMINAR_EXT_HOST_SOCK_LOCAL_PORT\n");
    emit_fn_sock_local_port(&mut out, mode);
    out.push_str("#endif\n\n");

    out.push_str("#ifdef LAMINAR_EXT_HOST_SOCK_SEND_TO\n");
    emit_fn_sock_send_to(&mut out, mode);
    out.push_str("#endif\n\n");

    out.push_str("#ifdef LAMINAR_EXT_HOST_SOCK_RECV\n");
    emit_fn_sock_recv(&mut out, mode);
    out.push_str("#endif\n\n");

    out.push_str("#ifdef LAMINAR_EXT_HOST_SOCK_CLOSE\n");
    emit_fn_sock_close(&mut out, mode);
    out.push_str("#endif\n\n");

    out.push_str("#endif /* LAMINAR_OS_DRIVERS_H */\n");
    out
}

fn emit_posix_includes(out: &mut String, need_clock: bool, need_sock: bool) {
    out.push_str(
        r#"#if !defined(_POSIX_C_SOURCE) || (_POSIX_C_SOURCE < 200809L)
#undef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
"#,
    );
    if need_clock {
        out.push_str("#include <time.h>\n");
    }
    if need_sock {
        out.push_str("#include <arpa/inet.h>\n");
        out.push_str("#include <errno.h>\n");
        out.push_str("#include <fcntl.h>\n");
        out.push_str("#include <netinet/in.h>\n");
        out.push_str("#include <sys/socket.h>\n");
        out.push_str("#include <unistd.h>\n");
    }
    out.push('\n');
}

fn emit_driver_trap_helper(out: &mut String) {
    out.push_str(
        r#"static inline void lam_drv_trap(const char *msg) {
    fprintf(stderr, "LAMINAR RUNTIME TRAP [host_trap]: %s\n", msg);
    lam_rt_release_frozen();
    exit(1);
}

"#,
    );
}

fn emit_mock_clock_support(out: &mut String) {
    out.push_str(
        r#"static int64_t lam_drv_mock_clock_now = INT64_C(0);
static int64_t lam_drv_mock_clock_step = INT64_C(1);

static inline void lam_drv_mock_clock_init(int64_t start_ns, int64_t step_ns) {
    lam_drv_mock_clock_now = (start_ns >= INT64_C(0)) ? start_ns : INT64_C(0);
    lam_drv_mock_clock_step = (step_ns >= INT64_C(0)) ? step_ns : INT64_C(0);
}

static inline int64_t lam_drv_mock_clock_peek_ns(void) {
    return lam_drv_mock_clock_now;
}

static inline void lam_drv_mock_clock_advance_ns(int64_t dt) {
    if (dt <= INT64_C(0)) {
        return;
    }
    if (lam_drv_mock_clock_now > INT64_MAX - dt) {
        lam_drv_mock_clock_now = INT64_MAX;
    } else {
        lam_drv_mock_clock_now += dt;
    }
}

static inline int64_t lam_drv_mock_clock_read_ns(void) {
    int64_t cur = lam_drv_mock_clock_now;
    if (lam_drv_mock_clock_step > INT64_C(0)) {
        if (cur > INT64_MAX - lam_drv_mock_clock_step) {
            lam_drv_mock_clock_now = INT64_MAX;
        } else {
            lam_drv_mock_clock_now = cur + lam_drv_mock_clock_step;
        }
    }
    return cur;
}

"#,
    );
}

fn emit_posix_clock_support(out: &mut String) {
    out.push_str(
        r#"static bool lam_drv_posix_clock_initialized = false;
static struct timespec lam_drv_posix_clock_origin = { 0, 0 };

static inline int64_t lam_drv_posix_clock_read_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return INT64_C(0);
    }
    if (!lam_drv_posix_clock_initialized) {
        lam_drv_posix_clock_origin = ts;
        lam_drv_posix_clock_initialized = true;
        return INT64_C(0);
    }
    int64_t dsec = (int64_t)ts.tv_sec - (int64_t)lam_drv_posix_clock_origin.tv_sec;
    int64_t dnsec = (int64_t)ts.tv_nsec - (int64_t)lam_drv_posix_clock_origin.tv_nsec;
    if (dnsec < INT64_C(0)) {
        dsec -= INT64_C(1);
        dnsec += INT64_C(1000000000);
    }
    if (dsec < INT64_C(0)) {
        return INT64_C(0);
    }
    if (dsec > (INT64_MAX - dnsec) / INT64_C(1000000000)) {
        return INT64_MAX;
    }
    return dsec * INT64_C(1000000000) + dnsec;
}

"#,
    );
}

fn emit_timer_table_support(out: &mut String) {
    out.push_str(
        r#"#define LAM_DRV_MAX_TIMERS ((size_t)1024U)

typedef struct {
    bool active;
    uint64_t handle_id;
    int64_t deadline_ns;
} lam_drv_timer_entry_t;

static lam_drv_timer_entry_t lam_drv_timers[LAM_DRV_MAX_TIMERS];

static inline lam_drv_timer_entry_t *lam_drv_timer_find(uint64_t handle_id) {
    for (size_t i = (size_t)0U; i < LAM_DRV_MAX_TIMERS; i++) {
        if (lam_drv_timers[i].active && lam_drv_timers[i].handle_id == handle_id) {
            return &lam_drv_timers[i];
        }
    }
    return NULL;
}

static inline lam_drv_timer_entry_t *lam_drv_timer_alloc_slot(void) {
    for (size_t i = (size_t)0U; i < LAM_DRV_MAX_TIMERS; i++) {
        if (!lam_drv_timers[i].active) {
            return &lam_drv_timers[i];
        }
    }
    return NULL;
}

"#,
    );
}

fn emit_mock_sock_support(out: &mut String) {
    out.push_str(
        r#"#define LAM_DRV_MAX_SOCKETS ((size_t)256U)
#define LAM_DRV_EPHEMERAL_START ((uint16_t)40000U)

typedef struct lam_drv_dgram {
    uint8_t *data;
    size_t len;
    struct lam_drv_dgram *next;
} lam_drv_dgram_t;

typedef struct {
    bool active;
    uint64_t handle_id;
    uint16_t port;
    lam_drv_dgram_t *q_head;
    lam_drv_dgram_t *q_tail;
} lam_drv_mock_sock_t;

static lam_drv_mock_sock_t lam_drv_mock_socks[LAM_DRV_MAX_SOCKETS];
static uint16_t lam_drv_mock_next_ephemeral = LAM_DRV_EPHEMERAL_START;

static inline lam_drv_mock_sock_t *lam_drv_mock_sock_find_id(uint64_t handle_id) {
    for (size_t i = (size_t)0U; i < LAM_DRV_MAX_SOCKETS; i++) {
        if (lam_drv_mock_socks[i].active && lam_drv_mock_socks[i].handle_id == handle_id) {
            return &lam_drv_mock_socks[i];
        }
    }
    return NULL;
}

static inline lam_drv_mock_sock_t *lam_drv_mock_sock_find_port(uint16_t port) {
    for (size_t i = (size_t)0U; i < LAM_DRV_MAX_SOCKETS; i++) {
        if (lam_drv_mock_socks[i].active && lam_drv_mock_socks[i].port == port) {
            return &lam_drv_mock_socks[i];
        }
    }
    return NULL;
}

static inline lam_drv_mock_sock_t *lam_drv_mock_sock_alloc_slot(void) {
    for (size_t i = (size_t)0U; i < LAM_DRV_MAX_SOCKETS; i++) {
        if (!lam_drv_mock_socks[i].active) {
            return &lam_drv_mock_socks[i];
        }
    }
    return NULL;
}

static inline uint16_t lam_drv_mock_choose_port(int64_t requested) {
    if (requested < INT64_C(0) || requested > INT64_C(65535)) {
        lam_drv_trap("`host_sock_bind_loopback` port out of range 0..=65535");
    }
    if (requested != INT64_C(0)) {
        uint16_t p = (uint16_t)requested;
        if (lam_drv_mock_sock_find_port(p) != NULL) {
            lam_drv_trap("`host_sock_bind_loopback` loopback port already bound");
        }
        return p;
    }
    uint32_t span = (uint32_t)65535U - (uint32_t)LAM_DRV_EPHEMERAL_START + (uint32_t)1U;
    uint16_t cand = lam_drv_mock_next_ephemeral;
    for (uint32_t i = (uint32_t)0U; i < span; i++) {
        if (lam_drv_mock_sock_find_port(cand) == NULL) {
            lam_drv_mock_next_ephemeral =
                (cand == (uint16_t)65535U) ? LAM_DRV_EPHEMERAL_START : (uint16_t)(cand + 1U);
            return cand;
        }
        cand = (cand == (uint16_t)65535U) ? LAM_DRV_EPHEMERAL_START : (uint16_t)(cand + 1U);
    }
    lam_drv_trap("`host_sock_bind_loopback` exhausted virtual ephemeral loopback ports");
    return (uint16_t)0U;
}

"#,
    );
}

fn emit_posix_sock_support(out: &mut String) {
    out.push_str(
        r#"#define LAM_DRV_MAX_SOCKETS ((size_t)256U)
#define LAM_DRV_MAX_UDP_RECV ((size_t)65535U)

typedef struct {
    bool active;
    uint64_t handle_id;
    int fd;
    uint16_t port;
} lam_drv_posix_sock_t;

static lam_drv_posix_sock_t lam_drv_posix_socks[LAM_DRV_MAX_SOCKETS];

static inline lam_drv_posix_sock_t *lam_drv_posix_sock_find_id(uint64_t handle_id) {
    for (size_t i = (size_t)0U; i < LAM_DRV_MAX_SOCKETS; i++) {
        if (lam_drv_posix_socks[i].active && lam_drv_posix_socks[i].handle_id == handle_id) {
            return &lam_drv_posix_socks[i];
        }
    }
    return NULL;
}

static inline lam_drv_posix_sock_t *lam_drv_posix_sock_alloc_slot(void) {
    for (size_t i = (size_t)0U; i < LAM_DRV_MAX_SOCKETS; i++) {
        if (!lam_drv_posix_socks[i].active) {
            return &lam_drv_posix_socks[i];
        }
    }
    return NULL;
}

"#,
    );
}

fn emit_fn_clock_now_ns(out: &mut String, mode: C99DriverMode) {
    let reader = match mode {
        C99DriverMode::MockDeterministic => "lam_drv_mock_clock_read_ns()",
        C99DriverMode::PosixOs => "lam_drv_posix_clock_read_ns()",
    };
    out.push_str("int64_t lam_ext_host_clock_now_ns(void) {\n");
    out.push_str("    return ");
    out.push_str(reader);
    out.push_str(";\n}\n\n");
}

fn emit_fn_timer_arm(out: &mut String, mode: C99DriverMode) {
    let reader = match mode {
        C99DriverMode::MockDeterministic => "lam_drv_mock_clock_read_ns()",
        C99DriverMode::PosixOs => "lam_drv_posix_clock_read_ns()",
    };
    out.push_str("lam_handle_t lam_ext_host_timer_arm(int64_t r_in_0) {\n");
    out.push_str(
        r#"    if (r_in_0 < INT64_C(0)) {
        lam_drv_trap("`host_timer_arm` requires delay_ns >= 0");
    }
    lam_drv_timer_entry_t *slot = lam_drv_timer_alloc_slot();
    if (slot == NULL) {
        lam_trap_oom("host_timer_arm");
    }
"#,
    );
    out.push_str("    int64_t now = ");
    out.push_str(reader);
    out.push_str(";\n");
    out.push_str(
        r#"    int64_t deadline = (now > INT64_MAX - r_in_0) ? INT64_MAX : (now + r_in_0);
    lam_handle_t h = lam_alloc_handle("timer");
    slot->active = true;
    slot->handle_id = h.id;
    slot->deadline_ns = deadline;
    return h;
}

"#,
    );
}

fn emit_fn_timer_is_ready(out: &mut String, mode: C99DriverMode) {
    let reader = match mode {
        C99DriverMode::MockDeterministic => "lam_drv_mock_clock_read_ns()",
        C99DriverMode::PosixOs => "lam_drv_posix_clock_read_ns()",
    };
    out.push_str(
        "lam_ret_ext_host_timer_is_ready_t lam_ext_host_timer_is_ready(lam_handle_t r_in_0) {\n",
    );
    out.push_str(
        r#"    lam_drv_timer_entry_t *slot = lam_drv_timer_find(r_in_0.id);
    if (slot == NULL) {
        lam_drv_trap("`host_timer_is_ready` received unknown timer handle");
    }
"#,
    );
    out.push_str("    int64_t now = ");
    out.push_str(reader);
    out.push_str(";\n");
    out.push_str(
        r#"    bool ready = (now >= slot->deadline_ns);
    return (lam_ret_ext_host_timer_is_ready_t){ .out_0 = ready, .out_1 = r_in_0 };
}

"#,
    );
}

fn emit_fn_timer_cancel(out: &mut String) {
    out.push_str(
        r#"void lam_ext_host_timer_cancel(lam_handle_t r_in_0) {
    lam_drv_timer_entry_t *slot = lam_drv_timer_find(r_in_0.id);
    if (slot == NULL) {
        lam_drv_trap("`host_timer_cancel` received unknown timer handle");
    }
    slot->active = false;
    slot->handle_id = UINT64_C(0);
    slot->deadline_ns = INT64_C(0);
    lam_close_handle_void(r_in_0);
}

"#,
    );
}

fn emit_fn_sock_bind(out: &mut String, mode: C99DriverMode) {
    match mode {
        C99DriverMode::MockDeterministic => {
            out.push_str(
                r#"lam_handle_t lam_ext_host_sock_bind_loopback(int64_t r_in_0) {
    uint16_t bound_port = lam_drv_mock_choose_port(r_in_0);
    lam_drv_mock_sock_t *slot = lam_drv_mock_sock_alloc_slot();
    if (slot == NULL) {
        lam_trap_oom("host_sock_bind_loopback");
    }
    lam_handle_t h = lam_alloc_handle("vsock");
    slot->active = true;
    slot->handle_id = h.id;
    slot->port = bound_port;
    slot->q_head = NULL;
    slot->q_tail = NULL;
    return h;
}

"#,
            );
        }
        C99DriverMode::PosixOs => {
            out.push_str(
                r#"lam_handle_t lam_ext_host_sock_bind_loopback(int64_t r_in_0) {
    if (r_in_0 < INT64_C(0) || r_in_0 > INT64_C(65535)) {
        lam_drv_trap("`host_sock_bind_loopback` port out of range 0..=65535");
    }
    lam_drv_posix_sock_t *slot = lam_drv_posix_sock_alloc_slot();
    if (slot == NULL) {
        lam_trap_oom("host_sock_bind_loopback");
    }
    int fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (fd < 0) {
        lam_drv_trap("`host_sock_bind_loopback` socket(AF_INET, SOCK_DGRAM) failed");
    }
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0 || fcntl(fd, F_SETFL, flags | O_NONBLOCK) != 0) {
        (void)close(fd);
        lam_drv_trap("`host_sock_bind_loopback` fcntl(O_NONBLOCK) failed");
    }
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = htons((uint16_t)r_in_0);
    if (bind(fd, (const struct sockaddr *)&addr, (socklen_t)sizeof(addr)) != 0) {
        (void)close(fd);
        lam_drv_trap("`host_sock_bind_loopback` bind(127.0.0.1) failed");
    }
    struct sockaddr_in bound;
    socklen_t blen = (socklen_t)sizeof(bound);
    memset(&bound, 0, sizeof(bound));
    if (getsockname(fd, (struct sockaddr *)&bound, &blen) != 0) {
        (void)close(fd);
        lam_drv_trap("`host_sock_bind_loopback` getsockname failed");
    }
    lam_handle_t h = lam_alloc_handle("osudp");
    slot->active = true;
    slot->handle_id = h.id;
    slot->fd = fd;
    slot->port = ntohs(bound.sin_port);
    return h;
}

"#,
            );
        }
    }
}

fn emit_fn_sock_local_port(out: &mut String, mode: C99DriverMode) {
    match mode {
        C99DriverMode::MockDeterministic => {
            out.push_str(
                r#"lam_ret_ext_host_sock_local_port_t lam_ext_host_sock_local_port(lam_handle_t r_in_0) {
    lam_drv_mock_sock_t *slot = lam_drv_mock_sock_find_id(r_in_0.id);
    if (slot == NULL) {
        lam_drv_trap("`host_sock_local_port` received unknown socket handle");
    }
    return (lam_ret_ext_host_sock_local_port_t){ .out_0 = (int64_t)slot->port, .out_1 = r_in_0 };
}

"#,
            );
        }
        C99DriverMode::PosixOs => {
            out.push_str(
                r#"lam_ret_ext_host_sock_local_port_t lam_ext_host_sock_local_port(lam_handle_t r_in_0) {
    lam_drv_posix_sock_t *slot = lam_drv_posix_sock_find_id(r_in_0.id);
    if (slot == NULL) {
        lam_drv_trap("`host_sock_local_port` received unknown socket handle");
    }
    return (lam_ret_ext_host_sock_local_port_t){ .out_0 = (int64_t)slot->port, .out_1 = r_in_0 };
}

"#,
            );
        }
    }
}

fn emit_fn_sock_send_to(out: &mut String, mode: C99DriverMode) {
    match mode {
        C99DriverMode::MockDeterministic => {
            out.push_str(
                r#"lam_ret_ext_host_sock_send_to_t lam_ext_host_sock_send_to(
    lam_handle_t r_in_0,
    int64_t r_in_1,
    lam_bytes_t r_in_2
) {
    if (lam_drv_mock_sock_find_id(r_in_0.id) == NULL) {
        lam_drv_trap("`host_sock_send_to` received unknown socket handle");
    }
    if (r_in_1 < INT64_C(0) || r_in_1 > INT64_C(65535)) {
        lam_drv_trap("`host_sock_send_to` dst_port out of range 0..=65535");
    }
    int64_t n = (r_in_2.len > INT64_C(0)) ? r_in_2.len : INT64_C(0);
    lam_drv_mock_sock_t *dst = lam_drv_mock_sock_find_port((uint16_t)r_in_1);
    if (dst != NULL) {
        lam_drv_dgram_t *dg = (lam_drv_dgram_t *)malloc(sizeof(lam_drv_dgram_t));
        if (dg == NULL) {
            lam_trap_oom("host_sock_send_to");
        }
        dg->len = (size_t)n;
        dg->next = NULL;
        if (n > INT64_C(0)) {
            dg->data = (uint8_t *)malloc((size_t)n);
            if (dg->data == NULL) {
                free(dg);
                lam_trap_oom("host_sock_send_to");
            }
            for (int64_t i = INT64_C(0); i < n; i++) {
                dg->data[i] = (uint8_t)((uint64_t)r_in_2.data[r_in_2.offset + i] & UINT64_C(0xFF));
            }
        } else {
            dg->data = NULL;
        }
        if (dst->q_tail != NULL) {
            dst->q_tail->next = dg;
        } else {
            dst->q_head = dg;
        }
        dst->q_tail = dg;
    }
    return (lam_ret_ext_host_sock_send_to_t){ .out_0 = n, .out_1 = r_in_0 };
}

"#,
            );
        }
        C99DriverMode::PosixOs => {
            out.push_str(
                r#"lam_ret_ext_host_sock_send_to_t lam_ext_host_sock_send_to(
    lam_handle_t r_in_0,
    int64_t r_in_1,
    lam_bytes_t r_in_2
) {
    lam_drv_posix_sock_t *slot = lam_drv_posix_sock_find_id(r_in_0.id);
    if (slot == NULL) {
        lam_drv_trap("`host_sock_send_to` received unknown socket handle");
    }
    if (r_in_1 < INT64_C(0) || r_in_1 > INT64_C(65535)) {
        lam_drv_trap("`host_sock_send_to` dst_port out of range 0..=65535");
    }
    struct sockaddr_in dst;
    memset(&dst, 0, sizeof(dst));
    dst.sin_family = AF_INET;
    dst.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    dst.sin_port = htons((uint16_t)r_in_1);
    int64_t n = (r_in_2.len > INT64_C(0)) ? r_in_2.len : INT64_C(0);
    ssize_t sent = (ssize_t)0;
    if (n == INT64_C(0)) {
        uint8_t dummy = (uint8_t)0U;
        sent = sendto(slot->fd, &dummy, (size_t)0U, 0, (const struct sockaddr *)&dst, (socklen_t)sizeof(dst));
    } else {
        uint8_t *raw = (uint8_t *)malloc((size_t)n);
        if (raw == NULL) {
            lam_trap_oom("host_sock_send_to");
        }
        for (int64_t i = INT64_C(0); i < n; i++) {
            raw[i] = (uint8_t)((uint64_t)r_in_2.data[r_in_2.offset + i] & UINT64_C(0xFF));
        }
        sent = sendto(slot->fd, raw, (size_t)n, 0, (const struct sockaddr *)&dst, (socklen_t)sizeof(dst));
        free(raw);
    }
    int64_t sent_i64 = INT64_C(0);
    if (sent < (ssize_t)0) {
        if (errno != EAGAIN && errno != EWOULDBLOCK) {
            lam_drv_trap("`host_sock_send_to` sendto(127.0.0.1) failed");
        }
        sent_i64 = INT64_C(0);
    } else {
        sent_i64 = ((int64_t)sent > n) ? n : (int64_t)sent;
    }
    return (lam_ret_ext_host_sock_send_to_t){ .out_0 = sent_i64, .out_1 = r_in_0 };
}

"#,
            );
        }
    }
}

fn emit_fn_sock_recv(out: &mut String, mode: C99DriverMode) {
    match mode {
        C99DriverMode::MockDeterministic => {
            out.push_str(
                r#"lam_ret_ext_host_sock_recv_t lam_ext_host_sock_recv(
    lam_handle_t r_in_0,
    int64_t r_in_1
) {
    lam_drv_mock_sock_t *slot = lam_drv_mock_sock_find_id(r_in_0.id);
    if (slot == NULL) {
        lam_drv_trap("`host_sock_recv` received unknown socket handle");
    }
    if (r_in_1 < INT64_C(0)) {
        lam_drv_trap("`host_sock_recv` requires max_len >= 0");
    }
    if (slot->q_head == NULL) {
        return (lam_ret_ext_host_sock_recv_t){ .out_0 = lam_bytes_empty(), .out_1 = r_in_0 };
    }
    lam_drv_dgram_t *dg = slot->q_head;
    slot->q_head = dg->next;
    if (slot->q_head == NULL) {
        slot->q_tail = NULL;
    }
    size_t take = dg->len;
    if ((uint64_t)r_in_1 < (uint64_t)take) {
        take = (size_t)r_in_1;
    }
    lam_bytes_t rx = lam_bytes_empty();
    if (take > (size_t)0U) {
        int64_t *words = (int64_t *)malloc(take * sizeof(int64_t));
        if (words == NULL) {
            free(dg->data);
            free(dg);
            lam_trap_oom("host_sock_recv");
        }
        for (size_t i = (size_t)0U; i < take; i++) {
            words[i] = (int64_t)dg->data[i];
        }
        lam_buf_t b = lam_alloc_buf_from_words(words, (int64_t)take);
        free(words);
        rx = lam_freeze_buf(b);
    }
    free(dg->data);
    free(dg);
    return (lam_ret_ext_host_sock_recv_t){ .out_0 = rx, .out_1 = r_in_0 };
}

"#,
            );
        }
        C99DriverMode::PosixOs => {
            out.push_str(
                r#"lam_ret_ext_host_sock_recv_t lam_ext_host_sock_recv(
    lam_handle_t r_in_0,
    int64_t r_in_1
) {
    lam_drv_posix_sock_t *slot = lam_drv_posix_sock_find_id(r_in_0.id);
    if (slot == NULL) {
        lam_drv_trap("`host_sock_recv` received unknown socket handle");
    }
    if (r_in_1 < INT64_C(0)) {
        lam_drv_trap("`host_sock_recv` requires max_len >= 0");
    }
    if (r_in_1 == INT64_C(0)) {
        uint8_t dummy = (uint8_t)0U;
        ssize_t n0 = recvfrom(slot->fd, &dummy, (size_t)0U, 0, NULL, NULL);
        if (n0 < (ssize_t)0 && errno != EAGAIN && errno != EWOULDBLOCK) {
            lam_drv_trap("`host_sock_recv` recvfrom failed");
        }
        return (lam_ret_ext_host_sock_recv_t){ .out_0 = lam_bytes_empty(), .out_1 = r_in_0 };
    }
    size_t buf_len = ((uint64_t)r_in_1 > (uint64_t)LAM_DRV_MAX_UDP_RECV)
        ? LAM_DRV_MAX_UDP_RECV
        : (size_t)r_in_1;
    uint8_t *raw = (uint8_t *)malloc(buf_len);
    if (raw == NULL) {
        lam_trap_oom("host_sock_recv");
    }
    ssize_t n = recvfrom(slot->fd, raw, buf_len, 0, NULL, NULL);
    if (n < (ssize_t)0) {
        int saved_errno = errno;
        free(raw);
        if (saved_errno == EAGAIN || saved_errno == EWOULDBLOCK) {
            return (lam_ret_ext_host_sock_recv_t){ .out_0 = lam_bytes_empty(), .out_1 = r_in_0 };
        }
        lam_drv_trap("`host_sock_recv` recvfrom failed");
    }
    if (n == (ssize_t)0) {
        free(raw);
        return (lam_ret_ext_host_sock_recv_t){ .out_0 = lam_bytes_empty(), .out_1 = r_in_0 };
    }
    size_t take = ((size_t)n > buf_len) ? buf_len : (size_t)n;
    int64_t *words = (int64_t *)malloc(take * sizeof(int64_t));
    if (words == NULL) {
        free(raw);
        lam_trap_oom("host_sock_recv");
    }
    for (size_t i = (size_t)0U; i < take; i++) {
        words[i] = (int64_t)raw[i];
    }
    free(raw);
    lam_buf_t b = lam_alloc_buf_from_words(words, (int64_t)take);
    free(words);
    lam_bytes_t rx = lam_freeze_buf(b);
    return (lam_ret_ext_host_sock_recv_t){ .out_0 = rx, .out_1 = r_in_0 };
}

"#,
            );
        }
    }
}

fn emit_fn_sock_close(out: &mut String, mode: C99DriverMode) {
    match mode {
        C99DriverMode::MockDeterministic => {
            out.push_str(
                r#"void lam_ext_host_sock_close(lam_handle_t r_in_0) {
    lam_drv_mock_sock_t *slot = lam_drv_mock_sock_find_id(r_in_0.id);
    if (slot == NULL) {
        lam_drv_trap("`host_sock_close` received unknown socket handle");
    }
    lam_drv_dgram_t *cur = slot->q_head;
    while (cur != NULL) {
        lam_drv_dgram_t *next = cur->next;
        free(cur->data);
        free(cur);
        cur = next;
    }
    slot->active = false;
    slot->handle_id = UINT64_C(0);
    slot->port = (uint16_t)0U;
    slot->q_head = NULL;
    slot->q_tail = NULL;
    lam_close_handle_void(r_in_0);
}

"#,
            );
        }
        C99DriverMode::PosixOs => {
            out.push_str(
                r#"void lam_ext_host_sock_close(lam_handle_t r_in_0) {
    lam_drv_posix_sock_t *slot = lam_drv_posix_sock_find_id(r_in_0.id);
    if (slot == NULL) {
        lam_drv_trap("`host_sock_close` received unknown socket handle");
    }
    (void)close(slot->fd);
    slot->active = false;
    slot->handle_id = UINT64_C(0);
    slot->fd = -1;
    slot->port = (uint16_t)0U;
    lam_close_handle_void(r_in_0);
}

"#,
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use laminar_core::{PlainType, Span};

    use super::{
        emit_c99_driver_header, emit_c99_driver_impl, C99DriverMode, HOST_CLOCK_NOW_NS,
        HOST_SOCK_BIND_LOOPBACK, HOST_TIMER_ARM,
    };
    use crate::CodegenExtern;

    #[test]
    fn driver_impl_emits_only_requested_subset_with_zero_duplicate_typedefs() {
        let non_driver = CodegenExtern {
            name: "read_u16_be".into(),
            inputs: vec![PlainType::int()],
            outputs: vec![PlainType::int()],
            span: Span::synthetic("read_u16_be"),
        };
        assert!(
            emit_c99_driver_impl(
                std::slice::from_ref(&non_driver),
                C99DriverMode::MockDeterministic
            )
            .is_empty()
        );

        let clock_only = CodegenExtern {
            name: HOST_CLOCK_NOW_NS.into(),
            inputs: vec![],
            outputs: vec![PlainType::int()],
            span: Span::synthetic(HOST_CLOCK_NOW_NS),
        };
        let impl_c = emit_c99_driver_impl(&[non_driver, clock_only], C99DriverMode::MockDeterministic);
        assert!(impl_c.contains("lam_ext_host_clock_now_ns"));
        assert!(impl_c.contains("lam_drv_mock_clock_init"));
        assert!(!impl_c.contains("lam_ext_host_timer_arm"));
        assert!(!impl_c.contains("lam_ext_host_sock_bind_loopback"));
        assert!(!impl_c.contains("lam_ret_ext_host_"));
        assert!(!impl_c.contains("<sys/socket.h>"));

        let posix_c = emit_c99_driver_impl(
            &[
                CodegenExtern {
                    name: HOST_TIMER_ARM.into(),
                    inputs: vec![PlainType::int()],
                    outputs: vec![PlainType::resource("Handle")],
                    span: Span::synthetic(HOST_TIMER_ARM),
                },
                CodegenExtern {
                    name: HOST_SOCK_BIND_LOOPBACK.into(),
                    inputs: vec![PlainType::int()],
                    outputs: vec![PlainType::resource("Handle")],
                    span: Span::synthetic(HOST_SOCK_BIND_LOOPBACK),
                },
            ],
            C99DriverMode::PosixOs,
        );
        assert!(posix_c.contains("CLOCK_MONOTONIC"));
        assert!(posix_c.contains("INADDR_LOOPBACK"));
        assert!(posix_c.contains("lam_ext_host_timer_arm"));
        assert!(posix_c.contains("lam_ext_host_sock_bind_loopback"));
        assert!(!posix_c.contains("lam_ext_host_sock_close"));
    }

    #[test]
    fn driver_header_contains_guards_and_all_nine_feature_macros() {
        for mode in [C99DriverMode::MockDeterministic, C99DriverMode::PosixOs] {
            let hdr = emit_c99_driver_header(mode);
            assert!(hdr.contains("#ifndef LAMINAR_OS_DRIVERS_H"));
            assert!(hdr.contains("#define LAMINAR_OS_DRIVERS_H"));
            assert!(hdr.contains("#ifdef LAMINAR_EXT_ALL"));
            for mac in [
                "LAMINAR_EXT_HOST_CLOCK_NOW_NS",
                "LAMINAR_EXT_HOST_TIMER_ARM",
                "LAMINAR_EXT_HOST_TIMER_IS_READY",
                "LAMINAR_EXT_HOST_TIMER_CANCEL",
                "LAMINAR_EXT_HOST_SOCK_BIND_LOOPBACK",
                "LAMINAR_EXT_HOST_SOCK_LOCAL_PORT",
                "LAMINAR_EXT_HOST_SOCK_SEND_TO",
                "LAMINAR_EXT_HOST_SOCK_RECV",
                "LAMINAR_EXT_HOST_SOCK_CLOSE",
            ] {
                assert!(hdr.contains(mac), "missing {mac} in header for {mode:?}");
            }
            assert!(!hdr.contains("typedef struct {\n    bool out_0;"));
        }
    }
}
