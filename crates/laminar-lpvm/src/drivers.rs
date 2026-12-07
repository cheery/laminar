//! Reusable `#![forbid(unsafe_code)]` pure-`std` OS Host Drivers for monotonic clocks,
//! deadline timers, and loopback UDP sockets (`specs/018-bitwise-and-monitored-c99-ffi.md` §3).
//!
//! All three drivers support both deterministic virtual/mock execution (zero OS FDs,
//! 100% deterministic under sandboxes and `1`-vs-`N` parallel replay) and real OS
//! (`Instant` / `127.0.0.1` non-blocking `UdpSocket`) execution. Every registered callback
//! uses `HostRegistry::register_sync_raw` (`Send + Sync`) with `HostPurity::EffectRoot`.

use std::collections::{BTreeMap, VecDeque};
use std::io::ErrorKind;
use std::net::{Ipv4Addr, SocketAddrV4, UdpSocket};
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use laminar_core::{Diagnostic, PlainType};

use crate::eval::{RtVal, LANE_ID_FLAG};
use crate::host::{HostHandle, HostPurity, HostRegistry, HostTrap, OwnedHandle, SharedBytes};
use crate::prim::{frozen_bytes_type, ExternSig};

/// Canonical extern name for [`ClockDriver`] monotonic nanosecond reads.
pub const HOST_CLOCK_NOW_NS: &str = "host_clock_now_ns";
/// Canonical extern name for [`TimerDriver`] deadline arming.
pub const HOST_TIMER_ARM: &str = "host_timer_arm";
/// Canonical extern name for [`TimerDriver`] readiness polling.
pub const HOST_TIMER_IS_READY: &str = "host_timer_is_ready";
/// Canonical extern name for [`TimerDriver`] handle cancellation.
pub const HOST_TIMER_CANCEL: &str = "host_timer_cancel";
/// Canonical extern name for [`LoopbackSocketDriver`] socket binding (`127.0.0.1`).
pub const HOST_SOCK_BIND_LOOPBACK: &str = "host_sock_bind_loopback";
/// Canonical extern name for [`LoopbackSocketDriver`] local port inspection.
pub const HOST_SOCK_LOCAL_PORT: &str = "host_sock_local_port";
/// Canonical extern name for [`LoopbackSocketDriver`] datagram transmission.
pub const HOST_SOCK_SEND_TO: &str = "host_sock_send_to";
/// Canonical extern name for [`LoopbackSocketDriver`] non-blocking datagram reception.
pub const HOST_SOCK_RECV: &str = "host_sock_recv";
/// Canonical extern name for [`LoopbackSocketDriver`] socket closure.
pub const HOST_SOCK_CLOSE: &str = "host_sock_close";

const VIRTUAL_EPHEMERAL_START: u16 = 40_000;
const MAX_UDP_RECV_BUF: usize = 65_535;

// ============================================================================
// 1. Monotonic Clock Driver (`ClockDriver`)
// ============================================================================

#[derive(Debug)]
enum ClockBackend {
    Virtual { now_ns: AtomicI64, step_ns: i64 },
    OsMonotonic { origin: Instant },
}

/// Reusable `Send + Sync` monotonic nanosecond clock driver supporting deterministic
/// virtual post-increment clocks (`virtual_at`) and real OS `Instant` clocks
/// (`os_monotonic`) (`specs/018-bitwise-and-monitored-c99-ffi.md` §3.2).
#[derive(Clone, Debug)]
pub struct ClockDriver {
    backend: Arc<ClockBackend>,
}

impl ClockDriver {
    /// Creates a deterministic virtual monotonic clock initialized at `start_ns` with
    /// per-read post-increment `step_ns` (both must be `>= 0`).
    ///
    /// Each observation via [`ClockDriver::now_ns`], `host_clock_now_ns`, or a linked
    /// [`TimerDriver`] returns the current counter and post-increments it by `step_ns`
    /// (saturating at `i64::MAX`).
    pub fn virtual_at(start_ns: i64, step_ns: i64) -> Self {
        assert!(
            start_ns >= 0,
            "ClockDriver::virtual_at requires start_ns >= 0, got {start_ns}"
        );
        assert!(
            step_ns >= 0,
            "ClockDriver::virtual_at requires step_ns >= 0, got {step_ns}"
        );
        Self {
            backend: Arc::new(ClockBackend::Virtual {
                now_ns: AtomicI64::new(start_ns),
                step_ns,
            }),
        }
    }

    /// Creates a real OS monotonic clock anchored at `Instant::now()` (nanoseconds since
    /// creation, saturating at `i64::MAX`).
    pub fn os_monotonic() -> Self {
        Self {
            backend: Arc::new(ClockBackend::OsMonotonic {
                origin: Instant::now(),
            }),
        }
    }

    /// Observes the current monotonic timestamp in nanoseconds (`>= 0`).
    ///
    /// In virtual mode, atomically returns the current counter and post-increments it
    /// by `step_ns` (saturating at `i64::MAX`).
    pub fn now_ns(&self) -> i64 {
        match self.backend.as_ref() {
            ClockBackend::Virtual { now_ns, step_ns } => {
                if *step_ns == 0 {
                    now_ns.load(Ordering::SeqCst)
                } else {
                    let mut cur = now_ns.load(Ordering::SeqCst);
                    loop {
                        let next = cur.saturating_add(*step_ns);
                        match now_ns.compare_exchange_weak(
                            cur,
                            next,
                            Ordering::SeqCst,
                            Ordering::SeqCst,
                        ) {
                            Ok(_) => return cur,
                            Err(actual) => cur = actual,
                        }
                    }
                }
            }
            ClockBackend::OsMonotonic { origin } => {
                i64::try_from(origin.elapsed().as_nanos()).unwrap_or(i64::MAX)
            }
        }
    }

    /// Reads the current monotonic timestamp without advancing a virtual clock.
    pub fn peek_ns(&self) -> i64 {
        match self.backend.as_ref() {
            ClockBackend::Virtual { now_ns, .. } => now_ns.load(Ordering::SeqCst),
            ClockBackend::OsMonotonic { origin } => {
                i64::try_from(origin.elapsed().as_nanos()).unwrap_or(i64::MAX)
            }
        }
    }

    /// Manually advances a virtual clock by `dt` nanoseconds (`dt >= 0`, saturating at
    /// `i64::MAX`). No-op in [`ClockDriver::os_monotonic`] mode.
    pub fn advance_ns(&self, dt: i64) {
        assert!(
            dt >= 0,
            "ClockDriver::advance_ns requires dt >= 0, got {dt}"
        );
        if let ClockBackend::Virtual { now_ns, .. } = self.backend.as_ref() {
            let mut cur = now_ns.load(Ordering::SeqCst);
            loop {
                let next = cur.saturating_add(dt);
                match now_ns.compare_exchange_weak(
                    cur,
                    next,
                    Ordering::SeqCst,
                    Ordering::SeqCst,
                ) {
                    Ok(_) => break,
                    Err(actual) => cur = actual,
                }
            }
        }
    }

    /// Registers `host_clock_now_ns( ; Int)` onto `host` with `Send + Sync`
    /// `HostPurity::EffectRoot`.
    pub fn register(&self, host: &mut HostRegistry) -> Result<(), Box<Diagnostic>> {
        let clock = self.clone();
        host.register_sync_raw(
            ExternSig::new(HOST_CLOCK_NOW_NS, vec![], vec![PlainType::int()]),
            HostPurity::EffectRoot,
            move |_ctx, args| {
                expect_arity(HOST_CLOCK_NOW_NS, &args, 0)?;
                Ok(vec![RtVal::Int(clock.now_ns())])
            },
        )
    }
}

// ============================================================================
// 2. Monotonic Deadline Timer Driver (`TimerDriver`)
// ============================================================================

#[derive(Debug)]
struct TimerTable {
    next_slot: u64,
    deadlines: BTreeMap<u64, i64>,
    /// Secondary lane-minted token lookup so handles minted inside parallel worker
    /// lanes (`LANE_ID_FLAG`) remain resolvable after canonical tag-commit ID remapping.
    lane_tokens: BTreeMap<String, u64>,
}

impl TimerTable {
    fn new() -> Self {
        Self {
            next_slot: 1,
            deadlines: BTreeMap::new(),
            lane_tokens: BTreeMap::new(),
        }
    }

    fn alloc_label(&mut self, deadline: i64) -> String {
        let slot = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        format!("timer:{slot}@{deadline}")
    }

    fn insert(&mut self, handle_id: u64, label: &str, deadline: i64) {
        self.deadlines.insert(handle_id, deadline);
        if (handle_id & LANE_ID_FLAG) != 0 {
            self.lane_tokens.insert(label.to_string(), handle_id);
        }
    }

    fn resolve_key(&mut self, handle_id: u64, label: &str) -> Option<u64> {
        if self.deadlines.contains_key(&handle_id) {
            return Some(handle_id);
        }
        if let Some(old_lane_id) = self.lane_tokens.remove(label) {
            if let Some(deadline) = self.deadlines.remove(&old_lane_id) {
                self.deadlines.insert(handle_id, deadline);
                return Some(handle_id);
            }
        }
        None
    }

    fn deadline_of(&mut self, handle_id: u64, label: &str) -> Option<i64> {
        let key = self.resolve_key(handle_id, label)?;
        self.deadlines.get(&key).copied()
    }

    fn remove(&mut self, handle_id: u64, label: &str) -> Option<i64> {
        let key = self.resolve_key(handle_id, label)?;
        self.lane_tokens.remove(label);
        self.deadlines.remove(&key)
    }
}

/// Reusable `Send + Sync` monotonic deadline timer driver backed by a [`ClockDriver`]
/// (`specs/018-bitwise-and-monitored-c99-ffi.md` §3.2).
#[derive(Clone, Debug)]
pub struct TimerDriver {
    clock: ClockDriver,
    table: Arc<Mutex<TimerTable>>,
}

impl TimerDriver {
    /// Creates a [`TimerDriver`] sharing `clock` (virtual or OS monotonic).
    pub fn with_clock(clock: ClockDriver) -> Self {
        Self {
            clock,
            table: Arc::new(Mutex::new(TimerTable::new())),
        }
    }

    /// Returns a reference to the underlying [`ClockDriver`].
    pub fn clock(&self) -> &ClockDriver {
        &self.clock
    }

    /// Returns the number of currently armed, uncancelled timer handles.
    pub fn active_count(&self) -> usize {
        self.table
            .lock()
            .map(|t| t.deadlines.len())
            .unwrap_or(0)
    }

    /// Registers `host_timer_arm`, `host_timer_is_ready`, and `host_timer_cancel`
    /// onto `host` with `Send + Sync` `HostPurity::EffectRoot`.
    pub fn register(&self, host: &mut HostRegistry) -> Result<(), Box<Diagnostic>> {
        let handle_ty = PlainType::resource("Handle");

        // 1. host_timer_arm(delay_ns: Int) -> Handle
        {
            let clock = self.clock.clone();
            let table = Arc::clone(&self.table);
            host.register_sync_raw(
                ExternSig::new(
                    HOST_TIMER_ARM,
                    vec![PlainType::int()],
                    vec![handle_ty.clone()],
                ),
                HostPurity::EffectRoot,
                move |ctx, args| {
                    expect_arity(HOST_TIMER_ARM, &args, 1)?;
                    let delay_ns = expect_int_arg(HOST_TIMER_ARM, &args[0])?;
                    if delay_ns < 0 {
                        return Err(HostTrap::new(format!(
                            "`{HOST_TIMER_ARM}` requires delay_ns >= 0, got {delay_ns}"
                        )));
                    }
                    let now = clock.now_ns();
                    let deadline = now.saturating_add(delay_ns);
                    let mut guard = lock_table(&table, HOST_TIMER_ARM)?;
                    let label = guard.alloc_label(deadline);
                    let h = ctx.alloc_handle(label);
                    guard.insert(h.id(), h.label(), deadline);
                    Ok(vec![h.into_rtval()])
                },
            )?;
        }

        // 2. host_timer_is_ready(t: Handle / Handle) -> Bool  [erased: (Handle ; Bool, Handle)]
        {
            let clock = self.clock.clone();
            let table = Arc::clone(&self.table);
            host.register_sync_raw(
                ExternSig::new(
                    HOST_TIMER_IS_READY,
                    vec![handle_ty.clone()],
                    vec![PlainType::bool_ty(), handle_ty.clone()],
                ),
                HostPurity::EffectRoot,
                move |_ctx, mut args| {
                    expect_arity(HOST_TIMER_IS_READY, &args, 1)?;
                    let (id, mut label) = expect_handle_arg(HOST_TIMER_IS_READY, args.remove(0))?;
                    let hh = HostHandle::new(id, &mut label);
                    let deadline = {
                        let mut guard = lock_table(&table, HOST_TIMER_IS_READY)?;
                        guard.deadline_of(hh.id(), hh.label()).ok_or_else(|| {
                            HostTrap::new(format!(
                                "`{HOST_TIMER_IS_READY}` received unknown timer handle #{}",
                                hh.id()
                            ))
                        })?
                    };
                    let now = clock.now_ns();
                    let ready = now >= deadline;
                    let kept_id = hh.id();
                    Ok(vec![
                        RtVal::Bool(ready),
                        RtVal::Handle { id: kept_id, label },
                    ])
                },
            )?;
        }

        // 3. host_timer_cancel(t: Handle) -> 1  [erased: (Handle ; )]
        {
            let table = Arc::clone(&self.table);
            host.register_sync_raw(
                ExternSig::new(HOST_TIMER_CANCEL, vec![handle_ty], vec![]),
                HostPurity::EffectRoot,
                move |ctx, mut args| {
                    expect_arity(HOST_TIMER_CANCEL, &args, 1)?;
                    let (id, label) = expect_handle_arg(HOST_TIMER_CANCEL, args.remove(0))?;
                    {
                        let mut guard = lock_table(&table, HOST_TIMER_CANCEL)?;
                        if guard.remove(id, &label).is_none() {
                            return Err(HostTrap::new(format!(
                                "`{HOST_TIMER_CANCEL}` received unknown timer handle #{id}"
                            )));
                        }
                    }
                    ctx.close_handle_unit(OwnedHandle { id, label });
                    Ok(vec![])
                },
            )?;
        }

        Ok(())
    }
}

// ============================================================================
// 3. Loopback Socket Driver (`LoopbackSocketDriver`, strictly `127.0.0.1`)
// ============================================================================

#[derive(Debug)]
struct VirtualSocketEntry {
    port: u16,
    queue: VecDeque<Vec<u8>>,
}

#[derive(Debug)]
struct VirtualSwitch {
    next_slot: u64,
    next_ephemeral: u16,
    sockets: BTreeMap<u64, VirtualSocketEntry>,
    port_owner: BTreeMap<u16, u64>,
    lane_tokens: BTreeMap<String, u64>,
}

impl VirtualSwitch {
    fn new() -> Self {
        Self {
            next_slot: 1,
            next_ephemeral: VIRTUAL_EPHEMERAL_START,
            sockets: BTreeMap::new(),
            port_owner: BTreeMap::new(),
            lane_tokens: BTreeMap::new(),
        }
    }

    fn alloc_label(&mut self, port: u16) -> String {
        let slot = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        format!("vsock:{slot}:{port}")
    }

    fn choose_port(&mut self, requested: u16) -> Result<u16, HostTrap> {
        if requested != 0 {
            if self.port_owner.contains_key(&requested) {
                return Err(HostTrap::new(format!(
                    "`{HOST_SOCK_BIND_LOOPBACK}`: loopback port {requested} is already bound"
                )));
            }
            return Ok(requested);
        }

        let span = u32::from(u16::MAX) - u32::from(VIRTUAL_EPHEMERAL_START) + 1;
        let mut candidate = self.next_ephemeral;
        for _ in 0..span {
            if !self.port_owner.contains_key(&candidate) {
                self.next_ephemeral = if candidate == u16::MAX {
                    VIRTUAL_EPHEMERAL_START
                } else {
                    candidate + 1
                };
                return Ok(candidate);
            }
            candidate = if candidate == u16::MAX {
                VIRTUAL_EPHEMERAL_START
            } else {
                candidate + 1
            };
        }
        Err(HostTrap::new(format!(
            "`{HOST_SOCK_BIND_LOOPBACK}`: exhausted virtual ephemeral loopback ports"
        )))
    }

    fn resolve_key(&mut self, handle_id: u64, label: &str) -> Option<u64> {
        if self.sockets.contains_key(&handle_id) {
            return Some(handle_id);
        }
        if let Some(old_lane_id) = self.lane_tokens.remove(label) {
            if let Some(entry) = self.sockets.remove(&old_lane_id) {
                let port = entry.port;
                self.sockets.insert(handle_id, entry);
                self.port_owner.insert(port, handle_id);
                return Some(handle_id);
            }
        }
        None
    }

    fn insert_socket(&mut self, handle_id: u64, label: &str, port: u16) {
        self.sockets.insert(
            handle_id,
            VirtualSocketEntry {
                port,
                queue: VecDeque::new(),
            },
        );
        self.port_owner.insert(port, handle_id);
        if (handle_id & LANE_ID_FLAG) != 0 {
            self.lane_tokens.insert(label.to_string(), handle_id);
        }
    }

    fn close_socket(&mut self, handle_id: u64, label: &str) -> bool {
        let Some(key) = self.resolve_key(handle_id, label) else {
            return false;
        };
        self.lane_tokens.remove(label);
        if let Some(entry) = self.sockets.remove(&key) {
            self.port_owner.remove(&entry.port);
            true
        } else {
            false
        }
    }
}

#[derive(Debug)]
struct OsUdpEntry {
    port: u16,
    socket: UdpSocket,
}

#[derive(Debug)]
struct OsUdpTable {
    next_slot: u64,
    sockets: BTreeMap<u64, OsUdpEntry>,
    lane_tokens: BTreeMap<String, u64>,
}

impl OsUdpTable {
    fn new() -> Self {
        Self {
            next_slot: 1,
            sockets: BTreeMap::new(),
            lane_tokens: BTreeMap::new(),
        }
    }

    fn alloc_label(&mut self, port: u16) -> String {
        let slot = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        format!("osudp:{slot}:{port}")
    }

    fn resolve_key(&mut self, handle_id: u64, label: &str) -> Option<u64> {
        if self.sockets.contains_key(&handle_id) {
            return Some(handle_id);
        }
        if let Some(old_lane_id) = self.lane_tokens.remove(label) {
            if let Some(entry) = self.sockets.remove(&old_lane_id) {
                self.sockets.insert(handle_id, entry);
                return Some(handle_id);
            }
        }
        None
    }

    fn insert_socket(&mut self, handle_id: u64, label: &str, port: u16, socket: UdpSocket) {
        self.sockets.insert(handle_id, OsUdpEntry { port, socket });
        if (handle_id & LANE_ID_FLAG) != 0 {
            self.lane_tokens.insert(label.to_string(), handle_id);
        }
    }

    fn close_socket(&mut self, handle_id: u64, label: &str) -> bool {
        let Some(key) = self.resolve_key(handle_id, label) else {
            return false;
        };
        self.lane_tokens.remove(label);
        self.sockets.remove(&key).is_some()
    }
}

#[derive(Debug)]
enum LoopbackBackend {
    Virtual(Mutex<VirtualSwitch>),
    OsUdp(Mutex<OsUdpTable>),
}

/// Reusable `Send + Sync` loopback datagram socket driver strictly confined to
/// `127.0.0.1` (`specs/018-bitwise-and-monitored-c99-ffi.md` §3.2).
///
/// Supports both deterministic in-memory virtual loopback (`virtual_loopback`, zero OS
/// FDs) and real OS non-blocking `UdpSocket` loopback (`os_udp_loopback`).
#[derive(Clone, Debug)]
pub struct LoopbackSocketDriver {
    backend: Arc<LoopbackBackend>,
}

impl LoopbackSocketDriver {
    /// Creates a deterministic in-memory loopback datagram switch (ephemeral ports
    /// starting at `40000`, zero OS FDs).
    pub fn virtual_loopback() -> Self {
        Self {
            backend: Arc::new(LoopbackBackend::Virtual(Mutex::new(VirtualSwitch::new()))),
        }
    }

    /// Creates a real OS non-blocking `UdpSocket` loopback driver strictly bound to
    /// `127.0.0.1` (`Ipv4Addr::LOCALHOST`).
    pub fn os_udp_loopback() -> Self {
        Self {
            backend: Arc::new(LoopbackBackend::OsUdp(Mutex::new(OsUdpTable::new()))),
        }
    }

    /// Returns the number of currently open loopback socket handles managed by this driver.
    pub fn active_count(&self) -> usize {
        match self.backend.as_ref() {
            LoopbackBackend::Virtual(m) => m.lock().map(|g| g.sockets.len()).unwrap_or(0),
            LoopbackBackend::OsUdp(m) => m.lock().map(|g| g.sockets.len()).unwrap_or(0),
        }
    }

    /// Registers `host_sock_bind_loopback`, `host_sock_local_port`, `host_sock_send_to`,
    /// `host_sock_recv`, and `host_sock_close` onto `host` with `Send + Sync`
    /// `HostPurity::EffectRoot`.
    pub fn register(&self, host: &mut HostRegistry) -> Result<(), Box<Diagnostic>> {
        let handle_ty = PlainType::resource("Handle");
        let bytes_ty = frozen_bytes_type();

        // 1. host_sock_bind_loopback(port: Int) -> Handle
        {
            let backend = Arc::clone(&self.backend);
            host.register_sync_raw(
                ExternSig::new(
                    HOST_SOCK_BIND_LOOPBACK,
                    vec![PlainType::int()],
                    vec![handle_ty.clone()],
                ),
                HostPurity::EffectRoot,
                move |ctx, args| {
                    expect_arity(HOST_SOCK_BIND_LOOPBACK, &args, 1)?;
                    let port_i64 = expect_int_arg(HOST_SOCK_BIND_LOOPBACK, &args[0])?;
                    let req_port = validate_port(HOST_SOCK_BIND_LOOPBACK, port_i64)?;
                    match backend.as_ref() {
                        LoopbackBackend::Virtual(mu) => {
                            let mut sw = lock_table(mu, HOST_SOCK_BIND_LOOPBACK)?;
                            let bound_port = sw.choose_port(req_port)?;
                            let label = sw.alloc_label(bound_port);
                            let h = ctx.alloc_handle(label);
                            sw.insert_socket(h.id(), h.label(), bound_port);
                            Ok(vec![h.into_rtval()])
                        }
                        LoopbackBackend::OsUdp(mu) => {
                            let addr = SocketAddrV4::new(Ipv4Addr::LOCALHOST, req_port);
                            let socket = UdpSocket::bind(addr).map_err(|e| {
                                HostTrap::new(format!(
                                    "`{HOST_SOCK_BIND_LOOPBACK}` failed to bind 127.0.0.1:{req_port}: {e}"
                                ))
                            })?;
                            socket.set_nonblocking(true).map_err(|e| {
                                HostTrap::new(format!(
                                    "`{HOST_SOCK_BIND_LOOPBACK}` failed to set non-blocking mode: {e}"
                                ))
                            })?;
                            let bound_port = socket
                                .local_addr()
                                .map_err(|e| {
                                    HostTrap::new(format!(
                                        "`{HOST_SOCK_BIND_LOOPBACK}` failed to read local_addr: {e}"
                                    ))
                                })?
                                .port();
                            let mut tbl = lock_table(mu, HOST_SOCK_BIND_LOOPBACK)?;
                            let label = tbl.alloc_label(bound_port);
                            let h = ctx.alloc_handle(label);
                            tbl.insert_socket(h.id(), h.label(), bound_port, socket);
                            Ok(vec![h.into_rtval()])
                        }
                    }
                },
            )?;
        }

        // 2. host_sock_local_port(s: Handle / Handle) -> Int  [erased: (Handle ; Int, Handle)]
        {
            let backend = Arc::clone(&self.backend);
            host.register_sync_raw(
                ExternSig::new(
                    HOST_SOCK_LOCAL_PORT,
                    vec![handle_ty.clone()],
                    vec![PlainType::int(), handle_ty.clone()],
                ),
                HostPurity::EffectRoot,
                move |_ctx, mut args| {
                    expect_arity(HOST_SOCK_LOCAL_PORT, &args, 1)?;
                    let (id, mut label) = expect_handle_arg(HOST_SOCK_LOCAL_PORT, args.remove(0))?;
                    let hh = HostHandle::new(id, &mut label);
                    let port = match backend.as_ref() {
                        LoopbackBackend::Virtual(mu) => {
                            let mut sw = lock_table(mu, HOST_SOCK_LOCAL_PORT)?;
                            let key = sw.resolve_key(hh.id(), hh.label()).ok_or_else(|| {
                                HostTrap::new(format!(
                                    "`{HOST_SOCK_LOCAL_PORT}` received unknown socket handle #{}",
                                    hh.id()
                                ))
                            })?;
                            sw.sockets[&key].port
                        }
                        LoopbackBackend::OsUdp(mu) => {
                            let mut tbl = lock_table(mu, HOST_SOCK_LOCAL_PORT)?;
                            let key = tbl.resolve_key(hh.id(), hh.label()).ok_or_else(|| {
                                HostTrap::new(format!(
                                    "`{HOST_SOCK_LOCAL_PORT}` received unknown socket handle #{}",
                                    hh.id()
                                ))
                            })?;
                            tbl.sockets[&key].port
                        }
                    };
                    let kept_id = hh.id();
                    Ok(vec![
                        RtVal::Int(i64::from(port)),
                        RtVal::Handle { id: kept_id, label },
                    ])
                },
            )?;
        }

        // 3. host_sock_send_to(s: Handle / Handle, dst_port: Int, payload: !Bytes) -> Int
        //    [erased: (Handle, Int, !Bytes ; Int, Handle)]
        {
            let backend = Arc::clone(&self.backend);
            host.register_sync_raw(
                ExternSig::new(
                    HOST_SOCK_SEND_TO,
                    vec![handle_ty.clone(), PlainType::int(), bytes_ty.clone()],
                    vec![PlainType::int(), handle_ty.clone()],
                ),
                HostPurity::EffectRoot,
                move |_ctx, mut args| {
                    expect_arity(HOST_SOCK_SEND_TO, &args, 3)?;
                    let payload = expect_shared_bytes_arg(HOST_SOCK_SEND_TO, args.pop().expect("arity 3"))?;
                    let dst_port_i64 = expect_int_arg(HOST_SOCK_SEND_TO, &args.pop().expect("arity 3"))?;
                    let (id, mut label) = expect_handle_arg(HOST_SOCK_SEND_TO, args.pop().expect("arity 3"))?;
                    let dst_port = validate_port(HOST_SOCK_SEND_TO, dst_port_i64)?;
                    let octets: Vec<u8> = payload
                        .as_slice()
                        .iter()
                        .map(|&w| (w & 0xFF) as u8)
                        .collect();
                    let hh = HostHandle::new(id, &mut label);
                    let sent = match backend.as_ref() {
                        LoopbackBackend::Virtual(mu) => {
                            let mut sw = lock_table(mu, HOST_SOCK_SEND_TO)?;
                            if sw.resolve_key(hh.id(), hh.label()).is_none() {
                                return Err(HostTrap::new(format!(
                                    "`{HOST_SOCK_SEND_TO}` received unknown socket handle #{}",
                                    hh.id()
                                )));
                            }
                            let n = i64::try_from(octets.len()).unwrap_or(i64::MAX);
                            if let Some(&dst_key) = sw.port_owner.get(&dst_port) {
                                if let Some(dst_sock) = sw.sockets.get_mut(&dst_key) {
                                    dst_sock.queue.push_back(octets);
                                }
                            }
                            n
                        }
                        LoopbackBackend::OsUdp(mu) => {
                            let mut tbl = lock_table(mu, HOST_SOCK_SEND_TO)?;
                            let key = tbl.resolve_key(hh.id(), hh.label()).ok_or_else(|| {
                                HostTrap::new(format!(
                                    "`{HOST_SOCK_SEND_TO}` received unknown socket handle #{}",
                                    hh.id()
                                ))
                            })?;
                            let dst = SocketAddrV4::new(Ipv4Addr::LOCALHOST, dst_port);
                            match tbl.sockets[&key].socket.send_to(&octets, dst) {
                                Ok(n) => {
                                    let clamped = n.min(octets.len());
                                    i64::try_from(clamped).unwrap_or(i64::MAX)
                                }
                                Err(e) if e.kind() == ErrorKind::WouldBlock => 0,
                                Err(e) => {
                                    return Err(HostTrap::new(format!(
                                        "`{HOST_SOCK_SEND_TO}` failed sending to 127.0.0.1:{dst_port}: {e}"
                                    )));
                                }
                            }
                        }
                    };
                    let kept_id = hh.id();
                    Ok(vec![
                        RtVal::Int(sent),
                        RtVal::Handle { id: kept_id, label },
                    ])
                },
            )?;
        }

        // 4. host_sock_recv(s: Handle / Handle, max_len: Int) -> !Bytes
        //    [erased: (Handle, Int ; !Bytes, Handle)]
        {
            let backend = Arc::clone(&self.backend);
            host.register_sync_raw(
                ExternSig::new(
                    HOST_SOCK_RECV,
                    vec![handle_ty.clone(), PlainType::int()],
                    vec![bytes_ty, handle_ty.clone()],
                ),
                HostPurity::EffectRoot,
                move |_ctx, mut args| {
                    expect_arity(HOST_SOCK_RECV, &args, 2)?;
                    let max_len_i64 = expect_int_arg(HOST_SOCK_RECV, &args.pop().expect("arity 2"))?;
                    let (id, mut label) = expect_handle_arg(HOST_SOCK_RECV, args.pop().expect("arity 2"))?;
                    if max_len_i64 < 0 {
                        return Err(HostTrap::new(format!(
                            "`{HOST_SOCK_RECV}` requires max_len >= 0, got {max_len_i64}"
                        )));
                    }
                    let max_len = usize::try_from(max_len_i64).unwrap_or(usize::MAX);
                    let hh = HostHandle::new(id, &mut label);
                    let received = match backend.as_ref() {
                        LoopbackBackend::Virtual(mu) => {
                            let mut sw = lock_table(mu, HOST_SOCK_RECV)?;
                            let key = sw.resolve_key(hh.id(), hh.label()).ok_or_else(|| {
                                HostTrap::new(format!(
                                    "`{HOST_SOCK_RECV}` received unknown socket handle #{}",
                                    hh.id()
                                ))
                            })?;
                            match sw.sockets.get_mut(&key).and_then(|s| s.queue.pop_front()) {
                                Some(mut packet) => {
                                    packet.truncate(max_len);
                                    SharedBytes::from_bytes(&packet)
                                }
                                None => SharedBytes::from_bytes(&[]),
                            }
                        }
                        LoopbackBackend::OsUdp(mu) => {
                            let mut tbl = lock_table(mu, HOST_SOCK_RECV)?;
                            let key = tbl.resolve_key(hh.id(), hh.label()).ok_or_else(|| {
                                HostTrap::new(format!(
                                    "`{HOST_SOCK_RECV}` received unknown socket handle #{}",
                                    hh.id()
                                ))
                            })?;
                            let buf_len = max_len.min(MAX_UDP_RECV_BUF);
                            let mut buf = vec![0u8; buf_len];
                            match tbl.sockets[&key].socket.recv_from(&mut buf) {
                                Ok((n, _)) => SharedBytes::from_bytes(&buf[..n.min(max_len)]),
                                Err(e) if e.kind() == ErrorKind::WouldBlock => {
                                    SharedBytes::from_bytes(&[])
                                }
                                Err(e) => {
                                    return Err(HostTrap::new(format!(
                                        "`{HOST_SOCK_RECV}` failed on socket #{}: {e}",
                                        hh.id()
                                    )));
                                }
                            }
                        }
                    };
                    let kept_id = hh.id();
                    Ok(vec![
                        received.into_rtval(),
                        RtVal::Handle { id: kept_id, label },
                    ])
                },
            )?;
        }

        // 5. host_sock_close(s: Handle) -> 1  [erased: (Handle ; )]
        {
            let backend = Arc::clone(&self.backend);
            host.register_sync_raw(
                ExternSig::new(HOST_SOCK_CLOSE, vec![handle_ty], vec![]),
                HostPurity::EffectRoot,
                move |ctx, mut args| {
                    expect_arity(HOST_SOCK_CLOSE, &args, 1)?;
                    let (id, label) = expect_handle_arg(HOST_SOCK_CLOSE, args.remove(0))?;
                    let existed = match backend.as_ref() {
                        LoopbackBackend::Virtual(mu) => {
                            let mut sw = lock_table(mu, HOST_SOCK_CLOSE)?;
                            sw.close_socket(id, &label)
                        }
                        LoopbackBackend::OsUdp(mu) => {
                            let mut tbl = lock_table(mu, HOST_SOCK_CLOSE)?;
                            tbl.close_socket(id, &label)
                        }
                    };
                    if !existed {
                        return Err(HostTrap::new(format!(
                            "`{HOST_SOCK_CLOSE}` received unknown socket handle #{id}"
                        )));
                    }
                    ctx.close_handle_unit(OwnedHandle { id, label });
                    Ok(vec![])
                },
            )?;
        }

        Ok(())
    }
}

// ============================================================================
// Convenience Driver Bundle (`OsHostDrivers`)
// ============================================================================

/// Convenience bundle combining [`ClockDriver`], [`TimerDriver`], and
/// [`LoopbackSocketDriver`] for one-call `HostRegistry` registration
/// (`specs/018-bitwise-and-monitored-c99-ffi.md` §3.2).
#[derive(Clone, Debug)]
pub struct OsHostDrivers {
    pub clock: ClockDriver,
    pub timer: TimerDriver,
    pub socket: LoopbackSocketDriver,
}

impl OsHostDrivers {
    /// Constructs a deterministic virtual/mock OS driver bundle (`virtual_at` clock +
    /// linked timer + in-memory `virtual_loopback` socket switch).
    pub fn virtual_deterministic(start_ns: i64, step_ns: i64) -> Self {
        let clock = ClockDriver::virtual_at(start_ns, step_ns);
        let timer = TimerDriver::with_clock(clock.clone());
        let socket = LoopbackSocketDriver::virtual_loopback();
        Self {
            clock,
            timer,
            socket,
        }
    }

    /// Constructs a real OS driver bundle (`Instant` monotonic clock + linked timer +
    /// non-blocking `127.0.0.1` UDP loopback sockets).
    pub fn os_real() -> Self {
        let clock = ClockDriver::os_monotonic();
        let timer = TimerDriver::with_clock(clock.clone());
        let socket = LoopbackSocketDriver::os_udp_loopback();
        Self {
            clock,
            timer,
            socket,
        }
    }

    /// Registers all nine canonical `host_*` OS driver procedures onto `host`
    /// (`Send + Sync`, `HostPurity::EffectRoot`).
    pub fn register_all(&self, host: &mut HostRegistry) -> Result<(), Box<Diagnostic>> {
        self.clock.register(host)?;
        self.timer.register(host)?;
        self.socket.register(host)?;
        Ok(())
    }
}

// ============================================================================
// Private Argument & Synchronization Helpers
// ============================================================================

fn lock_table<'a, T>(
    mu: &'a Mutex<T>,
    op: &str,
) -> Result<std::sync::MutexGuard<'a, T>, HostTrap> {
    mu.lock()
        .map_err(|_| HostTrap::new(format!("`{op}` internal driver lock poisoned")))
}

fn expect_arity(op: &str, args: &[RtVal], expected: usize) -> Result<(), HostTrap> {
    if args.len() != expected {
        return Err(HostTrap::new(format!(
            "`{op}` expected {expected} argument(s), got {}",
            args.len()
        )));
    }
    Ok(())
}

fn expect_int_arg(op: &str, val: &RtVal) -> Result<i64, HostTrap> {
    match val {
        RtVal::Int(n) => Ok(*n),
        other => Err(HostTrap::new(format!(
            "`{op}` expected `Int` argument, got `{other:?}`"
        ))),
    }
}

fn expect_handle_arg(op: &str, val: RtVal) -> Result<(u64, String), HostTrap> {
    match val {
        RtVal::Handle { id, label } => Ok((id, label)),
        other => Err(HostTrap::new(format!(
            "`{op}` expected `Handle` argument, got `{other:?}`"
        ))),
    }
}

fn expect_shared_bytes_arg(op: &str, val: RtVal) -> Result<SharedBytes, HostTrap> {
    match val {
        RtVal::Shared(inner) => match *inner {
            RtVal::Bytes(view) => Ok(SharedBytes::from_view(view)),
            other => Err(HostTrap::new(format!(
                "`{op}` expected `!Bytes` argument, got `Shared({other:?})`"
            ))),
        },
        other => Err(HostTrap::new(format!(
            "`{op}` expected `!Bytes` argument, got `{other:?}`"
        ))),
    }
}

fn validate_port(op: &str, port: i64) -> Result<u16, HostTrap> {
    u16::try_from(port).map_err(|_| {
        HostTrap::new(format!(
            "`{op}` requires port in 0..=65535, got {port}"
        ))
    })
}
