//! Deterministic zero-backtracking `LPVM_L` evaluator with dynamic linear-resource
//! lifecycle tracking (`specs/001-flow-to-lpvm.md` §2, `T02`, and `T05`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::{Arc, OnceLock};

use laminar_core::{
    CmpOp, Diagnostic, LpvmBody, LpvmEnd, LpvmGoal, LpvmModule, LpvmProc, LpvmVal, PlainType,
    ProcContracts, RelAtom, ScalarType, Span, TypedReg,
};

use crate::host::{
    extract_capabilities, invoke_host_checked, ContractBlame, ContractCheckMode,
    HostLinearityViolation, HostRegistry, HostTarget, ParallelHostView, ResTag,
    E_FFI_CONTRACT_VIOLATION, E_FFI_TYPE_MISMATCH,
};
use crate::prim::{is_builtin_prim, is_handle_resource, list_elem_type, zipper_elem_type};

/// Immutable `O(1)` zero-copy window over a shared `!Bytes` payload (`specs/009-bytes-slicing.md` §1).
///
/// Enforces `offset <= storage.len() && offset + len <= storage.len()` and normalizes
/// zero-length views to [`BytesView::empty`] so empty sub-slices retain zero heap backing memory.
#[derive(Clone, Debug)]
pub struct BytesView {
    storage: Arc<[i64]>,
    offset: usize,
    len: usize,
}

impl BytesView {
    /// Returns the canonical zero-length view retaining zero heap backing storage.
    pub fn empty() -> Self {
        static EMPTY: OnceLock<Arc<[i64]>> = OnceLock::new();
        let storage = Arc::clone(EMPTY.get_or_init(|| Arc::from([])));
        Self {
            storage,
            offset: 0,
            len: 0,
        }
    }

    /// Constructs a [`BytesView`] from an owned vector of 64-bit word elements.
    /// Empty vectors normalize to [`BytesView::empty`].
    pub fn from_vec(data: Vec<i64>) -> Self {
        if data.is_empty() {
            return Self::empty();
        }
        let len = data.len();
        Self {
            storage: Arc::from(data),
            offset: 0,
            len,
        }
    }

    /// Constructs a [`BytesView`] from unsigned octets (`0..=255`).
    /// Empty slices normalize to [`BytesView::empty`].
    pub fn from_bytes(bytes: &[u8]) -> Self {
        if bytes.is_empty() {
            return Self::empty();
        }
        Self::from_vec(bytes.iter().map(|&b| i64::from(b)).collect())
    }

    /// Number of word elements in this logical slice.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` iff this slice has zero elements.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Projects the logical sub-slice without copying (`#![forbid(unsafe_code)]`).
    pub fn as_slice(&self) -> &[i64] {
        &self.storage[self.offset..self.offset + self.len]
    }

    /// Copies the logical slice into a fresh `Vec<i64>`.
    pub fn to_vec(&self) -> Vec<i64> {
        self.as_slice().to_vec()
    }

    /// Attempts to carve an `O(1)` flat sub-slice `[off .. off + n)` without arithmetic overflow.
    /// Returns `None` if `off + n > self.len()`, or [`BytesView::empty`] when `n == 0`.
    pub fn try_subslice(&self, off: usize, n: usize) -> Option<Self> {
        let end = off.checked_add(n)?;
        if end > self.len {
            return None;
        }
        if n == 0 {
            return Some(Self::empty());
        }
        Some(Self {
            storage: Arc::clone(&self.storage),
            offset: self.offset + off,
            len: n,
        })
    }

    /// Carves an `O(1)` flat sub-slice `[off .. off + n)`.
    ///
    /// Panics if `off + n > self.len()`; callers should bounds-check beforehand or use
    /// [`BytesView::try_subslice`].
    pub fn subslice(&self, off: usize, n: usize) -> Self {
        self.try_subslice(off, n)
            .expect("BytesView::subslice bounds checked by caller")
    }

    /// Returns `true` iff `self` and `other` reference the same underlying `Arc<[i64]>` allocation.
    pub fn shares_storage(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.storage, &other.storage)
    }

    /// Copies this logical slice into a fresh exact-fit `Arc<[i64]>` allocation (`offset == 0`),
    /// detaching any retained oversized backing slab and normalizing empty slices to
    /// [`BytesView::empty`] (`specs/016-wrapping-compact-tco.md` §2.2).
    pub fn compact(&self) -> Self {
        if self.len == 0 {
            Self::empty()
        } else {
            Self::from_vec(self.as_slice().to_vec())
        }
    }
}

impl Default for BytesView {
    fn default() -> Self {
        Self::empty()
    }
}

impl PartialEq for BytesView {
    fn eq(&self, other: &Self) -> bool {
        (Arc::ptr_eq(&self.storage, &other.storage)
            && self.offset == other.offset
            && self.len == other.len)
            || self.as_slice() == other.as_slice()
    }
}

impl Eq for BytesView {}

impl Hash for BytesView {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

impl Deref for BytesView {
    type Target = [i64];

    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl AsRef<[i64]> for BytesView {
    fn as_ref(&self) -> &[i64] {
        self.as_slice()
    }
}

impl From<Vec<i64>> for BytesView {
    fn from(data: Vec<i64>) -> Self {
        Self::from_vec(data)
    }
}

impl From<&[u8]> for BytesView {
    fn from(bytes: &[u8]) -> Self {
        Self::from_bytes(bytes)
    }
}

/// First-order algebraic list zipper runtime node (`ZipNth = ZHere(List(A)) | ZNext(A, ZipNth)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZipVal {
    /// Focus at head of current suffix (`ZHere(tail)`, tag `0`).
    Here { tail: Vec<RtVal> },
    /// Focus deeper inside tail (`ZNext(head, rest)`, tag `1`).
    Next {
        head: Box<RtVal>,
        rest: Box<ZipVal>,
    },
}

/// First-order runtime value in the deterministic `LPVM_L` interpreter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RtVal {
    /// Unrestricted integer scalar (`Int`).
    Int(i64),
    /// Unrestricted boolean scalar (`Bool`).
    Bool(bool),
    /// Multiplicative pair (`A ⊗ B`).
    Pair(Box<RtVal>, Box<RtVal>),
    /// Left sum variant (`inl` of `A ⊕ B`; `None` when `A == 1`).
    Inl(Option<Box<RtVal>>),
    /// Right sum variant (`inr` of `A ⊕ B`; `None` when `B == 1`).
    Inr(Option<Box<RtVal>>),
    /// Unrestricted shared modality (`!A`).
    Shared(Box<RtVal>),
    /// Immutable zero-copy slice payload backing `!Bytes`.
    Bytes(BytesView),
    /// Linear mutable word buffer (`Buf`) tracked by unique runtime `id`.
    Buf { id: u64, data: Vec<i64> },
    /// Linear open resource handle (`Handle` / `OpenHandle`) tracked by unique runtime `id`.
    Handle { id: u64, label: String },
    /// Linear closed-handle receipt (`ClosedReceipt`) proving `handle_id` was finalized.
    Receipt {
        id: u64,
        handle_id: u64,
        label: String,
    },
    /// Homogeneous list (`List(A)`).
    List(Vec<RtVal>),
    /// Defunctionalized linear list zipper (`ZipNth` / `Zip(A)`).
    Zipper(ZipVal),
}

impl RtVal {
    /// Constructs a tracked linear buffer `Buf { id, data }`.
    pub fn buf(id: u64, data: impl Into<Vec<i64>>) -> Self {
        Self::Buf {
            id,
            data: data.into(),
        }
    }

    /// Constructs a tracked linear handle `Handle { id, label }`.
    pub fn handle(id: u64, label: impl Into<String>) -> Self {
        Self::Handle {
            id,
            label: label.into(),
        }
    }

    /// Constructs `!Bytes` (`Shared(Bytes(BytesView))`).
    pub fn shared_bytes(data: impl Into<Vec<i64>>) -> Self {
        Self::shared_bytes_view(BytesView::from_vec(data.into()))
    }

    /// Constructs `!Bytes` directly from a zero-copy [`BytesView`].
    pub fn shared_bytes_view(view: BytesView) -> Self {
        Self::Shared(Box::new(Self::Bytes(view)))
    }

    /// Extracts the frozen slice from a `!Bytes` value (`Shared(Bytes(..))`).
    pub fn as_frozen_bytes(&self) -> Option<&[i64]> {
        self.as_bytes_view().map(BytesView::as_slice)
    }

    /// Extracts the underlying zero-copy [`BytesView`] from a `!Bytes` value.
    pub fn as_bytes_view(&self) -> Option<&BytesView> {
        match self {
            Self::Shared(inner) => match inner.as_ref() {
                Self::Bytes(view) => Some(view),
                _ => None,
            },
            _ => None,
        }
    }

    /// Extracts the data slice from a live `Buf`.
    pub fn as_buf_data(&self) -> Option<&[i64]> {
        match self {
            Self::Buf { data, .. } => Some(data.as_slice()),
            _ => None,
        }
    }
}

/// Single committed `switch_cmp` branch decision recorded in [`ExecTrace`] (`T02`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchRecord {
    pub proc_name: String,
    pub op: CmpOp,
    pub lhs: i64,
    pub rhs: i64,
    pub taken: bool,
}

/// Deterministic execution trace and dynamic linear-resource lifecycle ledger.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExecTrace {
    /// Total goal evaluations and `switch_cmp` decisions executed.
    pub steps: usize,
    /// Ordered sequence of zero-backtracking guard commitments.
    pub branches: Vec<BranchRecord>,
    /// Buffer IDs remaining live in returned outputs at procedure completion.
    pub live_bufs: Vec<u64>,
    /// Buffer IDs frozen via `freeze_buf` into `!Bytes`.
    pub frozen_bufs: Vec<u64>,
    /// Buffer IDs freed via destructive consumers (`checksum_and_free`).
    pub freed_bufs: Vec<u64>,
    /// Handle IDs remaining live in returned outputs at procedure completion.
    pub live_handles: Vec<u64>,
    /// Handle IDs closed via `close_handle`.
    pub closed_handles: Vec<u64>,
}

/// High-bit sentinel marking tag-local worker capability IDs (`specs/013` §4.1).
pub const LANE_ID_FLAG: u64 = 1u64 << 63;

/// Maximum reaction lane ID representable in the 31-bit lane field (`0..=2^31 - 1`).
pub const MAX_LANE_ID: u64 = (1u64 << 31) - 1;

/// Per-reaction execution delta extracted from a worker-local [`ExecState`] for
/// deterministic canonical tag commit (`specs/013-parallel-reactor-scheduler.md` §4.1).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LaneLedgerDelta {
    /// Total goal/guard steps executed by this reaction.
    pub steps: usize,
    /// Ordered branch records emitted during this reaction.
    pub branches: Vec<BranchRecord>,
    /// Ordered sequence of `(ResTag, tmp_id)` capabilities minted in this lane.
    pub minted_order: Vec<(ResTag, u64)>,
    /// Buffer IDs frozen via `freeze_buf` (or host `ctx.freeze_buf`) in this lane.
    pub frozen_bufs: BTreeSet<u64>,
    /// Buffer IDs freed via destructive consumers in this lane.
    pub freed_bufs: BTreeSet<u64>,
    /// Handle IDs closed in this lane.
    pub closed_handles: BTreeSet<u64>,
    /// Receipt IDs consumed in this lane.
    pub consumed_receipts: BTreeSet<u64>,
}

/// Dynamic runtime state and linear resource sanity oracle across an `LPVM_L` invocation.
#[derive(Clone, Debug)]
pub struct ExecState {
    steps: usize,
    step_budget: usize,
    next_resource_id: u64,
    lane: Option<(u64, u32)>,
    lane_overflow: bool,
    minted_order: Vec<(ResTag, u64)>,
    live_bufs: BTreeSet<u64>,
    frozen_bufs: BTreeSet<u64>,
    freed_bufs: BTreeSet<u64>,
    live_handles: BTreeSet<u64>,
    closed_handles: BTreeSet<u64>,
    live_receipts: BTreeSet<u64>,
    consumed_receipts: BTreeSet<u64>,
    branches: Vec<BranchRecord>,
}

impl ExecState {
    /// Creates a fresh execution state bounded by `step_budget`.
    pub fn new(step_budget: usize) -> Self {
        Self {
            steps: 0,
            step_budget,
            next_resource_id: 1,
            lane: None,
            lane_overflow: false,
            minted_order: Vec::new(),
            live_bufs: BTreeSet::new(),
            frozen_bufs: BTreeSet::new(),
            freed_bufs: BTreeSet::new(),
            live_handles: BTreeSet::new(),
            closed_handles: BTreeSet::new(),
            live_receipts: BTreeSet::new(),
            consumed_receipts: BTreeSet::new(),
            branches: Vec::new(),
        }
    }

    /// Creates a worker-local [`ExecState`] allocating disjoint tag-local capability IDs
    /// `tmp_id(lane_id, k) = (1 << 63) | (lane_id << 32) | k` (`k = 1, 2, ...`,
    /// `specs/013-parallel-reactor-scheduler.md` §4.1).
    pub fn new_for_lane(step_budget: usize, lane_id: u64) -> Result<Self, EvalError> {
        if lane_id > MAX_LANE_ID {
            return Err(EvalError::StepBudgetExceeded {
                budget: step_budget,
            });
        }
        Ok(Self {
            steps: 0,
            step_budget,
            next_resource_id: 1,
            lane: Some((lane_id, 1)),
            lane_overflow: false,
            minted_order: Vec::new(),
            live_bufs: BTreeSet::new(),
            frozen_bufs: BTreeSet::new(),
            freed_bufs: BTreeSet::new(),
            live_handles: BTreeSet::new(),
            closed_handles: BTreeSet::new(),
            live_receipts: BTreeSet::new(),
            consumed_receipts: BTreeSet::new(),
            branches: Vec::new(),
        })
    }

    /// Returns the number of goal/guard steps charged in the current step window.
    pub const fn steps(&self) -> usize {
        self.steps
    }

    /// Seeds all linear capabilities nested in `val` as live entry capabilities in `self`.
    pub fn seed_entry_val(&mut self, val: &RtVal) -> Result<(), EvalError> {
        self.register_entry_val(val)
    }

    /// Ensures future canonical IDs minted by `self` stay strictly above any resource ID
    /// nested in `val` (without changing `live_*` membership).
    pub fn observe_rtval_ids(&mut self, val: &RtVal) {
        self.observe_nested_ids(val);
    }

    /// Ensures future canonical IDs minted by `self` stay strictly above `id`.
    pub fn observe_canonical_id(&mut self, id: u64) {
        self.observe_id(id);
    }

    /// Extracts the [`LaneLedgerDelta`] accumulated by a parallel worker lane.
    pub fn take_lane_delta(&mut self) -> LaneLedgerDelta {
        LaneLedgerDelta {
            steps: self.steps,
            branches: std::mem::take(&mut self.branches),
            minted_order: std::mem::take(&mut self.minted_order),
            frozen_bufs: std::mem::take(&mut self.frozen_bufs),
            freed_bufs: std::mem::take(&mut self.freed_bufs),
            closed_handles: std::mem::take(&mut self.closed_handles),
            consumed_receipts: std::mem::take(&mut self.consumed_receipts),
        }
    }

    /// Pass 1 of canonical tag commit: allocates deterministic canonical IDs for every
    /// `(res_tag, tmp_id)` minted in `delta` in exact `regular_order`, populating `remap`
    /// and registering them as live in `self` (`specs/013` §4.1).
    pub fn allocate_canonical_ids_for_delta(
        &mut self,
        delta: &LaneLedgerDelta,
        remap: &mut BTreeMap<u64, u64>,
    ) {
        for &(res_tag, tmp_id) in &delta.minted_order {
            let canon = self.fresh_id();
            remap.insert(tmp_id, canon);
            match res_tag {
                ResTag::Buf => {
                    self.live_bufs.insert(canon);
                }
                ResTag::Handle => {
                    self.live_handles.insert(canon);
                }
                ResTag::Receipt => {
                    self.live_receipts.insert(canon);
                }
            }
        }
    }

    /// Pass 2 of canonical tag commit: applies remapped finalizations, step count, and
    /// branch records from `delta` into `self` (`specs/013` §4.1).
    pub fn apply_remapped_delta(&mut self, delta: LaneLedgerDelta, remap: &BTreeMap<u64, u64>) {
        self.steps += delta.steps;
        self.branches.extend(delta.branches);
        for id in delta.frozen_bufs {
            let cid = remap.get(&id).copied().unwrap_or(id);
            self.live_bufs.remove(&cid);
            self.frozen_bufs.insert(cid);
        }
        for id in delta.freed_bufs {
            let cid = remap.get(&id).copied().unwrap_or(id);
            self.live_bufs.remove(&cid);
            self.freed_bufs.insert(cid);
        }
        for id in delta.closed_handles {
            let cid = remap.get(&id).copied().unwrap_or(id);
            self.live_handles.remove(&cid);
            self.closed_handles.insert(cid);
        }
        for id in delta.consumed_receipts {
            let cid = remap.get(&id).copied().unwrap_or(id);
            self.live_receipts.remove(&cid);
            self.consumed_receipts.insert(cid);
        }
    }

    fn check_lane_overflow(&self) -> Result<(), EvalError> {
        if self.lane_overflow {
            Err(EvalError::StepBudgetExceeded {
                budget: self.step_budget,
            })
        } else {
            Ok(())
        }
    }

    fn charge_step(&mut self) -> Result<(), EvalError> {
        self.check_lane_overflow()?;
        self.steps += 1;
        if self.steps > self.step_budget {
            Err(EvalError::StepBudgetExceeded {
                budget: self.step_budget,
            })
        } else {
            Ok(())
        }
    }

    fn fresh_id(&mut self) -> u64 {
        let id = self.next_resource_id;
        self.next_resource_id += 1;
        id
    }

    fn mint_id_for_tag(&mut self, tag: ResTag) -> u64 {
        if let Some((lane_id, ref mut seq)) = self.lane {
            if *seq == u32::MAX {
                self.lane_overflow = true;
            }
            let k = u64::from(*seq);
            *seq = seq.saturating_add(1);
            let tmp = LANE_ID_FLAG | (lane_id << 32) | k;
            self.minted_order.push((tag, tmp));
            tmp
        } else {
            self.fresh_id()
        }
    }

    fn observe_id(&mut self, id: u64) {
        if (id & LANE_ID_FLAG) == 0 && id >= self.next_resource_id {
            self.next_resource_id = id + 1;
        }
    }

    fn register_entry_val(&mut self, val: &RtVal) -> Result<(), EvalError> {
        match val {
            RtVal::Int(_) | RtVal::Bool(_) | RtVal::Bytes(_) => Ok(()),
            RtVal::Shared(inner) => {
                self.observe_nested_ids(inner);
                Ok(())
            }
            RtVal::Buf { id, .. } => {
                self.observe_id(*id);
                if self.frozen_bufs.contains(id)
                    || self.freed_bufs.contains(id)
                    || !self.live_bufs.insert(*id)
                {
                    return Err(EvalError::AliasedResourceId {
                        kind: "Buf",
                        id: *id,
                    });
                }
                Ok(())
            }
            RtVal::Handle { id, .. } => {
                self.observe_id(*id);
                if self.closed_handles.contains(id) || !self.live_handles.insert(*id) {
                    return Err(EvalError::AliasedResourceId {
                        kind: "Handle",
                        id: *id,
                    });
                }
                Ok(())
            }
            RtVal::Receipt { id, handle_id, .. } => {
                self.observe_id(*id);
                self.observe_id(*handle_id);
                if !self.live_receipts.insert(*id) {
                    return Err(EvalError::AliasedResourceId {
                        kind: "ClosedReceipt",
                        id: *id,
                    });
                }
                Ok(())
            }
            RtVal::Pair(lhs, rhs) => {
                self.register_entry_val(lhs)?;
                self.register_entry_val(rhs)
            }
            RtVal::Inl(Some(inner)) | RtVal::Inr(Some(inner)) => self.register_entry_val(inner),
            RtVal::Inl(None) | RtVal::Inr(None) => Ok(()),
            RtVal::List(items) => {
                for item in items {
                    self.register_entry_val(item)?;
                }
                Ok(())
            }
            RtVal::Zipper(zip) => self.register_entry_zip(zip),
        }
    }

    fn register_entry_zip(&mut self, zip: &ZipVal) -> Result<(), EvalError> {
        match zip {
            ZipVal::Here { tail } => {
                for item in tail {
                    self.register_entry_val(item)?;
                }
                Ok(())
            }
            ZipVal::Next { head, rest } => {
                self.register_entry_val(head)?;
                self.register_entry_zip(rest)
            }
        }
    }

    fn observe_nested_ids(&mut self, val: &RtVal) {
        match val {
            RtVal::Buf { id, .. } | RtVal::Handle { id, .. } => self.observe_id(*id),
            RtVal::Receipt { id, handle_id, .. } => {
                self.observe_id(*id);
                self.observe_id(*handle_id);
            }
            RtVal::Pair(l, r) => {
                self.observe_nested_ids(l);
                self.observe_nested_ids(r);
            }
            RtVal::Inl(Some(v)) | RtVal::Inr(Some(v)) | RtVal::Shared(v) => {
                self.observe_nested_ids(v);
            }
            RtVal::List(items) => {
                for item in items {
                    self.observe_nested_ids(item);
                }
            }
            RtVal::Zipper(z) => self.observe_zip_ids(z),
            RtVal::Int(_) | RtVal::Bool(_) | RtVal::Bytes(_) | RtVal::Inl(None) | RtVal::Inr(None) => {}
        }
    }

    fn observe_zip_ids(&mut self, zip: &ZipVal) {
        match zip {
            ZipVal::Here { tail } => {
                for item in tail {
                    self.observe_nested_ids(item);
                }
            }
            ZipVal::Next { head, rest } => {
                self.observe_nested_ids(head);
                self.observe_zip_ids(rest);
            }
        }
    }

    fn assert_buf_live(&self, id: u64, op: &str) -> Result<(), EvalError> {
        if self.frozen_bufs.contains(&id) {
            return Err(EvalError::InvalidResourceState {
                detail: format!("buffer #{id} was already frozen before `{op}`"),
            });
        }
        if self.freed_bufs.contains(&id) {
            return Err(EvalError::InvalidResourceState {
                detail: format!("buffer #{id} was already freed before `{op}`"),
            });
        }
        if !self.live_bufs.contains(&id) {
            return Err(EvalError::InvalidResourceState {
                detail: format!("buffer #{id} is not tracked as live at `{op}`"),
            });
        }
        Ok(())
    }

    fn freeze_buf_id(&mut self, id: u64) -> Result<(), EvalError> {
        self.assert_buf_live(id, "freeze_buf")?;
        self.live_bufs.remove(&id);
        self.frozen_bufs.insert(id);
        Ok(())
    }

    fn free_buf_id(&mut self, id: u64, op: &str) -> Result<(), EvalError> {
        self.assert_buf_live(id, op)?;
        self.live_bufs.remove(&id);
        self.freed_bufs.insert(id);
        Ok(())
    }

    fn close_handle_id(&mut self, id: u64) -> Result<(), EvalError> {
        if self.closed_handles.contains(&id) {
            return Err(EvalError::InvalidResourceState {
                detail: format!("handle #{id} was already closed before `close_handle`"),
            });
        }
        if !self.live_handles.remove(&id) {
            return Err(EvalError::InvalidResourceState {
                detail: format!("handle #{id} is not tracked as live at `close_handle`"),
            });
        }
        self.closed_handles.insert(id);
        Ok(())
    }

    pub(crate) fn mint_buf_id(&mut self) -> u64 {
        let id = self.mint_id_for_tag(ResTag::Buf);
        self.live_bufs.insert(id);
        id
    }

    pub(crate) fn mint_handle_id(&mut self) -> u64 {
        let id = self.mint_id_for_tag(ResTag::Handle);
        self.live_handles.insert(id);
        id
    }

    pub(crate) fn mint_receipt_id(&mut self) -> u64 {
        let id = self.mint_id_for_tag(ResTag::Receipt);
        self.live_receipts.insert(id);
        id
    }

    pub(crate) fn free_buf_id_checked(&mut self, id: u64) -> Result<(), EvalError> {
        self.free_buf_id(id, "HostCallCtx::consume_buf")
    }

    pub(crate) fn freeze_buf_id_checked(&mut self, id: u64) -> Result<(), EvalError> {
        self.freeze_buf_id(id)
    }

    pub(crate) fn close_handle_id_checked(&mut self, id: u64) -> Result<(), EvalError> {
        self.close_handle_id(id)
    }

    pub(crate) fn consume_receipt_id_checked(&mut self, id: u64) -> Result<(), EvalError> {
        if !self.live_receipts.remove(&id) {
            return Err(EvalError::InvalidResourceState {
                detail: format!("receipt #{id} is not tracked as live"),
            });
        }
        self.consumed_receipts.insert(id);
        Ok(())
    }

    /// Mints a fresh tracked `Buf` `RtVal` for external host / `physical action` ingress.
    pub fn alloc_host_buf(&mut self, data: impl Into<Vec<i64>>) -> RtVal {
        let id = self.mint_buf_id();
        RtVal::Buf {
            id,
            data: data.into(),
        }
    }

    /// Mints a fresh tracked `Handle` `RtVal` for external host / `physical action` ingress.
    pub fn alloc_host_handle(&mut self, label: impl Into<String>) -> RtVal {
        let id = self.mint_handle_id();
        RtVal::Handle {
            id,
            label: label.into(),
        }
    }

    /// Finalizes every live linear capability nested inside `val` (`Buf` -> `freed_bufs`,
    /// `Handle` -> `closed_handles`, `Receipt` -> consumed) for deterministic `shutdown`
    /// queue drainage (`specs/007-host-ffi.md` §4.3, `OQ-002-1`).
    pub fn finalize_value_capabilities(&mut self, val: &RtVal) -> Result<(), EvalError> {
        for (res, id) in extract_capabilities(val) {
            match res {
                ResTag::Buf => self.free_buf_id(id, "shutdown_drain")?,
                ResTag::Handle => self.close_handle_id(id)?,
                ResTag::Receipt => self.consume_receipt_id_checked(id)?,
            }
        }
        Ok(())
    }

    /// Resets per-tag step and branch counters while preserving cumulative resource ledgers.
    pub fn reset_step_window(&mut self, step_budget: usize) {
        self.steps = 0;
        self.step_budget = step_budget;
        self.branches.clear();
    }

    /// Snapshots the current execution trace without consuming `self`.
    pub fn trace_snapshot(&self) -> ExecTrace {
        ExecTrace {
            steps: self.steps,
            branches: self.branches.clone(),
            live_bufs: self.live_bufs.iter().copied().collect(),
            frozen_bufs: self.frozen_bufs.iter().copied().collect(),
            freed_bufs: self.freed_bufs.iter().copied().collect(),
            live_handles: self.live_handles.iter().copied().collect(),
            closed_handles: self.closed_handles.iter().copied().collect(),
        }
    }

    /// Consumes `self` into the final [`ExecTrace`].
    pub fn into_trace(self) -> ExecTrace {
        ExecTrace {
            steps: self.steps,
            branches: self.branches,
            live_bufs: self.live_bufs.into_iter().collect(),
            frozen_bufs: self.frozen_bufs.into_iter().collect(),
            freed_bufs: self.freed_bufs.into_iter().collect(),
            live_handles: self.live_handles.into_iter().collect(),
            closed_handles: self.closed_handles.into_iter().collect(),
        }
    }
}

/// Detailed witness payload for a Layer-3 host boundary contract failure
/// (`specs/008-host-contract-monitors.md` §3 & §4), boxed inside [`EvalError`] so
/// `Result<_, EvalError>` stays compact without lint suppressions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostContractViolation {
    pub proc_name: String,
    pub extern_name: String,
    pub blame: ContractBlame,
    pub atom: RelAtom,
    pub lhs_val: i128,
    pub rhs_val: i128,
    pub witness: String,
}

/// Runtime error returned by [`eval_proc`] when execution faults or violates dynamic sanity invariants.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalError {
    UnknownProc {
        name: String,
    },
    UnknownPrim {
        op: String,
    },
    ArityMismatch {
        target: String,
        expected_in: usize,
        actual_in: usize,
        expected_out: usize,
        actual_out: usize,
    },
    TypeMismatch {
        proc_name: String,
        detail: String,
    },
    UnitRegister {
        proc_name: String,
        reg: String,
    },
    RegisterRedefinition {
        proc_name: String,
        reg: String,
    },
    UnboundRegister {
        proc_name: String,
        reg: String,
    },
    LinearDoubleUse {
        proc_name: String,
        reg: String,
    },
    LinearLeak {
        proc_name: String,
        reg: String,
    },
    AliasedResourceId {
        kind: &'static str,
        id: u64,
    },
    InvalidResourceState {
        detail: String,
    },
    VariantMismatch {
        proc_name: String,
        op: &'static str,
        expected: &'static str,
        found: &'static str,
    },
    EmptyListUnpack {
        proc_name: String,
    },
    IndexOutOfBounds {
        proc_name: String,
        op: String,
        index: i64,
        len: usize,
    },
    DivisionByZero {
        proc_name: String,
    },
    ArithmeticOverflow {
        proc_name: String,
        op: String,
    },
    AssertionFailed {
        proc_name: String,
        op: CmpOp,
        lhs: i64,
        rhs: i64,
    },
    StepBudgetExceeded {
        budget: usize,
    },
    HostTrap {
        proc_name: String,
        extern_name: String,
        message: String,
    },
    HostTypeMismatch {
        proc_name: String,
        extern_name: String,
        detail: String,
    },
    HostLinearityViolation {
        proc_name: String,
        extern_name: String,
        violation: HostLinearityViolation,
    },
    HostContractViolation(Box<HostContractViolation>),
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownProc { name } => write!(f, "unknown procedure `{name}`"),
            Self::UnknownPrim { op } => write!(f, "unknown primitive operation `{op}`"),
            Self::ArityMismatch {
                target,
                expected_in,
                actual_in,
                expected_out,
                actual_out,
            } => write!(
                f,
                "arity mismatch on `{target}`: expected ({expected_in} ; {expected_out}), got ({actual_in} ; {actual_out})"
            ),
            Self::TypeMismatch { proc_name, detail } => {
                write!(f, "runtime type mismatch in `{proc_name}`: {detail}")
            }
            Self::UnitRegister { proc_name, reg } => {
                write!(f, "unit-erased register `{reg} : 1` encountered in `{proc_name}`")
            }
            Self::RegisterRedefinition { proc_name, reg } => {
                write!(f, "register `{reg}` redefined on execution path in `{proc_name}`")
            }
            Self::UnboundRegister { proc_name, reg } => {
                write!(f, "unbound register `{reg}` read in `{proc_name}`")
            }
            Self::LinearDoubleUse { proc_name, reg } => {
                write!(f, "linear register `{reg}` consumed more than once in `{proc_name}`")
            }
            Self::LinearLeak { proc_name, reg } => {
                write!(f, "linear register `{reg}` left unconsumed at exit of `{proc_name}`")
            }
            Self::AliasedResourceId { kind, id } => {
                write!(f, "aliased linear resource `{kind}` #{id} passed to evaluator")
            }
            Self::InvalidResourceState { detail } => {
                write!(f, "invalid linear resource lifecycle state: {detail}")
            }
            Self::VariantMismatch {
                proc_name,
                op,
                expected,
                found,
            } => write!(
                f,
                "`{op}` in `{proc_name}` expected variant `{expected}`, found `{found}`"
            ),
            Self::EmptyListUnpack { proc_name } => {
                write!(f, "`unpack_cons` on empty list in `{proc_name}`")
            }
            Self::IndexOutOfBounds {
                proc_name,
                op,
                index,
                len,
            } => write!(
                f,
                "`{op}` index {index} out of bounds for buffer of length {len} in `{proc_name}`"
            ),
            Self::DivisionByZero { proc_name } => {
                write!(f, "division by zero in `{proc_name}`")
            }
            Self::ArithmeticOverflow { proc_name, op } => {
                write!(f, "integer overflow in `{op}` inside `{proc_name}`")
            }
            Self::AssertionFailed {
                proc_name,
                op,
                lhs,
                rhs,
            } => write!(
                f,
                "`assert_cmp {op}({lhs}, {rhs})` failed in `{proc_name}`"
            ),
            Self::StepBudgetExceeded { budget } => {
                write!(f, "execution exceeded step budget of {budget} steps")
            }
            Self::HostTrap {
                proc_name,
                extern_name,
                message,
            } => write!(
                f,
                "host callback `{extern_name}` trapped in `{proc_name}`: {message}"
            ),
            Self::HostTypeMismatch {
                proc_name,
                extern_name,
                detail,
            } => write!(
                f,
                "[{E_FFI_TYPE_MISMATCH}] host callback `{extern_name}` in `{proc_name}` failed type check: {detail}"
            ),
            Self::HostLinearityViolation {
                proc_name,
                extern_name,
                violation,
            } => write!(
                f,
                "[{}] host callback `{extern_name}` in `{proc_name}` {violation}",
                crate::host::E_FFI_LINEAR_VIOLATION
            ),
            Self::HostContractViolation(v) => {
                let HostContractViolation {
                    proc_name,
                    extern_name,
                    blame,
                    atom,
                    lhs_val,
                    rhs_val,
                    witness,
                } = v.as_ref();
                let atom_str = fmt_rel_atom_infix(atom);
                let kind = match blame {
                    ContractBlame::Host => "postcondition",
                    ContractBlame::Caller => "precondition",
                };
                if witness.is_empty() {
                    write!(
                        f,
                        "[{E_FFI_CONTRACT_VIOLATION}] ({blame}) `{extern_name}` in `{proc_name}` violated {kind} `{atom_str}` (`{lhs_val} {} {rhs_val}` is false)",
                        atom.op
                    )
                } else {
                    write!(
                        f,
                        "[{E_FFI_CONTRACT_VIOLATION}] ({blame}) `{extern_name}` in `{proc_name}` violated {kind} `{atom_str}` (`{lhs_val} {} {rhs_val}` is false; witness: `{witness}`)",
                        atom.op
                    )
                }
            }
        }
    }
}

fn fmt_rel_atom_infix(atom: &RelAtom) -> String {
    format!("{} {} {}", atom.lhs, atom.op, atom.rhs)
}

impl EvalError {
    /// Renders host-boundary [`EvalError`] variants (`E-FFI-LINEAR-VIOLATION`,
    /// `E-FFI-TYPE-MISMATCH`, `E-FFI-CONTRACT-VIOLATION`) into canonical structured [`Diagnostic`]s.
    pub fn to_ffi_diagnostic(&self, span: Span) -> Option<Diagnostic> {
        match self {
            Self::HostLinearityViolation {
                extern_name,
                violation,
                ..
            } => Some(violation.to_diagnostic(extern_name, span)),
            Self::HostTypeMismatch {
                extern_name,
                detail,
                ..
            } => Some(
                Diagnostic::new(
                    E_FFI_TYPE_MISMATCH,
                    span,
                    format!("Host callback `{extern_name}` returned ill-typed output: {detail}."),
                )
                .with_repair(format!(
                    "Return values from `{extern_name}` matching its registered `ExternSig` ground types"
                )),
            ),
            Self::HostContractViolation(v) => {
                let HostContractViolation {
                    proc_name,
                    extern_name,
                    blame,
                    atom,
                    lhs_val,
                    rhs_val,
                    witness,
                } = v.as_ref();
                let atom_str = fmt_rel_atom_infix(atom);
                let witness_suffix = if witness.is_empty() {
                    String::new()
                } else {
                    format!("; witness: `{witness}`")
                };
                match blame {
                    ContractBlame::Host => Some(
                        Diagnostic::new(
                            E_FFI_CONTRACT_VIOLATION,
                            span,
                            format!(
                                "Host callback `{extern_name}` invoked from `{proc_name}` falsified postcondition `{atom_str}` (`{lhs_val} {} {rhs_val}` is false{witness_suffix}).",
                                atom.op
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Fix the registered Rust host callback for `{extern_name}` so its return values and buffer mutations satisfy `{atom_str}`"
                            ),
                            format!(
                                "weaken or correct `ensures` on `extern proc {extern_name}` and re-run `laminar verify`"
                            ),
                        ])
                        .with_blind_spot(
                            "Monitors `Oct_≠` scalar/measure postconditions upon callback return; does not verify bit-level functional correctness or undo external OS side effects committed before return.",
                        ),
                    ),
                    ContractBlame::Caller => Some(
                        Diagnostic::new(
                            E_FFI_CONTRACT_VIOLATION,
                            span,
                            format!(
                                "Unverified caller `{proc_name}` violated precondition `{atom_str}` before calling `{extern_name}` (`{lhs_val} {} {rhs_val}` is false{witness_suffix}).",
                                atom.op
                            ),
                        )
                        .with_repairs([
                            "Compile and verify with `laminar verify` (`CompileOptions::new()`) so Stage 4 `Oct_≠` proves preconditions statically".to_string(),
                            format!(
                                "guard the call in `{proc_name}` (or fix the entry arguments) to satisfy `{atom_str}` before calling `{extern_name}`"
                            ),
                        ])
                        .with_blind_spot(
                            "Dynamic entry precondition checks guard unverified execution paths when Stage 4 is disabled, but catch violations only on executed traces rather than all paths.",
                        ),
                    ),
                }
            }
            _ => None,
        }
    }
}

impl std::error::Error for EvalError {}

#[derive(Debug)]
enum FrameSlot {
    Unrestricted(RtVal),
    Linear(Option<RtVal>),
}

#[derive(Debug)]
struct Frame {
    proc_name: String,
    slots: HashMap<String, FrameSlot>,
}

impl Frame {
    fn new(proc_name: &str, cap: usize) -> Self {
        Self {
            proc_name: proc_name.to_string(),
            slots: HashMap::with_capacity(cap),
        }
    }

    fn bind(&mut self, reg: &TypedReg, val: RtVal) -> Result<(), EvalError> {
        if reg.ty.is_unit_erased() {
            return Err(EvalError::UnitRegister {
                proc_name: self.proc_name.clone(),
                reg: reg.name.clone(),
            });
        }
        if self.slots.contains_key(&reg.name) {
            return Err(EvalError::RegisterRedefinition {
                proc_name: self.proc_name.clone(),
                reg: reg.name.clone(),
            });
        }
        if !val_matches_type(&val, &reg.ty) {
            return Err(EvalError::TypeMismatch {
                proc_name: self.proc_name.clone(),
                detail: format!(
                    "register `{}` expects `{}`, got value `{:?}`",
                    reg.name, reg.ty, val
                ),
            });
        }
        let slot = if reg.ty.is_linear() {
            FrameSlot::Linear(Some(val))
        } else {
            FrameSlot::Unrestricted(val)
        };
        self.slots.insert(reg.name.clone(), slot);
        Ok(())
    }

    fn consume_reg(&mut self, name: &str) -> Result<RtVal, EvalError> {
        match self.slots.get_mut(name) {
            None => Err(EvalError::UnboundRegister {
                proc_name: self.proc_name.clone(),
                reg: name.to_string(),
            }),
            Some(FrameSlot::Unrestricted(v)) => Ok(v.clone()),
            Some(FrameSlot::Linear(opt)) => opt.take().ok_or_else(|| EvalError::LinearDoubleUse {
                proc_name: self.proc_name.clone(),
                reg: name.to_string(),
            }),
        }
    }

    fn eval_val(&mut self, val: &LpvmVal) -> Result<RtVal, EvalError> {
        match val {
            LpvmVal::IntLit(n) => Ok(RtVal::Int(*n)),
            LpvmVal::BoolLit(b) => Ok(RtVal::Bool(*b)),
            LpvmVal::Bytes(bytes) => Ok(RtVal::shared_bytes_view(BytesView::from_bytes(bytes))),
            LpvmVal::Reg(name) => self.consume_reg(name),
        }
    }

    fn peek_scalar_val(&self, val: &LpvmVal) -> Result<RtVal, EvalError> {
        match val {
            LpvmVal::IntLit(n) => Ok(RtVal::Int(*n)),
            LpvmVal::BoolLit(b) => Ok(RtVal::Bool(*b)),
            LpvmVal::Bytes(_) => Err(EvalError::TypeMismatch {
                proc_name: self.proc_name.clone(),
                detail: "scalar guard/assertion operand cannot be a `!Bytes` literal".into(),
            }),
            LpvmVal::Reg(name) => match self.slots.get(name) {
                None => Err(EvalError::UnboundRegister {
                    proc_name: self.proc_name.clone(),
                    reg: name.clone(),
                }),
                Some(FrameSlot::Unrestricted(v)) => Ok(v.clone()),
                Some(FrameSlot::Linear(_)) => Err(EvalError::TypeMismatch {
                    proc_name: self.proc_name.clone(),
                    detail: format!(
                        "scalar guard/assertion operand `{name}` cannot read a linear resource register"
                    ),
                }),
            },
        }
    }

    fn verify_no_linear_leaks(&self) -> Result<(), EvalError> {
        let mut leaked: Option<&str> = None;
        for (name, slot) in &self.slots {
            if matches!(slot, FrameSlot::Linear(Some(_))) {
                match leaked {
                    None => leaked = Some(name.as_str()),
                    Some(prev) if name.as_str() < prev => leaked = Some(name.as_str()),
                    Some(_) => {}
                }
            }
        }
        if let Some(reg) = leaked {
            Err(EvalError::LinearLeak {
                proc_name: self.proc_name.clone(),
                reg: reg.to_string(),
            })
        } else {
            Ok(())
        }
    }
}

/// Evaluates `entry_name(args)` in `module` deterministically with zero backtracking,
/// bounded by `step_budget` goal/guard steps (with no external host callbacks).
pub fn eval_proc(
    module: &LpvmModule,
    entry_name: &str,
    args: Vec<RtVal>,
    step_budget: usize,
) -> Result<(Vec<RtVal>, ExecTrace), EvalError> {
    let mut state = ExecState::new(step_budget);
    for arg in &args {
        state.register_entry_val(arg)?;
    }
    let outputs = eval_proc_in_state(module, entry_name, args, &mut state, None)?;
    Ok((outputs, state.into_trace()))
}

/// Evaluates `entry_name(args)` in `module` with capability-safe host `extern proc`
/// bindings from `host` (`specs/007-host-ffi.md` §2).
pub fn eval_proc_with_host(
    module: &LpvmModule,
    entry_name: &str,
    args: Vec<RtVal>,
    step_budget: usize,
    host: &mut HostRegistry,
) -> Result<(Vec<RtVal>, ExecTrace), EvalError> {
    let mut state = ExecState::new(step_budget);
    for arg in &args {
        state.register_entry_val(arg)?;
    }
    let outputs = eval_proc_in_state(module, entry_name, args, &mut state, Some(host))?;
    Ok((outputs, state.into_trace()))
}

/// Evaluates `entry_name(args)` in `module` with capability-safe host bindings from `host`
/// and explicit Layer-3 `extern proc` relational contracts (`specs/008-host-contract-monitors.md`).
pub fn eval_proc_with_host_contracts(
    module: &LpvmModule,
    entry_name: &str,
    args: Vec<RtVal>,
    step_budget: usize,
    host: &mut HostRegistry,
    extern_contracts: &BTreeMap<String, ProcContracts>,
    mode: ContractCheckMode,
) -> Result<(Vec<RtVal>, ExecTrace), EvalError> {
    let mut state = ExecState::new(step_budget);
    for arg in &args {
        state.register_entry_val(arg)?;
    }
    let outputs = eval_proc_in_state_with_contracts(
        module,
        entry_name,
        args,
        &mut state,
        Some(host),
        extern_contracts,
        mode,
    )?;
    Ok((outputs, state.into_trace()))
}

/// Recursively remaps tag-local lane capability IDs inside `val` to canonical IDs
/// according to `remap` (`specs/013-parallel-reactor-scheduler.md` §4.1).
pub fn remap_rtval_ids(val: &mut RtVal, remap: &BTreeMap<u64, u64>) {
    if remap.is_empty() {
        return;
    }
    match val {
        RtVal::Buf { id, .. } | RtVal::Handle { id, .. } => {
            if let Some(&canon) = remap.get(id) {
                *id = canon;
            }
        }
        RtVal::Receipt { id, handle_id, .. } => {
            if let Some(&canon) = remap.get(id) {
                *id = canon;
            }
            if let Some(&canon_h) = remap.get(handle_id) {
                *handle_id = canon_h;
            }
        }
        RtVal::Pair(lhs, rhs) => {
            remap_rtval_ids(lhs, remap);
            remap_rtval_ids(rhs, remap);
        }
        RtVal::Inl(Some(inner)) | RtVal::Inr(Some(inner)) | RtVal::Shared(inner) => {
            remap_rtval_ids(inner, remap);
        }
        RtVal::List(items) => {
            for item in items {
                remap_rtval_ids(item, remap);
            }
        }
        RtVal::Zipper(zip) => remap_zip_ids(zip, remap),
        RtVal::Int(_)
        | RtVal::Bool(_)
        | RtVal::Bytes(_)
        | RtVal::Inl(None)
        | RtVal::Inr(None) => {}
    }
}

fn remap_zip_ids(zip: &mut ZipVal, remap: &BTreeMap<u64, u64>) {
    match zip {
        ZipVal::Here { tail } => {
            for item in tail {
                remap_rtval_ids(item, remap);
            }
        }
        ZipVal::Next { head, rest } => {
            remap_rtval_ids(head, remap);
            remap_zip_ids(rest, remap);
        }
    }
}

/// Evaluates `entry_name(args)` against an existing [`ExecState`] (registering any
/// newly supplied linear IDs not already live in `state`), enabling persistent
/// multi-tag reactor execution across shared resource ledgers.
pub fn eval_proc_in_state(
    module: &LpvmModule,
    entry_name: &str,
    args: Vec<RtVal>,
    state: &mut ExecState,
    host: Option<&mut HostRegistry>,
) -> Result<Vec<RtVal>, EvalError> {
    eval_proc_in_state_inner(
        module,
        entry_name,
        args,
        state,
        host.map(HostTarget::Mut),
        None,
        None,
    )
}

/// Evaluates `entry_name(args)` against an existing [`ExecState`] with explicit Layer-3
/// `extern proc` relational contracts (`specs/008-host-contract-monitors.md` §2.3).
pub fn eval_proc_in_state_with_contracts(
    module: &LpvmModule,
    entry_name: &str,
    args: Vec<RtVal>,
    state: &mut ExecState,
    host: Option<&mut HostRegistry>,
    extern_contracts: &BTreeMap<String, ProcContracts>,
    mode: ContractCheckMode,
) -> Result<Vec<RtVal>, EvalError> {
    eval_proc_in_state_inner(
        module,
        entry_name,
        args,
        state,
        host.map(HostTarget::Mut),
        Some(extern_contracts),
        Some(mode),
    )
}

/// Evaluates `entry_name(args)` against a worker-local [`ExecState`] using an immutable,
/// `Send + Sync` [`ParallelHostView`] with full Layer-1/2/3 boundary monitoring
/// (`specs/013-parallel-reactor-scheduler.md` §2.3 & §3.1).
pub fn eval_proc_in_state_with_parallel_host(
    module: &LpvmModule,
    entry_name: &str,
    args: Vec<RtVal>,
    state: &mut ExecState,
    host: Option<&ParallelHostView>,
    extern_contracts: &BTreeMap<String, ProcContracts>,
    mode: ContractCheckMode,
) -> Result<Vec<RtVal>, EvalError> {
    eval_proc_in_state_inner(
        module,
        entry_name,
        args,
        state,
        host.map(HostTarget::Shared),
        Some(extern_contracts),
        Some(mode),
    )
}

fn eval_proc_in_state_inner(
    module: &LpvmModule,
    entry_name: &str,
    args: Vec<RtVal>,
    state: &mut ExecState,
    mut host: Option<HostTarget<'_>>,
    override_contracts: Option<&BTreeMap<String, ProcContracts>>,
    override_mode: Option<ContractCheckMode>,
) -> Result<Vec<RtVal>, EvalError> {
    let mut proc_table = HashMap::with_capacity(module.procs.len());
    for proc_ir in &module.procs {
        proc_table.insert(proc_ir.name.as_str(), proc_ir);
    }

    let entry_proc = proc_table
        .get(entry_name)
        .copied()
        .ok_or_else(|| EvalError::UnknownProc {
            name: entry_name.to_string(),
        })?;

    if args.len() != entry_proc.inputs.len() {
        return Err(EvalError::ArityMismatch {
            target: entry_name.to_string(),
            expected_in: entry_proc.inputs.len(),
            actual_in: args.len(),
            expected_out: entry_proc.outputs.len(),
            actual_out: entry_proc.outputs.len(),
        });
    }

    let res = exec_call(
        entry_proc,
        args,
        &proc_table,
        state,
        &mut host,
        override_contracts,
        override_mode,
    )?;
    state.check_lane_overflow()?;
    Ok(res)
}

fn exec_call<'a>(
    mut proc_ir: &'a LpvmProc,
    mut args: Vec<RtVal>,
    proc_table: &HashMap<&str, &'a LpvmProc>,
    state: &mut ExecState,
    host: &mut Option<HostTarget<'_>>,
    override_contracts: Option<&BTreeMap<String, ProcContracts>>,
    override_mode: Option<ContractCheckMode>,
) -> Result<Vec<RtVal>, EvalError> {
    'tco: loop {
        if args.len() != proc_ir.inputs.len() {
            return Err(EvalError::ArityMismatch {
                target: proc_ir.name.clone(),
                expected_in: proc_ir.inputs.len(),
                actual_in: args.len(),
                expected_out: proc_ir.outputs.len(),
                actual_out: proc_ir.outputs.len(),
            });
        }

        let mut frame = Frame::new(&proc_ir.name, proc_ir.inputs.len() + 8);
        for (inp_reg, arg_val) in proc_ir.inputs.iter().zip(args) {
            frame.bind(inp_reg, arg_val)?;
        }

        // Walk down the factored guard tree without backtracking (`T02`).
        let mut curr_body: &LpvmBody = &proc_ir.body;
        loop {
            let num_goals = curr_body.goals.len();
            for (goal_idx, goal) in curr_body.goals.iter().enumerate() {
                state.charge_step()?;
                // Tail-call loop optimization for `Done`-leaf procedure calls returning
                // directly into `proc_ir.outputs` (keeps deep `join_1 -> ... -> join_N`
                // chains and tail-recursive loops strictly `O(1)` Rust stack depth).
                if goal_idx + 1 == num_goals && matches!(curr_body.end, LpvmEnd::Done) {
                    if let LpvmGoal::Call {
                        callee,
                        inputs,
                        outputs,
                    } = goal
                    {
                        if outputs == &proc_ir.outputs {
                            if let Some(&callee_proc) = proc_table.get(callee.as_str()) {
                                let can_tco = inputs.len() == callee_proc.inputs.len()
                                    && outputs.len() == callee_proc.outputs.len()
                                    && callee_proc
                                        .outputs
                                        .iter()
                                        .zip(&proc_ir.outputs)
                                        .all(|(c_out, p_out)| c_out.ty == p_out.ty)
                                    && outputs.iter().all(|r| {
                                        !r.ty.is_unit_erased()
                                            && !frame.slots.contains_key(&r.name)
                                    })
                                    && {
                                        let mut seen_out = BTreeSet::new();
                                        outputs.iter().all(|r| seen_out.insert(r.name.as_str()))
                                    };
                                if can_tco {
                                    let mut call_args = Vec::with_capacity(inputs.len());
                                    for inp in inputs {
                                        call_args.push(frame.eval_val(inp)?);
                                    }
                                    frame.verify_no_linear_leaks()?;
                                    proc_ir = callee_proc;
                                    args = call_args;
                                    continue 'tco;
                                }
                            }
                        }
                    }
                }
                exec_goal(
                    goal,
                    &mut frame,
                    proc_table,
                    state,
                    host,
                    override_contracts,
                    override_mode,
                )?;
            }

            match &curr_body.end {
                LpvmEnd::Done => break,
                LpvmEnd::SwitchCmp {
                    op,
                    lhs,
                    rhs,
                    on_true,
                    on_false,
                } => {
                    state.charge_step()?;
                    let (l_num, r_num) = eval_matching_scalars(&frame, lhs, rhs)?;
                    let taken = op.eval_i64(l_num, r_num);
                    state.branches.push(BranchRecord {
                        proc_name: proc_ir.name.clone(),
                        op: *op,
                        lhs: l_num,
                        rhs: r_num,
                        taken,
                    });
                    curr_body = if taken { on_true } else { on_false };
                }
            }
        }

        let mut results = Vec::with_capacity(proc_ir.outputs.len());
        for out_reg in &proc_ir.outputs {
            let val = frame.consume_reg(&out_reg.name)?;
            if !val_matches_type(&val, &out_reg.ty) {
                return Err(EvalError::TypeMismatch {
                    proc_name: proc_ir.name.clone(),
                    detail: format!(
                        "head output `{}` expects `{}`, got `{:?}`",
                        out_reg.name, out_reg.ty, val
                    ),
                });
            }
            results.push(val);
        }

        frame.verify_no_linear_leaks()?;
        return Ok(results);
    }
}

fn exec_goal(
    goal: &LpvmGoal,
    frame: &mut Frame,
    proc_table: &HashMap<&str, &LpvmProc>,
    state: &mut ExecState,
    host: &mut Option<HostTarget<'_>>,
    override_contracts: Option<&BTreeMap<String, ProcContracts>>,
    override_mode: Option<ContractCheckMode>,
) -> Result<(), EvalError> {
    match goal {
        LpvmGoal::PrimOp {
            op,
            inputs,
            outputs,
        } => {
            if is_builtin_prim(op) {
                exec_prim(op, inputs, outputs, frame, state)
            } else if let Some(h) = host.as_mut() {
                let mut call_args = Vec::with_capacity(inputs.len());
                for inp in inputs {
                    call_args.push(frame.eval_val(inp)?);
                }
                if let Some(ret_vals) = invoke_host_checked(
                    &frame.proc_name,
                    op,
                    call_args,
                    state,
                    h,
                    override_contracts,
                    override_mode,
                )? {
                    for (out_reg, val) in outputs.iter().zip(ret_vals) {
                        frame.bind(out_reg, val)?;
                    }
                    Ok(())
                } else {
                    Err(EvalError::UnknownPrim { op: op.clone() })
                }
            } else {
                exec_prim(op, inputs, outputs, frame, state)
            }
        }
        LpvmGoal::Call {
            callee,
            inputs,
            outputs,
        } => {
            if let Some(&callee_proc) = proc_table.get(callee.as_str()) {
                if inputs.len() != callee_proc.inputs.len()
                    || outputs.len() != callee_proc.outputs.len()
                {
                    return Err(EvalError::ArityMismatch {
                        target: callee.clone(),
                        expected_in: callee_proc.inputs.len(),
                        actual_in: inputs.len(),
                        expected_out: callee_proc.outputs.len(),
                        actual_out: outputs.len(),
                    });
                }
                let mut call_args = Vec::with_capacity(inputs.len());
                for inp in inputs {
                    call_args.push(frame.eval_val(inp)?);
                }
                let ret_vals = exec_call(
                    callee_proc,
                    call_args,
                    proc_table,
                    state,
                    host,
                    override_contracts,
                    override_mode,
                )?;
                for (out_reg, val) in outputs.iter().zip(ret_vals) {
                    frame.bind(out_reg, val)?;
                }
                Ok(())
            } else if is_builtin_prim(callee) {
                exec_prim(callee, inputs, outputs, frame, state)
            } else if let Some(h) = host.as_mut() {
                if h.contains(callee) {
                    if outputs.len()
                        != h.sig(callee)
                            .map_or(outputs.len(), |sig| sig.outputs.len())
                    {
                        let sig = h.sig(callee).expect("checked `contains`");
                        return Err(EvalError::ArityMismatch {
                            target: callee.clone(),
                            expected_in: sig.inputs.len(),
                            actual_in: inputs.len(),
                            expected_out: sig.outputs.len(),
                            actual_out: outputs.len(),
                        });
                    }
                    let mut call_args = Vec::with_capacity(inputs.len());
                    for inp in inputs {
                        call_args.push(frame.eval_val(inp)?);
                    }
                    let ret_vals = invoke_host_checked(
                        &frame.proc_name,
                        callee,
                        call_args,
                        state,
                        h,
                        override_contracts,
                        override_mode,
                    )?
                    .expect("checked `contains`");
                    for (out_reg, val) in outputs.iter().zip(ret_vals) {
                        frame.bind(out_reg, val)?;
                    }
                    Ok(())
                } else {
                    Err(EvalError::UnknownProc {
                        name: callee.clone(),
                    })
                }
            } else {
                Err(EvalError::UnknownProc {
                    name: callee.clone(),
                })
            }
        }
        LpvmGoal::AssertCmp { op, lhs, rhs } => {
            let (l_num, r_num) = eval_matching_scalars(frame, lhs, rhs)?;
            if op.eval_i64(l_num, r_num) {
                Ok(())
            } else {
                Err(EvalError::AssertionFailed {
                    proc_name: frame.proc_name.clone(),
                    op: *op,
                    lhs: l_num,
                    rhs: r_num,
                })
            }
        }
        LpvmGoal::InspectTag {
            sum_in,
            tag_out,
            sum_out,
        } => {
            let sum_val = frame.consume_reg(sum_in)?;
            let tag = match &sum_val {
                RtVal::Inl(_) => 0,
                RtVal::Inr(_) => 1,
                other => {
                    return Err(EvalError::TypeMismatch {
                        proc_name: frame.proc_name.clone(),
                        detail: format!(
                            "`inspect_tag` expected sum value (`Inl`/`Inr`), got `{other:?}`"
                        ),
                    });
                }
            };
            frame.bind(tag_out, RtVal::Int(tag))?;
            frame.bind(sum_out, sum_val)
        }
        LpvmGoal::UnpackInl { sum_in, out } => {
            let sum_val = frame.consume_reg(sum_in)?;
            match sum_val {
                RtVal::Inl(payload) => match (payload, out) {
                    (None, None) => Ok(()),
                    (Some(inner), Some(out_reg)) => frame.bind(out_reg, *inner),
                    (None, Some(out_reg)) => Err(EvalError::TypeMismatch {
                        proc_name: frame.proc_name.clone(),
                        detail: format!(
                            "`unpack_inl` found unit-erased `Inl(None)` but expected payload for `{}`",
                            out_reg.name
                        ),
                    }),
                    (Some(_), None) => Err(EvalError::TypeMismatch {
                        proc_name: frame.proc_name.clone(),
                        detail: "`unpack_inl` found non-unit payload `Inl(Some(..))` with `out: None`"
                            .into(),
                    }),
                },
                RtVal::Inr(_) => Err(EvalError::VariantMismatch {
                    proc_name: frame.proc_name.clone(),
                    op: "unpack_inl",
                    expected: "Inl",
                    found: "Inr",
                }),
                other => Err(EvalError::TypeMismatch {
                    proc_name: frame.proc_name.clone(),
                    detail: format!("`unpack_inl` expected sum value, got `{other:?}`"),
                }),
            }
        }
        LpvmGoal::UnpackInr { sum_in, out } => {
            let sum_val = frame.consume_reg(sum_in)?;
            match sum_val {
                RtVal::Inr(payload) => match (payload, out) {
                    (None, None) => Ok(()),
                    (Some(inner), Some(out_reg)) => frame.bind(out_reg, *inner),
                    (None, Some(out_reg)) => Err(EvalError::TypeMismatch {
                        proc_name: frame.proc_name.clone(),
                        detail: format!(
                            "`unpack_inr` found unit-erased `Inr(None)` but expected payload for `{}`",
                            out_reg.name
                        ),
                    }),
                    (Some(_), None) => Err(EvalError::TypeMismatch {
                        proc_name: frame.proc_name.clone(),
                        detail: "`unpack_inr` found non-unit payload `Inr(Some(..))` with `out: None`"
                            .into(),
                    }),
                },
                RtVal::Inl(_) => Err(EvalError::VariantMismatch {
                    proc_name: frame.proc_name.clone(),
                    op: "unpack_inr",
                    expected: "Inr",
                    found: "Inl",
                }),
                other => Err(EvalError::TypeMismatch {
                    proc_name: frame.proc_name.clone(),
                    detail: format!("`unpack_inr` expected sum value, got `{other:?}`"),
                }),
            }
        }
        LpvmGoal::PackInl { in_val, sum_out } => {
            let payload = match in_val {
                None => None,
                Some(v) => Some(Box::new(frame.eval_val(v)?)),
            };
            frame.bind(sum_out, RtVal::Inl(payload))
        }
        LpvmGoal::PackInr { in_val, sum_out } => {
            let payload = match in_val {
                None => None,
                Some(v) => Some(Box::new(frame.eval_val(v)?)),
            };
            frame.bind(sum_out, RtVal::Inr(payload))
        }
        LpvmGoal::PackPair {
            left,
            right,
            pair_out,
        } => {
            let l_val = frame.eval_val(left)?;
            let r_val = frame.eval_val(right)?;
            frame.bind(pair_out, RtVal::Pair(Box::new(l_val), Box::new(r_val)))
        }
        LpvmGoal::UnpackPair {
            pair_in,
            left_out,
            right_out,
        } => {
            let pair_val = frame.consume_reg(pair_in)?;
            match pair_val {
                RtVal::Pair(l, r) => {
                    frame.bind(left_out, *l)?;
                    frame.bind(right_out, *r)
                }
                other => Err(EvalError::TypeMismatch {
                    proc_name: frame.proc_name.clone(),
                    detail: format!("`unpack_pair` expected `Pair`, got `{other:?}`"),
                }),
            }
        }
    }
}

fn exec_prim(
    op: &str,
    inputs: &[LpvmVal],
    outputs: &[TypedReg],
    frame: &mut Frame,
    state: &mut ExecState,
) -> Result<(), EvalError> {
    let require_arity = |exp_in: usize, exp_out: usize| -> Result<(), EvalError> {
        if inputs.len() != exp_in || outputs.len() != exp_out {
            Err(EvalError::ArityMismatch {
                target: op.to_string(),
                expected_in: exp_in,
                actual_in: inputs.len(),
                expected_out: exp_out,
                actual_out: outputs.len(),
            })
        } else {
            Ok(())
        }
    };

    match op {
        "const_int" | "copy_int" => {
            require_arity(1, 1)?;
            let n = eval_int(frame, &inputs[0], op)?;
            frame.bind(&outputs[0], RtVal::Int(n))
        }
        "const_bool" | "copy_bool" => {
            require_arity(1, 1)?;
            let b = eval_bool(frame, &inputs[0], op)?;
            frame.bind(&outputs[0], RtVal::Bool(b))
        }
        "const_bytes" => {
            require_arity(1, 1)?;
            let bytes = eval_shared_bytes_view(frame, &inputs[0], op)?;
            frame.bind(&outputs[0], RtVal::shared_bytes_view(bytes))
        }
        "len_bytes" => {
            require_arity(1, 1)?;
            let bytes = eval_shared_bytes_view(frame, &inputs[0], op)?;
            frame.bind(&outputs[0], RtVal::Int(bytes.len() as i64))
        }
        "get_byte" => {
            require_arity(2, 1)?;
            let bytes = eval_shared_bytes_view(frame, &inputs[0], op)?;
            let idx = eval_int(frame, &inputs[1], op)?;
            if idx < 0 || (idx as usize) >= bytes.len() {
                return Err(EvalError::IndexOutOfBounds {
                    proc_name: frame.proc_name.clone(),
                    op: op.to_string(),
                    index: idx,
                    len: bytes.len(),
                });
            }
            let octet = bytes.as_slice()[idx as usize] & 0xFF;
            frame.bind(&outputs[0], RtVal::Int(octet))
        }
        "eq_bytes" => {
            require_arity(2, 1)?;
            let a = eval_shared_bytes_view(frame, &inputs[0], op)?;
            let b = eval_shared_bytes_view(frame, &inputs[1], op)?;
            frame.bind(&outputs[0], RtVal::Bool(a == b))
        }
        "slice_bytes" => {
            require_arity(3, 1)?;
            let bytes = eval_shared_bytes_view(frame, &inputs[0], op)?;
            let off = eval_int(frame, &inputs[1], op)?;
            let n = eval_int(frame, &inputs[2], op)?;
            if off < 0 {
                return Err(EvalError::IndexOutOfBounds {
                    proc_name: frame.proc_name.clone(),
                    op: op.to_string(),
                    index: off,
                    len: bytes.len(),
                });
            }
            if n < 0 {
                return Err(EvalError::IndexOutOfBounds {
                    proc_name: frame.proc_name.clone(),
                    op: op.to_string(),
                    index: n,
                    len: bytes.len(),
                });
            }
            let end_u128 = (off as u128) + (n as u128);
            if end_u128 > (bytes.len() as u128) {
                let index = i64::try_from(end_u128).unwrap_or(i64::MAX);
                return Err(EvalError::IndexOutOfBounds {
                    proc_name: frame.proc_name.clone(),
                    op: op.to_string(),
                    index,
                    len: bytes.len(),
                });
            }
            frame.bind(
                &outputs[0],
                RtVal::shared_bytes_view(bytes.subslice(off as usize, n as usize)),
            )
        }
        "compact_bytes" => {
            require_arity(1, 1)?;
            let bytes = eval_shared_bytes_view(frame, &inputs[0], op)?;
            frame.bind(&outputs[0], RtVal::shared_bytes_view(bytes.compact()))
        }
        "append_bytes" => {
            require_arity(2, 1)?;
            let (id, mut data) = eval_buf(frame, &inputs[0], op)?;
            state.assert_buf_live(id, op)?;
            let bytes = eval_shared_bytes_view(frame, &inputs[1], op)?;
            data.extend_from_slice(bytes.as_slice());
            frame.bind(&outputs[0], RtVal::Buf { id, data })
        }
        "add_int" | "sub_int" | "mul_int" | "div_int" => {
            require_arity(2, 1)?;
            let lhs = eval_int(frame, &inputs[0], op)?;
            let rhs = eval_int(frame, &inputs[1], op)?;
            let res = match op {
                "add_int" => lhs.checked_add(rhs).ok_or_else(|| EvalError::ArithmeticOverflow {
                    proc_name: frame.proc_name.clone(),
                    op: op.to_string(),
                })?,
                "sub_int" => lhs.checked_sub(rhs).ok_or_else(|| EvalError::ArithmeticOverflow {
                    proc_name: frame.proc_name.clone(),
                    op: op.to_string(),
                })?,
                "mul_int" => lhs.checked_mul(rhs).ok_or_else(|| EvalError::ArithmeticOverflow {
                    proc_name: frame.proc_name.clone(),
                    op: op.to_string(),
                })?,
                "div_int" => {
                    if rhs == 0 {
                        return Err(EvalError::DivisionByZero {
                            proc_name: frame.proc_name.clone(),
                        });
                    }
                    lhs.checked_div(rhs).ok_or_else(|| EvalError::ArithmeticOverflow {
                        proc_name: frame.proc_name.clone(),
                        op: op.to_string(),
                    })?
                }
                _ => unreachable!(),
            };
            frame.bind(&outputs[0], RtVal::Int(res))
        }
        "wrapping_add_i64" | "wrapping_sub_i64" | "wrapping_mul_i64" => {
            require_arity(2, 1)?;
            let lhs = eval_int(frame, &inputs[0], op)?;
            let rhs = eval_int(frame, &inputs[1], op)?;
            let res = match op {
                "wrapping_add_i64" => lhs.wrapping_add(rhs),
                "wrapping_sub_i64" => lhs.wrapping_sub(rhs),
                "wrapping_mul_i64" => lhs.wrapping_mul(rhs),
                _ => unreachable!(),
            };
            frame.bind(&outputs[0], RtVal::Int(res))
        }
        "bitand_i64" | "bitor_i64" | "bitxor_i64" | "shl_i64" | "lshr_i64" | "rotr_i64" => {
            require_arity(2, 1)?;
            let lhs = eval_int(frame, &inputs[0], op)?;
            let rhs = eval_int(frame, &inputs[1], op)?;
            let shift = ((rhs as u64) & 63) as u32;
            let res = match op {
                "bitand_i64" => lhs & rhs,
                "bitor_i64" => lhs | rhs,
                "bitxor_i64" => lhs ^ rhs,
                "shl_i64" => ((lhs as u64) << shift) as i64,
                "lshr_i64" => ((lhs as u64) >> shift) as i64,
                "rotr_i64" => (lhs as u64).rotate_right(shift) as i64,
                _ => unreachable!(),
            };
            frame.bind(&outputs[0], RtVal::Int(res))
        }
        "alloc_buf" => {
            if inputs.len() > 1 || outputs.len() != 1 {
                return Err(EvalError::ArityMismatch {
                    target: op.to_string(),
                    expected_in: 1,
                    actual_in: inputs.len(),
                    expected_out: 1,
                    actual_out: outputs.len(),
                });
            }
            let data = if let Some(seed_val) = inputs.first() {
                vec![eval_int(frame, seed_val, op)?]
            } else {
                Vec::new()
            };
            let id = state.mint_buf_id();
            frame.bind(&outputs[0], RtVal::Buf { id, data })
        }
        "len_buf" => {
            require_arity(1, 2)?;
            let (id, data) = eval_buf(frame, &inputs[0], op)?;
            state.assert_buf_live(id, op)?;
            let len = data.len() as i64;
            frame.bind(&outputs[0], RtVal::Int(len))?;
            frame.bind(&outputs[1], RtVal::Buf { id, data })
        }
        "get_buf" => {
            require_arity(2, 2)?;
            let (id, data) = eval_buf(frame, &inputs[0], op)?;
            state.assert_buf_live(id, op)?;
            let idx = eval_int(frame, &inputs[1], op)?;
            if idx < 0 || (idx as usize) >= data.len() {
                return Err(EvalError::IndexOutOfBounds {
                    proc_name: frame.proc_name.clone(),
                    op: op.to_string(),
                    index: idx,
                    len: data.len(),
                });
            }
            let val = data[idx as usize];
            frame.bind(&outputs[0], RtVal::Int(val))?;
            frame.bind(&outputs[1], RtVal::Buf { id, data })
        }
        "set_buf" => {
            require_arity(3, 1)?;
            let (id, mut data) = eval_buf(frame, &inputs[0], op)?;
            state.assert_buf_live(id, op)?;
            let idx = eval_int(frame, &inputs[1], op)?;
            let val = eval_int(frame, &inputs[2], op)?;
            if idx < 0 || (idx as usize) >= data.len() {
                return Err(EvalError::IndexOutOfBounds {
                    proc_name: frame.proc_name.clone(),
                    op: op.to_string(),
                    index: idx,
                    len: data.len(),
                });
            }
            data[idx as usize] = val;
            frame.bind(&outputs[0], RtVal::Buf { id, data })
        }
        "append_int" => {
            require_arity(2, 1)?;
            let (id, mut data) = eval_buf(frame, &inputs[0], op)?;
            state.assert_buf_live(id, op)?;
            let x = eval_int(frame, &inputs[1], op)?;
            data.push(x);
            frame.bind(&outputs[0], RtVal::Buf { id, data })
        }
        "freeze_buf" => {
            require_arity(1, 1)?;
            let (id, data) = eval_buf(frame, &inputs[0], op)?;
            state.freeze_buf_id(id)?;
            frame.bind(&outputs[0], RtVal::shared_bytes(data))
        }
        "checksum_and_free" => {
            require_arity(1, 1)?;
            let (id, data) = eval_buf(frame, &inputs[0], op)?;
            state.free_buf_id(id, op)?;
            let mut acc = 0i64;
            for item in data {
                acc = acc
                    .checked_add(item)
                    .ok_or_else(|| EvalError::ArithmeticOverflow {
                        proc_name: frame.proc_name.clone(),
                        op: op.to_string(),
                    })?;
            }
            frame.bind(&outputs[0], RtVal::Int(acc))
        }
        "close_handle" => {
            if inputs.len() != 1 || outputs.len() > 1 {
                return Err(EvalError::ArityMismatch {
                    target: op.to_string(),
                    expected_in: 1,
                    actual_in: inputs.len(),
                    expected_out: 0,
                    actual_out: outputs.len(),
                });
            }
            let (handle_id, label) = eval_handle(frame, &inputs[0], op)?;
            state.close_handle_id(handle_id)?;
            if let Some(out_reg) = outputs.first() {
                let receipt_id = state.mint_receipt_id();
                frame.bind(
                    out_reg,
                    RtVal::Receipt {
                        id: receipt_id,
                        handle_id,
                        label,
                    },
                )?;
            }
            Ok(())
        }
        "pack_nil" => {
            require_arity(0, 1)?;
            frame.bind(&outputs[0], RtVal::List(Vec::new()))
        }
        "len_list" => {
            require_arity(1, 2)?;
            let items = eval_list(frame, &inputs[0], op)?;
            let len = items.len() as i64;
            frame.bind(&outputs[0], RtVal::Int(len))?;
            frame.bind(&outputs[1], RtVal::List(items))
        }
        "unpack_cons" => {
            require_arity(1, 2)?;
            let mut items = eval_list(frame, &inputs[0], op)?;
            if items.is_empty() {
                return Err(EvalError::EmptyListUnpack {
                    proc_name: frame.proc_name.clone(),
                });
            }
            let head = items.remove(0);
            frame.bind(&outputs[0], head)?;
            frame.bind(&outputs[1], RtVal::List(items))
        }
        "pack_cons" => {
            require_arity(2, 1)?;
            let head = frame.eval_val(&inputs[0])?;
            let mut tail = eval_list(frame, &inputs[1], op)?;
            let mut out = Vec::with_capacity(tail.len() + 1);
            out.push(head);
            out.append(&mut tail);
            frame.bind(&outputs[0], RtVal::List(out))
        }
        "pack_zhere" => {
            require_arity(1, 1)?;
            let tail = eval_list(frame, &inputs[0], op)?;
            frame.bind(&outputs[0], RtVal::Zipper(ZipVal::Here { tail }))
        }
        "pack_znext" => {
            require_arity(2, 1)?;
            let head = frame.eval_val(&inputs[0])?;
            let rest = eval_zipper(frame, &inputs[1], op)?;
            frame.bind(
                &outputs[0],
                RtVal::Zipper(ZipVal::Next {
                    head: Box::new(head),
                    rest: Box::new(rest),
                }),
            )
        }
        "unpack_zhere" => {
            require_arity(1, 1)?;
            let zip = eval_zipper(frame, &inputs[0], op)?;
            match zip {
                ZipVal::Here { tail } => frame.bind(&outputs[0], RtVal::List(tail)),
                ZipVal::Next { .. } => Err(EvalError::VariantMismatch {
                    proc_name: frame.proc_name.clone(),
                    op: "unpack_zhere",
                    expected: "ZHere",
                    found: "ZNext",
                }),
            }
        }
        "unpack_znext" => {
            require_arity(1, 2)?;
            let zip = eval_zipper(frame, &inputs[0], op)?;
            match zip {
                ZipVal::Next { head, rest } => {
                    frame.bind(&outputs[0], *head)?;
                    frame.bind(&outputs[1], RtVal::Zipper(*rest))
                }
                ZipVal::Here { .. } => Err(EvalError::VariantMismatch {
                    proc_name: frame.proc_name.clone(),
                    op: "unpack_znext",
                    expected: "ZNext",
                    found: "ZHere",
                }),
            }
        }
        "inspect_ztag" => {
            require_arity(1, 2)?;
            let zip = eval_zipper(frame, &inputs[0], op)?;
            let tag = match &zip {
                ZipVal::Here { .. } => 0,
                ZipVal::Next { .. } => 1,
            };
            frame.bind(&outputs[0], RtVal::Int(tag))?;
            frame.bind(&outputs[1], RtVal::Zipper(zip))
        }
        _ => Err(EvalError::UnknownPrim { op: op.to_string() }),
    }
}

fn eval_matching_scalars(
    frame: &Frame,
    lhs: &LpvmVal,
    rhs: &LpvmVal,
) -> Result<(i64, i64), EvalError> {
    let l_val = frame.peek_scalar_val(lhs)?;
    let r_val = frame.peek_scalar_val(rhs)?;
    match (&l_val, &r_val) {
        (RtVal::Int(a), RtVal::Int(b)) => Ok((*a, *b)),
        (RtVal::Bool(a), RtVal::Bool(b)) => Ok((i64::from(*a), i64::from(*b))),
        _ => Err(EvalError::TypeMismatch {
            proc_name: frame.proc_name.clone(),
            detail: format!(
                "comparison requires matching `Int` or `Bool` scalars, got `{l_val:?}` and `{r_val:?}`"
            ),
        }),
    }
}

fn eval_int(frame: &mut Frame, val: &LpvmVal, op: &str) -> Result<i64, EvalError> {
    match frame.eval_val(val)? {
        RtVal::Int(n) => Ok(n),
        other => Err(EvalError::TypeMismatch {
            proc_name: frame.proc_name.clone(),
            detail: format!("`{op}` expected `Int`, got `{other:?}`"),
        }),
    }
}

fn eval_bool(frame: &mut Frame, val: &LpvmVal, op: &str) -> Result<bool, EvalError> {
    match frame.eval_val(val)? {
        RtVal::Bool(b) => Ok(b),
        other => Err(EvalError::TypeMismatch {
            proc_name: frame.proc_name.clone(),
            detail: format!("`{op}` expected `Bool`, got `{other:?}`"),
        }),
    }
}

fn eval_buf(frame: &mut Frame, val: &LpvmVal, op: &str) -> Result<(u64, Vec<i64>), EvalError> {
    match frame.eval_val(val)? {
        RtVal::Buf { id, data } => Ok((id, data)),
        other => Err(EvalError::TypeMismatch {
            proc_name: frame.proc_name.clone(),
            detail: format!("`{op}` expected `Buf`, got `{other:?}`"),
        }),
    }
}

fn eval_shared_bytes_view(
    frame: &mut Frame,
    val: &LpvmVal,
    op: &str,
) -> Result<BytesView, EvalError> {
    match frame.eval_val(val)? {
        RtVal::Shared(inner) => match *inner {
            RtVal::Bytes(view) => Ok(view),
            other => Err(EvalError::TypeMismatch {
                proc_name: frame.proc_name.clone(),
                detail: format!("`{op}` expected `!Bytes`, got `Shared({other:?})`"),
            }),
        },
        other => Err(EvalError::TypeMismatch {
            proc_name: frame.proc_name.clone(),
            detail: format!("`{op}` expected `!Bytes`, got `{other:?}`"),
        }),
    }
}

fn eval_handle(frame: &mut Frame, val: &LpvmVal, op: &str) -> Result<(u64, String), EvalError> {
    match frame.eval_val(val)? {
        RtVal::Handle { id, label } => Ok((id, label)),
        other => Err(EvalError::TypeMismatch {
            proc_name: frame.proc_name.clone(),
            detail: format!("`{op}` expected `Handle`, got `{other:?}`"),
        }),
    }
}

fn eval_list(frame: &mut Frame, val: &LpvmVal, op: &str) -> Result<Vec<RtVal>, EvalError> {
    match frame.eval_val(val)? {
        RtVal::List(items) => Ok(items),
        other => Err(EvalError::TypeMismatch {
            proc_name: frame.proc_name.clone(),
            detail: format!("`{op}` expected `List`, got `{other:?}`"),
        }),
    }
}

fn eval_zipper(frame: &mut Frame, val: &LpvmVal, op: &str) -> Result<ZipVal, EvalError> {
    match frame.eval_val(val)? {
        RtVal::Zipper(z) => Ok(z),
        other => Err(EvalError::TypeMismatch {
            proc_name: frame.proc_name.clone(),
            detail: format!("`{op}` expected `Zipper`, got `{other:?}`"),
        }),
    }
}

/// Checks whether a runtime [`RtVal`] inhabits the ground [`PlainType`] `ty`
/// (rejecting any `Shared` wrapper around a linear resource per `specs/007` §2.3).
pub fn val_matches_type(val: &RtVal, ty: &PlainType) -> bool {
    match (val, ty) {
        (RtVal::Int(_), PlainType::Scalar(ScalarType::Int)) => true,
        (RtVal::Bool(_), PlainType::Scalar(ScalarType::Bool)) => true,
        (RtVal::Pair(l, r), PlainType::Tensor(lt, rt)) => {
            val_matches_type(l, lt) && val_matches_type(r, rt)
        }
        (RtVal::Inl(None), PlainType::Sum(lt, _)) => lt.is_unit_erased(),
        (RtVal::Inl(Some(v)), PlainType::Sum(lt, _)) => {
            !lt.is_unit_erased() && val_matches_type(v, lt)
        }
        (RtVal::Inr(None), PlainType::Sum(_, rt)) => rt.is_unit_erased(),
        (RtVal::Inr(Some(v)), PlainType::Sum(_, rt)) => {
            !rt.is_unit_erased() && val_matches_type(v, rt)
        }
        (RtVal::Shared(inner), PlainType::Shared(inner_ty)) => {
            extract_capabilities(inner).is_empty() && val_matches_type(inner, inner_ty)
        }
        (RtVal::Bytes(_), PlainType::Resource(name)) => name == "Bytes",
        (RtVal::Buf { .. }, PlainType::Resource(name)) => name == "Buf",
        (RtVal::Handle { .. }, res_ty) if is_handle_resource(res_ty) => true,
        (RtVal::Receipt { .. }, PlainType::Resource(name)) => name == "ClosedReceipt",
        (RtVal::List(items), list_ty) => match list_elem_type(list_ty) {
            Some(elem_ty) => items.iter().all(|item| val_matches_type(item, &elem_ty)),
            None => false,
        },
        (RtVal::Zipper(zip), zip_ty) => match zipper_elem_type(zip_ty) {
            Some(elem_ty) => zip_matches_elem(zip, &elem_ty),
            None => false,
        },
        _ => false,
    }
}

fn zip_matches_elem(zip: &ZipVal, elem_ty: &PlainType) -> bool {
    match zip {
        ZipVal::Here { tail } => tail.iter().all(|item| val_matches_type(item, elem_ty)),
        ZipVal::Next { head, rest } => {
            val_matches_type(head, elem_ty) && zip_matches_elem(rest, elem_ty)
        }
    }
}
