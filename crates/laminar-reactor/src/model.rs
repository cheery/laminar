//! Core `Reactor⁰` AST/IR model, superdense logical time tags, and hierarchical
//! instance flattener (`specs/002-reactor-ownership.md` §1 & §2).

use std::collections::BTreeMap;
use std::fmt;

use laminar_core::{CmpOp, Diagnostic, FlowType, LpvmVal, PlainType, Span, TypedReg, VarExpr};

/// Superdense logical time tag `g = (t, m) ∈ Nat × Nat` (`specs/002-reactor-ownership.md` §1.1).
///
/// Ordered strictly lexicographically: `(t₁, m₁) < (t₂, m₂) ⟺ (t₁ < t₂) ∨ (t₁ == t₂ ∧ m₁ < m₂)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Tag {
    /// Integer metric logical time ticks since startup epoch.
    pub t: u64,
    /// Causal microstep index within metric instant `t`.
    pub m: u32,
}

impl Tag {
    /// Initial origin tag `(0, 0)`.
    pub const ORIGIN: Self = Self { t: 0, m: 0 };

    /// Constructs superdense tag `(t, m)`.
    pub const fn new(t: u64, m: u32) -> Self {
        Self { t, m }
    }

    /// Advances logical time by metric `delay` (`specs/002-reactor-ownership.md` §1.1):
    /// - `delay == 0` ⟹ `(t, m + 1)` (exact `(0, 1)` microstep increment)
    /// - `delay > 0`  ⟹ `(t + delay, 0)` (metric advance resetting microstep `m` to `0`)
    pub const fn advance(self, delay: u64) -> Self {
        if delay == 0 {
            Self {
                t: self.t,
                m: self.m.saturating_add(1),
            }
        } else {
            Self {
                t: self.t.saturating_add(delay),
                m: 0,
            }
        }
    }
}

impl fmt::Display for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({}, {})", self.t, self.m)
    }
}

/// Origin of a reactor action (`A = A_L ⊎ A_P`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ActionOrigin {
    /// Deterministic logical action scheduled from within reactions.
    Logical,
    /// External physical action stamped from asynchronous host/interrupt arrivals.
    Physical,
}

impl fmt::Display for ActionOrigin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Logical => f.write_str("logical"),
            Self::Physical => f.write_str("physical"),
        }
    }
}

/// Minimum-spacing / same-tag collision resolution policy (`specs/002-reactor-ownership.md` §3.3).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SpacingPolicy {
    /// Lossless deferral to `(t_last + s_min, 0)` or `(t_last, m_last + 1)` (mandatory for linear payloads).
    #[default]
    Defer,
    /// Drops the newly scheduled payload on collision/spacing violation.
    Drop,
    /// Overwrites the pending queued payload on collision/spacing violation.
    Replace,
}

impl fmt::Display for SpacingPolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Defer => f.write_str("Defer"),
            Self::Drop => f.write_str("Drop"),
            Self::Replace => f.write_str("Replace"),
        }
    }
}

/// Default pending-event bound (`64` distinct tags) for a `physical action`
/// when `[capacity: k]` is omitted (`specs/007-host-ffi.md` §3.1).
pub const DEFAULT_PHYSICAL_CAPACITY: usize = 64;

/// Private logical or physical action declaration on a reactor.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ActionDecl {
    pub name: String,
    pub payload_ty: PlainType,
    pub origin: ActionOrigin,
    pub min_delay: u64,
    pub min_spacing: u64,
    pub policy: SpacingPolicy,
    pub capacity: Option<usize>,
    pub span: Span,
}

impl ActionDecl {
    /// Constructs a `logical` action with default `min_delay: 0`, `min_spacing: 0`, and `Defer` policy.
    pub fn logical(name: impl Into<String>, payload_ty: PlainType, span: Span) -> Self {
        Self {
            name: name.into(),
            payload_ty,
            origin: ActionOrigin::Logical,
            min_delay: 0,
            min_spacing: 0,
            policy: SpacingPolicy::Defer,
            capacity: None,
            span,
        }
    }

    /// Constructs a `physical` action with default `min_delay: 0`, `min_spacing: 0`,
    /// `Defer` policy, and default capacity (`None` => [`DEFAULT_PHYSICAL_CAPACITY`]).
    pub fn physical(name: impl Into<String>, payload_ty: PlainType, span: Span) -> Self {
        Self {
            name: name.into(),
            payload_ty,
            origin: ActionOrigin::Physical,
            min_delay: 0,
            min_spacing: 0,
            policy: SpacingPolicy::Defer,
            capacity: None,
            span,
        }
    }

    /// Sets `min_delay`.
    pub fn with_min_delay(mut self, min_delay: u64) -> Self {
        self.min_delay = min_delay;
        self
    }

    /// Sets `min_spacing`.
    pub fn with_min_spacing(mut self, min_spacing: u64) -> Self {
        self.min_spacing = min_spacing;
        self
    }

    /// Sets the collision/spacing `policy`.
    pub fn with_policy(mut self, policy: SpacingPolicy) -> Self {
        self.policy = policy;
        self
    }

    /// Sets explicit bounded queue `capacity` (`specs/007-host-ffi.md` §3.1).
    pub fn with_capacity(mut self, capacity: usize) -> Self {
        self.capacity = Some(capacity);
        self
    }

    /// Returns the effective pending-event capacity `cap_eff(a)` (`specs/007-host-ffi.md` §3.1):
    /// `Some(self.capacity.unwrap_or(DEFAULT_PHYSICAL_CAPACITY))` for [`ActionOrigin::Physical`],
    /// and `self.capacity` (`None` on well-formed logical actions) for [`ActionOrigin::Logical`].
    pub fn effective_capacity(&self) -> Option<usize> {
        match self.origin {
            ActionOrigin::Physical => Some(self.capacity.unwrap_or(DEFAULT_PHYSICAL_CAPACITY)),
            ActionOrigin::Logical => self.capacity,
        }
    }
}

/// Ephemeral input or output port declaration `p : A` (`PlainType`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PortDecl {
    pub name: String,
    pub ty: PlainType,
    pub span: Span,
}

impl PortDecl {
    /// Constructs a port declaration `name : ty`.
    pub fn new(name: impl Into<String>, ty: PlainType, span: Span) -> Self {
        Self {
            name: name.into(),
            ty,
            span,
        }
    }
}

/// Persistent private reactor state declaration `state s : S [= init]`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StateDecl {
    pub name: String,
    pub ty: PlainType,
    /// `true` when `state s : S = InitExpr` provides a default initial value;
    /// `false` when initialization must occur via a `startup` reaction (`1 / S`).
    pub has_default_init: bool,
    pub span: Span,
}

impl StateDecl {
    /// Constructs a state declaration with a pure default initializer (`= init`).
    pub fn with_init(name: impl Into<String>, ty: PlainType, span: Span) -> Self {
        Self {
            name: name.into(),
            ty,
            has_default_init: true,
            span,
        }
    }

    /// Constructs an uninitialized state declaration requiring a `startup: 1 / S` reaction.
    pub fn uninit(name: impl Into<String>, ty: PlainType, span: Span) -> Self {
        Self {
            name: name.into(),
            ty,
            has_default_init: false,
            span,
        }
    }
}

/// Named child reactor instantiation `child instance_name = reactor_name;`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ChildDecl {
    pub instance_name: String,
    pub reactor_name: String,
    pub span: Span,
}

impl ChildDecl {
    /// Constructs a child instantiation declaration.
    pub fn new(
        instance_name: impl Into<String>,
        reactor_name: impl Into<String>,
        span: Span,
    ) -> Self {
        Self {
            instance_name: instance_name.into(),
            reactor_name: reactor_name.into(),
            span,
        }
    }
}

/// Single-level port reference within a reactor (`p` or `child.p`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortRef {
    /// Port belonging directly to the enclosing reactor.
    Local(String),
    /// Port belonging to an immediate child reactor instance.
    Child { child: String, port: String },
}

impl PortRef {
    /// Constructs `PortRef::Local(name)`.
    pub fn local(name: impl Into<String>) -> Self {
        Self::Local(name.into())
    }

    /// Constructs `PortRef::Child { child, port }`.
    pub fn child(child: impl Into<String>, port: impl Into<String>) -> Self {
        Self::Child {
            child: child.into(),
            port: port.into(),
        }
    }
}

impl fmt::Display for PortRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Local(name) => f.write_str(name),
            Self::Child { child, port } => write!(f, "{}.{}", child, port),
        }
    }
}

/// Directed single-level port connection `connect src -> dst;`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Connection {
    pub src: PortRef,
    pub dst: PortRef,
    pub span: Span,
}

impl Connection {
    /// Constructs `connect src -> dst;`.
    pub fn new(src: PortRef, dst: PortRef, span: Span) -> Self {
        Self { src, dst, span }
    }
}

/// Intra-reactor priority assignment `P : N(r) -> Z⁺ ∪ {*}` (`specs/002-reactor-ownership.md` §2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Priority {
    /// Positive integer priority `k >= 1` (`Ordered(1)` runs before `Ordered(2)`).
    Ordered(u32),
    /// Unordered concurrent reaction (`*`), valid iff omitting `state` and disjoint on `effects ∪ actions`.
    Stateless,
}

impl fmt::Display for Priority {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ordered(k) => write!(f, "priority {}", k),
            Self::Stateless => f.write_str("stateless"),
        }
    }
}

/// Event source capable of triggering a reaction (`T(n)`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TriggerRef {
    Startup,
    Shutdown,
    Port(PortRef),
    Action(String),
}

impl fmt::Display for TriggerRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Startup => f.write_str("startup"),
            Self::Shutdown => f.write_str("shutdown"),
            Self::Port(p) => write!(f, "{}", p),
            Self::Action(a) => f.write_str(a),
        }
    }
}

/// Parameter binding in a reaction's `triggers` list.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TriggerBinding {
    /// Optional LPVM parameter register bound to the unwrapped payload (`|T| == 1`)
    /// or `1 ⊕ A` sum register (`|T| >= 2`). `None` for unit-erased triggers such as `startup`.
    pub param_reg: Option<String>,
    pub trigger: TriggerRef,
    pub span: Span,
}

impl TriggerBinding {
    /// Binds a triggering port `param_reg : port`.
    pub fn port(param_reg: impl Into<String>, port: PortRef, span: Span) -> Self {
        Self {
            param_reg: Some(param_reg.into()),
            trigger: TriggerRef::Port(port),
            span,
        }
    }

    /// Binds a unit-typed triggering port (`1`) with no payload register.
    pub fn unit_port(port: PortRef, span: Span) -> Self {
        Self {
            param_reg: None,
            trigger: TriggerRef::Port(port),
            span,
        }
    }

    /// Binds a triggering action `param_reg : action`.
    pub fn action(param_reg: impl Into<String>, action: impl Into<String>, span: Span) -> Self {
        Self {
            param_reg: Some(param_reg.into()),
            trigger: TriggerRef::Action(action.into()),
            span,
        }
    }

    /// Binds a unit-typed triggering action (`1`).
    pub fn unit_action(action: impl Into<String>, span: Span) -> Self {
        Self {
            param_reg: None,
            trigger: TriggerRef::Action(action.into()),
            span,
        }
    }

    /// Binds built-in `startup` lifecycle trigger.
    pub fn startup(span: Span) -> Self {
        Self {
            param_reg: None,
            trigger: TriggerRef::Startup,
            span,
        }
    }

    /// Binds built-in `shutdown` lifecycle trigger.
    pub fn shutdown(span: Span) -> Self {
        Self {
            param_reg: None,
            trigger: TriggerRef::Shutdown,
            span,
        }
    }
}

/// Non-triggering readable port binding in `sources` (`u : Maybe(A)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SourceBinding {
    pub param_reg: String,
    pub port: PortRef,
    pub span: Span,
}

impl SourceBinding {
    /// Binds non-triggering source port `param_reg : Maybe(port)`.
    pub fn new(param_reg: impl Into<String>, port: PortRef, span: Span) -> Self {
        Self {
            param_reg: param_reg.into(),
            port,
            span,
        }
    }
}

/// Writable port capability declaration in `effects` (`OutLin(A)` or `OutShare(A)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct EffectBinding {
    pub port: PortRef,
    pub span: Span,
}

impl EffectBinding {
    /// Declares writable port capability `port` in `effects`.
    pub fn new(port: PortRef, span: Span) -> Self {
        Self { port, span }
    }
}

/// Schedulable action capability declaration in `actions` (`ActCap(A)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ActionCapBinding {
    pub action: String,
    pub span: Span,
}

impl ActionCapBinding {
    /// Declares schedulable action `action` in `actions`.
    pub fn new(action: impl Into<String>, span: Span) -> Self {
        Self {
            action: action.into(),
            span,
        }
    }
}

/// Reactor entity referenced inside a reaction body (for scope & closure-escape checking).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ReactionTarget {
    State(String),
    Port(PortRef),
    Action(String),
}

impl fmt::Display for ReactionTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::State(s) => f.write_str(s),
            Self::Port(p) => write!(f, "{}", p),
            Self::Action(a) => f.write_str(a),
        }
    }
}

/// Access mode for [`ReactionOp::AccessSymbol`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AccessKind {
    Read,
    Write,
    Schedule,
}

/// Structured intra-reaction operation supporting both static ownership/scope/escape
/// verification (`ownership`) and deterministic `LPVM_L` lowering (`lower`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ReactionOp {
    /// Pure or linear primitive LPVM operation `op(inputs ; outputs)`.
    PrimOp {
        op: String,
        inputs: Vec<LpvmVal>,
        outputs: Vec<TypedReg>,
        span: Span,
    },
    /// First-order `LPVM_L` helper/extern procedure call `callee(inputs ; outputs)`.
    CallStepProc {
        callee: String,
        inputs: Vec<LpvmVal>,
        outputs: Vec<TypedReg>,
        span: Span,
    },
    /// Capability-threading sum tag inspection `inspect_tag(sum_in ; tag_out, sum_out)` (`T05`).
    InspectTag {
        sum_in: String,
        tag_out: TypedReg,
        sum_out: TypedReg,
        span: Span,
    },
    /// Left sum destructor `unpack_inl(sum_in ; [out])`.
    UnpackInl {
        sum_in: String,
        out: Option<TypedReg>,
        span: Span,
    },
    /// Right sum destructor `unpack_inr(sum_in ; [out])`.
    UnpackInr {
        sum_in: String,
        out: Option<TypedReg>,
        span: Span,
    },
    /// Updates the reactor state lens (`~state := val`) for the current reaction path.
    WriteState { val: LpvmVal, span: Span },
    /// Emits a linear payload on `OutLin(A) := 1 / (1 ⊕ A)` (`send(~port, val)`).
    SendPort {
        port: PortRef,
        val: Option<LpvmVal>,
        span: Span,
    },
    /// Explicitly marks a linear output port `Absent` (`omit(~port)` -> `pack_inl`).
    OmitPort { port: PortRef, span: Span },
    /// Sets an unrestricted output port on `OutShare(A) := (1 ⊕ A) / (1 ⊕ A)` (`set(~port, val)`).
    SetSharedPort {
        port: PortRef,
        val: Option<LpvmVal>,
        span: Span,
    },
    /// Schedules an action event `schedule(~action, delay, payload)` via `ActCap(A)`.
    ScheduleAction {
        action: String,
        delay: LpvmVal,
        payload: Option<LpvmVal>,
        span: Span,
    },
    /// References a reactor port, action, or `state` symbol for scope verification.
    AccessSymbol {
        target: ReactionTarget,
        kind: AccessKind,
        span: Span,
    },
    /// Attempts to capture a reaction symbol inside a closure `fn(...)` (`T01` check).
    CaptureInClosure {
        closure_label: String,
        captured: ReactionTarget,
        span: Span,
    },
}

/// Guarded control-flow block inside a reaction body.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ReactionBlock {
    pub ops: Vec<ReactionOp>,
    pub end: ReactionEnd,
}

/// Tail of a [`ReactionBlock`]: straight-line exit or complementary guard fork (`T02`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ReactionEnd {
    Done,
    SwitchCmp {
        op: CmpOp,
        lhs: LpvmVal,
        rhs: LpvmVal,
        on_true: Box<ReactionBlock>,
        on_false: Box<ReactionBlock>,
        span: Span,
    },
}

impl ReactionBlock {
    /// Constructs a straight-line reaction block.
    pub fn done(ops: Vec<ReactionOp>) -> Self {
        Self {
            ops,
            end: ReactionEnd::Done,
        }
    }

    /// Constructs a complementary binary guard branch inside a reaction.
    pub fn switch_cmp(
        ops: Vec<ReactionOp>,
        op: CmpOp,
        lhs: LpvmVal,
        rhs: LpvmVal,
        on_true: ReactionBlock,
        on_false: ReactionBlock,
        span: Span,
    ) -> Self {
        Self {
            ops,
            end: ReactionEnd::SwitchCmp {
                op,
                lhs,
                rhs,
                on_true: Box::new(on_true),
                on_false: Box::new(on_false),
                span,
            },
        }
    }
}

/// Complete reaction body with optional explicit incoming state register name.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ReactionBody {
    /// Name of the register holding incoming reactor state `S_before` on entry to `block`
    /// (defaults to `<state_name>_0` when `None`).
    pub state_in_reg: Option<String>,
    pub block: ReactionBlock,
}

impl ReactionBody {
    /// Constructs a reaction body with default incoming state register naming.
    pub fn new(block: ReactionBlock) -> Self {
        Self {
            state_in_reg: None,
            block,
        }
    }

    /// Constructs a reaction body binding incoming state to `state_in_reg`.
    pub fn with_state_in(state_in_reg: impl Into<String>, block: ReactionBlock) -> Self {
        Self {
            state_in_reg: Some(state_in_reg.into()),
            block,
        }
    }

    /// Empty no-op reaction body.
    pub fn empty() -> Self {
        Self::new(ReactionBlock::done(Vec::new()))
    }
}

/// First-class Flow-Typed reaction declaration (`specs/002-reactor-ownership.md` §2.1).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ReactionDecl {
    pub name: String,
    pub priority: Priority,
    pub state_flow: Option<FlowType>,
    pub triggers: Vec<TriggerBinding>,
    pub sources: Vec<SourceBinding>,
    pub effects: Vec<EffectBinding>,
    pub actions: Vec<ActionCapBinding>,
    pub body: ReactionBody,
    pub span: Span,
}

/// Static-topology `Reactor⁰` declaration (`specs/002-reactor-ownership.md` §1.2).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ReactorDecl {
    pub name: String,
    pub state: Option<StateDecl>,
    pub inputs: Vec<PortDecl>,
    pub outputs: Vec<PortDecl>,
    pub actions: Vec<ActionDecl>,
    pub children: Vec<ChildDecl>,
    pub connections: Vec<Connection>,
    pub reactions: Vec<ReactionDecl>,
    /// Optional cross-tag microstep termination ranking variant (`decreases V;`, `specs/010` §3).
    pub decreases: Option<(VarExpr, Span)>,
    pub span: Span,
}

impl ReactorDecl {
    /// Constructs an empty reactor shell with the given `name` and `span`.
    pub fn new(name: impl Into<String>, span: Span) -> Self {
        Self {
            name: name.into(),
            state: None,
            inputs: Vec::new(),
            outputs: Vec::new(),
            actions: Vec::new(),
            children: Vec::new(),
            connections: Vec::new(),
            reactions: Vec::new(),
            decreases: None,
            span,
        }
    }

    /// Attaches a cross-tag reactor ranking variant `decreases V;` (`specs/010-reactor-zeno-bounds.md` §3).
    pub fn with_decreases(mut self, variant: VarExpr, span: Span) -> Self {
        self.decreases = Some((variant, span));
        self
    }

    /// Returns the reactor's state carrier type `S_r` (`1` when stateless).
    pub fn state_ty(&self) -> PlainType {
        self.state
            .as_ref()
            .map(|s| s.ty.clone())
            .unwrap_or_else(PlainType::unit)
    }
}

/// Complete `Reactor⁰` module with a designated root reactor name.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ReactorModule {
    pub reactors: Vec<ReactorDecl>,
    pub root: String,
}

impl ReactorModule {
    /// Constructs a reactor module rooted at `root`.
    pub fn new(reactors: Vec<ReactorDecl>, root: impl Into<String>) -> Self {
        Self {
            reactors,
            root: root.into(),
        }
    }

    /// Looks up a reactor declaration by name.
    pub fn find_reactor(&self, name: &str) -> Option<&ReactorDecl> {
        self.reactors.iter().find(|r| r.name == name)
    }
}

// ============================================================================
// Flattened Static Hierarchy (`R*(r_root)`)
// ============================================================================

/// Dense identifier for an instantiated reactor in `R*(r_root)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InstanceId(pub usize);

/// Dense identifier for an instantiated port in `V_P`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PortNodeId(pub usize);

/// Dense identifier for an instantiated private action in `A*(r_root)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ActionNodeId(pub usize);

/// Dense identifier for an instantiated reaction in `V_N`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReactionNodeId(pub usize);

/// Port direction on a reactor boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortDirection {
    Input,
    Output,
}

/// Instantiated reactor node in `R*(r_root)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactorInstance {
    pub id: InstanceId,
    /// Instance path from `r_root` (empty `[]` for `r_root`, `["ctrl"]` for child `ctrl`).
    pub path: Vec<String>,
    pub decl_name: String,
    pub state: Option<StateDecl>,
    pub children: BTreeMap<String, InstanceId>,
    pub inputs: BTreeMap<String, PortNodeId>,
    pub outputs: BTreeMap<String, PortNodeId>,
    pub actions: BTreeMap<String, ActionNodeId>,
    pub reactions: Vec<ReactionNodeId>,
    /// Propagated cross-tag reactor ranking variant `decreases V;` from `ReactorDecl`.
    pub decreases: Option<(VarExpr, Span)>,
    pub span: Span,
}

impl ReactorInstance {
    /// Formats a member name relative to `r_root` (`p` at root, `c.p` in child `c`).
    pub fn qualify_member(&self, member: &str) -> String {
        if self.path.is_empty() {
            member.to_string()
        } else {
            format!("{}.{}", self.path.join("."), member)
        }
    }

    /// Formats a `PortRef` relative to `r_root`.
    pub fn qualify_port_ref(&self, port_ref: &PortRef) -> String {
        match port_ref {
            PortRef::Local(p) => self.qualify_member(p),
            PortRef::Child { child, port } => {
                if self.path.is_empty() {
                    format!("{}.{}", child, port)
                } else {
                    format!("{}.{}.{}", self.path.join("."), child, port)
                }
            }
        }
    }
}

/// Instantiated port node in `V_P`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortInstance {
    pub id: PortNodeId,
    pub owner: InstanceId,
    pub direction: PortDirection,
    pub name: String,
    pub qualified_name: String,
    pub ty: PlainType,
    pub span: Span,
}

/// Instantiated private action node in `A*(r_root)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionInstance {
    pub id: ActionNodeId,
    pub owner: InstanceId,
    pub qualified_name: String,
    pub decl: ActionDecl,
}

/// Instantiated directed port wire `(src -> dst) ∈ Conn`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireInstance {
    pub container: InstanceId,
    pub src: PortNodeId,
    pub dst: PortNodeId,
    pub span: Span,
}

/// Instantiated reaction node in `V_N`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactionInstance {
    pub id: ReactionNodeId,
    pub owner: InstanceId,
    pub qualified_name: String,
    pub decl: ReactionDecl,
}

/// Verified acyclic static instance hierarchy `R*(r_root)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlattenedHierarchy {
    pub root_id: InstanceId,
    pub root_decl_name: String,
    pub instances: Vec<ReactorInstance>,
    pub ports: Vec<PortInstance>,
    pub actions: Vec<ActionInstance>,
    pub wires: Vec<WireInstance>,
    pub reactions: Vec<ReactionInstance>,
}

impl FlattenedHierarchy {
    /// Resolves a [`PortRef`] written inside `instance_id` to its [`PortNodeId`], if valid.
    pub fn resolve_port_ref(&self, instance_id: InstanceId, port_ref: &PortRef) -> Option<PortNodeId> {
        let inst = &self.instances[instance_id.0];
        match port_ref {
            PortRef::Local(name) => inst
                .inputs
                .get(name)
                .or_else(|| inst.outputs.get(name))
                .copied(),
            PortRef::Child { child, port } => {
                let child_id = *inst.children.get(child)?;
                let child_inst = &self.instances[child_id.0];
                child_inst
                    .inputs
                    .get(port)
                    .or_else(|| child_inst.outputs.get(port))
                    .copied()
            }
        }
    }
}

/// Flattens `module` starting from `module.root`, verifying:
/// 1. Unique reactor/port/action/child/reaction names,
/// 2. Finite acyclic containment (`R*(r_root)`), and
/// 3. Single-level directional port wiring (`SrcPorts(r) -> DstPorts(r)`) with matching payload types.
pub fn flatten_hierarchy(module: &ReactorModule) -> Result<FlattenedHierarchy, Vec<Diagnostic>> {
    let mut diags = Vec::new();
    let mut defs: BTreeMap<&str, &ReactorDecl> = BTreeMap::new();

    for decl in &module.reactors {
        if defs.contains_key(decl.name.as_str()) {
            diags.push(
                Diagnostic::new(
                    "E-REACTOR-DUPLICATE-DECL",
                    decl.span.clone(),
                    format!("Duplicate reactor declaration `{}` in module.", decl.name),
                )
                .with_repair(format!(
                    "Rename or merge the duplicate `reactor {}` definition.",
                    decl.name
                )),
            );
        } else {
            defs.insert(decl.name.as_str(), decl);
        }
    }

    let Some(&root_decl) = defs.get(module.root.as_str()) else {
        diags.push(
            Diagnostic::new(
                "E-REACTOR-UNKNOWN-DEF",
                Span::synthetic(module.root.clone()),
                format!("Root reactor `{}` is not declared in `ReactorModule`.", module.root),
            )
            .with_repair(format!(
                "Declare `reactor {} {{ ... }}` or set `ReactorModule::root` to an existing reactor name.",
                module.root
            )),
        );
        return Err(diags);
    };

    // Validate per-reactor member uniqueness and child target existence.
    for decl in defs.values() {
        validate_decl_members(decl, &defs, &mut diags);
    }
    if !diags.is_empty() {
        return Err(diags);
    }

    // Check containment acyclicity reachable from all declarations before instantiation.
    let mut visit_state: BTreeMap<&str, u8> = BTreeMap::new();
    let mut stack: Vec<&str> = Vec::new();
    check_containment_acyclic(root_decl.name.as_str(), &defs, &mut visit_state, &mut stack, &mut diags);
    if !diags.is_empty() {
        return Err(diags);
    }

    let mut builder = HierarchyBuilder {
        defs: &defs,
        instances: Vec::new(),
        ports: Vec::new(),
        actions: Vec::new(),
        wires: Vec::new(),
        reactions: Vec::new(),
        diags: &mut diags,
    };

    let root_id = builder.instantiate(root_decl, Vec::new(), root_decl.span.clone());
    let HierarchyBuilder {
        instances,
        ports,
        actions,
        wires,
        reactions,
        ..
    } = builder;
    if !diags.is_empty() {
        return Err(diags);
    }

    Ok(FlattenedHierarchy {
        root_id,
        root_decl_name: root_decl.name.clone(),
        instances,
        ports,
        actions,
        wires,
        reactions,
    })
}

fn validate_decl_members<'a>(
    decl: &'a ReactorDecl,
    defs: &BTreeMap<&'a str, &'a ReactorDecl>,
    diags: &mut Vec<Diagnostic>,
) {
    let mut seen_ports: BTreeMap<&str, &Span> = BTreeMap::new();
    for p in decl.inputs.iter().chain(decl.outputs.iter()) {
        if let Some(prev) = seen_ports.insert(p.name.as_str(), &p.span) {
            diags.push(
                Diagnostic::new(
                    "E-REACTOR-DUPLICATE-DECL",
                    p.span.clone(),
                    format!(
                        "Duplicate port `{}` in reactor `{}` (first declared at `{}`).",
                        p.name, decl.name, prev
                    ),
                )
                .with_repair(format!(
                    "Give each input and output port of `{}` a distinct name.",
                    decl.name
                )),
            );
        }
    }

    let mut seen_actions: BTreeMap<&str, &Span> = BTreeMap::new();
    for a in &decl.actions {
        if let Some(prev) = seen_actions.insert(a.name.as_str(), &a.span) {
            diags.push(
                Diagnostic::new(
                    "E-REACTOR-DUPLICATE-DECL",
                    a.span.clone(),
                    format!(
                        "Duplicate action `{}` in reactor `{}` (first declared at `{}`).",
                        a.name, decl.name, prev
                    ),
                )
                .with_repair(format!(
                    "Rename the duplicate action `{}` in reactor `{}`.",
                    a.name, decl.name
                )),
            );
        }
    }

    let mut seen_children: BTreeMap<&str, &Span> = BTreeMap::new();
    for c in &decl.children {
        if let Some(prev) = seen_children.insert(c.instance_name.as_str(), &c.span) {
            diags.push(
                Diagnostic::new(
                    "E-REACTOR-DUPLICATE-DECL",
                    c.span.clone(),
                    format!(
                        "Duplicate child instance `{}` in reactor `{}` (first declared at `{}`).",
                        c.instance_name, decl.name, prev
                    ),
                )
                .with_repair(format!(
                    "Use distinct child instance names inside reactor `{}`.",
                    decl.name
                )),
            );
        }
        if !defs.contains_key(c.reactor_name.as_str()) {
            diags.push(
                Diagnostic::new(
                    "E-REACTOR-UNKNOWN-DEF",
                    c.span.clone(),
                    format!(
                        "Child `{}` in reactor `{}` instantiates unknown reactor `{}`.",
                        c.instance_name, decl.name, c.reactor_name
                    ),
                )
                .with_repair(format!(
                    "Declare `reactor {} {{ ... }}` or point `child {}` to an existing reactor.",
                    c.reactor_name, c.instance_name
                )),
            );
        }
    }

    let mut seen_reactions: BTreeMap<&str, &Span> = BTreeMap::new();
    for r in &decl.reactions {
        if let Some(prev) = seen_reactions.insert(r.name.as_str(), &r.span) {
            diags.push(
                Diagnostic::new(
                    "E-REACTOR-DUPLICATE-DECL",
                    r.span.clone(),
                    format!(
                        "Duplicate reaction `{}` in reactor `{}` (first declared at `{}`).",
                        r.name, decl.name, prev
                    ),
                )
                .with_repair(format!(
                    "Give every reaction inside reactor `{}` a unique name.",
                    decl.name
                )),
            );
        }
    }
}

fn check_containment_acyclic<'a>(
    name: &'a str,
    defs: &BTreeMap<&'a str, &'a ReactorDecl>,
    state: &mut BTreeMap<&'a str, u8>,
    stack: &mut Vec<&'a str>,
    diags: &mut Vec<Diagnostic>,
) {
    state.insert(name, 1);
    stack.push(name);

    let decl = defs[name];
    for child in &decl.children {
        let target = child.reactor_name.as_str();
        match state.get(target).copied().unwrap_or(0) {
            1 => {
                let start = stack.iter().position(|&n| n == target).unwrap_or(0);
                let mut cycle: Vec<&str> = stack[start..].to_vec();
                cycle.push(target);
                diags.push(
                    Diagnostic::new(
                        "E-REACTOR-CONTAINMENT-CYCLE",
                        child.span.clone(),
                        format!(
                            "Recursive reactor containment cycle `{}`; `Reactor⁰` requires a finite static hierarchy `R*(r_root)`.",
                            cycle.join(" -> ")
                        ),
                    )
                    .with_repair(
                        "Break recursive child instantiation so reactor containment forms a finite tree/DAG.",
                    ),
                );
            }
            0 => check_containment_acyclic(target, defs, state, stack, diags),
            _ => {}
        }
    }

    stack.pop();
    state.insert(name, 2);
}

struct HierarchyBuilder<'a> {
    defs: &'a BTreeMap<&'a str, &'a ReactorDecl>,
    instances: Vec<ReactorInstance>,
    ports: Vec<PortInstance>,
    actions: Vec<ActionInstance>,
    wires: Vec<WireInstance>,
    reactions: Vec<ReactionInstance>,
    diags: &'a mut Vec<Diagnostic>,
}

impl<'a> HierarchyBuilder<'a> {
    fn instantiate(
        &mut self,
        decl: &ReactorDecl,
        path: Vec<String>,
        inst_span: Span,
    ) -> InstanceId {
        let id = InstanceId(self.instances.len());
        self.instances.push(ReactorInstance {
            id,
            path: path.clone(),
            decl_name: decl.name.clone(),
            state: decl.state.clone(),
            children: BTreeMap::new(),
            inputs: BTreeMap::new(),
            outputs: BTreeMap::new(),
            actions: BTreeMap::new(),
            reactions: Vec::new(),
            decreases: decl.decreases.clone(),
            span: inst_span,
        });

        let mut inputs = BTreeMap::new();
        for p in &decl.inputs {
            let pid = PortNodeId(self.ports.len());
            let qname = self.instances[id.0].qualify_member(&p.name);
            self.ports.push(PortInstance {
                id: pid,
                owner: id,
                direction: PortDirection::Input,
                name: p.name.clone(),
                qualified_name: qname,
                ty: p.ty.clone(),
                span: p.span.clone(),
            });
            inputs.insert(p.name.clone(), pid);
        }

        let mut outputs = BTreeMap::new();
        for p in &decl.outputs {
            let pid = PortNodeId(self.ports.len());
            let qname = self.instances[id.0].qualify_member(&p.name);
            self.ports.push(PortInstance {
                id: pid,
                owner: id,
                direction: PortDirection::Output,
                name: p.name.clone(),
                qualified_name: qname,
                ty: p.ty.clone(),
                span: p.span.clone(),
            });
            outputs.insert(p.name.clone(), pid);
        }

        let mut actions = BTreeMap::new();
        for a in &decl.actions {
            let aid = ActionNodeId(self.actions.len());
            let qname = self.instances[id.0].qualify_member(&a.name);
            self.actions.push(ActionInstance {
                id: aid,
                owner: id,
                qualified_name: qname,
                decl: a.clone(),
            });
            actions.insert(a.name.clone(), aid);
        }

        self.instances[id.0].inputs = inputs;
        self.instances[id.0].outputs = outputs;
        self.instances[id.0].actions = actions;

        let mut children = BTreeMap::new();
        for c in &decl.children {
            let child_decl = self.defs[c.reactor_name.as_str()];
            let mut child_path = path.clone();
            child_path.push(c.instance_name.clone());
            let cid = self.instantiate(child_decl, child_path, c.span.clone());
            children.insert(c.instance_name.clone(), cid);
        }
        self.instances[id.0].children = children;

        let mut reaction_ids = Vec::new();
        for r in &decl.reactions {
            let rid = ReactionNodeId(self.reactions.len());
            let qname = self.instances[id.0].qualify_member(&r.name);
            self.reactions.push(ReactionInstance {
                id: rid,
                owner: id,
                qualified_name: qname,
                decl: r.clone(),
            });
            reaction_ids.push(rid);
        }
        self.instances[id.0].reactions = reaction_ids;

        for conn in &decl.connections {
            let src_pid = self.resolve_wire_endpoint(id, &conn.src, true, &conn.span);
            let dst_pid = self.resolve_wire_endpoint(id, &conn.dst, false, &conn.span);
            if let (Some(src), Some(dst)) = (src_pid, dst_pid) {
                let src_ty = &self.ports[src.0].ty;
                let dst_ty = &self.ports[dst.0].ty;
                if src_ty != dst_ty {
                    self.diags.push(
                        Diagnostic::new(
                            "E-REACTOR-WIRE-TYPE-MISMATCH",
                            conn.span.clone(),
                            format!(
                                "Connection `{} -> {}` in reactor `{}` has mismatched port types `{}` vs `{}`.",
                                conn.src, conn.dst, decl.name, src_ty, dst_ty
                            ),
                        )
                        .with_repairs([
                            format!(
                                "Change `{}` or `{}` so both endpoints carry identical plain type `{}`",
                                conn.src, conn.dst, src_ty
                            ),
                            "insert an adapter reaction converting between the payload types".to_string(),
                        ]),
                    );
                } else {
                    self.wires.push(WireInstance {
                        container: id,
                        src,
                        dst,
                        span: conn.span.clone(),
                    });
                }
            }
        }

        id
    }

    fn resolve_wire_endpoint(
        &mut self,
        container_id: InstanceId,
        port_ref: &PortRef,
        is_src: bool,
        span: &Span,
    ) -> Option<PortNodeId> {
        let inst = &self.instances[container_id.0];
        let decl_name = inst.decl_name.clone();
        match port_ref {
            PortRef::Local(name) => {
                if is_src {
                    if let Some(&pid) = inst.inputs.get(name) {
                        Some(pid)
                    } else if inst.outputs.contains_key(name) {
                        self.diags.push(
                            Diagnostic::new(
                                "E-REACTOR-INVALID-WIRE",
                                span.clone(),
                                format!(
                                    "Local output port `{}` of reactor `{}` cannot appear as a `connect` source (`SrcPorts(r) = I(r) ∪ ⋃ O(c)`).",
                                    name, decl_name
                                ),
                            )
                            .with_repair(format!(
                                "Drive `{}` from a child output or reaction `effects`, or declare `{}` as an `input` port.",
                                name, name
                            )),
                        );
                        None
                    } else {
                        self.diags.push(
                            Diagnostic::new(
                                "E-REACTOR-INVALID-WIRE",
                                span.clone(),
                                format!(
                                    "Unknown local port `{}` in `connect` inside reactor `{}`.",
                                    name, decl_name
                                ),
                            )
                            .with_repair(format!(
                                "Declare `input {} : <Type>;` on reactor `{}`.",
                                name, decl_name
                            )),
                        );
                        None
                    }
                } else if let Some(&pid) = inst.outputs.get(name) {
                    Some(pid)
                } else if inst.inputs.contains_key(name) {
                    self.diags.push(
                        Diagnostic::new(
                            "E-REACTOR-INVALID-WIRE",
                            span.clone(),
                            format!(
                                "Local input port `{}` of reactor `{}` cannot appear as a `connect` destination (`DstPorts(r) = O(r) ∪ ⋃ I(c)`).",
                                name, decl_name
                            ),
                        )
                        .with_repair(format!(
                            "Forward `{}` to a child input port or declare `{}` as an `output` port.",
                            name, name
                        )),
                    );
                    None
                } else {
                    self.diags.push(
                        Diagnostic::new(
                            "E-REACTOR-INVALID-WIRE",
                            span.clone(),
                            format!(
                                "Unknown local port `{}` in `connect` inside reactor `{}`.",
                                name, decl_name
                            ),
                        )
                        .with_repair(format!(
                            "Declare `output {} : <Type>;` on reactor `{}`.",
                            name, decl_name
                        )),
                    );
                    None
                }
            }
            PortRef::Child { child, port } => {
                let Some(&child_id) = inst.children.get(child) else {
                    self.diags.push(
                        Diagnostic::new(
                            "E-REACTOR-INVALID-WIRE",
                            span.clone(),
                            format!(
                                "Unknown child instance `{}` referenced in `connect` inside reactor `{}`.",
                                child, decl_name
                            ),
                        )
                        .with_repair(format!(
                            "Declare `child {} = <Reactor>;` inside reactor `{}`.",
                            child, decl_name
                        )),
                    );
                    return None;
                };
                let child_inst = &self.instances[child_id.0];
                let child_decl_name = child_inst.decl_name.clone();
                if is_src {
                    if let Some(&pid) = child_inst.outputs.get(port) {
                        Some(pid)
                    } else if child_inst.inputs.contains_key(port) {
                        self.diags.push(
                            Diagnostic::new(
                                "E-REACTOR-INVALID-WIRE",
                                span.clone(),
                                format!(
                                    "Child input port `{}.{}` cannot appear as a `connect` source (`SrcPorts(r) = I(r) ∪ ⋃ O(c)`).",
                                    child, port
                                ),
                            )
                            .with_repair(format!(
                                "Reverse the connection to drive `{}.{}`, or expose `{}` as an `output` of `{}`.",
                                child, port, port, child_decl_name
                            )),
                        );
                        None
                    } else {
                        self.diags.push(
                            Diagnostic::new(
                                "E-REACTOR-INVALID-WIRE",
                                span.clone(),
                                format!(
                                    "Child `{}` (`{}`) has no output port `{}`.",
                                    child, child_decl_name, port
                                ),
                            )
                            .with_repair(format!(
                                "Declare `output {} : <Type>;` on reactor `{}`.",
                                port, child_decl_name
                            )),
                        );
                        None
                    }
                } else if let Some(&pid) = child_inst.inputs.get(port) {
                    Some(pid)
                } else if child_inst.outputs.contains_key(port) {
                    self.diags.push(
                        Diagnostic::new(
                            "E-REACTOR-INVALID-WIRE",
                            span.clone(),
                            format!(
                                "Child output port `{}.{}` cannot appear as a `connect` destination (`DstPorts(r) = O(r) ∪ ⋃ I(c)`).",
                                child, port
                            ),
                        )
                        .with_repair(format!(
                            "Use `{}.{}` as the `connect` source instead, or declare `{}` as an `input` of `{}`.",
                            child, port, port, child_decl_name
                        )),
                    );
                    None
                } else {
                    self.diags.push(
                        Diagnostic::new(
                            "E-REACTOR-INVALID-WIRE",
                            span.clone(),
                            format!(
                                "Child `{}` (`{}`) has no input port `{}`.",
                                child, child_decl_name, port
                            ),
                        )
                        .with_repair(format!(
                            "Declare `input {} : <Type>;` on reactor `{}`.",
                            port, child_decl_name
                        )),
                    );
                    None
                }
            }
        }
    }
}
