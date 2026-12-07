//! Relational abstract domain `Oct_≠`: tightly closed integer Octagons with
//! disequalities (`specs/003-horn-verification.md` §2.2, `T06`).
//!
//! Combines Miné's tightly closed integer difference-bound matrices over signed
//! dimensions `{ +u, -u }` (*Higher-Order and Symbolic Computation*, 2006) with a
//! finite disequality set `Δ`, endpoint tightening (`≠-Tighten`), bounded
//! disequality splitting (`K_split = 16`), and deterministic minimal-magnitude
//! counterexample witness extraction.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use laminar_core::{CmpOp, LinTerm, PosTerm, RelAtom};

/// Default disequality split budget `K_split` (`specs/003-horn-verification.md` §2.3).
pub const DEFAULT_MAX_SPLITS: usize = 16;

/// Overflow-safe internal infinity sentinel for signed DBM entries.
/// Chosen even so `-INF` is invariant under unary parity tightening
/// `2 * floor(c / 2)` and every finite entry stays in `[-INF, INF - 1]`.
const INF: i128 = (i128::MAX / 4) & !1;

/// Canonical disequality atom stored in `Δ` (`specs/003-horn-verification.md` §2.2).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Diseq {
    /// Unary disequality `var != val`.
    Unary { var: String, val: i128 },
    /// Canonical binary difference disequality `lhs - rhs != diff` with `lhs < rhs`.
    Diff {
        lhs: String,
        rhs: String,
        diff: i128,
    },
}

impl Diseq {
    fn unary(var: impl Into<String>, val: i128) -> Self {
        Self::Unary {
            var: var.into(),
            val,
        }
    }

    fn diff(lhs: impl Into<String>, rhs: impl Into<String>, diff: i128) -> Option<Self> {
        let lhs = lhs.into();
        let rhs = rhs.into();
        if lhs == rhs {
            return None;
        }
        if lhs < rhs {
            Some(Self::Diff { lhs, rhs, diff })
        } else {
            diff.checked_neg().map(|neg_diff| Self::Diff {
                lhs: rhs,
                rhs: lhs,
                diff: neg_diff,
            })
        }
    }
}

impl fmt::Display for Diseq {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unary { var, val } => write!(f, "{} != {}", var, val),
            Self::Diff { lhs, rhs, diff } => write!(f, "{} - {} != {}", lhs, rhs, diff),
        }
    }
}

/// Tightly closed integer Octagon paired with disequalities `(M, Δ)`.
///
/// Signed literal indexing for dimension `u`:
/// - `2 * u` represents `+u`
/// - `2 * u + 1` represents `-u`
/// - `i ^ 1` negates a signed literal (`ī`)
///
/// Matrix entry `m[i * dim + j] = c` (`c < INF`) encodes `v_i - v_j <= c`.
#[derive(Clone, Debug)]
pub struct OctDomain {
    is_bot: bool,
    vars: Vec<String>,
    var_idx: BTreeMap<String, usize>,
    m: Vec<i128>,
    diseqs: BTreeSet<Diseq>,
}

impl Default for OctDomain {
    fn default() -> Self {
        Self::top()
    }
}

impl PartialEq for OctDomain {
    fn eq(&self, other: &Self) -> bool {
        if self.is_bot && other.is_bot {
            return true;
        }
        if self.is_bot != other.is_bot {
            return false;
        }
        let mut a = self.clone();
        let mut b = other.clone();
        a.close();
        b.close();
        if a.is_bot && b.is_bot {
            return true;
        }
        if a.is_bot != b.is_bot {
            return false;
        }
        a.align_vars(&mut b);
        a.m == b.m && a.diseqs == b.diseqs
    }
}

impl Eq for OctDomain {}

impl OctDomain {
    /// Constructs the unconstrained top element `⊤`.
    pub fn top() -> Self {
        Self {
            is_bot: false,
            vars: Vec::new(),
            var_idx: BTreeMap::new(),
            m: Vec::new(),
            diseqs: BTreeSet::new(),
        }
    }

    /// Constructs the inconsistent bottom element `⊥`.
    pub fn bot() -> Self {
        Self {
            is_bot: true,
            vars: Vec::new(),
            var_idx: BTreeMap::new(),
            m: Vec::new(),
            diseqs: BTreeSet::new(),
        }
    }

    /// Returns `true` if this abstract state has already reduced to `⊥` under
    /// tight integer closure and `≠-Tighten`.
    pub fn is_bot(&self) -> bool {
        self.is_bot
    }

    /// Returns the tracked variable/measure dimension names in canonical index order.
    pub fn vars(&self) -> &[String] {
        &self.vars
    }

    /// Returns the residual disequalities `Δ` not yet absorbed into `M`.
    pub fn diseqs(&self) -> &BTreeSet<Diseq> {
        &self.diseqs
    }

    /// Returns `true` if `name` is currently a tracked dimension in this domain.
    pub fn has_var(&self, name: &str) -> bool {
        self.var_idx.contains_key(name)
    }

    fn make_bot(&mut self) {
        self.is_bot = true;
        self.m.clear();
        self.diseqs.clear();
    }

    /// Ensures `name` has a dimension index, growing the DBM with unconstrained
    /// bounds (`+∞` off-diagonal, `0` diagonal) if new.
    pub fn ensure_var(&mut self, name: &str) -> usize {
        if let Some(&idx) = self.var_idx.get(name) {
            return idx;
        }
        let new_idx = self.vars.len();
        let old_dim = 2 * new_idx;
        let new_dim = old_dim + 2;
        self.vars.push(name.to_string());
        self.var_idx.insert(name.to_string(), new_idx);

        if !self.is_bot {
            let mut new_m = vec![INF; new_dim * new_dim];
            for i in 0..old_dim {
                for j in 0..old_dim {
                    new_m[i * new_dim + j] = self.m[i * old_dim + j];
                }
            }
            new_m[old_dim * new_dim + old_dim] = 0;
            new_m[(old_dim + 1) * new_dim + (old_dim + 1)] = 0;
            self.m = new_m;
        }
        new_idx
    }

    #[inline]
    const fn pos(u: usize) -> usize {
        2 * u
    }

    #[inline]
    const fn neg(u: usize) -> usize {
        2 * u + 1
    }

    /// Tightens raw signed DBM constraint `v_i - v_j <= c` (and its coherent twin
    /// `v_{j^1} - v_{i^1} <= c`) without running full closure yet.
    fn tighten_raw(&mut self, i: usize, j: usize, c: i128) {
        if self.is_bot || c >= INF {
            return;
        }
        let c = c.max(-INF);
        let dim = 2 * self.vars.len();
        if c < self.m[i * dim + j] {
            self.m[i * dim + j] = c;
        }
        let jb = j ^ 1;
        let ib = i ^ 1;
        if c < self.m[jb * dim + ib] {
            self.m[jb * dim + ib] = c;
        }
        if i == j && c < 0 {
            self.make_bot();
        }
    }

    fn tighten_var_le_idx(&mut self, u: usize, c: i128) {
        self.tighten_raw(Self::pos(u), Self::neg(u), c.saturating_mul(2));
    }

    fn tighten_var_ge_idx(&mut self, u: usize, c: i128) {
        self.tighten_raw(
            Self::neg(u),
            Self::pos(u),
            c.saturating_neg().saturating_mul(2),
        );
    }

    fn tighten_diff_le_idx(&mut self, lhs: usize, rhs: usize, c: i128) {
        if lhs == rhs {
            if c < 0 {
                self.make_bot();
            }
            return;
        }
        self.tighten_raw(Self::pos(lhs), Self::pos(rhs), c);
    }

    /// Adds unary upper bound `var <= c` and re-closes `(M, Δ)`.
    pub fn add_var_le(&mut self, var: &str, c: i128) {
        if self.is_bot {
            return;
        }
        let u = self.ensure_var(var);
        self.tighten_var_le_idx(u, c);
        self.close();
    }

    /// Adds unary lower bound `var >= c` and re-closes `(M, Δ)`.
    pub fn add_var_ge(&mut self, var: &str, c: i128) {
        if self.is_bot {
            return;
        }
        let u = self.ensure_var(var);
        self.tighten_var_ge_idx(u, c);
        self.close();
    }

    /// Adds unary equality `var == c` and re-closes `(M, Δ)`.
    pub fn add_var_eq(&mut self, var: &str, c: i128) {
        if self.is_bot {
            return;
        }
        let u = self.ensure_var(var);
        self.tighten_var_le_idx(u, c);
        self.tighten_var_ge_idx(u, c);
        self.close();
    }

    /// Adds unary disequality `var != c` and runs `≠-Tighten` closure.
    pub fn add_var_ne(&mut self, var: &str, c: i128) {
        if self.is_bot {
            return;
        }
        self.ensure_var(var);
        self.diseqs.insert(Diseq::unary(var, c));
        self.close();
    }

    /// Adds difference bound `lhs - rhs <= c` and re-closes `(M, Δ)`.
    pub fn add_diff_le(&mut self, lhs: &str, rhs: &str, c: i128) {
        if self.is_bot {
            return;
        }
        let u = self.ensure_var(lhs);
        let w = self.ensure_var(rhs);
        self.tighten_diff_le_idx(u, w, c);
        self.close();
    }

    /// Adds difference equality `lhs - rhs == c` and re-closes `(M, Δ)`.
    pub fn add_diff_eq(&mut self, lhs: &str, rhs: &str, c: i128) {
        if self.is_bot {
            return;
        }
        let u = self.ensure_var(lhs);
        let w = self.ensure_var(rhs);
        self.tighten_diff_le_idx(u, w, c);
        self.tighten_diff_le_idx(w, u, c.saturating_neg());
        self.close();
    }

    /// Adds difference disequality `lhs - rhs != c` and runs `≠-Tighten` closure.
    pub fn add_diff_ne(&mut self, lhs: &str, rhs: &str, c: i128) {
        if self.is_bot {
            return;
        }
        self.ensure_var(lhs);
        self.ensure_var(rhs);
        match Diseq::diff(lhs, rhs, c) {
            Some(d) => {
                self.diseqs.insert(d);
                self.close();
            }
            None => {
                if c == 0 {
                    self.make_bot();
                }
            }
        }
    }

    /// Adds octagonal sum bound `lhs + rhs <= c` and re-closes `(M, Δ)`.
    pub fn add_sum_le(&mut self, lhs: &str, rhs: &str, c: i128) {
        if self.is_bot {
            return;
        }
        let u = self.ensure_var(lhs);
        let w = self.ensure_var(rhs);
        self.tighten_raw(Self::pos(u), Self::neg(w), c);
        self.close();
    }

    /// Adds octagonal negative-sum bound `-lhs - rhs <= c` (`lhs + rhs >= -c`) and re-closes.
    pub fn add_neg_sum_le(&mut self, lhs: &str, rhs: &str, c: i128) {
        if self.is_bot {
            return;
        }
        let u = self.ensure_var(lhs);
        let w = self.ensure_var(rhs);
        self.tighten_raw(Self::neg(u), Self::pos(w), c);
        self.close();
    }

    /// Adds octagonal sum equality `lhs + rhs == c` (`lhs == c - rhs`) and re-closes.
    pub fn add_sum_eq(&mut self, lhs: &str, rhs: &str, c: i128) {
        if self.is_bot {
            return;
        }
        let u = self.ensure_var(lhs);
        let w = self.ensure_var(rhs);
        self.tighten_raw(Self::pos(u), Self::neg(w), c);
        self.tighten_raw(Self::neg(u), Self::pos(w), c.saturating_neg());
        self.close();
    }

    /// Normalizes a [`PosTerm`] into `(optional_dim_name, constant_offset)`.
    pub fn normalize_pos_term(term: &PosTerm) -> (Option<String>, i128) {
        match term {
            PosTerm::Const(c) => (None, i128::from(*c)),
            PosTerm::Var(v) => (Some(v.clone()), 0),
            PosTerm::Measure { measure, reg } => (Some(format!("{}({})", measure, reg)), 0),
        }
    }

    /// Normalizes a [`LinTerm`] into `(optional_dim_name, constant_offset)`.
    pub fn normalize_lin_term(term: &LinTerm) -> (Option<String>, i128) {
        match term {
            LinTerm::Base(p) => Self::normalize_pos_term(p),
            LinTerm::VarOffset { reg, offset } => (Some(reg.clone()), i128::from(*offset)),
            LinTerm::MeasureOffset {
                measure,
                reg,
                offset,
            } => (Some(format!("{}({})", measure, reg)), i128::from(*offset)),
        }
    }

    /// Conjoins an atomic relational comparison `op(lhs, rhs)` into `(M, Δ)`.
    pub fn add_rel_atom(&mut self, atom: &RelAtom) {
        if self.is_bot {
            return;
        }
        let (lhs_var, lhs_c) = Self::normalize_lin_term(&atom.lhs);
        let (rhs_var, rhs_c) = Self::normalize_lin_term(&atom.rhs);
        self.add_cmp_normalized(
            atom.op,
            lhs_var.as_deref(),
            lhs_c,
            rhs_var.as_deref(),
            rhs_c,
        );
    }

    /// Conjoins `op(lhs_var + lhs_c, rhs_var + rhs_c)` into `(M, Δ)`, where
    /// `None` represents `0`.
    pub fn add_cmp_normalized(
        &mut self,
        op: CmpOp,
        lhs_var: Option<&str>,
        lhs_c: i128,
        rhs_var: Option<&str>,
        rhs_c: i128,
    ) {
        if self.is_bot {
            return;
        }
        match (lhs_var, rhs_var) {
            (None, None) => {
                let holds = match op {
                    CmpOp::Eq => lhs_c == rhs_c,
                    CmpOp::Ne => lhs_c != rhs_c,
                    CmpOp::Lt => lhs_c < rhs_c,
                    CmpOp::Le => lhs_c <= rhs_c,
                    CmpOp::Gt => lhs_c > rhs_c,
                    CmpOp::Ge => lhs_c >= rhs_c,
                };
                if !holds {
                    self.make_bot();
                }
            }
            (Some(v), None) => match op {
                CmpOp::Le => self.add_var_le(v, rhs_c.saturating_sub(lhs_c)),
                CmpOp::Lt => {
                    self.add_var_le(v, rhs_c.saturating_sub(lhs_c).saturating_sub(1));
                }
                CmpOp::Ge => {
                    // `v >= rhs_c - lhs_c` <=> `-2 * v <= 2 * (lhs_c - rhs_c)`
                    let u = self.ensure_var(v);
                    self.tighten_raw(
                        Self::neg(u),
                        Self::pos(u),
                        lhs_c.saturating_sub(rhs_c).saturating_mul(2),
                    );
                    self.close();
                }
                CmpOp::Gt => {
                    // `v >= rhs_c - lhs_c + 1` <=> `-2 * v <= 2 * (lhs_c - rhs_c - 1)`
                    let u = self.ensure_var(v);
                    self.tighten_raw(
                        Self::neg(u),
                        Self::pos(u),
                        lhs_c
                            .saturating_sub(rhs_c)
                            .saturating_sub(1)
                            .saturating_mul(2),
                    );
                    self.close();
                }
                CmpOp::Eq => {
                    if let Some(k) = rhs_c.checked_sub(lhs_c) {
                        self.add_var_eq(v, k);
                    } else if rhs_c > lhs_c {
                        self.add_var_ge(v, i128::MAX);
                    } else {
                        self.add_var_le(v, i128::MIN);
                    }
                }
                CmpOp::Ne => {
                    if let Some(k) = rhs_c.checked_sub(lhs_c) {
                        self.add_var_ne(v, k);
                    }
                }
            },
            (None, Some(w)) => {
                // `op(lhs_c, w + rhs_c)` <=> `op_flipped(w, lhs_c - rhs_c)`
                match op {
                    CmpOp::Le => {
                        // `w >= lhs_c - rhs_c` <=> `-2 * w <= 2 * (rhs_c - lhs_c)`
                        let u = self.ensure_var(w);
                        self.tighten_raw(
                            Self::neg(u),
                            Self::pos(u),
                            rhs_c.saturating_sub(lhs_c).saturating_mul(2),
                        );
                        self.close();
                    }
                    CmpOp::Lt => {
                        // `w >= lhs_c - rhs_c + 1` <=> `-2 * w <= 2 * (rhs_c - lhs_c - 1)`
                        let u = self.ensure_var(w);
                        self.tighten_raw(
                            Self::neg(u),
                            Self::pos(u),
                            rhs_c
                                .saturating_sub(lhs_c)
                                .saturating_sub(1)
                                .saturating_mul(2),
                        );
                        self.close();
                    }
                    CmpOp::Ge => self.add_var_le(w, lhs_c.saturating_sub(rhs_c)),
                    CmpOp::Gt => {
                        self.add_var_le(w, lhs_c.saturating_sub(rhs_c).saturating_sub(1));
                    }
                    CmpOp::Eq => {
                        if let Some(nk) = lhs_c.checked_sub(rhs_c) {
                            self.add_var_eq(w, nk);
                        } else if lhs_c > rhs_c {
                            self.add_var_ge(w, i128::MAX);
                        } else {
                            self.add_var_le(w, i128::MIN);
                        }
                    }
                    CmpOp::Ne => {
                        if let Some(nk) = lhs_c.checked_sub(rhs_c) {
                            self.add_var_ne(w, nk);
                        }
                    }
                }
            }
            (Some(v), Some(w)) => match op {
                CmpOp::Le => self.add_diff_le(v, w, rhs_c.saturating_sub(lhs_c)),
                CmpOp::Lt => {
                    self.add_diff_le(v, w, rhs_c.saturating_sub(lhs_c).saturating_sub(1));
                }
                CmpOp::Ge => self.add_diff_le(w, v, lhs_c.saturating_sub(rhs_c)),
                CmpOp::Gt => {
                    self.add_diff_le(w, v, lhs_c.saturating_sub(rhs_c).saturating_sub(1));
                }
                CmpOp::Eq => {
                    if let Some(k) = rhs_c.checked_sub(lhs_c) {
                        self.add_diff_eq(v, w, k);
                    } else if rhs_c > lhs_c {
                        self.add_diff_le(w, v, i128::MIN);
                    } else {
                        self.add_diff_le(v, w, i128::MIN);
                    }
                }
                CmpOp::Ne => {
                    if let Some(k) = rhs_c.checked_sub(lhs_c) {
                        self.add_diff_ne(v, w, k);
                    }
                }
            },
        }
    }

    /// Runs Miné's tight integer closure on `M`, followed by the `≠-Tighten`
    /// fixpoint loop (`specs/003-horn-verification.md` §2.2, `T06`).
    pub fn close(&mut self) {
        if self.is_bot {
            return;
        }
        loop {
            self.tight_close_dbm();
            if self.is_bot || self.diseqs.is_empty() {
                return;
            }

            let mut changed = false;
            let mut next_diseqs = BTreeSet::new();
            let current: Vec<Diseq> = self.diseqs.iter().cloned().collect();

            for d in current {
                match d {
                    Diseq::Unary { var, val } => {
                        let Some(&u) = self.var_idx.get(&var) else {
                            next_diseqs.insert(Diseq::Unary { var, val });
                            continue;
                        };
                        let (lo, hi) = self.var_bounds_idx(u);
                        if lo.is_some_and(|l| val < l) || hi.is_some_and(|h| val > h) {
                            // Entailed by tight interval bounds; drop redundant disequality.
                            continue;
                        }
                        if lo == Some(val) && hi == Some(val) {
                            self.make_bot();
                            return;
                        }
                        if lo == Some(val) {
                            self.tighten_var_ge_idx(u, val.saturating_add(1));
                            changed = true;
                        } else if hi == Some(val) {
                            self.tighten_var_le_idx(u, val.saturating_sub(1));
                            changed = true;
                        } else {
                            next_diseqs.insert(Diseq::Unary { var, val });
                        }
                    }
                    Diseq::Diff { lhs, rhs, diff } => {
                        let (Some(&u), Some(&w)) =
                            (self.var_idx.get(&lhs), self.var_idx.get(&rhs))
                        else {
                            next_diseqs.insert(Diseq::Diff { lhs, rhs, diff });
                            continue;
                        };
                        let (lo, hi) = self.diff_bounds_idx(u, w);
                        if lo.is_some_and(|l| diff < l) || hi.is_some_and(|h| diff > h) {
                            continue;
                        }
                        if lo == Some(diff) && hi == Some(diff) {
                            self.make_bot();
                            return;
                        }
                        if lo == Some(diff) {
                            self.tighten_diff_le_idx(
                                w,
                                u,
                                diff.saturating_add(1).saturating_neg(),
                            );
                            changed = true;
                        } else if hi == Some(diff) {
                            self.tighten_diff_le_idx(u, w, diff.saturating_sub(1));
                            changed = true;
                        } else {
                            next_diseqs.insert(Diseq::Diff { lhs, rhs, diff });
                        }
                    }
                }
                if self.is_bot {
                    return;
                }
            }

            self.diseqs = next_diseqs;
            if !changed {
                break;
            }
        }
    }

    /// Miné (2006) Theorem 4: Floyd–Warshall shortest paths + unary even-parity
    /// tightening + strong binary coherence + negative diagonal detection.
    fn tight_close_dbm(&mut self) {
        if self.is_bot {
            return;
        }
        let dim = 2 * self.vars.len();
        if dim == 0 {
            return;
        }

        // 1. All-pairs shortest paths over signed dimensions.
        //    Short-circuit immediately if any diagonal becomes `< 0` (`⊥`) so a
        //    negative cycle cannot double exponentially past `i128::MIN` (`BUG-011`).
        for k in 0..dim {
            if self.m[k * dim + k] < 0 {
                self.make_bot();
                return;
            }
            let row_k = k * dim;
            for i in 0..dim {
                let row_i = i * dim;
                let ik = self.m[row_i + k];
                if ik >= INF {
                    continue;
                }
                for j in 0..dim {
                    let kj = self.m[row_k + j];
                    if kj < INF {
                        let cand = ik.saturating_add(kj).clamp(-INF, INF);
                        if cand < self.m[row_i + j] {
                            self.m[row_i + j] = cand;
                        }
                    }
                }
                if self.m[row_i + i] < 0 {
                    self.make_bot();
                    return;
                }
            }
        }

        // 2. Unary integer parity tightening: `2 * v_i <= c` => `2 * v_i <= 2 * floor(c / 2)`.
        for i in 0..dim {
            let idx = i * dim + (i ^ 1);
            let c = self.m[idx];
            if c < INF {
                self.m[idx] = c.div_euclid(2).saturating_mul(2).clamp(-INF, INF);
            }
        }

        // 3. Tight binary coherence: `v_i - v_j <= (M[i, -i] + M[-j, j]) / 2`
        //    and diagonal re-check for integer parity inconsistency (`T06` / Miné §4.3).
        for i in 0..dim {
            let u_i = self.m[i * dim + (i ^ 1)];
            if u_i >= INF {
                continue;
            }
            let row_i = i * dim;
            for j in 0..dim {
                let u_jb = self.m[(j ^ 1) * dim + j];
                if u_jb < INF {
                    let cand = u_i.saturating_add(u_jb).div_euclid(2).clamp(-INF, INF);
                    if cand < self.m[row_i + j] {
                        self.m[row_i + j] = cand;
                    }
                }
            }
            if self.m[row_i + i] < 0 {
                self.make_bot();
                return;
            }
        }
    }

    fn var_bounds_idx(&self, u: usize) -> (Option<i128>, Option<i128>) {
        let dim = 2 * self.vars.len();
        let pos = Self::pos(u);
        let neg = Self::neg(u);
        let raw_hi = self.m[pos * dim + neg];
        let raw_lo = self.m[neg * dim + pos];
        let lo = if raw_lo < INF {
            Some(-(raw_lo.div_euclid(2)))
        } else {
            None
        };
        let hi = if raw_hi < INF {
            Some(raw_hi.div_euclid(2))
        } else {
            None
        };
        (lo, hi)
    }

    fn diff_bounds_idx(&self, u: usize, w: usize) -> (Option<i128>, Option<i128>) {
        if u == w {
            return (Some(0), Some(0));
        }
        let dim = 2 * self.vars.len();
        let pu = Self::pos(u);
        let pw = Self::pos(w);
        let raw_hi = self.m[pu * dim + pw];
        let raw_lo = self.m[pw * dim + pu];
        let lo = if raw_lo < INF { Some(-raw_lo) } else { None };
        let hi = if raw_hi < INF { Some(raw_hi) } else { None };
        (lo, hi)
    }

    /// Returns tight integer bounds `(lower, upper)` for `var` (`None` = `±∞`).
    /// Returns `(None, None)` if `self.is_bot()` or `var` is unconstrained.
    pub fn var_bounds(&self, var: &str) -> (Option<i128>, Option<i128>) {
        if self.is_bot {
            return (None, None);
        }
        let Some(&u) = self.var_idx.get(var) else {
            return (None, None);
        };
        self.var_bounds_idx(u)
    }

    /// Returns tight integer bounds `(lower, upper)` for `lhs - rhs` (`None` = `±∞`).
    pub fn diff_bounds(&self, lhs: &str, rhs: &str) -> (Option<i128>, Option<i128>) {
        if self.is_bot {
            return (None, None);
        }
        if lhs == rhs {
            return (Some(0), Some(0));
        }
        let (Some(&u), Some(&w)) = (self.var_idx.get(lhs), self.var_idx.get(rhs)) else {
            return (None, None);
        };
        self.diff_bounds_idx(u, w)
    }

    /// Returns tight integer bounds `(lower, upper)` for `lhs + rhs` (`None` = `±∞`).
    pub fn sum_bounds(&self, lhs: &str, rhs: &str) -> (Option<i128>, Option<i128>) {
        if self.is_bot {
            return (None, None);
        }
        let (Some(&u), Some(&w)) = (self.var_idx.get(lhs), self.var_idx.get(rhs)) else {
            return (None, None);
        };
        let dim = 2 * self.vars.len();
        let raw_hi = self.m[Self::pos(u) * dim + Self::neg(w)];
        let raw_lo = self.m[Self::neg(u) * dim + Self::pos(w)];
        let lo = if raw_lo < INF { Some(-raw_lo) } else { None };
        let hi = if raw_hi < INF { Some(raw_hi) } else { None };
        (lo, hi)
    }

    /// Existentially projects out `var` (`∃var. (M, Δ)`).
    ///
    /// First propagates any equality `var == other + c` into `Δ` so disequalities
    /// survive across scalar copies and constant offsets, then removes `var` from
    /// the dimension table while keeping all transitive tight bounds on remaining
    /// dimensions.
    pub fn forget_var(&mut self, var: &str) {
        if self.is_bot {
            return;
        }
        self.close();
        if self.is_bot {
            return;
        }
        let Some(&drop_idx) = self.var_idx.get(var) else {
            return;
        };

        // Check whether `var` equals `other + eq_offset` for some surviving `other`,
        // or equals a constant `const_val`, so disequalities in `Δ` are preserved!
        let (var_lo, var_hi) = self.var_bounds_idx(drop_idx);
        let const_eq = if var_lo.is_some() && var_lo == var_hi {
            var_lo
        } else {
            None
        };

        let mut alias: Option<(String, i128)> = None;
        if const_eq.is_none() {
            for (idx, other_name) in self.vars.iter().enumerate() {
                if idx != drop_idx {
                    let (d_lo, d_hi) = self.diff_bounds_idx(drop_idx, idx);
                    if let (Some(lo), Some(hi)) = (d_lo, d_hi) {
                        if lo == hi {
                            alias = Some((other_name.clone(), lo));
                            break;
                        }
                    }
                }
            }
        }

        // Rewrite or drop disequalities mentioning `var`.
        let old_diseqs: Vec<Diseq> = self.diseqs.iter().cloned().collect();
        self.diseqs.clear();
        for d in old_diseqs {
            match d {
                Diseq::Unary { var: dv, val } if dv == var => {
                    if let Some(c) = const_eq {
                        if c == val {
                            self.make_bot();
                            return;
                        }
                    } else if let Some((ref other, off)) = alias {
                        // `other + off != val` <=> `other != val - off`
                        if let Some(nval) = val.checked_sub(off) {
                            self.diseqs.insert(Diseq::unary(other.clone(), nval));
                        }
                    }
                }
                Diseq::Diff { lhs, rhs, diff } if lhs == var || rhs == var => {
                    if lhs == var {
                        // `var - rhs != diff`
                        if let Some(c) = const_eq {
                            // `c - rhs != diff` <=> `rhs != c - diff`
                            if let Some(nval) = c.checked_sub(diff) {
                                self.diseqs.insert(Diseq::unary(rhs, nval));
                            }
                        } else if let Some((ref other, off)) = alias {
                            // `(other + off) - rhs != diff` <=> `other - rhs != diff - off`
                            if let Some(ndiff) = diff.checked_sub(off) {
                                match Diseq::diff(other.clone(), rhs, ndiff) {
                                    Some(nd) => {
                                        self.diseqs.insert(nd);
                                    }
                                    None if ndiff == 0 => {
                                        self.make_bot();
                                        return;
                                    }
                                    None => {}
                                }
                            }
                        }
                    } else {
                        // `lhs - var != diff`
                        if let Some(c) = const_eq {
                            // `lhs - c != diff` <=> `lhs != c + diff`
                            if let Some(nval) = c.checked_add(diff) {
                                self.diseqs.insert(Diseq::unary(lhs, nval));
                            }
                        } else if let Some((ref other, off)) = alias {
                            // `lhs - (other + off) != diff` <=> `lhs - other != diff + off`
                            if let Some(ndiff) = diff.checked_add(off) {
                                match Diseq::diff(lhs, other.clone(), ndiff) {
                                    Some(nd) => {
                                        self.diseqs.insert(nd);
                                    }
                                    None if ndiff == 0 => {
                                        self.make_bot();
                                        return;
                                    }
                                    None => {}
                                }
                            }
                        }
                    }
                }
                keep => {
                    self.diseqs.insert(keep);
                }
            }
        }

        // Remove `drop_idx` from `vars`, `var_idx`, and `m`.
        let old_n = self.vars.len();
        let new_n = old_n - 1;
        let old_dim = 2 * old_n;
        let new_dim = 2 * new_n;

        let mut new_vars = Vec::with_capacity(new_n);
        let mut new_idx_map = BTreeMap::new();
        for (i, name) in self.vars.iter().enumerate() {
            if i != drop_idx {
                let ni = new_vars.len();
                new_vars.push(name.clone());
                new_idx_map.insert(name.clone(), ni);
            }
        }

        let mut new_m = vec![INF; new_dim * new_dim];
        let map_signed = |s: usize| -> Option<usize> {
            let v = s / 2;
            let sign = s & 1;
            if v == drop_idx {
                None
            } else if v < drop_idx {
                Some(2 * v + sign)
            } else {
                Some(2 * (v - 1) + sign)
            }
        };

        for i in 0..old_dim {
            let Some(ni) = map_signed(i) else { continue };
            for j in 0..old_dim {
                let Some(nj) = map_signed(j) else { continue };
                new_m[ni * new_dim + nj] = self.m[i * old_dim + j];
            }
        }

        self.vars = new_vars;
        self.var_idx = new_idx_map;
        self.m = new_m;
        self.close();
    }

    /// Retains only dimensions present in `keep`, projecting out all other dimensions.
    pub fn retain_vars(&mut self, keep: &BTreeSet<String>) {
        if self.is_bot {
            return;
        }
        let to_drop: Vec<String> = self
            .vars
            .iter()
            .filter(|v| !keep.contains(*v))
            .cloned()
            .collect();
        for v in to_drop {
            self.forget_var(&v);
            if self.is_bot {
                return;
            }
        }
    }

    /// Renames dimensions according to `mapping` (projecting out any overwritten target first).
    pub fn rename_vars(&mut self, mapping: &BTreeMap<String, String>) {
        if self.is_bot || mapping.is_empty() {
            return;
        }
        // Use two-phase temporary names to support arbitrary swaps or chains cleanly.
        let mut temp_to_final = Vec::new();
        let mut next_vars = self.vars.clone();
        for (idx, name) in next_vars.iter_mut().enumerate() {
            if let Some(dst) = mapping.get(name) {
                if dst != name {
                    let tmp = format!("__oct_rename_tmp_{}", idx);
                    *name = tmp.clone();
                    temp_to_final.push((idx, tmp, dst.clone()));
                }
            }
        }
        if temp_to_final.is_empty() {
            return;
        }

        // Rewrite disequalities through mapping simultaneously.
        let map_name = |s: &str| -> String {
            mapping
                .get(s)
                .cloned()
                .unwrap_or_else(|| s.to_string())
        };
        let old_diseqs: Vec<Diseq> = self.diseqs.iter().cloned().collect();
        self.diseqs.clear();
        for d in old_diseqs {
            match d {
                Diseq::Unary { var, val } => {
                    self.diseqs.insert(Diseq::unary(map_name(&var), val));
                }
                Diseq::Diff { lhs, rhs, diff } => {
                    match Diseq::diff(map_name(&lhs), map_name(&rhs), diff) {
                        Some(nd) => {
                            self.diseqs.insert(nd);
                        }
                        None if diff == 0 => {
                            self.make_bot();
                            return;
                        }
                        None => {}
                    }
                }
            }
        }

        self.vars = next_vars;
        self.var_idx.clear();
        for (i, v) in self.vars.iter().enumerate() {
            self.var_idx.insert(v.clone(), i);
        }

        // If a destination name already exists in `self.vars` (unmapped), merge by equality
        // or project out collision cleanly; in disjoint renaming no collision exists.
        for (_, tmp, dst) in temp_to_final {
            if self.var_idx.contains_key(&dst) {
                self.add_diff_eq(&tmp, &dst, 0);
                self.forget_var(&tmp);
            } else if let Some(&idx) = self.var_idx.get(&tmp) {
                self.var_idx.remove(&tmp);
                self.vars[idx] = dst.clone();
                self.var_idx.insert(dst, idx);
            }
        }
        self.close();
    }

    /// Aligns `self` and `other` onto the exact same variable ordering so their
    /// DBM matrices can be combined entrywise.
    fn align_vars(&mut self, other: &mut Self) {
        if self.is_bot || other.is_bot {
            return;
        }
        let mut all_vars = BTreeSet::new();
        for v in &self.vars {
            all_vars.insert(v.clone());
        }
        for v in &other.vars {
            all_vars.insert(v.clone());
        }
        let ordered: Vec<String> = all_vars.into_iter().collect();
        self.reorder_to(&ordered);
        other.reorder_to(&ordered);
    }

    fn reorder_to(&mut self, ordered: &[String]) {
        if self.is_bot || self.vars == ordered {
            return;
        }
        for v in ordered {
            self.ensure_var(v);
        }
        let n = ordered.len();
        let dim = 2 * n;
        let old_dim = 2 * self.vars.len();
        let perm: Vec<usize> = ordered.iter().map(|v| self.var_idx[v]).collect();
        let map_s = |s: usize| -> usize {
            let v = perm[s / 2];
            2 * v + (s & 1)
        };
        let mut new_m = vec![INF; dim * dim];
        for i in 0..dim {
            let oi = map_s(i);
            for j in 0..dim {
                let oj = map_s(j);
                new_m[i * dim + j] = self.m[oi * old_dim + oj];
            }
        }
        self.vars = ordered.to_vec();
        self.var_idx.clear();
        for (i, v) in self.vars.iter().enumerate() {
            self.var_idx.insert(v.clone(), i);
        }
        self.m = new_m;
    }

    /// Greatest lower bound (conjunction `self ⊓ other`).
    pub fn meet(&self, other: &Self) -> Self {
        if self.is_bot || other.is_bot {
            return Self::bot();
        }
        let mut a = self.clone();
        let mut b = other.clone();
        a.align_vars(&mut b);
        for (dst, &src) in a.m.iter_mut().zip(b.m.iter()) {
            if src < *dst {
                *dst = src;
            }
        }
        for d in &b.diseqs {
            a.diseqs.insert(d.clone());
        }
        a.close();
        a
    }

    fn entails_diseq(&self, d: &Diseq) -> bool {
        if self.is_bot || self.diseqs.contains(d) {
            return true;
        }
        match d {
            Diseq::Unary { var, val } => {
                let (lo, hi) = self.var_bounds(var);
                lo.is_some_and(|l| *val < l) || hi.is_some_and(|h| *val > h)
            }
            Diseq::Diff { lhs, rhs, diff } => {
                let (lo, hi) = self.diff_bounds(lhs, rhs);
                lo.is_some_and(|l| *diff < l) || hi.is_some_and(|h| *diff > h)
            }
        }
    }

    /// Least upper bound (convex hull `self ⊔ other` in `Oct_≠`).
    pub fn join(&self, other: &Self) -> Self {
        if self.is_bot {
            return other.clone();
        }
        if other.is_bot {
            return self.clone();
        }
        let mut a = self.clone();
        let mut b = other.clone();
        a.close();
        b.close();
        if a.is_bot {
            return b;
        }
        if b.is_bot {
            return a;
        }
        a.align_vars(&mut b);

        let mut candidate_diseqs = BTreeSet::new();
        for d in a.diseqs.iter().chain(b.diseqs.iter()) {
            if a.entails_diseq(d) && b.entails_diseq(d) {
                candidate_diseqs.insert(d.clone());
            }
        }

        for (dst, &src) in a.m.iter_mut().zip(b.m.iter()) {
            if src > *dst {
                *dst = src;
            }
        }
        a.diseqs = candidate_diseqs;
        a.close();
        a
    }

    /// Standard Octagon widening `self ∇ next` for Kleene fixpoint convergence.
    pub fn widen(&self, next: &Self) -> Self {
        if self.is_bot {
            return next.clone();
        }
        if next.is_bot {
            return self.clone();
        }
        let mut a = self.clone();
        let mut b = next.clone();
        a.close();
        b.close();
        if a.is_bot {
            return b;
        }
        if b.is_bot {
            return a;
        }
        a.align_vars(&mut b);

        let mut kept_diseqs = BTreeSet::new();
        for d in &a.diseqs {
            if b.entails_diseq(d) {
                kept_diseqs.insert(d.clone());
            }
        }

        for (dst, &src) in a.m.iter_mut().zip(b.m.iter()) {
            if src > *dst {
                *dst = INF;
            }
        }
        a.diseqs = kept_diseqs;
        a
    }

    /// Models 3-variable `z = x + y` in `Oct_≠` (`specs/003-horn-verification.md` §2.2):
    /// exact 2-variable equality whenever `x` or `y` has singleton bounds `[c, c]`,
    /// otherwise projects tight unary and sum bounds onto `z`, `z - x`, and `z - y`.
    pub fn assign_add_vars(&mut self, z: &str, x: &str, y: &str) {
        if self.is_bot {
            return;
        }
        self.forget_var(z);
        let (lx, ux) = self.var_bounds(x);
        let (ly, uy) = self.var_bounds(y);
        let (lsum, usum) = self.sum_bounds(x, y);

        if lx.is_some() && lx == ux {
            self.add_diff_eq(z, y, lx.unwrap_or(0));
            return;
        }
        if ly.is_some() && ly == uy {
            self.add_diff_eq(z, x, ly.unwrap_or(0));
            return;
        }

        self.ensure_var(z);
        if let Some(l) = ly {
            self.add_diff_le(x, z, -l);
        }
        if let Some(u) = uy {
            self.add_diff_le(z, x, u);
        }
        if let Some(l) = lx {
            self.add_diff_le(y, z, -l);
        }
        if let Some(u) = ux {
            self.add_diff_le(z, y, u);
        }
        if let Some(l) = lsum {
            self.add_var_ge(z, l);
        }
        if let Some(u) = usum {
            self.add_var_le(z, u);
        }
        self.close();
    }

    /// Models 3-variable `z = x - y` in `Oct_≠`:
    /// exact 2-variable equality whenever `x` or `y` is singleton or `x - y == c`,
    /// otherwise projects tight unary and difference bounds onto `z`, `z - x`, and `z + y`.
    pub fn assign_sub_vars(&mut self, z: &str, x: &str, y: &str) {
        if self.is_bot {
            return;
        }
        self.forget_var(z);
        let (lx, ux) = self.var_bounds(x);
        let (ly, uy) = self.var_bounds(y);
        let (ldiff, udiff) = self.diff_bounds(x, y);

        if ly.is_some() && ly == uy {
            self.add_diff_eq(z, x, -ly.unwrap_or(0));
            return;
        }
        if lx.is_some() && lx == ux {
            self.add_sum_eq(z, y, lx.unwrap_or(0));
            return;
        }
        if ldiff.is_some() && ldiff == udiff {
            self.add_var_eq(z, ldiff.unwrap_or(0));
            return;
        }

        self.ensure_var(z);
        if let Some(l) = ly {
            // `z - x = -y <= -l`
            self.add_diff_le(z, x, -l);
        }
        if let Some(u) = uy {
            // `z - x = -y >= -u` <=> `x - z <= u`
            self.add_diff_le(x, z, u);
        }
        if let Some(l) = lx {
            // `z + y = x >= l` <=> `-z - y <= -l`
            self.add_neg_sum_le(z, y, -l);
        }
        if let Some(u) = ux {
            // `z + y = x <= u`
            self.add_sum_le(z, y, u);
        }
        if let Some(l) = ldiff {
            self.add_var_ge(z, l);
        }
        if let Some(u) = udiff {
            self.add_var_le(z, u);
        }
        self.close();
    }

    /// Splits residual disequalities in `Δ` up to `max_splits` (`K_split`, `T06`)
    /// and returns `None` if every branch collapses to `⊥` (proving unsatisfiability
    /// over `ℤ`, including multi-variable pigeonhole exhaustions), or returns the
    /// first satisfiable branch ordered toward minimal magnitude around `0`.
    pub fn first_sat_branch(&self, max_splits: usize) -> Option<Self> {
        let mut root = self.clone();
        root.close();
        if root.is_bot {
            return None;
        }
        if root.diseqs.is_empty() || max_splits == 0 {
            return Some(root);
        }

        let mut stack = vec![root];
        let mut splits_used = 0usize;

        while let Some(cur) = stack.pop() {
            if cur.is_bot {
                continue;
            }
            if cur.diseqs.is_empty() || splits_used >= max_splits {
                return Some(cur);
            }

            let Some(d) = cur.diseqs.iter().next().cloned() else {
                return Some(cur);
            };
            splits_used += 1;

            let mut base = cur;
            base.diseqs.remove(&d);

            let (mut br_le, mut br_ge, prefer_le) = match d {
                Diseq::Unary { var, val } => {
                    let mut le = base.clone();
                    le.add_var_le(&var, val.saturating_sub(1));
                    let mut ge = base;
                    ge.add_var_ge(&var, val.saturating_add(1));
                    (le, ge, val >= 1)
                }
                Diseq::Diff { lhs, rhs, diff } => {
                    let mut le = base.clone();
                    le.add_diff_le(&lhs, &rhs, diff.saturating_sub(1));
                    let mut ge = base;
                    ge.add_diff_le(&rhs, &lhs, diff.saturating_add(1).saturating_neg());
                    (le, ge, diff >= 1)
                }
            };

            br_le.close();
            br_ge.close();

            if prefer_le {
                if !br_ge.is_bot {
                    stack.push(br_ge);
                }
                if !br_le.is_bot {
                    stack.push(br_le);
                }
            } else {
                if !br_le.is_bot {
                    stack.push(br_le);
                }
                if !br_ge.is_bot {
                    stack.push(br_ge);
                }
            }
        }

        None
    }

    /// Returns `true` iff `(M, Δ)` is unsatisfiable over `ℤ` within `max_splits`
    /// residual disequality splits (`T06`).
    pub fn is_unsat_bounded(&self, max_splits: usize) -> bool {
        self.first_sat_branch(max_splits).is_none()
    }

    /// Deterministic minimal-magnitude witness extraction (`specs/003-horn-verification.md` §2.3):
    /// instantiates `target_vars` in order, choosing `0` when `0 ∈ [L, U]`, `L` when `L > 0`,
    /// and `U` when `U < 0`, returning both the assignment map and the conditioned state.
    pub fn extract_witness_with_state(
        &self,
        target_vars: &[String],
    ) -> Option<(BTreeMap<String, i64>, Self)> {
        let mut cur = self.first_sat_branch(DEFAULT_MAX_SPLITS)?;
        let mut witness = BTreeMap::new();

        for var in target_vars {
            if witness.contains_key(var) {
                continue;
            }
            cur.ensure_var(var);
            let (lo, hi) = cur.var_bounds(var);
            let pref = match (lo, hi) {
                (Some(l), _) if l > 0 => l,
                (_, Some(u)) if u < 0 => u,
                _ => 0,
            };

            let chosen = Self::pick_consistent_value(&mut cur, var, pref, lo, hi)?;
            witness.insert(var.clone(), chosen.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64);
        }

        Some((witness, cur))
    }

    /// Extracts a deterministic minimal-magnitude integer counterexample for `target_vars`,
    /// or returns `None` if `(self)` is unsatisfiable over `ℤ`.
    pub fn extract_witness(&self, target_vars: &[String]) -> Option<BTreeMap<String, i64>> {
        self.extract_witness_with_state(target_vars)
            .map(|(w, _)| w)
    }

    fn pick_consistent_value(
        cur: &mut Self,
        var: &str,
        pref: i128,
        lo: Option<i128>,
        hi: Option<i128>,
    ) -> Option<i128> {
        let mut attempt = cur.clone();
        attempt.add_var_eq(var, pref);
        if !attempt.is_bot {
            *cur = attempt;
            return Some(pref);
        }

        // Only reachable if `> DEFAULT_MAX_SPLITS` residual disequalities remained.
        for delta in 1..=64i128 {
            if let Some(up) = pref.checked_add(delta) {
                if hi.is_none_or(|u| up <= u) {
                    let mut try_up = cur.clone();
                    try_up.add_var_eq(var, up);
                    if !try_up.is_bot {
                        *cur = try_up;
                        return Some(up);
                    }
                }
            }
            if let Some(down) = pref.checked_sub(delta) {
                if lo.is_none_or(|l| down >= l) {
                    let mut try_down = cur.clone();
                    try_down.add_var_eq(var, down);
                    if !try_down.is_bot {
                        *cur = try_down;
                        return Some(down);
                    }
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::OctDomain;

    #[test]
    fn trap_t06_integer_disequality_exhaustion_is_bot() {
        let mut oct = OctDomain::top();
        oct.add_var_ge("x", 0);
        oct.add_var_le("x", 1);
        assert!(!oct.is_bot());

        oct.add_var_ne("x", 0);
        assert!(!oct.is_bot());
        assert_eq!(oct.var_bounds("x"), (Some(1), Some(1)));

        oct.add_var_ne("x", 1);
        assert!(oct.is_bot());
    }

    #[test]
    fn trap_t06_lower_bound_with_nonzero_tightens_to_at_least_one() {
        let mut oct = OctDomain::top();
        oct.add_var_ge("i_0", 0);
        oct.add_var_ne("i_0", 0);
        assert!(!oct.is_bot());
        assert_eq!(oct.var_bounds("i_0"), (Some(1), None));
        assert!(oct.diseqs().is_empty());
    }

    #[test]
    fn trap_t06_three_var_binary_pigeonhole_is_unsat_via_bounded_splits() {
        // 0 <= x, y, z <= 1 with x != y, x != z, y != z has rational models
        // when disequalities are treated independently, but zero integer models!
        let mut oct = OctDomain::top();
        for v in ["x", "y", "z"] {
            oct.add_var_ge(v, 0);
            oct.add_var_le(v, 1);
        }
        oct.add_diff_ne("x", "y", 0);
        oct.add_diff_ne("x", "z", 0);
        oct.add_diff_ne("y", "z", 0);

        assert!(oct.is_unsat_bounded(16));
        assert_eq!(oct.extract_witness(&["x".into(), "y".into(), "z".into()]), None);
    }

    #[test]
    fn rational_satisfiable_integer_unsatisfiable_octagon_collapses_via_tight_closure() {
        // Satisfiable over Q at (x = 0.5, y = 0.5), unsatisfiable over Z!
        let mut oct = OctDomain::top();
        oct.add_sum_le("x", "y", 1);
        oct.add_diff_le("x", "y", 0);
        oct.add_diff_le("y", "x", 0);
        oct.add_neg_sum_le("x", "y", -1);
        assert!(oct.is_bot());
    }

    #[test]
    fn minimal_magnitude_witness_extraction_matches_spec_conventions() {
        // Unconstrained x_0, a_0 == -1 -> { x_0: 0, a_0: -1 }
        let mut neg01 = OctDomain::top();
        neg01.ensure_var("x_0");
        neg01.add_var_eq("a_0", -1);
        let w1 = neg01
            .extract_witness(&["x_0".into(), "a_0".into()])
            .expect("sat");
        assert_eq!(w1["x_0"], 0);
        assert_eq!(w1["a_0"], -1);

        // i_0 <= -1, len(xs_0) >= 0 -> { i_0: -1, len(xs_0): 0 }
        let mut neg03 = OctDomain::top();
        neg03.add_var_le("i_0", -1);
        neg03.add_var_ge("len(xs_0)", 0);
        neg03.add_diff_le("i_0", "len(xs_0)", -1);
        let w3 = neg03
            .extract_witness(&["i_0".into(), "len(xs_0)".into()])
            .expect("sat");
        assert_eq!(w3["i_0"], -1);
        assert_eq!(w3["len(xs_0)"], 0);
    }
}
