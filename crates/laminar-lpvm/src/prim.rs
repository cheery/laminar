//! External procedure signatures and built-in `LPVM_L` primitive type rules
//! (`specs/001-flow-to-lpvm.md` §2 and `specs/003-horn-verification.md` §1.3).

use laminar_core::PlainType;

/// Erased plain-type signature of an external host/runtime procedure callable from `LPVM_L`.
///
/// Unit (`1`) parameters and returns must already be erased (`!ty.is_unit_erased()`),
/// matching [`laminar_core::lower_proc_signature`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExternSig {
    pub name: String,
    pub inputs: Vec<PlainType>,
    pub outputs: Vec<PlainType>,
}

impl ExternSig {
    /// Constructs an external procedure signature `name(inputs ; outputs)`.
    pub fn new(
        name: impl Into<String>,
        inputs: Vec<PlainType>,
        outputs: Vec<PlainType>,
    ) -> Self {
        Self {
            name: name.into(),
            inputs,
            outputs,
        }
    }
}

/// Returns `true` if `name` is a recognized built-in `LPVM_L` primitive operation.
pub fn is_builtin_prim(name: &str) -> bool {
    matches!(
        name,
        "const_int"
            | "const_bool"
            | "const_bytes"
            | "copy_int"
            | "copy_bool"
            | "add_int"
            | "sub_int"
            | "mul_int"
            | "div_int"
            | "wrapping_add_i64"
            | "wrapping_sub_i64"
            | "wrapping_mul_i64"
            | "bitand_i64"
            | "bitor_i64"
            | "bitxor_i64"
            | "shl_i64"
            | "lshr_i64"
            | "rotr_i64"
            | "alloc_buf"
            | "len_buf"
            | "get_buf"
            | "set_buf"
            | "append_int"
            | "append_bytes"
            | "len_bytes"
            | "get_byte"
            | "eq_bytes"
            | "slice_bytes"
            | "compact_bytes"
            | "freeze_buf"
            | "checksum_and_free"
            | "close_handle"
            | "pack_nil"
            | "len_list"
            | "pack_cons"
            | "unpack_cons"
            | "pack_zhere"
            | "pack_znext"
            | "unpack_zhere"
            | "unpack_znext"
            | "inspect_ztag"
    )
}

/// Returns `true` if `name` is a built-in `LPVM_L` primitive or compiler-intrinsic
/// Flow surface operation whose `Oct_≠` axioms are fixed in `PrimRegistry` and
/// therefore cannot be shadowed by `HostRegistry` (`specs/007-host-ffi.md` §2.1).
pub fn is_reserved_ffi_name(name: &str) -> bool {
    is_builtin_prim(name)
        || matches!(
            name,
            "assert_eq"
                | "assert_ne"
                | "assert_lt"
                | "assert_le"
                | "assert_gt"
                | "assert_ge"
                | "cons_buf"
                | "uncons_buf"
        )
}

/// Extracts the element type `A` from a first-order list resource type `List(A)`.
pub fn list_elem_type(ty: &PlainType) -> Option<PlainType> {
    match ty {
        PlainType::Resource(name) => {
            let inner = name.strip_prefix("List(")?.strip_suffix(')')?.trim();
            if inner.is_empty() {
                None
            } else {
                Some(parse_plain_type_expr(inner))
            }
        }
        _ => None,
    }
}

/// Constructs the canonical list resource type `List(elem)`.
pub fn list_type_of(elem: &PlainType) -> PlainType {
    PlainType::resource(format!("List({elem})"))
}

/// Extracts the focused element type `A` from a defunctionalized list zipper type
/// (`ZipNth` for `List(Buf)` per `specs/001-flow-to-lpvm.md` `POS-04`, or parameterized
/// `ZipNth(A)` / `Zip(A)`).
pub fn zipper_elem_type(ty: &PlainType) -> Option<PlainType> {
    match ty {
        PlainType::Resource(name) if name == "ZipNth" => Some(PlainType::resource("Buf")),
        PlainType::Resource(name) => {
            let inner = name
                .strip_prefix("ZipNth(")
                .or_else(|| name.strip_prefix("Zip("))?
                .strip_suffix(')')?
                .trim();
            if inner.is_empty() {
                None
            } else {
                Some(parse_plain_type_expr(inner))
            }
        }
        _ => None,
    }
}

/// Returns `true` if `ty` is a valid linear handle resource (`Handle` or `OpenHandle`).
pub fn is_handle_resource(ty: &PlainType) -> bool {
    matches!(ty, PlainType::Resource(name) if name == "Handle" || name == "OpenHandle")
}

/// Canonical frozen byte-slice type `!Bytes` produced by `freeze_buf`.
pub fn frozen_bytes_type() -> PlainType {
    PlainType::shared(PlainType::resource("Bytes"))
}

/// Parses a formatted [`PlainType`] expression occurring inside parameterized resource
/// names such as `List(Buf)`, `List(1 ⊕ Buf)`, or `Zip(Int)`.
fn parse_plain_type_expr(raw: &str) -> PlainType {
    let s = strip_enclosing_parens(raw.trim());

    if let Some((lhs, rhs)) = split_top_level_infix(s, " ⊕ ") {
        return PlainType::sum(parse_plain_type_expr(lhs), parse_plain_type_expr(rhs));
    }
    if let Some((lhs, rhs)) = split_top_level_infix(s, " ⊗ ") {
        return PlainType::tensor(parse_plain_type_expr(lhs), parse_plain_type_expr(rhs));
    }
    if let Some(rest) = s.strip_prefix('!') {
        return PlainType::shared(parse_plain_type_expr(rest));
    }

    match s {
        "1" => PlainType::unit(),
        "0" => PlainType::Empty,
        "Int" => PlainType::int(),
        "Bool" => PlainType::bool_ty(),
        other => PlainType::resource(other),
    }
}

fn strip_enclosing_parens(mut s: &str) -> &str {
    loop {
        if !(s.starts_with('(') && s.ends_with(')')) {
            return s;
        }
        let mut depth = 0usize;
        let mut wraps_all = true;
        for (byte_idx, ch) in s.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && byte_idx + ch.len_utf8() < s.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && depth == 0 {
            s = s[1..s.len() - 1].trim();
        } else {
            return s;
        }
    }
}

fn split_top_level_infix<'a>(s: &'a str, sep: &str) -> Option<(&'a str, &'a str)> {
    let mut depth = 0usize;
    let mut split_at = None;
    for (byte_idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            _ if depth == 0 && s[byte_idx..].starts_with(sep) => {
                split_at = Some(byte_idx);
            }
            _ => {}
        }
    }
    let idx = split_at?;
    Some((&s[..idx], &s[idx + sep.len()..]))
}
