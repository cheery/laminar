//! Collision-free, bijective ISO C99 §7.1.3-safe identifier and literal mangling
//! (`specs/012-c99-codegen.md` §3.1).

use std::fmt::Write;

/// Encodes an arbitrary UTF-8 Laminar identifier into a bijective ASCII C99
/// identifier suffix (`specs/012-c99-codegen.md` §3.1).
///
/// - If `raw` is non-empty, consists strictly of ASCII `[A-Za-z0-9_]`, and does
///   not contain `_X`, returns `raw` verbatim.
/// - Otherwise escapes `_` as `_X5f` and every byte outside `[A-Za-z0-9]` as
///   `_X<hh>` (lowercase hex); empty strings encode as `_X`.
pub fn mangle_slug(raw: &str) -> String {
    if raw.is_empty() {
        return "_X".to_string();
    }
    let clean = raw.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') && !raw.contains("_X");
    if clean {
        return raw.to_string();
    }
    let mut out = String::with_capacity(raw.len() + 8);
    for b in raw.bytes() {
        if b.is_ascii_alphanumeric() {
            out.push(b as char);
        } else {
            let _ = write!(out, "_X{:02x}", b);
        }
    }
    out
}

/// C99 function name for a defined `LpvmProc`.
pub fn proc_fn_name(name: &str) -> String {
    format!("lam_p_{}", mangle_slug(name))
}

/// C99 prototype name for a foreign `CodegenExtern`.
pub fn extern_fn_name(name: &str) -> String {
    format!("lam_ext_{}", mangle_slug(name))
}

/// C99 monitored wrapper name for a foreign `CodegenExtern` (`specs/018` §2.4).
pub fn monitored_extern_fn_name(name: &str) -> String {
    format!("lam_monitored_ext_{}", mangle_slug(name))
}

/// C99 multi-output return struct `typedef` name for a defined `LpvmProc`.
pub fn proc_ret_type(name: &str) -> String {
    format!("lam_ret_{}_t", mangle_slug(name))
}

/// C99 multi-output return struct `typedef` name for a foreign `CodegenExtern`.
pub fn extern_ret_type(name: &str) -> String {
    format!("lam_ret_ext_{}_t", mangle_slug(name))
}

/// C99 local/parameter variable name for an `LPVM_L` register.
pub fn reg_var_name(name: &str) -> String {
    format!("r_{}", mangle_slug(name))
}

/// Formats a 64-bit signed integer literal safely for ISO C99 §6.4.4.1 (`specs/012` §2.1).
///
/// `i64::MIN` emits `INT64_MIN`; all `n > i64::MIN` emit `INT64_C(n)`.
pub fn format_i64_lit(n: i64) -> String {
    if n == i64::MIN {
        "INT64_MIN".to_string()
    } else {
        format!("INT64_C({n})")
    }
}

/// Formats a Rust string slice as an escaped ISO C99 string literal (`"..."`).
pub fn format_c_str(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 2);
    out.push('"');
    for b in raw.bytes() {
        match b {
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7E => out.push(b as char),
            other => {
                // Use octal escape so following hex digits cannot be absorbed in C99.
                let _ = write!(out, "\\{:03o}", other);
            }
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::{
        extern_fn_name, extern_ret_type, format_c_str, format_i64_lit, mangle_slug,
        monitored_extern_fn_name, proc_fn_name, proc_ret_type, reg_var_name,
    };

    #[test]
    fn mangle_slug_preserves_clean_ids_and_is_injective_on_escapes() {
        assert_eq!(mangle_slug("build_packet"), "build_packet");
        assert_eq!(mangle_slug("codec__encode"), "codec__encode");
        assert_eq!(mangle_slug("_id_Int"), "_id_Int");
        assert_eq!(proc_fn_name("build_packet"), "lam_p_build_packet");
        assert_eq!(extern_fn_name("read_u16_be"), "lam_ext_read_u16_be");
        assert_eq!(
            monitored_extern_fn_name("read_u16_be"),
            "lam_monitored_ext_read_u16_be"
        );
        assert_eq!(proc_ret_type("nth_buf_get"), "lam_ret_nth_buf_get_t");
        assert_eq!(
            extern_ret_type("append_u16_be"),
            "lam_ret_ext_append_u16_be_t"
        );
        assert_eq!(reg_var_name("double_0"), "r_double_0");

        let s1 = mangle_slug("a_X5fb");
        let s2 = mangle_slug("a_b");
        let s3 = mangle_slug("a-b");
        let s4 = mangle_slug("");
        assert_ne!(s1, s2);
        assert_ne!(s1, s3);
        assert_ne!(s2, s3);
        assert_ne!(s1, s4);
        assert_ne!(s2, s4);
        assert_ne!(s3, s4);
    }

    #[test]
    fn i64_min_uses_macro_and_c_str_escapes_safely() {
        assert_eq!(format_i64_lit(i64::MIN), "INT64_MIN");
        assert_eq!(format_i64_lit(i64::MAX), "INT64_C(9223372036854775807)");
        assert_eq!(format_i64_lit(-1), "INT64_C(-1)");
        assert_eq!(format_c_str("a\"b\\c\n"), "\"a\\\"b\\\\c\\n\"");
    }
}
