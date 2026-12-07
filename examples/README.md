# Laminar Curated Examples Gallery

Runnable single- and multi-file `.lam` showcase programs exercising Laminar's three pillars—Flow Typing, zero-backtracking `LPVM_L` / ISO C99 codegen, and deterministic Reactors—verified automatically by `crates/laminar-cli/tests/examples_gallery.rs`.

## Gallery Index

| Example | Entrypoint | Pillars & Verified Properties |
| :--- | :--- | :--- |
| **Linear `Buf` Framing Codec** | [buf_frame_codec.lam](buf_frame_codec.lam) | In-place `Buf` assembly (`alloc_buf`, `append_bytes`, `set_buf`, `len_buf` capability threading), `freeze_buf` to `!Bytes`, `slice_bytes` / `eq_bytes` verification, `--strict-i64` overflow freedom. |
| **Recursive `Zip` List Lenses** | [zip_list_lens.lam](zip_list_lens.lam) | Recursive `nth_buf : List(Buf) / List(Buf) -> Buf / Buf` lens defunctionalized into a linear `ZipNth` zipper (`decreases i`), composed with in-place update (`append_tag_at`, `stamp_pair`) and read (`read_slot_head`). |
| **Zero-Copy `!Bytes` Multicast Router** | [bytes_router/cmd/router.lam](bytes_router/cmd/router.lam) | Multi-file `--package-root` diamond DAG importing [framing.lam](bytes_router/pkg/framing.lam) and [sinks.lam](bytes_router/pkg/sinks.lam); zero-copy `b"..."`, `slice_bytes`, `eq_bytes`, `OutShare(!Bytes)` fan-out, and cross-reactor `invariant s1.bytes_seen - s2.bytes_seen == 0`. |
| **Zeno-Bounded Retry Reactor** | [zeno_retry_reactor.lam](zeno_retry_reactor.lam) | Superdense-time zero-delay `logical action` retry/backoff loop proven Zeno-free via `decreases 4 - attempts`, threading a linear `Buf` across microsteps `(0, 0)`..`(0, 4)` with zero leaks and `--strict-i64`. |
| **`--strict-i64` Arithmetic Kernel** | [strict_i64_kernel.lam](strict_i64_kernel.lam) | Signed 64-bit overflow-free clamping, `safe_abs`, total division (`den == 0` and `i64::MIN / -1`), fixed-point `ema_step`, `weighted_blend`, and tail-recursive `saturating_sum_range` (`while (1)` C99 TCO with zero checked-overflow helpers). |

## Running Examples

All commands below run offline from the repository root via `cargo run --offline -p laminar-cli -- ...`:

### 1. Linear `Buf` Framing Codec

```bash
cargo run --offline -p laminar-cli -- verify examples/buf_frame_codec.lam --strict-i64
cargo run --offline -p laminar-cli -- run examples/buf_frame_codec.lam --entry roundtrip_frame --arg 41 --arg 'b"hello"' --strict-i64
cargo run --offline -p laminar-cli -- emit-c examples/buf_frame_codec.lam --entry roundtrip_frame --arg 41 --arg 'b"hello"' --strict-i64 > /tmp/buf_frame_codec.c
cc -std=c99 -Wall -Wextra -Werror -pedantic -O2 /tmp/buf_frame_codec.c -o /tmp/buf_frame_codec && /tmp/buf_frame_codec
```

### 2. Recursive `Zip` List Lenses

```bash
cargo run --offline -p laminar-cli -- verify examples/zip_list_lens.lam --strict-i64
cargo run --offline -p laminar-cli -- run examples/zip_list_lens.lam --entry append_tag_at --arg 'list[buf[10], buf[20], buf[30]]' --arg 1 --arg 99 --strict-i64
cargo run --offline -p laminar-cli -- run examples/zip_list_lens.lam --entry read_slot_head --arg 'list[buf[10], buf[20], buf[30]]' --arg 2 --arg -1 --strict-i64
```

### 3. Zero-Copy `!Bytes` Multicast Router (Multi-File Package)

```bash
cargo run --offline -p laminar-cli -- verify examples/bytes_router/cmd/router.lam --package-root examples/bytes_router
cargo run --offline -p laminar-cli -- run examples/bytes_router/cmd/router.lam --package-root examples/bytes_router --reactor PacketRouter --steps 5
cargo run --offline -p laminar-cli -- run examples/bytes_router/cmd/router.lam --package-root examples/bytes_router --entry inspect_payload --arg 'b"LAM\x01\xde\xad"'
```

### 4. Zeno-Bounded Retry/Backoff Reactor

```bash
cargo run --offline -p laminar-cli -- verify examples/zeno_retry_reactor.lam --strict-i64
cargo run --offline -p laminar-cli -- run examples/zeno_retry_reactor.lam --reactor RetryBackoff --steps 8 --strict-i64
cargo run --offline -p laminar-cli -- emit-c examples/zeno_retry_reactor.lam --reactor RetryBackoff --steps 8 --strict-i64 > /tmp/zeno_retry.c
cc -std=c99 -Wall -Wextra -Werror -pedantic -O2 /tmp/zeno_retry.c -o /tmp/zeno_retry && /tmp/zeno_retry
```

### 5. `--strict-i64` Overflow-Verified Arithmetic Kernel

```bash
cargo run --offline -p laminar-cli -- verify examples/strict_i64_kernel.lam --strict-i64
cargo run --offline -p laminar-cli -- run examples/strict_i64_kernel.lam --entry weighted_blend --arg 1000 --arg 2000 --arg 25 --strict-i64
cargo run --offline -p laminar-cli -- run examples/strict_i64_kernel.lam --entry saturating_sum_range --arg 0 --arg 101 --arg 0 --strict-i64
```

## Automated Differential Gallery Suite

Run the full gallery check (covering `check`, `verify`, `emit-c` library compilation, and `laminar run` vs `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` differential stdout equivalence for every file under `examples/`):

```bash
cargo test --offline -p laminar-cli --test examples_gallery
```
