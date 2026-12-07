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
| **Named `struct`/`enum` Protocol ADTs** | [protocol_adts.lam](protocol_adts.lam) | Stage-1 named `struct`/`enum` ADTs (`Frame`, `SealedFrame`, `Header`, `WireMsg`, `RouteCmd`), linear field borrow lenses (`~f.body`, `~f.version := 2`, `..` partial borrow), exhaustive owned/borrowed `match` (`T02`, `T05`), unboxed `Tensor`/`Sum` lowering, and `ProtocolSwitch` reactor (`OutLin`/`OutShare`) under `--strict-i64`. |
| **Wrapping `i64` Hash Kernel** | [wrapping_hash_kernel.lam](wrapping_hash_kernel.lam) | Explicit two's-complement 64-bit modular arithmetic (`wrapping_add_i64`, `wrapping_sub_i64`, `wrapping_mul_i64`), `Oct_!=` boundary constant folding, `--strict-i64` verification, and unconditional branch-free `uint64_t` ISO C99 lowering with zero checked-overflow helpers. |
| **`compact_bytes` Bounded-Heap Header Cache** | [compact_header_cache.lam](compact_header_cache.lam) | First-class `compact_bytes` (`BytesView::compact` / `lam_bytes_compact`), `Oct_!=` `LinDef` & length preservation (`compact_then_slice_first`), and 2,000-step `CompactHeaderCache` reactor detaching 4-word (`32`-byte) headers from 1028-word frames so `LAMINAR_TRACE_EPOCHS=1` proves `O(1)` live slabs/bytes. |
| **Deep Mutual-TCO State Machine** | [mutual_tco_fsm.lam](mutual_tco_fsm.lam) | Mutually tail-recursive 3-state FSM (`state_a`/`state_b`/`state_c`, `|SCC| = 3`) and linear `Buf` ping-pong (`ping_buf`/`pong_buf`, `|SCC| = 2`) verified under `--strict-i64`, fusing into `lam_tco_run_*` tagged `switch` C99 trampolines executing `300,000+` hops in `O(1)` stack depth. |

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

### 6. Named `struct`/`enum` Protocol ADTs

```bash
cargo run --offline -p laminar-cli -- verify examples/protocol_adts.lam --strict-i64
cargo run --offline -p laminar-cli -- run examples/protocol_adts.lam --entry roundtrip_frame --arg 99 --strict-i64
cargo run --offline -p laminar-cli -- run examples/protocol_adts.lam --entry exercise_wire_msg --arg 1 --arg 'b"err"' --strict-i64
cargo run --offline -p laminar-cli -- run examples/protocol_adts.lam --reactor ProtocolSwitch --steps 5 --strict-i64
```

### 7. Wrapping `i64` Hash Kernel

```bash
cargo run --offline -p laminar-cli -- verify examples/wrapping_hash_kernel.lam --strict-i64
cargo run --offline -p laminar-cli -- run examples/wrapping_hash_kernel.lam --entry hash_bytes --arg 'b"LAM"' --strict-i64
cargo run --offline -p laminar-cli -- run examples/wrapping_hash_kernel.lam --entry wrap_max_plus_one --strict-i64
cargo run --offline -p laminar-cli -- emit-c examples/wrapping_hash_kernel.lam --entry hash_bytes --arg 'b"LAM"' --strict-i64 > /tmp/wrapping_hash.c
cc -std=c99 -Wall -Wextra -Werror -pedantic -O2 /tmp/wrapping_hash.c -o /tmp/wrapping_hash && /tmp/wrapping_hash
```

### 8. `compact_bytes` Bounded-Heap Header Cache

```bash
cargo run --offline -p laminar-cli -- verify examples/compact_header_cache.lam --strict-i64
cargo run --offline -p laminar-cli -- run examples/compact_header_cache.lam --entry compact_then_slice_first --arg 'b"LAM\x01hello"' --arg 4 --arg 5 --strict-i64
cargo run --offline -p laminar-cli -- run examples/compact_header_cache.lam --reactor CompactHeaderCache --steps 2000 --strict-i64
cargo run --offline -p laminar-cli -- emit-c examples/compact_header_cache.lam --reactor CompactHeaderCache --steps 2000 --strict-i64 > /tmp/compact_cache.c
cc -std=c99 -Wall -Wextra -Werror -pedantic -O2 /tmp/compact_cache.c -o /tmp/compact_cache && LAMINAR_TRACE_EPOCHS=1 /tmp/compact_cache
```

### 9. Deep Mutual-TCO State Machine

```bash
cargo run --offline -p laminar-cli -- verify examples/mutual_tco_fsm.lam --strict-i64
cargo run --offline -p laminar-cli -- run examples/mutual_tco_fsm.lam --entry state_a --arg 300 --arg 0 --strict-i64
cargo run --offline -p laminar-cli -- run examples/mutual_tco_fsm.lam --entry ping_buf --arg 'buf[0]' --arg 6 --strict-i64
cargo run --offline -p laminar-cli -- emit-c examples/mutual_tco_fsm.lam --entry state_a --arg 300000 --arg 0 --strict-i64 > /tmp/mutual_tco.c
cc -std=c99 -Wall -Wextra -Werror -pedantic -O2 /tmp/mutual_tco.c -o /tmp/mutual_tco && /tmp/mutual_tco
```

## Automated Differential Gallery Suite

Run the full gallery check (covering `check`, `verify`, `emit-c` library compilation, `laminar run` vs `cc -std=c99 -Wall -Wextra -Werror -pedantic -O2` differential stdout equivalence, `LAMINAR_TRACE_EPOCHS` bounded-heap telemetry, zero checked-overflow helper elision, and `300,000`-hop `O(1)`-stack mutual-TCO execution for every file under `examples/`):

```bash
cargo test --offline -p laminar-cli --test examples_gallery
```
