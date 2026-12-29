# Law v2 (`abi contract` + Native Law v1) — Pure-Rust Verifier

`law` is a zero-dependency native Rust binary (`rust/`, < 1 MB) that runs:
- **Law v2 (`abi contract`)** natively in **~4 ms** via a sound pure-Rust exact-rational interval prover (`fast_smt.rs`) with automatic Z3 fallback for complex/multi-variable formulas, plus comment/string-safe AST `forbid` checks and pure-Rust PNG pixel probes.
- **Law v1 core (`state`/`input`/`output`/Z3/trace replay)** natively with zero Python (`specs/budget.law`, `fee.law`, `quote.law`, `net.law`).
- **Linked ARM64 Mach-O integer leaf & binary64 (`abi f64 registers|predicate|buffers`) machine proofs** natively in Rust (`arm64.rs`, `fp.rs`).
- **ARM64 machine-code specs (`abi f64|schedule|decision|calls|scan`)** proved natively in Rust via Z3 SMT-LIB.

## Anti-cheat layers

| Failure mode | How `Law v2` blocks it |
|---|---|
| Shortcut hacks (species hardcodes, alpha cards, stubs, `unsafe`) | Line modes (`text`, `itext`, `symbol`, `quoted`) and comment/string-safe AST modes (`code_symbol`, `call`, `string_lit`) over non-empty globs with self-falsification |
| Stale receipts, renders, or oracle reports | `fresh_after` verifies every `json`, `files`, `image`, and `oracle` is newer than its upstream sources |
| Unchanged / blank / low-res renders | `image` decodes PNGs natively in pure Rust with `width()`, `height()`, `mean_luma()`, `min_luma()`, `max_luma()`, and `pixel_rmse(a, b)` probes |
| Loosening thresholds or dropping rules across rounds | `extends` and `--against` prove `child => parent` symbolically in Z3 (`child and not parent` must be `unsat`) |
| Deleting or tampering with contracts in git | `universal-laws-gate.mjs --strict --diff-base <ref>` auto-verifies `abi contract` files with `--against <ref>` and blocks deletion |
| Fake or vacuous checks | Every `measure` and `ratchet` requires a `reject` mutation proved statically in Z3 and live on real receipts/probes |
| Single-family or failed blind reviews | `oracle` verifies distinct `ok` model families (`min_families`), freshness, and optional `max_spotted` |

## Grammar

```text
law <Name>
abi contract
[extends <relative_parent.law>]

sources <name> = "<glob>" [| "<glob2>" ...]
json    <name> = "<path>" [fresh_after <dep>[, <dep>...]]
files   <name> = "<glob>" [fresh_after <dep>[, <dep>...]]
image   <name> = "<path>" [fresh_after <dep>[, <dep>...]]

forbid (text|itext|symbol|quoted|code_symbol|call|string_lit) <name> = "<p1>" [| "<p2>" ...] in <sources_name>

measure <name> = <bool_expr>
ratchet <name> = <bool_expr>
reject  <name>: <field_or_probe> = <literal> [, <field2> = <literal2> ...]

oracle  <name> = "<path>" [fresh_after <dep>[, ...]] [min_families <N>] [max_spotted <M>]
```

## Build & Run

```sh
# Build native release binary (zero external crates)
CARGO_TARGET_DIR=/path/to/repo cargo build --release --manifest-path rust/Cargo.toml

# Static proof + Z3 monotonic ratchet chain (V9 => V8 => V7)
law examples/pipeline_v2.law

# Full workspace verification (freshness + AST forbids + receipts + PNG probes + blind oracle)
law examples/pipeline_v2.law --root /path/to/repo --artifacts /path/to/artifacts --json

# Native Law v1 proof + trace replay
law specs/budget.law --trace tests/budget.json

# Universal Stop hook (exits 2 on any failure)
LAW_CONTRACT=examples/pipeline_v2.law LAW_ROOT=/path/to/repo LAW_ARTIFACTS=/path/to/artifacts law-stop-hook.sh
```
