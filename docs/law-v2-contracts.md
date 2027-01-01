# Law v2 (`abi contract` + Native Law v1) — Pure-Rust Verifier

`law` is a pure-Rust native binary (`rust/`, ~1.1 MiB, zero external crates, zero `unsafe`) that runs:
- **Law v2 (`abi contract`)** natively in **~4 ms** via a sound pure-Rust exact-rational interval prover (`fast_smt.rs`, including verified counterexamples with zero Z3 required for conjunctive contracts, plus optional Z3 fallback for nonlinear/multi-variable formulas), comment/string-safe lexer `forbid` checks, SHA-256 `digest_of` receipt bindings, and pure-Rust PNG pixel probes.
- **Law v1 core (`state`/`input`/`output`/Z3/trace replay)** natively with zero Python (`specs/budget.law`, `fee.law`, `quote.law`, `net.law`).
- **Linked ARM64 Mach-O integer leaf & binary64 (`abi f64 registers|predicate|buffers`) machine proofs** natively in Rust (`arm64.rs`, `fp.rs`).
- **ARM64 machine-code specs (`abi f64|schedule|decision|calls|scan`)** proved natively in Rust via Z3 SMT-LIB.

## Anti-cheat layers

| Failure mode | How `Law v2` blocks it |
|---|---|
| Shortcut hacks (hardcoded special cases, stubs, `unsafe`, `eval`) | Line modes (`text`, `itext`, `symbol`, `quoted`) and comment/string-safe lexer modes (`code_symbol`, `call`, `string_lit`) over non-empty globs with self-falsification |
| Stale or `touch`-spoofed receipts, renders, or oracle reports | `fresh_after` checks mtime lineage; `digest_of <dep> [at "<field>"]` cryptographically verifies a JSON receipt's SHA-256 against the current source tree |
| Unchanged / blank / low-res renders | `image` decodes PNGs natively in pure Rust with `width()`, `height()`, `mean_luma()`, `min_luma()`, `max_luma()`, and `pixel_rmse(a, b)` probes |
| Loosening thresholds or dropping rules across rounds | `extends` and `--against` prove `child => parent` symbolically via pure-Rust exact-rational interval proving (with Z3 fallback for nonlinear formulas) and emit concrete counterexamples |
| Deleting or tampering with contracts in git | Run `law <contract.law> --against <base_ref_contract.law>` in CI to block threshold loosening or dropped rules |
| Fake or vacuous checks | Every `measure` and `ratchet` requires a `reject` mutation proved statically in Z3 and live on real receipts/probes |
| Single-family or failed blind reviews | `oracle` verifies distinct `ok` model families (`min_families`), freshness, and optional `max_spotted` |
| Comment-only specs, umbrella dumps, or missing formal coverage | `universe` extracts closed-world entities in pure Rust; `complete` proves `U = M ⊔ W ⊔ G` with comment-stripped executable token & variant coverage, `max_fan_in`, solver receipts, per-entity no-downgrade, and automatic static + live anti-vacuity falsifications |
| Async race conditions, short JS fallback timers, unfenced callbacks, and broken JS ↔ Native bridges | `extract async_races` and `extract bridge_pairs` discover timers, unfenced async writers, uncancelled React effects, and cross-boundary bridges; `race` blocks enforce timing bounds, teardown hooks, monotonic fences, exact-rational SMT `--against` monotonicity, and automatic synthetic-violation `race_self_test` |
| Architectural sprawl & LLM monolith stuffing | Generic extractors (`files`, `exported_symbols`, `pattern_matches`) feed `singularity` ceilings (`max_count`, `max_lines`, `max_exports`) with SMT monotonicity, downward `law ratchet`, and structured offending-entity diagnostics |
| Runtime UI geometry, clipping, or latency regressions | `trace` rules evaluate `max`, `min`, `count`, and `p95` assertions against `--trace <file.json>` (fail-closed on missing fields or violated bounds; reports `skipped (no --trace)` when omitted unless `--strict-trace` is passed) |
| CSS cascade clobbers, blanket `!important` overrides, and inflated mobile icon boxes | `extract css_cascade_clobbers`, `extract css_blanket_important`, and `extract css_inflated_mobile_icons` parse CSS + TSX/JSX/HTML in pure Rust with comment/string safety and exact CSS specificity to catch modifier-clobbered rules, shared-primitive `!important` overrides (`[role="dialog"]`, `[role="menu"]`, `[data-kit=`, `[data-kit-face]`, `[data-overlay-`), and visible `>= 40px` mobile icon boxes while ignoring `prefers-reduced-motion`, `.sr-only`/`.visually-hidden`, and `::before`/`::after` hit targets |

## Grammar

```text
law <Name>
abi contract
[extends <relative_parent.law>]

sources <name> = "<glob>" [| "<glob2>" ...]
json    <name> = "<path>" [fresh_after <dep>[, <dep>...]] [digest_of <dep> [at "<json.path>"] [, ...]]
files   <name> = "<glob>" [fresh_after <dep>[, <dep>...]]
image   <name> = "<path>" [fresh_after <dep>[, <dep>...]]

forbid (text|itext|symbol|quoted|code_symbol|call|string_lit) <name> = "<p1>" [| "<p2>" ...] in <sources_name>

measure <name> = <bool_expr>
ratchet <name> = <bool_expr>
reject  <name>: <field_or_probe> = <literal> [, <field2> = <literal2> ...]

oracle  <name> = "<path>" [fresh_after <dep>[, ...]] [min_families <N>] [max_spotted <M>]

universe <name> = extract (files|exported_symbols|pattern_matches|rust_state_machines|ts_state_machines|swift_state_machines|sql_status_machines|async_races|bridge_pairs|css_cascade_clobbers|css_blanket_important|css_inflated_mobile_icons) from <sources> [| <sources2> ...] [matching "<regex>"]

singularity <name> on <universe>
    max_count <N>
    [max_lines <L>]
    [max_exports <E>]

trace <name>
    assert (max|min|count|p95)(<json.path>) (<=|<|>=|>|==|!=) <number>

complete <name> on <universe>
    using <registry_json>
    [specs <specs_sources>]
    [receipt <solver_receipt_json>]
    [baseline <prev_law_json>]
    [min_tier (empirical|spec_code_bound|inductive_proved|trace_refined|machine_proved)]
    [require_variant_coverage >= <0.0..1.0>]
    [max_fan_in <N>]
    [max_waivers <N>]
    [max_gaps <N>]
    [min_trace_rows <N>]

race <rule_id> on <universe> {
    [min_fallback_ms >= <N>]
    [js_fallback_ms > <N_or_json.field>]
    [require_cancel_on ["pagehide", "beforeunload"]]
    [require_monotonic_fence]
    [max_unfenced <= <K>]
    [max_unpaired <= <K>]
    [allow "<rel_path_glob_or_entity>" [reason "<why>"]]
}

# Completeness numeric probes usable in measure/ratchet/reject:
#   universe_size(u), covered_count(u), gap_count(u), waived_count(u),
#   covered_ratio(u), tier_count(u, "<tier>"), tier_ratio(u, "<tier>")
#
# Race & bridge numeric probes usable in measure/ratchet/reject:
#   race_count(u), unfenced_race_count(u), min_fallback_ms(u),
#   bridge_pair_count(u), unpaired_bridge_count(u)
```

## Build & Run

```sh
# Build native release binary (zero external crates)
CARGO_TARGET_DIR=/path/to/repo cargo build --release --manifest-path rust/Cargo.toml

# Static proof + Z3 monotonic ratchet chain (V9 => V8 => V7)
law examples/pipeline_v2.law

# Full workspace verification + runtime trace invariants (add --strict-trace to require --trace)
law examples/pipeline_v2.law --root /path/to/repo --artifacts /path/to/artifacts --trace /path/to/trace.json --strict-trace --json

# Native Law v1 proof + trace replay
law specs/budget.law --trace tests/budget.json

# Universal Stop hook (exits 2 on any failure)
LAW_CONTRACT=examples/pipeline_v2.law LAW_ROOT=/path/to/repo LAW_ARTIFACTS=/path/to/artifacts law-stop-hook.sh
```
