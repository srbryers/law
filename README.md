# Law

**Executable contracts, static proofs, and machine-code verification for AI coding agents.**

Law is a single, zero-dependency, pure-Rust binary (**~1.1 MiB**, zero external crates, zero `unsafe` — self-verified by [`specs/law_self.law`](specs/law_self.law)) that checks software and coding-agent work in milliseconds.

## 30-Second Reproducible Demo

Clone, build from source (zero crates to download), and run the self-contained demo:

```bash
git clone https://github.com/srbryers/law && cd law
cargo build --release --manifest-path rust/Cargo.toml
./examples/verify-demo/run_demo.sh
```

`run_demo.sh` runs 5 concrete checks on a fresh temp workspace (and is executed on every commit in GitHub Actions on both macOS and Ubuntu):

1. **Self-verifies Law's own source** (`specs/law_self.law`: 0 `unsafe`, 0 shell spawns, 0 `todo!()`, 0 external crates).
2. **Verifies a clean codebase + anti-vacuity `reject` controls** (`contract_v1.law` passes; comments mentioning `eval()` are ignored).
3. **Catches an injected shortcut** (`eval(s)` in real code fails closed on `no_eval` with exact `file:line`).
4. **Catches a stale test receipt** (editing source after `metrics.json` fails closed on `fresh_after`).
5. **Mathematically rejects a weakened ratchet** (`--against contract_v1.law` fails when `tests_passed >= 40` is loosened to `>= 10`, printing the counterexample `((v_0 10.0))`).

## Install

### Homebrew (Apple Silicon macOS)

```bash
brew install srbryers/tap/law
```

### Build from source (macOS & Linux)

```bash
cargo build --release --manifest-path rust/Cargo.toml
install -m 755 rust/target/release/law /usr/local/bin/law
```

## Quickstart

```bash
# 1. Auto-detect stack (Rust, Node/TS, Python, Swift) & scaffold contract + agent hooks
law init . --hooks

# 2. Print the concise constraint sheet for an agent's SessionStart hook
law brief contract.law --root .

# 3. Verify fail-closed (sources, AST forbids, freshness, PNG probes, ratchets, rejects)
law contract.law --root .

# 4. Auto-lock winning metrics into the next child version (monotonically proved via --against)
law ratchet specs/v1.law --out specs/v2.law --root . --artifacts ./artifacts
```

## What This Catches vs. Why Bugs Still Happen

Formal verification does not eliminate every bug in a real codebase. It eliminates **specific, named classes of bugs** and fails closed when an agent or developer tries to slip past a proven boundary:

| Class of bug | Caught by Law? | How it is verified |
|---|---|---|
| Weakened thresholds / loosened test gates | **Yes** | Exact-rational interval prover (with Z3 fallback) proves child contracts monotonically tighten parent bounds (`extends` / `--against`). |
| Vacuous assertions (tests that never fail) | **Yes** | Mandatory `reject` mutation controls prove every `measure` / `ratchet` actually fails when its input is corrupted. |
| Agent shortcuts (`eval`, `todo!()`, `unsafe`, stubs) | **Yes** | Comment- and string-safe AST lexer (`forbid code_symbol`, `forbid call`, `forbid string_lit`) across Rust, Swift, JS/TS, Python, C/C++, and WGSL. |
| Stale screenshots, logs, or test receipts | **Yes** | `fresh_after` lineage check rejects any receipt older than the source files it measures. |
| Blank / black / unchanged visual renders | **Yes** | Pure-Rust PNG pixel probes (`width`, `height`, `mean_luma`, `min_luma`, `max_luma`, `pixel_rmse`). |
| Unfenced async races, missing state-machine coverage, CSS cascade clobbers | **Yes** | Pure-Rust extractors (`races`, `universe` + `complete`, `singularity`, `css_ui`, `trace`). |
| Synchronous state-machine & ARM64 leaf arithmetic / buffer-bounds bugs | **Yes** (with Z3) | `Law v1` inductive Z3 proofs + concrete `--trace` replay, plus Mach-O ARM64 `abi f64`, `abi schedule`, `abi decision`, `abi calls`, `abi scan`. |
| **Wrong specification** (you proved the wrong requirement) | **No** | A proof only proves the spec you wrote. |
| **External APIs, third-party services, OS/browser quirks** | **No** | Outside the model boundary; requires integration tests and live smoke checks. |
| **Visual aesthetics, UX feel, unmodeled runtime paths** | **No** | Requires human review or empirical harnesses alongside formal checks. |

## Core Capabilities (`Law v2.4`)

- **Comment- and string-safe AST forbids** (`forbid code_symbol`, `forbid call`, `forbid string_lit`, `forbid text`, `forbid symbol`).
- **Freshness proofs** (`fresh_after`) ensuring receipts, renders, and logs are strictly newer than every source file they measure.
- **Pure-Rust PNG pixel probes** (`width`, `height`, `mean_luma`, `min_luma`, `max_luma`, `pixel_rmse`).
- **Monotonic inheritance (`extends` + `--against`)** proved mathematically via Law's built-in exact-rational interval prover (with automatic Z3 fallback for nonlinear arithmetic).
- **Completeness, async races, singularity & CSS/UI extractors** (`universe`/`complete`, `races`, `singularity`, `css_ui`, `trace`).
- **Mandatory anti-vacuity `reject` controls** proving every check actually fails when mutated.
- **Machine-code & formal specs (`Law v1` + ARM64):** Synchronous state machines (`law <spec.law> --trace <trace.json>`) and compiled ARM64 Mach-O functions (`abi f64`, `abi schedule`, `abi decision`, `abi calls`, `abi scan`) via Z3 SMT-LIB proofs.

## Documentation

- [Law v2 Contract Language Reference](docs/law-v2-contracts.md)
- [30-Second Verifiable Demo](examples/verify-demo/)
- [Pipeline Examples](examples/)

## License

Apache-2.0
