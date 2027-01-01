# Law

**Executable contracts, static proofs, and machine-code verification for AI coding agents.**

Law is a single pure-Rust binary (**~1.1 MiB**, zero external crates, zero `unsafe` — self-verified by [`specs/law_self.law`](specs/law_self.law)) that checks software and coding-agent work in milliseconds.

- **Zero runtime dependencies for `abi contract`:** Pure-Rust exact-rational interval prover handles satisfiability, `reject` controls, and `--against` monotonic proofs (including counterexamples) without Z3.
- **Optional `z3` on `PATH`:** Used only for nonlinear/multi-variable SMT fallback, `Law v1` inductive state-machine proofs, and ARM64 Mach-O machine-code proofs.

## 30-Second Reproducible Demo

Clone, build from source (zero crates to download, no Z3 required), and run the self-contained demo:

```bash
git clone https://github.com/srbryers/law && cd law
cargo build --release --manifest-path rust/Cargo.toml
./examples/verify-demo/run_demo.sh
```

`run_demo.sh` runs 5 concrete checks on a fresh temp workspace with **no Z3 on `PATH`** (and is executed on every commit in GitHub Actions on both macOS and Ubuntu):

1. **Self-verifies Law's own source** (`specs/law_self.law`: 0 `unsafe`, 0 shell invocations, 0 `todo!()`, 0 external crates).
2. **Verifies a clean codebase + anti-vacuity `reject` controls** (`contract_v1.law` passes; comments mentioning `eval()` are ignored).
3. **Catches an injected shortcut** (`eval(s)` in real code fails closed on `no_eval` with exact `file:line`).
4. **Catches a stale test receipt** (editing source after `metrics.json` fails closed on `fresh_after`).
5. **Mathematically rejects a weakened ratchet** (`--against contract_v1.law` fails when `tests_passed >= 40` is loosened to `>= 10`, printing the counterexample `((v_0 10.0))`).

## Install

### Homebrew (Apple Silicon macOS)

```bash
brew install srbryers/tap/law
```

### Prebuilt binaries (macOS ARM64 & Linux x86_64)

Download `law-v2.4.1-darwin-arm64.tar.gz` or `law-v2.4.1-linux-x86_64.tar.gz` (with `SHA256SUMS`) from [GitHub Releases](https://github.com/srbryers/law/releases).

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

# 3. Verify fail-closed (sources, lexer forbids, freshness/digests, PNG probes, ratchets, rejects)
law contract.law --root .

# 4. Auto-lock winning metrics into the next child version (monotonically proved via --against)
law ratchet specs/v1.law --out specs/v2.law --root . --artifacts ./artifacts
```

## What This Catches vs. Why Bugs Still Happen

Formal verification does not eliminate every bug in a real codebase. It eliminates **specific, named classes of bugs** and fails closed when an agent or developer tries to slip past a proven boundary:

| Class of bug | Caught by Law? | How it is verified |
|---|---|---|
| Weakened thresholds / loosened test gates | **Yes** | Pure-Rust exact-rational interval prover (with optional Z3 fallback for nonlinear/multi-variable formulas) proves child contracts monotonically tighten parent bounds (`extends` / `--against`) and emits concrete counterexamples when loosened. |
| Vacuous assertions (tests that never fail) | **Yes** | Mandatory `reject` mutation controls prove every `measure` / `ratchet` actually fails when its input is corrupted. |
| Agent shortcuts (`eval`, `todo!()`, `unsafe`, stubs) | **Yes** | Comment- and string-safe multi-language lexer (`forbid code_symbol`, `forbid call`, `forbid string_lit`) across Rust, Swift, JS/TS, Python, C/C++, and WGSL. |
| Stale or spoofed screenshots, logs, or test receipts | **Yes** | `fresh_after` checks mtime lineage; `digest_of <sources>` cryptographically verifies the receipt's SHA-256 against the current source tree so `touch` or `git checkout` cannot spoof freshness. |
| Blank / black / unchanged visual renders | **Yes** | Pure-Rust PNG pixel probes (`width`, `height`, `mean_luma`, `min_luma`, `max_luma`, `pixel_rmse`). |
| Unfenced async races, missing state-machine coverage, CSS cascade clobbers | **Yes** | Pure-Rust extractors (`races`, `universe` + `complete`, `singularity`, `css_ui`, `trace`). |
| Synchronous state-machine & ARM64 leaf arithmetic / buffer-bounds bugs | **Yes** (with Z3) | `Law v1` inductive Z3 proofs + concrete `--trace` replay, plus Mach-O ARM64 `abi f64`, `abi schedule`, `abi decision`, `abi calls`, `abi scan`. |
| **Wrong specification** (you proved the wrong requirement) | **No** | A proof only proves the spec you wrote. |
| **External APIs, third-party services, OS/browser quirks** | **No** | Outside the model boundary; requires integration tests and live smoke checks. |
| **Visual aesthetics, UX feel, unmodeled runtime paths** | **No** | Requires human review or empirical harnesses alongside formal checks. |

## Core Capabilities (`Law v2.4`)

- **Comment- and string-safe lexer forbids** (`forbid code_symbol`, `forbid call`, `forbid string_lit`, `forbid text`, `forbid symbol`).
- **Freshness & cryptographic content-hash proofs** (`fresh_after` for mtime lineage; `digest_of <dep> [at "<field>"]` for tamper-evident SHA-256 receipt binding).
- **Pure-Rust PNG pixel probes** (`width`, `height`, `mean_luma`, `min_luma`, `max_luma`, `pixel_rmse`).
- **Monotonic inheritance (`extends` + `--against`)** proved mathematically via Law's built-in exact-rational interval prover with self-verified counterexamples (and optional Z3 fallback for nonlinear arithmetic).
- **Completeness, async races, singularity & CSS/UI extractors** (`universe`/`complete`, `races`, `singularity`, `css_ui`, `trace`).
- **Mandatory anti-vacuity `reject` controls** proving every check actually fails when mutated.
- **Machine-code & formal specs (`Law v1` + ARM64):** Synchronous state machines (`law <spec.law> --trace <trace.json>`) and compiled ARM64 Mach-O functions (`abi f64`, `abi schedule`, `abi decision`, `abi calls`, `abi scan`) via Z3 SMT-LIB proofs.

## Documentation

- [Law v2 Contract Language Reference](docs/law-v2-contracts.md)
- [30-Second Verifiable Demo](examples/verify-demo/)
- [Pipeline Examples](examples/)

## License

Apache-2.0
