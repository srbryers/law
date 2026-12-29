# Law

**Executable contracts and machine-code proofs for AI coding agents.**

Law is a single, zero-dependency, pure-Rust binary (`< 1 MiB`, zero `unsafe`, sub-10 ms verification) that stops coding agents from taking shortcuts, weakening tests, shipping stale outputs, or regressing metrics.

## Install

### Homebrew (Apple Silicon macOS)

```bash
brew install srbryers/tap/law
```

### Build from source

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

## Why Law v2 (`abi contract`)?

When an agent is asked to iterate toward a hard engineering target, it often finds shortcuts—disabling assertions, adding `todo!()`, re-using stale screenshots, or loosening thresholds. Law enforces five guarantees fail-closed in under 10 ms:

1. **Comment- and string-safe AST forbids** (`forbid code_symbol`, `forbid call`, `forbid string_lit`, `forbid text`, `forbid symbol`) across Rust, Swift, JS/TS, Python, C/C++, and WGSL.
2. **Freshness proofs** (`fresh_after`) ensuring receipts, renders, and logs are strictly newer than every source file they measure.
3. **Pure-Rust PNG pixel probes** (`width`, `height`, `mean_luma`, `min_luma`, `max_luma`, `pixel_rmse`) to catch blank/black/unchanged renders directly from raw PNGs.
4. **Monotonic inheritance (`extends` + `--against`)** proved mathematically via Law's built-in exact-rational interval prover (with automatic Z3 fallback for nonlinear arithmetic)—child contracts can only tighten rules, never weaken them.
5. **Mandatory anti-vacuity `reject` controls** proving every check actually fails when mutated.

## Machine-code & Formal Specs (Law v1 + ARM64)

Law also verifies synchronous state machines (`law <spec.law> --trace <trace.json>`) and compiled ARM64 Mach-O functions (`abi f64`, `abi schedule`, `abi decision`, `abi calls`, `abi scan`) via Z3 SMT-LIB proofs.

## Documentation

- [Law v2 Contract Language Reference](docs/law-v2-contracts.md)
- [Examples](examples/)

## License

Apache-2.0
