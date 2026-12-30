# Open-Source Law v2.3 Specification — Generic Architectural Singularity, Anti-Stuffing & Downward Ratchets

**Repository:** `srbryers/law` (pure Rust, zero external crates, zero `unsafe`, `< 1.2 MiB` LTO binary)
**Design Principle:** 100% generic across **any** software or AI-assisted codebase. ZERO product-specific or Mahi-specific keywords, extractors, or paths anywhere in `law`.

---

## 1. Mission
Law is a fast, deterministic, zero-dependency **architectural steering wheel for AI coding agents**:
1. `law brief <contract.law>` emits a compact, token-efficient rulebook injected into any LLM agent (Claude Code, Codex, Antigravity, Cursor) *before* it writes code.
2. `law <contract.law>` verifies architecture ceilings, layer boundaries, closed-world completeness, async race safety, and runtime `--trace` assertions in milliseconds.
3. `law ratchet <base.law> --out <next.law>` tightens constraints monotonically—both **upward** (coverage `>=`) and **downward** (complexity / surface count `<=`) so every cleanup permanently prevents drift.

---

## 2. New Generic Primitives in Law v2.3

### A. Generic Source-Driven `universe` Extractors
Extend `universe <name> = extract <kind> from <sources>` beyond language-specific state machines with 3 universal extractors that work across TS/TSX, JS/MJS, Rust, Swift, Python, and Go:
1. **`files`** — every file matching `<sources>` (with per-file metrics: `lines`, `exports`, `functions`, `state_hooks`).
2. **`exported_symbols`** — every exported function/class/component/struct/const matching an optional `matching "<regex>"` filter (captures symbol name, file, line count, and complexity).
3. **`pattern_matches`** — every distinct module/entity matching a structural declaration regex (e.g. `matching "<regex>"`), ideal for inventorying API routes, MCP tool registrations, registered services, webhook handlers, or UI surfaces in *any* repo.

### B. Singularity & Anti-Stuffing Rules (`budget` / `singularity`)
Allow any `.law` contract to declare hard ceilings on a `universe` **plus** anti-stuffing per-entity caps (preventing an LLM from stuffing 5 widgets into one 3,000-line monolith to pass `count <= 2`):
```law
singularity single_rollup_owner on rollup_calculators
    max_count 1
    max_lines 400
    max_exports 12

singularity minimal_status_surfaces on status_ui_files
    max_count 2
    max_lines 650
    max_exports 8
```
- **SMT Monotonicity (`--against` / `extends`):** A child/ratcheted contract can only tighten (`new_max_count <= base_max_count`, `new_max_lines <= base_max_lines`, `new_max_exports <= base_max_exports`); loosening fails verification!
- **Anti-Vacuity & Exact Reporting:** On failure, prints the exact offending files/symbols, their line/export counts, and the violated ceiling—both in human output and `--json`.

### C. First-Class Downward Simplification Ratchets (`<=`) in `law ratchet`
- Support `universe_size(u) <= N` and `singularity ... max_count N` in `law ratchet`.
- When a codebase deletes 4 redundant files (`universe_size` drops from `16` to `12`), `law ratchet` automatically lowers the ceiling from `<= 16` to `<= 12` (never loosening, always monotonically tightening!).
- Preserve anti-vacuity (`universe_size(u) >= 1` when non-empty) alongside `gap_count(u) == 0` so deletion is rewarded while broken extractors still fail closed.

### D. Generic Runtime `--trace <json>` Invariant Rules (`trace`)
Allow any contract to evaluate assertions against a JSON trace produced by Playwright, XCUITest, GPUI, or API tests:
```law
trace ui_geometry_and_latency
    assert max(events.overflow_px) <= 0
    assert count(events.clipping_violations) == 0
    assert p95(events.lead_reply_ms) <= 3000
```
- When `--trace <file.json>` is passed, Law verifies every `trace` rule deterministically (failing closed on missing fields or violated bounds).
- Enables any project to verify live UI geometry, accessibility, and latency with the same Law engine used for static architecture.

### E. Concise, Agent-Native `law brief`
Upgrade `law brief <contract.law>` so it renders a crisp, token-minimal Markdown/plain brief containing:
- Active `singularity` ceilings (current count vs max allowed + max lines/exports),
- Active `forbid` / `only_allowed_in` boundaries,
- Active `race` & `complete` obligations,
- Zero noise, directly injectable into any LLM system prompt or subagent brief.

---

## 3. Hard Constraints
- **0 external Rust crates** (`Cargo.toml` dependencies remain empty).
- **0 `unsafe` blocks**.
- **0 Mahi/Taura-specific identifiers** in `rust/src/`.
- Full unit + integration + self-contract tests passing (`cargo test`, release LTO binary `< 1.2 MiB`).
