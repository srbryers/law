//! Mathematical completeness evaluator for Law v2.1 (`complete <name> on <universe>`).
//!
//! Verifies a total disjoint partition `U = M ⊔ W ⊔ G` over a closed-world extracted
//! universe `U` (`|U| >= 1`), enforcing:
//!   - A1: Non-vacuous universe (`|U| >= 1`) and fresh inputs
//!   - A2: Comment-stripped executable spec token & variant coverage, `max_fan_in`,
//!         and solver receipt validation (`passed && proved > 0 && proved == obligations && can_fail >= 1`,
//!         plus `trace_rows >= min_trace_rows` and `machine_proved` for higher tiers)
//!   - A3: Monotonic lattice inheritance (`extends` / `--against`) and per-entity no-downgrade
//!   - A4: Automatic static synthetic-leak and live-drop anti-vacuity falsifications

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::fast_smt::Rat;
use crate::json::Json;
use crate::lexer::{self, LangStyle, LexKind};
use crate::universe::{normalize_rel_path, EntityKey, EntitySig, ExtractedUniverse, ExtractorKind};

pub const MIN_WAIVER_REASON_LEN: usize = 12;

/// Totally ordered verification soundness lattice:
/// `Unmapped < Empirical < SpecCodeBound < InductiveProved < TraceRefined < MachineProved`
#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
// universal-law:stateless(ordered formal verification tier lattice value)
pub enum Tier {
    Unmapped = 0,
    Empirical = 1,
    SpecCodeBound = 2,
    InductiveProved = 3,
    TraceRefined = 4,
    MachineProved = 5,
}

impl Tier {
    pub fn parse_required(s: &str) -> Option<Self> {
        match s {
            "empirical" => Some(Self::Empirical),
            "spec_code_bound" => Some(Self::SpecCodeBound),
            "inductive_proved" => Some(Self::InductiveProved),
            "trace_refined" => Some(Self::TraceRefined),
            "machine_proved" => Some(Self::MachineProved),
            _ => None,
        }
    }

    pub fn parse_any(s: &str) -> Option<Self> {
        match s {
            "unmapped" | "waived" | "stateless" | "gap" => Some(Self::Unmapped),
            other => Self::parse_required(other),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Unmapped => "unmapped",
            Self::Empirical => "empirical",
            Self::SpecCodeBound => "spec_code_bound",
            Self::InductiveProved => "inductive_proved",
            Self::TraceRefined => "trace_refined",
            Self::MachineProved => "machine_proved",
        }
    }

    pub fn all_named() -> [Tier; 5] {
        [
            Tier::Empirical,
            Tier::SpecCodeBound,
            Tier::InductiveProved,
            Tier::TraceRefined,
            Tier::MachineProved,
        ]
    }
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct CompleteSpec {
    pub universe: String,
    pub registry: String,
    pub specs: Option<String>,
    pub receipt: Option<String>,
    pub baseline: Option<String>,
    pub min_tier: Tier,
    pub min_variant_coverage: Option<(f64, String)>,
    pub max_fan_in: Option<usize>,
    pub max_waivers: usize,
    pub max_gaps: usize,
    pub min_trace_rows: usize,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct CompleteEvalResult {
    pub universe_name: String,
    pub universe_digest: String,
    pub universe_size: usize,
    pub covered_count: usize,
    pub waived_count: usize,
    pub gap_count: usize,
    pub tier_counts: BTreeMap<Tier, usize>, // cumulative: count of M entities with tier >= t
    pub entity_tiers: BTreeMap<String, String>, // canonical_id -> tier | "waived" | "gap"
    pub max_observed_fan_in: usize,
    pub gaps: Vec<String>,
}

impl CompleteEvalResult {
    pub fn covered_ratio(&self) -> f64 {
        if self.universe_size == 0 {
            0.0
        } else {
            self.covered_count as f64 / self.universe_size as f64
        }
    }

    pub fn tier_count(&self, tier: Tier) -> usize {
        self.tier_counts.get(&tier).copied().unwrap_or(0)
    }

    pub fn tier_ratio(&self, tier: Tier) -> f64 {
        if self.universe_size == 0 {
            0.0
        } else {
            self.tier_count(tier) as f64 / self.universe_size as f64
        }
    }

    pub fn to_json(&self) -> Json {
        let mut obj = BTreeMap::new();
        obj.insert("universe".into(), Json::Str(self.universe_name.clone()));
        obj.insert("universe_digest".into(), Json::Str(self.universe_digest.clone()));
        obj.insert("universe_size".into(), Json::Num(self.universe_size as f64));
        obj.insert("covered_count".into(), Json::Num(self.covered_count as f64));
        obj.insert("waived_count".into(), Json::Num(self.waived_count as f64));
        obj.insert("gap_count".into(), Json::Num(self.gap_count as f64));
        obj.insert("covered_ratio".into(), Json::Num(self.covered_ratio()));
        obj.insert(
            "max_observed_fan_in".into(),
            Json::Num(self.max_observed_fan_in as f64),
        );

        let mut tiers_map = BTreeMap::new();
        for t in Tier::all_named() {
            tiers_map.insert(t.as_str().to_string(), Json::Num(self.tier_count(t) as f64));
        }
        obj.insert("tier_counts".into(), Json::Obj(tiers_map));

        let mut entity_map = BTreeMap::new();
        for (k, v) in &self.entity_tiers {
            entity_map.insert(k.clone(), Json::Str(v.clone()));
        }
        obj.insert("entity_tiers".into(), Json::Obj(entity_map));
        obj.insert(
            "gaps".into(),
            Json::Arr(self.gaps.iter().cloned().map(Json::Str).collect()),
        );
        Json::Obj(obj)
    }
}

/// Static monotonicity proof for `complete` rules across `extends` / `--against` (Axiom A3).
pub fn check_complete_monotonicity(
    key: &str,
    parent: &CompleteSpec,
    child: &CompleteSpec,
    tag: &str,
) -> Result<(), String> {
    if child.universe != parent.universe {
        return Err(format!(
            "{tag}: complete {key} cannot change universe ({:?} -> {:?})",
            parent.universe, child.universe
        ));
    }
    if child.max_gaps > parent.max_gaps {
        return Err(format!(
            "{tag}: complete {key} loosened max_gaps ({} > {})",
            child.max_gaps, parent.max_gaps
        ));
    }
    if child.max_waivers > parent.max_waivers {
        return Err(format!(
            "{tag}: complete {key} loosened max_waivers ({} > {})",
            child.max_waivers, parent.max_waivers
        ));
    }
    if child.min_tier < parent.min_tier {
        return Err(format!(
            "{tag}: complete {key} lowered min_tier ({} < {})",
            child.min_tier.as_str(),
            parent.min_tier.as_str()
        ));
    }
    if child.min_trace_rows < parent.min_trace_rows {
        return Err(format!(
            "{tag}: complete {key} lowered min_trace_rows ({} < {})",
            child.min_trace_rows, parent.min_trace_rows
        ));
    }
    if let Some(p_fan) = parent.max_fan_in {
        match child.max_fan_in {
            Some(c_fan) if c_fan <= p_fan => {}
            Some(c_fan) => {
                return Err(format!(
                    "{tag}: complete {key} loosened max_fan_in ({c_fan} > {p_fan})"
                ));
            }
            None => {
                return Err(format!(
                    "{tag}: complete {key} dropped inherited max_fan_in {p_fan}"
                ));
            }
        }
    }
    if let Some((p_cov, ref p_raw)) = parent.min_variant_coverage {
        match &child.min_variant_coverage {
            Some((c_cov, c_raw)) => {
                let ok = match (Rat::from_decimal(c_raw), Rat::from_decimal(p_raw)) {
                    (Some(cr), Some(pr)) => cr
                        .cmp_exact(pr)
                        .map(|o| o != std::cmp::Ordering::Less)
                        .unwrap_or(*c_cov >= p_cov),
                    _ => *c_cov >= p_cov,
                };
                if !ok {
                    return Err(format!(
                        "{tag}: complete {key} lowered require_variant_coverage ({c_raw} < {p_raw})"
                    ));
                }
            }
            None => {
                return Err(format!(
                    "{tag}: complete {key} dropped inherited require_variant_coverage >= {p_raw}"
                ));
            }
        }
    }
    if parent.specs.is_some() && child.specs.is_none() {
        return Err(format!("{tag}: complete {key} dropped inherited specs binding"));
    }
    if parent.receipt.is_some() && child.receipt.is_none() {
        return Err(format!(
            "{tag}: complete {key} dropped inherited receipt binding"
        ));
    }
    if parent.baseline.is_some() && child.baseline.is_none() {
        return Err(format!(
            "{tag}: complete {key} dropped inherited baseline binding"
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Comment-stripped executable spec token index
// ---------------------------------------------------------------------------

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Default)]
pub struct SpecTokens {
    pub exact: BTreeSet<String>,
    pub normalized: BTreeSet<String>,
}

pub fn normalize_ident(s: &str) -> String {
    s.chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

pub fn index_spec_text(text: &str, style: LangStyle) -> SpecTokens {
    let toks = lexer::lex_source(text, style);
    let mut exact = BTreeSet::new();
    let mut normalized = BTreeSet::new();
    for t in toks {
        if matches!(t.kind, LexKind::Ident | LexKind::StringLit) {
            let s = t.text.as_ref();
            if !s.is_empty() {
                exact.insert(s.to_string());
                let n = normalize_ident(s);
                if !n.is_empty() {
                    normalized.insert(n);
                }
            }
        }
    }
    SpecTokens { exact, normalized }
}

pub fn build_spec_token_index(
    spec_paths: &[PathBuf],
    source_bytes: &BTreeMap<PathBuf, Vec<u8>>,
    root: &Path,
) -> Result<BTreeMap<String, SpecTokens>, String> {
    let mut index = BTreeMap::new();
    for p in spec_paths {
        let rel = normalize_rel_path(p, root);
        let bytes = source_bytes
            .get(p)
            .ok_or_else(|| format!("missing cached spec file {}", p.display()))?;
        let text = std::str::from_utf8(bytes)
            .map_err(|e| format!("invalid UTF-8 in spec {}: {e}", p.display()))?;
        let style = LangStyle::from_path(p);
        index.insert(rel, index_spec_text(text, style));
    }
    Ok(index)
}

fn token_matches(tokens: &SpecTokens, candidate: &str, min_norm_len: usize) -> bool {
    if tokens.exact.contains(candidate) {
        return true;
    }
    let norm = normalize_ident(candidate);
    norm.len() >= min_norm_len && tokens.normalized.contains(&norm)
}

fn check_executable_spec_binding(
    universe_kind: ExtractorKind,
    key: &EntityKey,
    sig: &EntitySig,
    spec_tokens: &SpecTokens,
    explicit_symbol: Option<&str>,
    min_variant_coverage: Option<f64>,
) -> Result<(), String> {
    if spec_tokens.exact.is_empty() {
        return Err("spec contains zero executable tokens (empty or comment-only)".into());
    }

    if universe_kind == ExtractorKind::Files {
        if let Some(sym) = explicit_symbol {
            if !token_matches(spec_tokens, sym, 3) {
                return Err(format!(
                    "declared symbol {sym:?} not found in executable (comment-stripped) spec tokens"
                ));
            }
        }
        return Ok(());
    }

    let lookup_sym = explicit_symbol.unwrap_or(&key.symbol);
    let short_sym = lookup_sym
        .rsplit(|c| c == '.' || c == ':')
        .find(|s| !s.is_empty())
        .unwrap_or(lookup_sym);
    let symbol_hit = token_matches(spec_tokens, lookup_sym, 3)
        || token_matches(spec_tokens, short_sym, 3);

    if !sig.variants.is_empty() {
        let matched = sig
            .variants
            .iter()
            .filter(|v| token_matches(spec_tokens, v, 2))
            .count();
        let ratio = matched as f64 / sig.variants.len() as f64;
        if let Some(min_cov) = min_variant_coverage {
            if ratio + 1e-12 < min_cov {
                return Err(format!(
                    "executable variant coverage {matched}/{} ({:.2}) < required {:.2} (comment-only claims rejected)",
                    sig.variants.len(),
                    ratio,
                    min_cov
                ));
            }
            if min_cov > 0.0 && matched == 0 {
                return Err(
                    "zero declared variants appear in executable (comment-stripped) spec tokens"
                        .into(),
                );
            }
            return Ok(());
        }
        if !symbol_hit && matched == 0 {
            return Err(format!(
                "neither symbol {:?} nor any of its {} declared variants appear in executable (comment-stripped) spec tokens",
                key.symbol,
                sig.variants.len()
            ));
        }
        return Ok(());
    }

    if !symbol_hit {
        return Err(format!(
            "symbol {:?} does not appear in executable (comment-stripped) spec tokens",
            key.symbol
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Binding ledger (`using <registry>`) parser
// ---------------------------------------------------------------------------

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub enum LedgerStatus {
    Covered {
        spec: Option<String>,
        witness_symbol: Option<String>,
        empirical_evidence: Option<String>,
    },
    Waived,
}

fn normalize_spec_rel(raw: &str, root: &Path) -> String {
    let cleaned = raw.trim().replace('\\', "/");
    let root_str = root.to_string_lossy().replace('\\', "/");
    let stripped = if !root_str.is_empty() {
        if let Some(rest) = cleaned.strip_prefix(&root_str) {
            rest.trim_start_matches('/')
        } else {
            cleaned.as_str()
        }
    } else {
        cleaned.as_str()
    };
    stripped.trim_start_matches("./").to_string()
}

pub fn parse_registry(
    doc: &Json,
    root: &Path,
    universe_kind: ExtractorKind,
) -> Result<BTreeMap<EntityKey, LedgerStatus>, String> {
    let mut map: BTreeMap<EntityKey, LedgerStatus> = BTreeMap::new();

    let mut ingest_entry = |key: EntityKey, obj: &BTreeMap<String, Json>| -> Result<(), String> {
        let status_raw = obj
            .get("status")
            .or_else(|| obj.get("kind"))
            .and_then(Json::as_str)
            .ok_or_else(|| format!("registry entry {} missing string 'status'", key.canonical_id()))?;
        let status_lc = status_raw.to_ascii_lowercase();
        let parsed = match status_lc.as_str() {
            "waived" | "stateless" => {
                let reason = obj
                    .get("reason")
                    .or_else(|| obj.get("note"))
                    .and_then(Json::as_str)
                    .map(str::trim)
                    .unwrap_or("");
                if reason.len() < MIN_WAIVER_REASON_LEN {
                    return Err(format!(
                        "waiver for {} requires 'reason' with length >= {} (got {})",
                        key.canonical_id(),
                        MIN_WAIVER_REASON_LEN,
                        reason.len()
                    ));
                }
                LedgerStatus::Waived
            }
            "modeled"
            | "proved"
            | "covered"
            | "empirical"
            | "spec_code_bound"
            | "inductive_proved"
            | "trace_refined"
            | "machine_proved" => {
                let spec = obj
                    .get("spec")
                    .and_then(Json::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(|s| normalize_spec_rel(s, root));
                let witness_symbol = obj
                    .get("spec_symbol")
                    .or_else(|| obj.get("witness_symbol"))
                    .and_then(Json::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(String::from);
                let empirical_evidence = obj
                    .get("evidence")
                    .or_else(|| obj.get("witness"))
                    .or_else(|| obj.get("test"))
                    .or_else(|| obj.get("claim_id"))
                    .or_else(|| obj.get("note"))
                    .and_then(Json::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(String::from);
                LedgerStatus::Covered {
                    spec,
                    witness_symbol,
                    empirical_evidence,
                }
            }
            other => {
                return Err(format!(
                    "registry entry {} has unknown status {other:?}",
                    key.canonical_id()
                ));
            }
        };

        if map.insert(key.clone(), parsed).is_some() {
            return Err(format!(
                "duplicate registry entry for {}",
                key.canonical_id()
            ));
        }
        Ok(())
    };

    let parse_entry_obj = |obj: &BTreeMap<String, Json>| -> Result<EntityKey, String> {
        if let Some(k) = obj.get("key").and_then(Json::as_str) {
            if let Some((f, s)) = k.split_once("::") {
                return Ok(EntityKey {
                    rel_path: normalize_spec_rel(f, root),
                    symbol: s.trim().to_string(),
                });
            }
            let rel = normalize_spec_rel(k, root);
            return Ok(EntityKey {
                rel_path: rel.clone(),
                symbol: rel,
            });
        }
        let file = obj
            .get("file")
            .or_else(|| obj.get("rel_path"))
            .or_else(|| obj.get("path"))
            .and_then(Json::as_str)
            .ok_or_else(|| "registry entry missing 'file' or 'key'".to_string())?;
        let rel = normalize_spec_rel(file, root);
        let sym = obj
            .get("name")
            .or_else(|| obj.get("symbol"))
            .and_then(Json::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty());
        match sym {
            Some(s) => Ok(EntityKey {
                rel_path: rel,
                symbol: s.to_string(),
            }),
            None if universe_kind == ExtractorKind::Files => Ok(EntityKey {
                rel_path: rel.clone(),
                symbol: rel,
            }),
            None => Err(format!("registry entry for {rel} missing 'name'/'symbol'")),
        }
    };

    match doc {
        Json::Arr(items) => {
            for item in items {
                let obj = item
                    .as_obj()
                    .ok_or_else(|| "registry array elements must be JSON objects".to_string())?;
                let key = parse_entry_obj(obj)?;
                ingest_entry(key, obj)?;
            }
        }
        Json::Obj(top) => {
            if let Some(entries) = top.get("entries").and_then(Json::as_arr) {
                for item in entries {
                    let obj = item
                        .as_obj()
                        .ok_or_else(|| "registry 'entries' elements must be JSON objects".to_string())?;
                    let key = parse_entry_obj(obj)?;
                    ingest_entry(key, obj)?;
                }
            } else if let Some(bindings) = top.get("bindings") {
                match bindings {
                    Json::Arr(items) => {
                        for item in items {
                            let obj = item.as_obj().ok_or_else(|| {
                                "registry 'bindings' elements must be JSON objects".to_string()
                            })?;
                            let key = parse_entry_obj(obj)?;
                            ingest_entry(key, obj)?;
                        }
                    }
                    Json::Obj(bmap) => {
                        for (k, v) in bmap {
                            let obj = v.as_obj().ok_or_else(|| {
                                format!("registry binding {k:?} must be a JSON object")
                            })?;
                            let key = if let Some((f, s)) = k.split_once("::") {
                                EntityKey {
                                    rel_path: normalize_spec_rel(f, root),
                                    symbol: s.trim().to_string(),
                                }
                            } else {
                                let rel = normalize_spec_rel(k, root);
                                EntityKey {
                                    rel_path: rel.clone(),
                                    symbol: rel,
                                }
                            };
                            ingest_entry(key, obj)?;
                        }
                    }
                    _ => return Err("registry 'bindings' must be an array or object".into()),
                }
            } else {
                return Err("registry JSON must contain 'entries' array or 'bindings'".into());
            }
        }
        _ => return Err("registry JSON must be an object or array".into()),
    }

    Ok(map)
}

// ---------------------------------------------------------------------------
// Cross-engine solver receipt parser (Spock, Law, TLA+, Lean)
// ---------------------------------------------------------------------------

#[cfg_attr(test, derive(Debug))]
#[derive(Clone)]
pub struct SpecReceipt {
    pub seen_any: bool,
    pub all_passed: bool,
    pub obligations: u64,
    pub proved: u64,
    pub can_fail: u64,
    pub trace_rows: u64,
    pub trace_failed: bool,
    pub machine_proved: bool,
}

impl Default for SpecReceipt {
    fn default() -> Self {
        Self {
            seen_any: false,
            all_passed: true,
            obligations: 0,
            proved: 0,
            can_fail: 0,
            trace_rows: 0,
            trace_failed: false,
            machine_proved: false,
        }
    }
}

impl SpecReceipt {
    pub fn is_inductive_proved(&self) -> bool {
        self.seen_any
            && self.all_passed
            && self.proved > 0
            && self.proved == self.obligations
            && self.can_fail >= 1
    }

    pub fn is_trace_refined(&self, min_trace_rows: usize) -> bool {
        self.is_inductive_proved()
            && !self.trace_failed
            && self.trace_rows >= min_trace_rows as u64
    }

    pub fn is_machine_proved(&self, min_trace_rows: usize) -> bool {
        self.is_trace_refined(min_trace_rows) && self.machine_proved
    }
}

fn json_u64(v: Option<&Json>) -> Option<u64> {
    match v {
        Some(Json::Int(i)) if *i >= 0 => Some(*i as u64),
        Some(Json::Num(n)) if n.is_finite() && *n >= 0.0 && n.fract() == 0.0 => Some(*n as u64),
        _ => None,
    }
}

fn ingest_receipt_record(
    entry: &mut SpecReceipt,
    obj: &BTreeMap<String, Json>,
) {
    entry.seen_any = true;
    let passed = match obj.get("passed") {
        Some(Json::Bool(b)) => *b,
        _ => false,
    };
    let sorry = json_u64(obj.get("sorry").or_else(|| obj.get("sorry_count"))).unwrap_or(0);
    let axioms = json_u64(obj.get("axioms").or_else(|| obj.get("axiom_count"))).unwrap_or(0);
    if !passed || sorry > 0 || axioms > 0 {
        entry.all_passed = false;
    }

    let engine = obj
        .get("engine")
        .and_then(Json::as_str)
        .unwrap_or("");

    if let Some(ob) = json_u64(obj.get("obligations")) {
        entry.obligations = entry.obligations.saturating_add(ob);
    } else if let Some(thms) = json_u64(obj.get("theorems")) {
        entry.obligations = entry.obligations.saturating_add(thms);
        if passed && sorry == 0 && axioms == 0 && obj.get("proved").is_none() {
            entry.proved = entry.proved.saturating_add(thms);
        }
    }

    if let Some(pr) = json_u64(obj.get("proved")) {
        entry.proved = entry.proved.saturating_add(pr);
    }

    if let Some(cf) = json_u64(obj.get("can_fail")) {
        entry.can_fail = entry.can_fail.saturating_add(cf);
    } else if passed {
        // Real `spock test --json` marks bug/can-fail models with `expected != "ok"`
        if let Some(exp) = obj.get("expected").and_then(Json::as_str) {
            if !exp.is_empty() && exp != "ok" {
                entry.can_fail = entry.can_fail.saturating_add(1);
            }
        } else if engine.eq_ignore_ascii_case("lean") && sorry == 0 && axioms == 0 {
            if json_u64(obj.get("theorems")).unwrap_or(0) > 0 {
                entry.can_fail = entry.can_fail.saturating_add(1);
            }
        }
    }

    if let Some(Json::Bool(false)) = obj.get("trace_passed") {
        entry.trace_failed = true;
    }
    if let Some(rows) = json_u64(obj.get("trace_rows").or_else(|| obj.get("rows"))) {
        if passed && obj.get("trace_passed") != Some(&Json::Bool(false)) {
            entry.trace_rows = entry.trace_rows.saturating_add(rows);
        }
    }

    if obj.get("machine_proved") == Some(&Json::Bool(true)) {
        entry.machine_proved = true;
    } else if let Some(m) = obj.get("machine").and_then(Json::as_obj) {
        let ins = json_u64(m.get("instructions")).unwrap_or(0);
        let paths = json_u64(m.get("paths")).unwrap_or(0);
        if passed && ins > 0 && paths > 0 {
            entry.machine_proved = true;
        }
    }
}

pub fn parse_solver_receipt(
    doc: &Json,
    root: &Path,
) -> Result<BTreeMap<String, SpecReceipt>, String> {
    let top = doc
        .as_obj()
        .ok_or_else(|| "solver receipt must be a JSON object".to_string())?;
    let mut map: BTreeMap<String, SpecReceipt> = BTreeMap::new();

    // 1. `results`: array (real `spock test --json` format or unified list)
    if let Some(results) = top.get("results").and_then(Json::as_arr) {
        for item in results {
            let obj = item
                .as_obj()
                .ok_or_else(|| "receipt 'results' elements must be JSON objects".to_string())?;
            let raw_spec = obj
                .get("spec")
                .or_else(|| obj.get("file"))
                .and_then(Json::as_str)
                .ok_or_else(|| "receipt result missing 'spec'".to_string())?;
            let key = normalize_spec_rel(raw_spec, root);
            let entry = map.entry(key).or_default();
            ingest_receipt_record(entry, obj);
        }
    }

    // 2. `specs`: object map OR array
    if let Some(specs_val) = top.get("specs") {
        match specs_val {
            Json::Obj(smap) => {
                for (k, v) in smap {
                    let obj = v
                        .as_obj()
                        .ok_or_else(|| format!("receipt specs[{k:?}] must be an object"))?;
                    let key = normalize_spec_rel(k, root);
                    let entry = map.entry(key).or_default();
                    ingest_receipt_record(entry, obj);
                }
            }
            Json::Arr(items) => {
                for item in items {
                    let obj = item
                        .as_obj()
                        .ok_or_else(|| "receipt 'specs' array elements must be objects".to_string())?;
                    let raw_spec = obj
                        .get("spec")
                        .or_else(|| obj.get("file"))
                        .and_then(Json::as_str)
                        .ok_or_else(|| "receipt spec record missing 'spec'".to_string())?;
                    let key = normalize_spec_rel(raw_spec, root);
                    let entry = map.entry(key).or_default();
                    ingest_receipt_record(entry, obj);
                }
            }
            _ => return Err("receipt 'specs' must be an object or array".into()),
        }
    }

    // 3. Optional `traces` overlay: `{ "specs/foo.spock": { "passed": true, "rows": 18 } }`
    if let Some(traces_val) = top.get("traces") {
        if let Some(tmap) = traces_val.as_obj() {
            for (k, v) in tmap {
                let obj = v
                    .as_obj()
                    .ok_or_else(|| format!("receipt traces[{k:?}] must be an object"))?;
                let key = normalize_spec_rel(k, root);
                let entry = map.entry(key).or_default();
                let passed = obj.get("passed").and_then(|b| match b {
                    Json::Bool(v) => Some(*v),
                    _ => None,
                });
                if passed == Some(false) {
                    entry.trace_failed = true;
                } else if let Some(rows) =
                    json_u64(obj.get("rows").or_else(|| obj.get("trace_rows")))
                {
                    entry.trace_rows = entry.trace_rows.saturating_add(rows);
                }
            }
        }
    }

    if map.is_empty() {
        return Err("solver receipt contains zero spec records".into());
    }
    Ok(map)
}

// ---------------------------------------------------------------------------
// Baseline tier parser (Axiom A3 per-entity no-downgrade)
// ---------------------------------------------------------------------------

pub fn parse_baseline_tiers(
    doc: &Json,
    rule_name: &str,
) -> Result<BTreeMap<String, Tier>, String> {
    let top = doc
        .as_obj()
        .ok_or_else(|| "completeness baseline must be a JSON object".to_string())?;

    // Accept Law's own `--json` output directly: `completeness.<rule_name>.entity_tiers`
    let tiers_obj = if let Some(comp) = top.get("completeness").and_then(Json::as_obj) {
        let rule_obj = comp
            .get(rule_name)
            .and_then(Json::as_obj)
            .ok_or_else(|| {
                format!("baseline JSON missing completeness.{rule_name}")
            })?;
        rule_obj
            .get("entity_tiers")
            .and_then(Json::as_obj)
            .ok_or_else(|| {
                format!("baseline JSON missing completeness.{rule_name}.entity_tiers")
            })?
    } else if let Some(et) = top.get("entity_tiers").and_then(Json::as_obj) {
        et
    } else if let Some(ents) = top.get("entities").and_then(Json::as_obj) {
        ents
    } else {
        return Err(
            "baseline JSON must contain 'entity_tiers', 'entities', or 'completeness.<rule>.entity_tiers'"
                .into(),
        );
    };

    let mut out = BTreeMap::new();
    for (k, v) in tiers_obj {
        let tier_str = match v {
            Json::Str(s) => s.as_str(),
            Json::Obj(m) => m
                .get("tier")
                .or_else(|| m.get("status"))
                .and_then(Json::as_str)
                .ok_or_else(|| format!("baseline entity {k:?} missing 'tier' string"))?,
            _ => return Err(format!("baseline entity {k:?} has invalid tier value")),
        };
        let tier = Tier::parse_any(tier_str)
            .ok_or_else(|| format!("baseline entity {k:?} has unknown tier {tier_str:?}"))?;
        out.insert(k.clone(), tier);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Core Completeness Evaluation Engine
// ---------------------------------------------------------------------------

pub fn evaluate_complete(
    rule_name: &str,
    spec: &CompleteSpec,
    universe: &ExtractedUniverse,
    registry: &BTreeMap<EntityKey, LedgerStatus>,
    spec_tokens: Option<&BTreeMap<String, SpecTokens>>,
    receipts: Option<&BTreeMap<String, SpecReceipt>>,
    baseline_tiers: Option<&BTreeMap<String, Tier>>,
) -> Result<CompleteEvalResult, String> {
    if universe.entities.is_empty() {
        return Err(format!(
            "complete {rule_name}: universe {} is empty (Axiom A1)",
            universe.name
        ));
    }

    let mut covered_count = 0usize;
    let mut waived_count = 0usize;
    let mut gaps: Vec<String> = Vec::new();
    let mut tier_counts: BTreeMap<Tier, usize> = BTreeMap::new();
    for t in Tier::all_named() {
        tier_counts.insert(t, 0);
    }
    let mut entity_tiers: BTreeMap<String, String> = BTreeMap::new();
    let mut fan_in: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for (key, sig) in &universe.entities {
        let cid = key.canonical_id();
        match registry.get(key) {
            None => {
                gaps.push(cid.clone());
                entity_tiers.insert(cid, "gap".into());
            }
            Some(LedgerStatus::Waived) => {
                waived_count += 1;
                entity_tiers.insert(cid, "waived".into());
            }
            Some(LedgerStatus::Covered {
                spec: spec_path_opt,
                witness_symbol,
                empirical_evidence,
            }) => {
                // Compute actual verified tier from real artifacts — never trust self-labels
                let mut achieved = Tier::Unmapped;
                let mut fail_reason: Option<String> = None;

                if empirical_evidence.is_some() || spec_path_opt.is_some() {
                    achieved = Tier::Empirical;
                } else {
                    fail_reason = Some("entry has neither spec nor empirical evidence".into());
                }

                if let Some(sp) = spec_path_opt {
                    fan_in.entry(sp.clone()).or_default().push(cid.clone());
                    if let Some(st_index) = spec_tokens {
                        match st_index.get(sp) {
                            None => {
                                fail_reason = Some(format!(
                                    "spec {sp:?} not found in declared specs source set"
                                ));
                            }
                            Some(tokens) => {
                                let min_vc = spec.min_variant_coverage.as_ref().map(|(v, _)| *v);
                                match check_executable_spec_binding(
                                    universe.kind,
                                    key,
                                    sig,
                                    tokens,
                                    witness_symbol.as_deref(),
                                    min_vc,
                                ) {
                                    Ok(()) => {
                                        achieved = Tier::SpecCodeBound;
                                        if let Some(rc_map) = receipts {
                                            match rc_map.get(sp) {
                                                None => {
                                                    fail_reason = Some(format!(
                                                        "spec {sp:?} missing from solver receipt"
                                                    ));
                                                }
                                                Some(rc) => {
                                                    if rc.is_machine_proved(spec.min_trace_rows) {
                                                        achieved = Tier::MachineProved;
                                                    } else if rc
                                                        .is_trace_refined(spec.min_trace_rows)
                                                    {
                                                        achieved = Tier::TraceRefined;
                                                    } else if rc.is_inductive_proved() {
                                                        achieved = Tier::InductiveProved;
                                                    } else {
                                                        fail_reason = Some(format!(
                                                            "receipt for {sp:?} failed inductive proof check (passed={}, proved={}/{}, can_fail={})",
                                                            rc.all_passed,
                                                            rc.proved,
                                                            rc.obligations,
                                                            rc.can_fail
                                                        ));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    Err(reason) => {
                                        fail_reason = Some(format!("spec {sp:?}: {reason}"));
                                    }
                                }
                            }
                        }
                    }
                } else if spec.min_tier >= Tier::SpecCodeBound {
                    fail_reason = Some("entry missing 'spec' field required for min_tier".into());
                }

                if achieved < spec.min_tier {
                    let detail = fail_reason.unwrap_or_else(|| {
                        if let (Some(sp), Some(rc_map)) = (spec_path_opt, receipts) {
                            if let Some(rc) = rc_map.get(sp) {
                                format!(
                                    "spec {sp:?} reached {} (trace_rows={}, machine_proved={})",
                                    achieved.as_str(),
                                    rc.trace_rows,
                                    rc.machine_proved
                                )
                            } else {
                                format!("reached {}", achieved.as_str())
                            }
                        } else {
                            format!("reached {}", achieved.as_str())
                        }
                    });
                    return Err(format!(
                        "complete {rule_name}: entity {cid} achieved tier {} < required min_tier {} ({detail})",
                        achieved.as_str(),
                        spec.min_tier.as_str()
                    ));
                }

                covered_count += 1;
                for t in Tier::all_named() {
                    if achieved >= t {
                        *tier_counts.get_mut(&t).unwrap() += 1;
                    }
                }
                entity_tiers.insert(cid, achieved.as_str().to_string());
            }
        }
    }

    // Fan-in anti-umbrella check (Axiom A2)
    let mut max_observed_fan_in = 0usize;
    for (sp, entities) in &fan_in {
        if entities.len() > max_observed_fan_in {
            max_observed_fan_in = entities.len();
        }
        if let Some(limit) = spec.max_fan_in {
            if entities.len() > limit {
                return Err(format!(
                    "complete {rule_name}: umbrella spec {sp:?} binds {} entities > max_fan_in {limit} ({:?})",
                    entities.len(),
                    entities
                ));
            }
        }
    }

    // Partition bounds
    if waived_count > spec.max_waivers {
        return Err(format!(
            "complete {rule_name}: waived count {waived_count} exceeds max_waivers {}",
            spec.max_waivers
        ));
    }
    if gaps.len() > spec.max_gaps {
        let preview: Vec<&str> = gaps.iter().take(8).map(String::as_str).collect();
        return Err(format!(
            "complete {rule_name}: {} unmapped gap(s) exceed max_gaps {} (e.g. {:?})",
            gaps.len(),
            spec.max_gaps,
            preview
        ));
    }

    // Axiom A3: per-entity no-downgrade against baseline tiers (if provided)
    if let Some(base) = baseline_tiers {
        for (cid, &prev_tier) in base {
            if prev_tier == Tier::Unmapped {
                continue;
            }
            if let Some(cur_str) = entity_tiers.get(cid) {
                let cur_tier = Tier::parse_any(cur_str).unwrap_or(Tier::Unmapped);
                if cur_tier < prev_tier {
                    return Err(format!(
                        "complete {rule_name}: per-entity monotonic downgrade on {cid} ({} -> {cur_str})",
                        prev_tier.as_str()
                    ));
                }
            }
        }
    }

    debug_assert_eq!(
        covered_count + waived_count + gaps.len(),
        universe.entities.len()
    );

    Ok(CompleteEvalResult {
        universe_name: universe.name.clone(),
        universe_digest: universe.digest.clone(),
        universe_size: universe.entities.len(),
        covered_count,
        waived_count,
        gap_count: gaps.len(),
        tier_counts,
        entity_tiers,
        max_observed_fan_in,
        gaps,
    })
}

// ---------------------------------------------------------------------------
// Axiom A4: Automatic Anti-Vacuity Controls (Static Synthetic Leak + Live Drop)
// ---------------------------------------------------------------------------

/// Runs static synthetic anti-vacuity falsifications for every `complete` rule:
/// 1. Inject `max_gaps + 1` unmapped entities -> must fail.
/// 2. If `min_tier >= SpecCodeBound`, inject a comment-only fake witness -> must fail.
/// 3. If `min_tier >= InductiveProved`, inject a `proved = 0` receipt -> must fail.
/// 4. If `max_fan_in` is set, inject `max_fan_in + 1` entities onto one spec -> must fail.
pub fn run_static_self_test(rule_name: &str, spec: &CompleteSpec) -> Result<(), String> {
    // 1. Unmapped leak exceeds max_gaps
    let mut leak_entities = BTreeMap::new();
    for idx in 0..=spec.max_gaps {
        leak_entities.insert(
            EntityKey {
                rel_path: format!("__law_synthetic__/leak_{idx}.rs"),
                symbol: format!("SyntheticLeak{idx}"),
            },
            EntitySig {
                kind: "rust_enum".into(),
                line: 1,
                variants: vec!["Alpha".into(), "Beta".into()],
            },
        );
    }
    let leak_u = ExtractedUniverse::from_entities(
        spec.universe.clone(),
        ExtractorKind::RustStateMachines,
        leak_entities,
    );
    let empty_reg = BTreeMap::new();
    let empty_specs = BTreeMap::new();
    let empty_rc = BTreeMap::new();
    if evaluate_complete(
        rule_name,
        spec,
        &leak_u,
        &empty_reg,
        spec.specs.as_ref().map(|_| &empty_specs),
        spec.receipt.as_ref().map(|_| &empty_rc),
        None,
    )
    .is_ok()
    {
        return Err(format!(
            "complete {rule_name}: static anti-vacuity leak test unexpectedly passed"
        ));
    }

    // 2. Comment-only fake witness must fail when min_tier >= SpecCodeBound
    if spec.min_tier >= Tier::SpecCodeBound {
        let key = EntityKey {
            rel_path: "__law_synthetic__/comment_only.rs".into(),
            symbol: "SyntheticCommentOnly".into(),
        };
        let mut ents = BTreeMap::new();
        ents.insert(
            key.clone(),
            EntitySig {
                kind: "rust_enum".into(),
                line: 1,
                variants: vec!["Alpha".into(), "Beta".into(), "Gamma".into()],
            },
        );
        let syn_u = ExtractedUniverse::from_entities(
            spec.universe.clone(),
            ExtractorKind::RustStateMachines,
            ents,
        );
        let mut reg = BTreeMap::new();
        reg.insert(
            key,
            LedgerStatus::Covered {
                spec: Some("specs/syn_comment_only.spock".into()),
                witness_symbol: None,
                empirical_evidence: Some("synthetic".into()),
            },
        );
        let mut st = BTreeMap::new();
        st.insert(
            "specs/syn_comment_only.spock".into(),
            index_spec_text(
                "// SyntheticCommentOnly Alpha Beta Gamma\nstruct Unrelated { x: Int }\n",
                LangStyle::CStyle,
            ),
        );
        let mut rc = BTreeMap::new();
        rc.insert(
            "specs/syn_comment_only.spock".into(),
            SpecReceipt {
                seen_any: true,
                all_passed: true,
                obligations: 10,
                proved: 10,
                can_fail: 1,
                trace_rows: spec.min_trace_rows.max(1) as u64,
                trace_failed: false,
                machine_proved: true,
            },
        );
        if evaluate_complete(rule_name, spec, &syn_u, &reg, Some(&st), Some(&rc), None).is_ok() {
            return Err(format!(
                "complete {rule_name}: static comment-only anti-vacuity test unexpectedly passed"
            ));
        }
    }

    // 3. Zero-proved receipt must fail when min_tier >= InductiveProved
    if spec.min_tier >= Tier::InductiveProved {
        let key = EntityKey {
            rel_path: "__law_synthetic__/unproved.rs".into(),
            symbol: "SyntheticUnproved".into(),
        };
        let mut ents = BTreeMap::new();
        ents.insert(
            key.clone(),
            EntitySig {
                kind: "rust_enum".into(),
                line: 1,
                variants: vec!["Alpha".into(), "Beta".into()],
            },
        );
        let syn_u = ExtractedUniverse::from_entities(
            spec.universe.clone(),
            ExtractorKind::RustStateMachines,
            ents,
        );
        let mut reg = BTreeMap::new();
        reg.insert(
            key,
            LedgerStatus::Covered {
                spec: Some("specs/syn_unproved.spock".into()),
                witness_symbol: None,
                empirical_evidence: Some("synthetic".into()),
            },
        );
        let mut st = BTreeMap::new();
        st.insert(
            "specs/syn_unproved.spock".into(),
            index_spec_text(
                "type SyntheticUnproved = | Alpha | Beta;\n",
                LangStyle::CStyle,
            ),
        );
        let mut rc = BTreeMap::new();
        rc.insert(
            "specs/syn_unproved.spock".into(),
            SpecReceipt {
                seen_any: true,
                all_passed: true,
                obligations: 10,
                proved: 0,
                can_fail: 1,
                trace_rows: spec.min_trace_rows.max(1) as u64,
                trace_failed: false,
                machine_proved: true,
            },
        );
        if evaluate_complete(rule_name, spec, &syn_u, &reg, Some(&st), Some(&rc), None).is_ok() {
            return Err(format!(
                "complete {rule_name}: static zero-proved receipt anti-vacuity test unexpectedly passed"
            ));
        }
    }

    // 4. Fan-in umbrella overflow must fail when max_fan_in is configured
    if let Some(limit) = spec.max_fan_in {
        let mut ents = BTreeMap::new();
        let mut reg = BTreeMap::new();
        let mut spec_code = String::new();
        for idx in 0..=limit {
            let sym = format!("SyntheticUmbrella{idx}");
            let key = EntityKey {
                rel_path: format!("__law_synthetic__/umbrella_{idx}.rs"),
                symbol: sym.clone(),
            };
            ents.insert(
                key.clone(),
                EntitySig {
                    kind: "rust_enum".into(),
                    line: 1,
                    variants: vec!["Alpha".into(), "Beta".into()],
                },
            );
            reg.insert(
                key,
                LedgerStatus::Covered {
                    spec: Some("specs/syn_umbrella.spock".into()),
                    witness_symbol: None,
                    empirical_evidence: Some("synthetic".into()),
                },
            );
            spec_code.push_str(&format!("type {sym} = | Alpha | Beta;\n"));
        }
        let syn_u = ExtractedUniverse::from_entities(
            spec.universe.clone(),
            ExtractorKind::RustStateMachines,
            ents,
        );
        let mut st = BTreeMap::new();
        st.insert(
            "specs/syn_umbrella.spock".into(),
            index_spec_text(&spec_code, LangStyle::CStyle),
        );
        let mut rc = BTreeMap::new();
        rc.insert(
            "specs/syn_umbrella.spock".into(),
            SpecReceipt {
                seen_any: true,
                all_passed: true,
                obligations: 10,
                proved: 10,
                can_fail: 1,
                trace_rows: spec.min_trace_rows.max(1) as u64,
                trace_failed: false,
                machine_proved: true,
            },
        );
        if evaluate_complete(rule_name, spec, &syn_u, &reg, Some(&st), Some(&rc), None).is_ok() {
            return Err(format!(
                "complete {rule_name}: static fan-in anti-vacuity test unexpectedly passed"
            ));
        }
    }

    Ok(())
}

/// Runs live-drop anti-vacuity falsification on real workspace data (Axiom A4):
/// Drops/corrupts a real binding from `M` (or sets one receipt's `proved = 0`)
/// and asserts live evaluation fails.
pub fn run_live_drop_falsification(
    rule_name: &str,
    spec: &CompleteSpec,
    universe: &ExtractedUniverse,
    registry: &BTreeMap<EntityKey, LedgerStatus>,
    spec_tokens: Option<&BTreeMap<String, SpecTokens>>,
    receipts: Option<&BTreeMap<String, SpecReceipt>>,
    baseline_tiers: Option<&BTreeMap<String, Tier>>,
    live_res: &CompleteEvalResult,
) -> Result<(), String> {
    // Find a real covered entity in M
    let first_covered: Option<(&EntityKey, Option<&String>)> = universe
        .entities
        .keys()
        .find_map(|k| match registry.get(k) {
            Some(LedgerStatus::Covered { spec: sp, .. }) => Some((k, sp.as_ref())),
            _ => None,
        });

    if let Some((key, sp_opt)) = first_covered {
        // Mutation 1: If receipts are active and min_tier >= InductiveProved, set proved = 0 on one real spec
        if spec.min_tier >= Tier::InductiveProved {
            if let (Some(sp), Some(rc_map)) = (sp_opt, receipts) {
                let mut bad_rc = rc_map.clone();
                if let Some(r) = bad_rc.get_mut(sp) {
                    r.proved = 0;
                }
                if evaluate_complete(
                    rule_name,
                    spec,
                    universe,
                    registry,
                    spec_tokens,
                    Some(&bad_rc),
                    baseline_tiers,
                )
                .is_ok()
                {
                    return Err(format!(
                        "complete_reject_live {rule_name} failed: setting proved=0 on {sp:?} still passed"
                    ));
                }
                return Ok(());
            }
        }

        // Mutation 2: If specs are active and min_tier >= SpecCodeBound, strip executable tokens from one real spec
        if spec.min_tier >= Tier::SpecCodeBound {
            if let (Some(sp), Some(st_map)) = (sp_opt, spec_tokens) {
                let mut bad_st = st_map.clone();
                bad_st.insert(sp.clone(), SpecTokens::default());
                if evaluate_complete(
                    rule_name,
                    spec,
                    universe,
                    registry,
                    Some(&bad_st),
                    receipts,
                    baseline_tiers,
                )
                .is_ok()
                {
                    return Err(format!(
                        "complete_reject_live {rule_name} failed: stripping executable tokens on {sp:?} still passed"
                    ));
                }
                return Ok(());
            }
        }

        // Mutation 3: Drop real binding(s) or invalidate evidence
        let mut bad_reg = registry.clone();
        if live_res.gap_count == spec.max_gaps {
            bad_reg.remove(key);
        } else {
            bad_reg.insert(
                key.clone(),
                LedgerStatus::Covered {
                    spec: None,
                    witness_symbol: None,
                    empirical_evidence: None,
                },
            );
        }
        if evaluate_complete(
            rule_name,
            spec,
            universe,
            &bad_reg,
            spec_tokens,
            receipts,
            baseline_tiers,
        )
        .is_ok()
        {
            return Err(format!(
                "complete_reject_live {rule_name} failed: dropping binding {} still passed",
                key.canonical_id()
            ));
        }
        return Ok(());
    }

    // Fallback when M is empty (all items waived or within max_gaps): inject gaps past max_gaps
    let needed = spec.max_gaps.saturating_sub(live_res.gap_count) + 1;
    let mut bad_u = universe.clone();
    for idx in 0..needed {
        bad_u.entities.insert(
            EntityKey {
                rel_path: format!("__law_live_drop__/leak_{idx}.rs"),
                symbol: format!("LiveDropLeak{idx}"),
            },
            EntitySig {
                kind: "rust_enum".into(),
                line: 1,
                variants: vec!["A".into(), "B".into()],
            },
        );
    }
    if evaluate_complete(
        rule_name,
        spec,
        &bad_u,
        registry,
        spec_tokens,
        receipts,
        baseline_tiers,
    )
    .is_ok()
    {
        return Err(format!(
            "complete_reject_live {rule_name} failed: injecting {needed} unmapped entities still passed"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json;

    #[test]
    fn rejects_comment_only_spec_and_umbrella_fan_in_and_tier_downgrade() {
        let mut ents = BTreeMap::new();
        let k1 = EntityKey {
            rel_path: "src/a.rs".into(),
            symbol: "LeaseState".into(),
        };
        ents.insert(
            k1.clone(),
            EntitySig {
                kind: "rust_enum".into(),
                line: 10,
                variants: vec!["Idle".into(), "Active".into(), "Revoked".into()],
            },
        );
        let u = ExtractedUniverse::from_entities(
            "rust_sms".into(),
            ExtractorKind::RustStateMachines,
            ents,
        );

        let reg_doc = json::parse_strict(
            r#"{"entries":[{"file":"src/a.rs","name":"LeaseState","status":"modeled","spec":"specs/lease.spock"}]}"#,
        )
        .unwrap();
        let reg = parse_registry(&reg_doc, Path::new("/repo"), ExtractorKind::RustStateMachines).unwrap();

        let rc_doc = json::parse_strict(
            r#"{
                "results": [
                    {"spec": "specs/lease.spock", "model": "inductive", "passed": true, "expected": "ok", "obligations": 12, "proved": 12, "trace_rows": 20},
                    {"spec": "specs/lease.spock", "model": "bug_guard", "passed": true, "expected": "invariant(State::safe)"}
                ]
            }"#,
        )
        .unwrap();
        let rc = parse_solver_receipt(&rc_doc, Path::new("/repo")).unwrap();

        let cspec = CompleteSpec {
            universe: "rust_sms".into(),
            registry: "reg".into(),
            specs: Some("specs".into()),
            receipt: Some("rc".into()),
            baseline: None,
            min_tier: Tier::InductiveProved,
            min_variant_coverage: Some((0.5, "0.5".into())),
            max_fan_in: Some(2),
            max_waivers: 0,
            max_gaps: 0,
            min_trace_rows: 1,
        };

        // 1. Comment-only spec MUST fail
        let mut comment_only_specs = BTreeMap::new();
        comment_only_specs.insert(
            "specs/lease.spock".into(),
            index_spec_text(
                "// LeaseState: Idle Active Revoked\nstruct Other { x: Int }\n",
                LangStyle::CStyle,
            ),
        );
        let err = evaluate_complete(
            "closure",
            &cspec,
            &u,
            &reg,
            Some(&comment_only_specs),
            Some(&rc),
            None,
        )
        .unwrap_err();
        assert!(err.contains("variant coverage"), "{err}");

        // 2. Real executable spec passes at TraceRefined
        let mut real_specs = BTreeMap::new();
        real_specs.insert(
            "specs/lease.spock".into(),
            index_spec_text(
                "type LeaseState = | Idle | Active | Revoked;\n",
                LangStyle::CStyle,
            ),
        );
        let ok = evaluate_complete(
            "closure",
            &cspec,
            &u,
            &reg,
            Some(&real_specs),
            Some(&rc),
            None,
        )
        .unwrap();
        assert_eq!(ok.covered_count, 1);
        assert_eq!(ok.tier_count(Tier::TraceRefined), 1);
        assert_eq!(ok.tier_count(Tier::InductiveProved), 1);

        // 3. Per-entity downgrade from MachineProved -> TraceRefined MUST fail
        let mut base = BTreeMap::new();
        base.insert("src/a.rs::LeaseState".into(), Tier::MachineProved);
        let err2 = evaluate_complete(
            "closure",
            &cspec,
            &u,
            &reg,
            Some(&real_specs),
            Some(&rc),
            Some(&base),
        )
        .unwrap_err();
        assert!(err2.contains("monotonic downgrade"), "{err2}");
    }

    fn make_tmp_workspace(tag: &str) -> std::path::PathBuf {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("law_complete_{tag}_{nanos}"));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn end_to_end_contract_completeness_probes_monotonicity_and_ratchet() {
        let tmp = make_tmp_workspace("e2e");
        let repo = tmp.join("repo");
        let arts = tmp.join("arts");
        std::fs::create_dir_all(repo.join("src")).unwrap();
        std::fs::create_dir_all(repo.join("ui")).unwrap();
        std::fs::create_dir_all(repo.join("specs")).unwrap();
        std::fs::create_dir_all(repo.join("docs")).unwrap();
        std::fs::create_dir_all(&arts).unwrap();

        // Rust source with 2 enums (1 modeled, 1 waived) + 1 stateful struct (modeled)
        std::fs::write(
            repo.join("src/lease.rs"),
            r#"
pub enum LeaseState {
    Idle,
    Acquired,
    Revoked,
}

pub enum UiThemeMode {
    Light,
    Dark,
}

pub struct LeaseLedger {
    active: usize,
}

impl LeaseLedger {
    pub fn acquire(&mut self) {
        self.active += 1;
    }
}
"#,
        )
        .unwrap();

        // TypeScript source with string-literal union
        std::fs::write(
            repo.join("ui/status.ts"),
            r#"export type JobStatus = "queued" | "running" | "done";"#,
        )
        .unwrap();

        // Executable Spock specs (real tokens, NOT comments)
        std::fs::write(
            repo.join("specs/lease.spock"),
            r#"
// Lease specification
type LeaseState = | Idle | Acquired | Revoked;
struct LeaseLedger {
    active: Int,
}
"#,
        )
        .unwrap();

        std::fs::write(
            repo.join("specs/job.spock"),
            r#"
type JobStatus = | queued | running | done;
"#,
        )
        .unwrap();

        // Freshness: write registry and solver receipt AFTER sources/specs
        std::fs::write(
            repo.join("docs/registry.json"),
            r#"{
  "entries": [
    {
      "file": "src/lease.rs",
      "name": "LeaseState",
      "status": "modeled",
      "spec": "specs/lease.spock"
    },
    {
      "file": "src/lease.rs",
      "name": "LeaseLedger",
      "status": "modeled",
      "spec": "specs/lease.spock"
    },
    {
      "file": "src/lease.rs",
      "name": "UiThemeMode",
      "status": "stateless",
      "reason": "Pure static display theme selection enum with no state transitions."
    },
    {
      "file": "ui/status.ts",
      "name": "JobStatus",
      "status": "modeled",
      "spec": "specs/job.spock"
    }
  ]
}"#,
        )
        .unwrap();

        std::fs::write(
            repo.join("docs/file-registry.json"),
            r#"{
  "entries": [
    { "file": "src/lease.rs", "status": "modeled", "spec": "specs/lease.spock" },
    { "file": "ui/status.ts", "status": "modeled", "spec": "specs/job.spock" }
  ]
}"#,
        )
        .unwrap();

        // Real `spock test --json` shaped receipt + traces overlay
        std::fs::write(
            arts.join("spock-report.json"),
            r#"{
  "version": 1,
  "passed": 4,
  "failed": 0,
  "results": [
    {
      "spec": "specs/lease.spock",
      "model": "inductive",
      "passed": true,
      "expected": "ok",
      "obligations": 42,
      "proved": 42
    },
    {
      "spec": "specs/lease.spock",
      "model": "bug_missing_guard",
      "passed": true,
      "expected": "invariant(State::safe)"
    },
    {
      "spec": "specs/job.spock",
      "model": "inductive",
      "passed": true,
      "expected": "ok",
      "obligations": 18,
      "proved": 18
    },
    {
      "spec": "specs/job.spock",
      "model": "bug_skip_running",
      "passed": true,
      "expected": "invariant(State::valid)"
    }
  ],
  "traces": {
    "specs/lease.spock": { "passed": true, "rows": 24 }
  }
}"#,
        )
        .unwrap();

        let v1_law = repo.join("specs/completeness_v1.law");
        std::fs::write(
            &v1_law,
            r#"law MahiCompletenessV1
abi contract

sources prod_rs = "src/**/*.rs"
sources prod_ts = "ui/**/*.ts"
sources specs   = "specs/**/*.spock"

universe rust_sms = extract rust_state_machines from prod_rs
universe ts_sms   = extract ts_state_machines   from prod_ts
universe prod_all = extract files               from prod_rs | prod_ts

json registry      = "docs/registry.json"          fresh_after prod_rs, prod_ts
json file_registry = "docs/file-registry.json"     fresh_after prod_rs, prod_ts
json spock_rc      = "@artifacts/spock-report.json" fresh_after specs

complete rust_sm_closure on rust_sms
    using registry
    specs specs
    receipt spock_rc
    min_tier inductive_proved
    require_variant_coverage >= 0.5
    max_fan_in 3
    max_waivers 2
    max_gaps 1

complete ts_sm_closure on ts_sms
    using registry
    specs specs
    receipt spock_rc
    min_tier inductive_proved
    require_variant_coverage >= 1.0
    max_fan_in 2
    max_waivers 0
    max_gaps 0

complete file_closure on prod_all
    using file_registry
    specs specs
    receipt spock_rc
    min_tier inductive_proved
    max_waivers 0
    max_gaps 0

ratchet trace_refinement = tier_ratio(rust_sms, "trace_refined") >= 0.35
reject  trace_refinement: tier_ratio(rust_sms, "trace_refined") = 0.0

ratchet file_coverage = covered_ratio(prod_all) >= 0.60
reject  file_coverage: covered_ratio(prod_all) = 0.0

measure rust_size = universe_size(rust_sms) >= 3 and covered_count(rust_sms) >= 2 and gap_count(rust_sms) == 0 and waived_count(rust_sms) <= 1 and tier_count(rust_sms, "trace_refined") >= 2
reject  rust_size: universe_size(rust_sms) = 0, covered_count(rust_sms) = 0, gap_count(rust_sms) = 3, waived_count(rust_sms) = 2, tier_count(rust_sms, "trace_refined") = 0
"#,
        )
        .unwrap();

        // 1. Verify v1 live -> MUST PASS using pure-Rust fast_smt (no Z3 needed!)
        let res = crate::contract::verify(&v1_law, Some(&repo), Some(&arts), None, true).unwrap();
        let obj = res.as_obj().unwrap();
        assert_eq!(
            obj.get("solver").and_then(Json::as_str),
            Some("law-exact-rational-v1")
        );
        let comp = obj.get("completeness").and_then(Json::as_obj).unwrap();
        let rust_c = comp.get("rust_sm_closure").and_then(Json::as_obj).unwrap();
        assert_eq!(rust_c.get("universe_size"), Some(&Json::Num(3.0)));
        assert_eq!(rust_c.get("covered_count"), Some(&Json::Num(2.0)));
        assert_eq!(rust_c.get("waived_count"), Some(&Json::Num(1.0)));
        assert_eq!(rust_c.get("gap_count"), Some(&Json::Num(0.0)));

        // Save v1 JSON report as a baseline ledger for Axiom A3 per-entity no-downgrade testing
        std::fs::write(arts.join("baseline-v1.json"), res.to_json_string()).unwrap();

        // 2. Test `law ratchet` auto-tightens complete max_gaps/max_waivers AND tier_ratio/covered_ratio
        let v2_law = repo.join("specs/completeness_v2.law");
        let rrep = crate::ratchet::run(&v1_law, &v2_law, None, Some(&repo), Some(&arts), false)
            .unwrap();
        assert_eq!(rrep.next_name, "MahiCompletenessV2");
        let v2_src = std::fs::read_to_string(&v2_law).unwrap();
        assert!(v2_src.contains("max_waivers 1"), "{v2_src}");
        assert!(v2_src.contains("max_gaps 0"), "{v2_src}");
        assert!(v2_src.contains("covered_ratio(prod_all) >= 1"), "{v2_src}");

        // 3. Test `law brief` includes COMPLETENESS OBLIGATIONS
        let brief = crate::contract::format_brief(&v1_law, Some(&repo), Some(&arts)).unwrap();
        assert!(brief.contains("COMPLETENESS OBLIGATIONS"), "{brief}");
        assert!(brief.contains("LIVE STATUS: PASS"), "{brief}");

        // 4. Anti-tampering monotonicity: loosening max_gaps, max_fan_in, min_tier, or require_variant_coverage MUST FAIL
        let bad_loose = repo.join("specs/bad_loose.law");
        std::fs::write(
            &bad_loose,
            r#"law BadLoose
abi contract
extends completeness_v1.law

complete rust_sm_closure on rust_sms
    max_gaps 2
"#,
        )
        .unwrap();
        let err = crate::contract::verify(&bad_loose, None, None, None, false).unwrap_err();
        assert!(err.contains("loosened max_gaps"), "{err}");

        let bad_tier = repo.join("specs/bad_tier.law");
        std::fs::write(
            &bad_tier,
            r#"law BadTier
abi contract
extends completeness_v1.law

complete rust_sm_closure on rust_sms
    min_tier spec_code_bound
"#,
        )
        .unwrap();
        let err = crate::contract::verify(&bad_tier, None, None, None, false).unwrap_err();
        assert!(err.contains("lowered min_tier"), "{err}");

        let bad_fan = repo.join("specs/bad_fan.law");
        std::fs::write(
            &bad_fan,
            r#"law BadFan
abi contract
extends completeness_v1.law

complete rust_sm_closure on rust_sms
    max_fan_in 10
"#,
        )
        .unwrap();
        let err = crate::contract::verify(&bad_fan, None, None, None, false).unwrap_err();
        assert!(err.contains("loosened max_fan_in"), "{err}");

        let bad_vc = repo.join("specs/bad_vc.law");
        std::fs::write(
            &bad_vc,
            r#"law BadVc
abi contract
extends completeness_v1.law

complete rust_sm_closure on rust_sms
    require_variant_coverage >= 0.25
"#,
        )
        .unwrap();
        let err = crate::contract::verify(&bad_vc, None, None, None, false).unwrap_err();
        assert!(err.contains("lowered require_variant_coverage"), "{err}");

        // 5. Per-entity no-downgrade via baseline JSON: moving LeaseState from proved -> waived MUST FAIL
        std::fs::write(
            repo.join("docs/registry_downgraded.json"),
            r#"{
  "entries": [
    {
      "file": "src/lease.rs",
      "name": "LeaseState",
      "status": "waived",
      "reason": "Attempting to downgrade a previously proved state machine to waived."
    },
    {
      "file": "src/lease.rs",
      "name": "LeaseLedger",
      "status": "modeled",
      "spec": "specs/lease.spock"
    },
    {
      "file": "src/lease.rs",
      "name": "UiThemeMode",
      "status": "stateless",
      "reason": "Pure static display theme selection enum with no state transitions."
    }
  ]
}"#,
        )
        .unwrap();
        let bl_law = repo.join("specs/with_baseline.law");
        std::fs::write(
            &bl_law,
            r#"law WithBaseline
abi contract

sources prod_rs = "src/**/*.rs"
sources specs   = "specs/**/*.spock"
universe rust_sms = extract rust_state_machines from prod_rs
json reg_bad = "docs/registry_downgraded.json"
json spock_rc = "@artifacts/spock-report.json"
json prev_rep = "@artifacts/baseline-v1.json"

complete rust_sm_closure on rust_sms
    using reg_bad
    specs specs
    receipt spock_rc
    baseline prev_rep
    min_tier inductive_proved
    max_waivers 2
    max_gaps 0
"#,
        )
        .unwrap();
        let err = crate::contract::verify(&bl_law, Some(&repo), Some(&arts), None, false).unwrap_err();
        assert!(err.contains("per-entity monotonic downgrade"), "{err}");

        // 6. Short waiver reason (< 12 chars) MUST FAIL
        std::fs::write(
            repo.join("docs/registry_short_waiver.json"),
            r#"{
  "entries": [
    { "file": "src/lease.rs", "name": "LeaseState", "status": "modeled", "spec": "specs/lease.spock" },
    { "file": "src/lease.rs", "name": "LeaseLedger", "status": "modeled", "spec": "specs/lease.spock" },
    { "file": "src/lease.rs", "name": "UiThemeMode", "status": "waived", "reason": "skip" }
  ]
}"#,
        )
        .unwrap();
        let short_w = repo.join("specs/short_waiver.law");
        std::fs::write(
            &short_w,
            r#"law ShortWaiver
abi contract
sources prod_rs = "src/**/*.rs"
sources specs = "specs/**/*.spock"
universe rust_sms = extract rust_state_machines from prod_rs
json reg = "docs/registry_short_waiver.json"
json spock_rc = "@artifacts/spock-report.json"
complete rust_sm_closure on rust_sms
    using reg
    specs specs
    receipt spock_rc
    min_tier inductive_proved
    max_waivers 2
    max_gaps 0
"#,
        )
        .unwrap();
        let err = crate::contract::verify(&short_w, Some(&repo), Some(&arts), None, false).unwrap_err();
        assert!(err.contains("length >= 12"), "{err}");

        // 7. Umbrella fan-in breach (max_fan_in 1 when lease.spock covers 2 entities) MUST FAIL
        let fan_breach = repo.join("specs/fan_breach.law");
        std::fs::write(
            &fan_breach,
            r#"law FanBreach
abi contract
sources prod_rs = "src/**/*.rs"
sources specs = "specs/**/*.spock"
universe rust_sms = extract rust_state_machines from prod_rs
json reg = "docs/registry.json"
json spock_rc = "@artifacts/spock-report.json"
complete rust_sm_closure on rust_sms
    using reg
    specs specs
    receipt spock_rc
    min_tier inductive_proved
    max_fan_in 1
    max_waivers 2
    max_gaps 0
"#,
        )
        .unwrap();
        let err =
            crate::contract::verify(&fan_breach, Some(&repo), Some(&arts), None, false).unwrap_err();
        assert!(err.contains("umbrella spec"), "{err}");

        // 8. Cross-engine Lean receipt with 0 sorry / 0 axiom passes, while sorry > 0 fails
        std::fs::write(
            repo.join("specs/LeaseProof.lean"),
            "-- LeaseState comment\ninductive LeaseState where\n  | Idle\n  | Acquired\n  | Revoked\nstructure LeaseLedger where\n  active : Nat\n",
        )
        .unwrap();
        std::fs::write(
            repo.join("docs/lean-registry.json"),
            r#"{
  "entries": [
    { "file": "src/lease.rs", "name": "LeaseState", "status": "modeled", "spec": "specs/LeaseProof.lean" },
    { "file": "src/lease.rs", "name": "LeaseLedger", "status": "modeled", "spec": "specs/LeaseProof.lean" },
    { "file": "src/lease.rs", "name": "UiThemeMode", "status": "stateless", "reason": "Static display theme preference with zero transitions." }
  ]
}"#,
        )
        .unwrap();
        std::fs::write(
            arts.join("lean-ok.json"),
            r#"{
  "specs": {
    "specs/LeaseProof.lean": { "engine": "lean", "passed": true, "theorems": 14, "sorry": 0, "axioms": 0 }
  }
}"#,
        )
        .unwrap();
        std::fs::write(
            arts.join("lean-sorry.json"),
            r#"{
  "specs": {
    "specs/LeaseProof.lean": { "engine": "lean", "passed": true, "theorems": 14, "sorry": 1, "axioms": 0 }
  }
}"#,
        )
        .unwrap();
        let lean_ok_law = repo.join("specs/lean_ok.law");
        std::fs::write(
            &lean_ok_law,
            r#"law LeanOk
abi contract
sources prod_rs = "src/**/*.rs"
sources lean_specs = "specs/**/*.lean"
universe rust_sms = extract rust_state_machines from prod_rs
json reg = "docs/lean-registry.json"
json rc = "@artifacts/lean-ok.json"
complete rust_lean on rust_sms
    using reg
    specs lean_specs
    receipt rc
    min_tier inductive_proved
    require_variant_coverage >= 1.0
    max_waivers 1
    max_gaps 0
"#,
        )
        .unwrap();
        crate::contract::verify(&lean_ok_law, Some(&repo), Some(&arts), None, false).unwrap();

        let lean_sorry_law = repo.join("specs/lean_sorry.law");
        std::fs::write(
            &lean_sorry_law,
            r#"law LeanSorry
abi contract
sources prod_rs = "src/**/*.rs"
sources lean_specs = "specs/**/*.lean"
universe rust_sms = extract rust_state_machines from prod_rs
json reg = "docs/lean-registry.json"
json rc = "@artifacts/lean-sorry.json"
complete rust_lean on rust_sms
    using reg
    specs lean_specs
    receipt rc
    min_tier inductive_proved
    max_waivers 1
    max_gaps 0
"#,
        )
        .unwrap();
        let err =
            crate::contract::verify(&lean_sorry_law, Some(&repo), Some(&arts), None, false)
                .unwrap_err();
        assert!(err.contains("failed inductive proof check"), "{err}");

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
