"""Living Theory Base (T_t): persistent JSON state machine and epistemic ledger."""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


@dataclass
class TheoryEntry:
    """Single item in the 3-column epistemic ledger (verified / observed / hypothesized)."""

    entry_id: str
    statement: str
    status: str  # "verified" | "observed" | "hypothesized" | "refuted"
    kind: str  # "sufficient" | "necessary" | "nogo" | "formula" | "threshold" | "representation"
    tier: str = "Unclassified"  # "Tier A" | "Tier B" | "Tier C" | "Tier D" | "Unclassified"
    round_created: int = 0
    evidence: dict[str, Any] = field(default_factory=dict)
    lean_module: str | None = None
    lean_theorems: list[str] = field(default_factory=list)
    created_at: str = field(default_factory=_utc_now)


class LivingTheoryBase:
    """Persistent Living Theory Base T_t with generalized gap tracking & stagnation detection."""

    def __init__(self, run_dir: Path, domain_name: str, problem_type: str) -> None:
        self.run_dir = Path(run_dir)
        self.run_dir.mkdir(parents=True, exist_ok=True)
        self.state_path = self.run_dir / "theory_base.json"
        self.trace_path = self.run_dir / "trace.jsonl"
        self.metrics_path = self.run_dir / "metrics.json"

        self.domain_name = domain_name
        self.problem_type = problem_type
        self.round_index: int = 0
        self.verified: list[TheoryEntry] = []
        self.observed: list[TheoryEntry] = []
        self.hypothesized: list[TheoryEntry] = []
        self.nogo_bank: list[TheoryEntry] = []
        self.gap_history: list[dict[str, Any]] = []
        self.failure_feedback_queue: list[dict[str, Any]] = []
        self.active_verified_filters: list[dict[str, Any]] = []
        self.kill_fast_rules: dict[str, Any] = {}
        self.counters: dict[str, int] = {
            "cegar_candidates_mined": 0,
            "cegar_killed_by_holdout": 0,
            "llm_conjectures_proposed": 0,
            "llm_killed_by_verifier": 0,
            "llm_killed_by_guide": 0,
            "llm_refuted_by_hunter": 0,
            # Legacy keys retained for backwards compatibility with v0.1 runs
            "candidates_evaluated": 0,
            "conjectures_proposed": 0,
            "conjectures_killed_by_holdout": 0,
            "conjectures_killed_by_guide": 0,
            "conjectures_refuted_by_hunter": 0,
            "counterexamples_found": 0,
            "lean_attempts_total": 0,
            "lean_first_pass_successes": 0,
            "lean_audits_passed": 0,
            "lean_audits_failed": 0,
            "abstentions": 0,
        }
        self.weighted_model_cost: float = 0.0
        self._next_id = 1

        if self.state_path.exists():
            self.load()

    def _alloc_id(self, prefix: str) -> str:
        eid = f"{prefix}-{self._next_id:04d}"
        self._next_id += 1
        return eid

    def add_entry(
        self,
        statement: str,
        status: str,
        kind: str,
        tier: str = "Unclassified",
        evidence: dict[str, Any] | None = None,
        lean_module: str | None = None,
        lean_theorems: list[str] | None = None,
    ) -> TheoryEntry:
        prefix = {
            "verified": "VER",
            "observed": "OBS",
            "hypothesized": "HYP",
            "refuted": "NOGO",
        }.get(status, "ENT")
        entry = TheoryEntry(
            entry_id=self._alloc_id(prefix),
            statement=statement,
            status=status,
            kind=kind,
            tier=tier,
            round_created=self.round_index,
            evidence=evidence or {},
            lean_module=lean_module,
            lean_theorems=lean_theorems or [],
        )
        if status == "verified":
            self.verified.append(entry)
        elif status == "observed":
            self.observed.append(entry)
        elif status == "hypothesized":
            self.hypothesized.append(entry)
            self.counters["conjectures_proposed"] += 1
        elif status == "refuted":
            self.nogo_bank.append(entry)
        else:
            self.observed.append(entry)
        return entry

    def record_gap(self, round_idx: int, normalized_gap: float, details: dict[str, Any]) -> None:
        self.round_index = round_idx
        self.gap_history.append(
            {
                "round": round_idx,
                "normalized_gap": round(normalized_gap, 6),
                "details": details,
                "timestamp": _utc_now(),
            }
        )

    def is_stagnant(self, window: int = 2, min_delta: float = 0.01) -> bool:
        """Detect if generalized gap failed to shrink across the last `window` rounds."""
        if len(self.gap_history) < window + 1:
            return False
        recent = self.gap_history[-(window + 1) :]
        drops = [
            recent[i]["normalized_gap"] - recent[i + 1]["normalized_gap"]
            for i in range(window)
        ]
        return all(d < min_delta for d in drops)

    def push_failure_feedback(self, diagnostic: dict[str, Any]) -> None:
        self.failure_feedback_queue.append(
            {
                "round": self.round_index,
                "timestamp": _utc_now(),
                **diagnostic,
            }
        )

    def pop_all_failure_feedback(self) -> list[dict[str, Any]]:
        items = list(self.failure_feedback_queue)
        self.failure_feedback_queue.clear()
        return items

    def log_trace(self, event_type: str, payload: dict[str, Any]) -> None:
        record = {
            "timestamp": _utc_now(),
            "round": self.round_index,
            "event": event_type,
            "payload": payload,
        }
        with open(self.trace_path, "a", encoding="utf-8") as f:
            f.write(json.dumps(record, ensure_ascii=False) + "\n")

    def register_verified_filter(
        self,
        entry_id: str,
        kind: str,
        name: str,
        python_predicate: str,
    ) -> None:
        """Hot-register a verified sufficient/necessary Python predicate for Round t+1 peeling."""
        if not python_predicate.strip():
            return
        if any(f.get("entry_id") == entry_id for f in self.active_verified_filters):
            return
        self.active_verified_filters.append(
            {
                "entry_id": entry_id,
                "kind": kind,
                "name": name,
                "python_predicate": python_predicate,
                "round_registered": self.round_index,
            }
        )

    def orthogonal_metrics(self) -> dict[str, float | None]:
        """Three orthogonal anti-hallucination & formalization metrics (P0 Upgrade)."""
        cegar_tot = self.counters.get("cegar_candidates_mined", 0)
        cegar_kill = self.counters.get(
            "cegar_killed_by_holdout", self.counters.get("conjectures_killed_by_holdout", 0)
        )
        llm_tot = self.counters.get(
            "llm_conjectures_proposed", self.counters.get("conjectures_proposed", 0)
        )
        llm_rej = (
            self.counters.get("llm_killed_by_verifier", 0)
            + self.counters.get("llm_killed_by_guide", self.counters.get("conjectures_killed_by_guide", 0))
            + self.counters.get("llm_refuted_by_hunter", self.counters.get("conjectures_refuted_by_hunter", 0))
        )
        lean_tot = self.counters.get("lean_audits_passed", 0) + self.counters.get("lean_audits_failed", 0)
        return {
            "holdout_cegar_kill_rate": round(cegar_kill / cegar_tot, 4) if cegar_tot > 0 else None,
            "verifier_guide_reject_rate": round(llm_rej / llm_tot, 4) if llm_tot > 0 else None,
            "lean_first_pass_rate": (
                round(self.counters.get("lean_first_pass_successes", 0) / max(1, self.counters.get("lean_audits_passed", 0)), 4)
                if self.counters.get("lean_audits_passed", 0) > 0
                else None
            ),
            "lean_audit_pass_rate": round(self.counters.get("lean_audits_passed", 0) / lean_tot, 4) if lean_tot > 0 else None,
        }

    def mirage_rejection_precision(self) -> float | None:
        killed = (
            self.counters["conjectures_killed_by_holdout"]
            + self.counters["conjectures_killed_by_guide"]
            + self.counters["conjectures_refuted_by_hunter"]
        )
        total = max(
            self.counters["candidates_evaluated"],
            killed + self.counters["conjectures_proposed"],
        )
        if total == 0:
            return None
        return round(killed / total, 4)

    def save(self) -> None:
        state = {
            "domain_name": self.domain_name,
            "problem_type": self.problem_type,
            "round_index": self.round_index,
            "next_id": self._next_id,
            "kill_fast_rules": self.kill_fast_rules,
            "counters": self.counters,
            "weighted_model_cost": round(self.weighted_model_cost, 4),
            "active_verified_filters": self.active_verified_filters,
            "gap_history": self.gap_history,
            "failure_feedback_queue": self.failure_feedback_queue,
            "verified": [asdict(e) for e in self.verified],
            "observed": [asdict(e) for e in self.observed],
            "hypothesized": [asdict(e) for e in self.hypothesized],
            "nogo_bank": [asdict(e) for e in self.nogo_bank],
        }
        self.state_path.write_text(
            json.dumps(state, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        tier_counts: dict[str, int] = {}
        for e in self.verified:
            tier_counts[e.tier] = tier_counts.get(e.tier, 0) + 1
        metrics = {
            "domain_name": self.domain_name,
            "problem_type": self.problem_type,
            "rounds_completed": self.round_index,
            "gap_trajectory": [g["normalized_gap"] for g in self.gap_history],
            "stagnant": self.is_stagnant(),
            "mirage_rejection_precision": self.mirage_rejection_precision(),
            "orthogonal_metrics": self.orthogonal_metrics(),
            "weighted_model_cost": round(self.weighted_model_cost, 4),
            "active_verified_filter_count": len(self.active_verified_filters),
            "verified_by_tier": tier_counts,
            "counters": self.counters,
            "verified_count": len(self.verified),
            "nogo_count": len(self.nogo_bank),
        }
        self.metrics_path.write_text(
            json.dumps(metrics, indent=2, ensure_ascii=False), encoding="utf-8"
        )

    def load(self) -> None:
        data = json.loads(self.state_path.read_text(encoding="utf-8"))
        self.domain_name = data.get("domain_name", self.domain_name)
        self.problem_type = data.get("problem_type", self.problem_type)
        self.round_index = data.get("round_index", 0)
        self._next_id = data.get("next_id", 1)
        self.kill_fast_rules = data.get("kill_fast_rules", {})
        self.counters.update(data.get("counters", {}))
        self.weighted_model_cost = float(data.get("weighted_model_cost", 0.0))
        self.active_verified_filters = data.get("active_verified_filters", [])
        self.gap_history = data.get("gap_history", [])
        self.failure_feedback_queue = data.get("failure_feedback_queue", [])
        self.verified = [TheoryEntry(**e) for e in data.get("verified", [])]
        self.observed = [TheoryEntry(**e) for e in data.get("observed", [])]
        self.hypothesized = [TheoryEntry(**e) for e in data.get("hypothesized", [])]
        self.nogo_bank = [TheoryEntry(**e) for e in data.get("nogo_bank", [])]

    def compact_snapshot_for_llm(self, max_items: int = 12) -> dict[str, Any]:
        """Return a token-budgeted structured snapshot for Gemini 4 Neon prompts."""
        return {
            "domain": self.domain_name,
            "problem_type": self.problem_type,
            "round": self.round_index,
            "stagnant_trigger_representation_shift": self.is_stagnant(),
            "gap_trajectory": self.gap_history[-5:],
            "verified_theorems": [
                {"id": e.entry_id, "tier": e.tier, "kind": e.kind, "statement": e.statement}
                for e in self.verified[-max_items:]
            ],
            "nogo_bank": [
                {"id": e.entry_id, "statement": e.statement, "evidence": e.evidence}
                for e in self.nogo_bank[-max_items:]
            ],
            "recent_observations": [
                {"id": e.entry_id, "statement": e.statement}
                for e in self.observed[-max_items:]
            ],
            "pending_failure_feedback": self.failure_feedback_queue[-5:],
            "counters": self.counters,
        }
