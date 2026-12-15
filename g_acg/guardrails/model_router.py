"""Deterministic Static Two-Tier Model Router & Cost Accountant (Engineering Guardrail).

Replaces over-engineered online UCB1 bandits (which cannot converge over 10-20 calls per
discovery run) with transparent, reproducible static role-to-tier assignment:
  - Cheap tier (`flash`): screening, novelty grading, mechanical syntax/linter repair
  - Strong tier (`inherit` / Gemini 4 Neon): concept induction, primary proof & disproof
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

# Relative cost weights across Antigravity model tiers
TIER_COSTS: dict[str, float] = {
    "flash_lite": 0.25,
    "flash": 1.0,
    "pro": 3.0,
    "inherit": 4.0,  # Gemini 4 Neon (High) inherited from host session
}

STATIC_ROLE_TIER: dict[str, str] = {
    "router_scout": "inherit",
    "guide_filter": "flash",
    "inducer_refiner": "inherit",
    "adversary_obstruction": "inherit",
    "formalizer_concept": "inherit",
    "formalizer_syntax_fix": "flash",
    "representation_scout": "inherit",
}


@dataclass
class StaticTierRouter:
    """Deterministic role-based tier router with weighted cost tracking."""

    use_tiered_routing: bool = True
    calls: dict[str, dict[str, int]] = field(default_factory=dict)

    def select_model(self, role: str) -> str:
        """Return deterministic model tier (`flash` or `inherit`) for `role`."""
        if not self.use_tiered_routing:
            return "inherit"
        return STATIC_ROLE_TIER.get(role, "inherit")

    def record(self, role: str, tier: str) -> float:
        """Record a call and return its incremental weighted cost."""
        role_counts = self.calls.setdefault(role, {})
        role_counts[tier] = role_counts.get(tier, 0) + 1
        return TIER_COSTS.get(tier, 1.0)

    def total_weighted_cost(self) -> float:
        return sum(
            cnt * TIER_COSTS.get(tier, 1.0)
            for tier_map in self.calls.values()
            for tier, cnt in tier_map.items()
        )

    def all_inherit_equivalent_cost(self) -> float:
        total_calls = sum(cnt for tier_map in self.calls.values() for cnt in tier_map.values())
        return total_calls * TIER_COSTS["inherit"]

    def summary(self) -> dict[str, Any]:
        actual = self.total_weighted_cost()
        baseline = self.all_inherit_equivalent_cost()
        return {
            "use_tiered_routing": self.use_tiered_routing,
            "total_weighted_cost": round(actual, 4),
            "all_inherit_equivalent_cost": round(baseline, 4),
            "cost_savings_ratio": round(1.0 - actual / baseline, 4) if baseline > 0 else 0.0,
            "calls": self.calls,
        }
