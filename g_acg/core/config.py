"""Configuration and clean 4-core ablation presets for G-ACG experiments."""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any


@dataclass
class AblationConfig:
    """Feature switches cleanly split into the 4 methodological core axes + guardrails."""

    name: str = "full"
    # ---- The 4 Core Methodological Axes ----
    # 1. Living Theory & Residual Peeling
    enable_peeling: bool = True
    # 2. Cross-Scale Holdout & Stage 3.5 Empirical Falsification
    enable_holdout: bool = True
    enable_stage35_verifier: bool = True
    enable_cegar: bool = True
    enable_attribution_probe: bool = True
    # 3. Continuous Margin & Diversity Search
    enable_margin_hunter: bool = True
    enable_map_elites: bool = True
    # 4. Formal Verification-as-a-Sensor (Failure Feedback & Prove-or-Disprove Split)
    enable_failure_feedback: bool = True
    enable_prove_or_disprove_split: bool = True

    # ---- Engineering Guardrails (non-methodological hygiene) ----
    enable_guide_filter: bool = True
    enable_novelty_grounding: bool = True
    enable_static_tier_routing: bool = True

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "AblationConfig":
        # Backwards compatibility for old preset key name
        normalized = dict(data)
        if "enable_bandit_routing" in normalized and "enable_static_tier_routing" not in normalized:
            normalized["enable_static_tier_routing"] = normalized.pop("enable_bandit_routing")
        valid = {k: v for k, v in normalized.items() if k in cls.__dataclass_fields__}
        return cls(**valid)


def load_ablation_preset(preset_name: str, config_path: Path | None = None) -> AblationConfig:
    """Load a named ablation preset from configs/ablations.json."""
    if config_path is None:
        config_path = Path(__file__).resolve().parent.parent / "configs" / "ablations.json"
    with open(config_path, "r", encoding="utf-8") as f:
        presets = json.load(f)
    if preset_name not in presets:
        raise KeyError(f"Unknown ablation preset '{preset_name}'. Available: {sorted(presets)}")
    entry = dict(presets[preset_name])
    entry["name"] = preset_name
    return AblationConfig.from_dict(entry)
