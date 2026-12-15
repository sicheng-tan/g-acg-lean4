"""Engineering guardrails & evaluation tooling (non-methodological hygiene layer)."""

from .experiment_report import collect_run_metrics, render_markdown_table
from .grounding import LocalCorpusSearcher, MathlibSearcher
from .lean_auditor import FailureDiagnostic, LeanAuditReport, LeanAuditor
from .model_router import STATIC_ROLE_TIER, TIER_COSTS, StaticTierRouter

__all__ = [
    "FailureDiagnostic",
    "LeanAuditReport",
    "LeanAuditor",
    "LocalCorpusSearcher",
    "MathlibSearcher",
    "STATIC_ROLE_TIER",
    "StaticTierRouter",
    "TIER_COSTS",
    "collect_run_metrics",
    "render_markdown_table",
]
