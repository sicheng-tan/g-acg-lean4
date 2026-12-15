"""Pure domain-agnostic core of G-ACG (the 4 methodological primitives)."""

from .adapter import DomainAdapter, EvalResult, ProblemType
from .cegar_miner import AttributionProbe, CEGARMiner, CandidatePredicate, HoldoutGate
from .config import AblationConfig, load_ablation_preset
from .engine import DeterministicStageEngine
from .margin_hunter import MAPElitesMarginHunter
from .theory_base import LivingTheoryBase
from .verifier_sandbox import ConjectureVerifierSandbox, compile_safe_predicate

__all__ = [
    "AblationConfig",
    "AttributionProbe",
    "CEGARMiner",
    "CandidatePredicate",
    "ConjectureVerifierSandbox",
    "DeterministicStageEngine",
    "DomainAdapter",
    "EvalResult",
    "HoldoutGate",
    "LivingTheoryBase",
    "MAPElitesMarginHunter",
    "ProblemType",
    "compile_safe_predicate",
    "load_ablation_preset",
]
