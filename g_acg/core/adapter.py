"""Layer 0 Domain Adapter protocol and Layer 1 Problem-Type Router primitives."""

from __future__ import annotations

import abc
import random
from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Callable, Hashable, Iterable


class ProblemType(str, Enum):
    """Four fundamental mathematical discovery archetypes."""

    TYPE_I_CHARACTERIZATION = "type_I_characterization"
    TYPE_II_EXISTENCE_SPECTRUM = "type_II_existence_spectrum"
    TYPE_III_EXTREMAL_GAP = "type_III_extremal_gap"
    TYPE_IV_TARGETED_PROOF = "type_IV_targeted_proof"


@dataclass
class EvalResult:
    """Unified output of DomainAdapter.eval(x).

    Domain adapters populate only the fields meaningful to their domain:
      - target_holds: primary boolean predicate P(x) (for Type I/II).
      - secondary_predicates: optional named predicates (e.g., 26a/26b/26c, unimodal).
      - poly: optional integer polynomial coefficients [c_0, c_1, ..., c_d].
      - score: optional scalar value (for Type III extremal problems).
      - margin: continuous violation margin mu(x) where mu < 0 certifies a counterexample.
      - features: named human-readable invariants for CEGAR & Holdout mining.
      - raw_vector: optional numeric motif vector for AttributionProbe.
      - descriptor: discrete MAP-Elites behavior descriptor tuple.
      - covered_by_known: optional label of known sufficient family covering x (for peeling).
    """

    obj_id: str
    scale: int
    target_holds: bool
    secondary_predicates: dict[str, bool] = field(default_factory=dict)
    poly: list[int] | None = None
    score: float | None = None
    margin: float | None = None
    features: dict[str, Any] = field(default_factory=dict)
    raw_vector: dict[str, float] = field(default_factory=dict)
    descriptor: tuple[Any, ...] = ()
    covered_by_known: str | None = None
    metadata: dict[str, Any] = field(default_factory=dict)

    def to_summary_dict(self) -> dict[str, Any]:
        return {
            "obj_id": self.obj_id,
            "scale": self.scale,
            "target_holds": self.target_holds,
            "secondary_predicates": self.secondary_predicates,
            "poly": self.poly,
            "score": self.score,
            "margin": self.margin,
            "features": self.features,
            "descriptor": list(self.descriptor),
            "covered_by_known": self.covered_by_known,
        }


class DomainAdapter(abc.ABC):
    """Minimal 4-interface protocol decoupling domain logic from the G-ACG kernel."""

    name: str = "unnamed_adapter"
    problem_type: ProblemType = ProblemType.TYPE_I_CHARACTERIZATION
    description: str = ""
    target_property_name: str = "P"
    # Default scale split for exhaustive train vs strict cross-scale holdout
    default_train_scales: tuple[int, ...] = (3, 4)
    default_holdout_scale: int = 5
    default_hunter_scales: tuple[int, ...] = (6,)

    # ---- Interface 1: Stratified Enumeration & Sampling ----

    @abc.abstractmethod
    def enumerate(self, n: int) -> Iterable[Any]:
        """Yield canonical or raw objects at scale n."""

    @abc.abstractmethod
    def sample(self, n: int, rng: random.Random, slice_name: str = "full") -> Any:
        """Sample a single object at scale n (optionally in a symmetry slice)."""

    def available_slices(self) -> list[str]:
        """Named slices for MarginWitnessHunter (always includes 'full')."""
        return ["full"]

    # ---- Interface 2: Canonical Representative under Symmetry ----

    @abc.abstractmethod
    def canonicalize(self, x: Any) -> Hashable:
        """Return a hashable canonical representative under domain symmetries."""

    def format_object(self, x: Any) -> str:
        """Human-readable compact representation of x."""
        return str(x)

    # ---- Interface 3: Natural Reduction, Composition & Local Perturbation ----

    @abc.abstractmethod
    def reduce(self, x: Any) -> list[tuple[str, Any]]:
        """Return natural 1-step reductions [(op_label, reduced_obj), ...]."""

    def compose(self, x: Any, y: Any) -> list[tuple[str, Any]]:
        """Optional natural compositions [(op_label, composed_obj), ...]."""
        return []

    @abc.abstractmethod
    def mutate(self, x: Any, rng: random.Random, slice_name: str = "full") -> Any:
        """Return a local neighbor of x for MarginWitnessHunter."""

    # ---- Interface 4: Evaluation ----

    @abc.abstractmethod
    def eval(self, x: Any) -> EvalResult:
        """Evaluate target predicate(s), margin, features, and descriptors for x."""

    def known_sufficient_reason(self, x: Any, ev: EvalResult) -> str | None:
        """Optional domain hook identifying if x is already explained by baseline theory."""
        return ev.covered_by_known

    def extra_cegar_primitives(self) -> list[tuple[str, str, Callable[[EvalResult], bool]]]:
        """Optional pluggable domain-specific obstruction primitives (e.g., polynomial plugins)."""
        return []

    def domain_context_for_llm(self) -> str:
        """Short mathematical specification passed to Gemini 4 Neon agents."""
        return f"Domain: {self.name}\nArchetype: {self.problem_type.value}\n{self.description}"
