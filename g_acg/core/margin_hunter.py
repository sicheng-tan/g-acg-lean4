"""Domain-agnostic Continuous Violation Margin & MAP-Elites Witness Hunter.

Eliminates the RP-ACG 1.0 "streetlight effect" by searching full spaces and
symmetry slices with continuous relaxation margins mu(x) (mu < 0 => counterexample),
while maintaining a MAP-Elites diversity archive across structural niches.

Polynomial-specific margin helpers (unimodality, log-concavity, symmetry) live in
`plugins/polynomial.py` (`PolyMarginFunctions`).
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass
from typing import Any, Callable

from .adapter import DomainAdapter, EvalResult


@dataclass
class ArchiveCell:
    obj: Any
    eval_result: EvalResult
    margin: float


class MAPElitesMarginHunter:
    """Simulated annealing + MAP-Elites diversity archive for adversarial witness hunting."""

    def __init__(
        self,
        enable_map_elites: bool = True,
        seed: int = 42,
    ) -> None:
        self.enable_map_elites = enable_map_elites
        self.rng = random.Random(seed)

    def hunt(
        self,
        adapter: DomainAdapter,
        scale: int,
        budget: int = 200,
        slice_name: str = "full",
        custom_margin_fn: Callable[[EvalResult], float] | None = None,
        stop_on_first_counterexample: bool = False,
        temp_start: float = 2.0,
        temp_end: float = 0.05,
    ) -> dict[str, Any]:
        """Search at `scale` in `slice_name`, minimizing violation margin mu(x)."""
        archive: dict[tuple[Any, ...], ArchiveCell] = {}
        seen_canonical: set[Any] = set()
        counterexamples: list[EvalResult] = []
        best_cell: ArchiveCell | None = None

        def get_margin(ev: EvalResult) -> float:
            if custom_margin_fn is not None:
                return float(custom_margin_fn(ev))
            if ev.margin is not None:
                return float(ev.margin)
            return 0.0 if ev.target_holds else -1.0

        def record(obj: Any) -> tuple[EvalResult, float, bool]:
            nonlocal best_cell
            canon = adapter.canonicalize(obj)
            is_novel = canon not in seen_canonical
            seen_canonical.add(canon)
            ev = adapter.eval(obj)
            m = get_margin(ev)
            cell = ArchiveCell(obj=obj, eval_result=ev, margin=m)
            if best_cell is None or m < best_cell.margin:
                best_cell = cell
            if m < 0 and is_novel:
                counterexamples.append(ev)
            if self.enable_map_elites:
                key = ev.descriptor if ev.descriptor else (scale,)
                prev = archive.get(key)
                if prev is None or m < prev.margin:
                    archive[key] = cell
            return ev, m, is_novel

        # Phase A: Diverse initial seeding (20% of budget)
        init_steps = max(5, budget // 5)
        current_obj = adapter.sample(scale, self.rng, slice_name=slice_name)
        _, current_m, _ = record(current_obj)
        for _ in range(init_steps - 1):
            cand = adapter.sample(scale, self.rng, slice_name=slice_name)
            _, m, _ = record(cand)
            if m < current_m:
                current_obj, current_m = cand, m
            if stop_on_first_counterexample and counterexamples:
                break

        # Phase B: MAP-Elites parent selection + Simulated Annealing perturbations
        sa_steps = max(0, budget - init_steps)
        for step in range(sa_steps):
            if stop_on_first_counterexample and counterexamples:
                break
            frac = step / max(1, sa_steps - 1)
            temp = temp_start * ((temp_end / temp_start) ** frac)

            # With MAP-Elites, occasionally jump to a random niche elite to escape local valleys
            if self.enable_map_elites and archive and self.rng.random() < 0.25:
                parent_cell = self.rng.choice(list(archive.values()))
                base_obj, base_m = parent_cell.obj, parent_cell.margin
            else:
                base_obj, base_m = current_obj, current_m

            cand_obj = adapter.mutate(base_obj, self.rng, slice_name=slice_name)
            _, cand_m, is_novel = record(cand_obj)
            # Novelty rejection bonus: slightly favor unexplored canonical states
            delta = cand_m - base_m - (0.05 if is_novel else 0.0)
            if delta <= 0 or self.rng.random() < math.exp(-delta / max(temp, 1e-6)):
                current_obj, current_m = cand_obj, cand_m

        elites_summary = sorted(
            [
                {
                    "descriptor": list(k),
                    "obj_id": c.eval_result.obj_id,
                    "margin": c.margin,
                    "target_holds": c.eval_result.target_holds,
                    "features": c.eval_result.features,
                }
                for k, c in archive.items()
            ],
            key=lambda d: d["margin"],
        )[:10]

        return {
            "scale": scale,
            "slice": slice_name,
            "evaluations": budget,
            "unique_canonical_visited": len(seen_canonical),
            "counterexamples_found": len(counterexamples),
            "counterexamples": [ev.to_summary_dict() for ev in counterexamples[:5]],
            "best_margin": best_cell.margin if best_cell else None,
            "best_witness": best_cell.eval_result.to_summary_dict() if best_cell else None,
            "map_elites_niches": len(archive),
            "top_elites": elites_summary,
        }
