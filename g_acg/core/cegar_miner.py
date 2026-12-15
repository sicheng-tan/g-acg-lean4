"""Domain-agnostic Holdout Gate, CEGAR Obstruction Miner, and Attribution Probe.

Strictly free of domain-specific primitives (e.g., polynomial utilities live in
`plugins/polynomial.py` and are injected optionally via `extra_primitives`).
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Any, Callable

from .adapter import EvalResult


@dataclass
class CandidatePredicate:
    """A candidate necessary or sufficient condition mined by CEGARMiner."""

    name: str
    direction: str  # "necessary" (P -> phi) | "sufficient" (phi -> P)
    expression: str
    check_fn: Callable[[EvalResult], bool] = field(repr=False)
    train_pass_rate: float = 1.0
    train_pruning_rate: float = 0.0
    holdout_passed: bool | None = None
    holdout_counterexamples: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "direction": self.direction,
            "expression": self.expression,
            "train_pass_rate": round(self.train_pass_rate, 6),
            "train_pruning_rate": round(self.train_pruning_rate, 6),
            "holdout_passed": self.holdout_passed,
            "holdout_counterexamples": self.holdout_counterexamples[:5],
        }


class HoldoutGate:
    """Strict Cross-Scale Holdout Guillotine (zero-exception filter on n_hold)."""

    def verify(
        self,
        candidates: list[CandidatePredicate],
        holdout_evals: list[EvalResult],
        target_key: str | None = None,
    ) -> tuple[list[CandidatePredicate], list[CandidatePredicate]]:
        """Split candidates into (survivors, killed_mirages) on unseen holdout scale."""
        survivors: list[CandidatePredicate] = []
        killed: list[CandidatePredicate] = []
        for cand in candidates:
            cex: list[str] = []
            for ev in holdout_evals:
                holds_p = (
                    ev.secondary_predicates[target_key]
                    if target_key is not None
                    else ev.target_holds
                )
                holds_phi = cand.check_fn(ev)
                if cand.direction == "necessary":
                    if holds_p and not holds_phi:
                        cex.append(ev.obj_id)
                elif cand.direction == "sufficient":
                    if holds_phi and not holds_p:
                        cex.append(ev.obj_id)
            cand.holdout_counterexamples = cex
            cand.holdout_passed = len(cex) == 0
            if cand.holdout_passed:
                survivors.append(cand)
            else:
                killed.append(cand)
        return survivors, killed


class CEGARMiner:
    """Domain-agnostic Counterexample-Guided Obstruction & Necessary Condition Synthesizer.

    Synthesizes exact feature equalities, boolean flags, 1D bounds, and optional
    domain-injected plugin primitives (`extra_primitives`).
    """

    def mine_necessary_conditions(
        self,
        train_evals: list[EvalResult],
        target_key: str | None = None,
        existing_necessary: list[CandidatePredicate] | None = None,
        extra_primitives: list[tuple[str, str, Callable[[EvalResult], bool]]] | None = None,
        exclude_primitives: set[str] | None = None,
    ) -> list[CandidatePredicate]:
        """Mine 100%-exact necessary conditions on D_train, focused on the necessity gap G_t."""
        existing = existing_necessary or []
        excluded = exclude_primitives or set()

        def is_pos(ev: EvalResult) -> bool:
            return (
                ev.secondary_predicates[target_key]
                if target_key is not None
                else ev.target_holds
            )

        positives = [ev for ev in train_evals if is_pos(ev)]
        negatives = [ev for ev in train_evals if not is_pos(ev)]
        if not positives or not negatives:
            return []

        # Restrict negative pool to the necessity gap G_t (items passing all existing filters)
        gap_negatives = [
            ev for ev in negatives if all(c.check_fn(ev) for c in existing)
        ]
        if not gap_negatives:
            return []

        candidates: list[CandidatePredicate] = []

        # 1. Optional domain-injected plugin primitives (e.g., polynomial obstructions)
        for name, expr, fn in (extra_primitives or []):
            if name in excluded:
                continue
            if all(fn(ev) for ev in positives):
                pruned = sum(1 for ev in gap_negatives if not fn(ev))
                if pruned > 0:
                    candidates.append(
                        CandidatePredicate(
                            name=name,
                            direction="necessary",
                            expression=expr,
                            check_fn=fn,
                            train_pass_rate=1.0,
                            train_pruning_rate=pruned / len(gap_negatives),
                        )
                    )

        # 2. General feature-based necessary conditions (equalities, boolean flags, 1D bounds)
        feature_keys = sorted(
            {k for ev in positives for k in ev.features.keys()}
        )
        numeric_keys: list[str] = []
        bool_keys: list[str] = []
        for k in feature_keys:
            vals = [ev.features[k] for ev in positives if k in ev.features]
            if len(vals) != len(positives):
                continue
            if all(isinstance(v, bool) for v in vals):
                bool_keys.append(k)
            elif all(isinstance(v, (int, float)) and not isinstance(v, bool) for v in vals):
                numeric_keys.append(k)

        # 2a. Boolean necessary flags
        for k in bool_keys:
            if all(ev.features.get(k) is True for ev in positives):
                fn = lambda ev, key=k: bool(ev.features.get(key)) is True
                pruned = sum(1 for ev in gap_negatives if not fn(ev))
                if pruned > 0:
                    candidates.append(
                        CandidatePredicate(
                            name=f"feat_true_{k}",
                            direction="necessary",
                            expression=f"{k} == True",
                            check_fn=fn,
                            train_pass_rate=1.0,
                            train_pruning_rate=pruned / len(gap_negatives),
                        )
                    )
            elif all(ev.features.get(k) is False for ev in positives):
                fn = lambda ev, key=k: bool(ev.features.get(key)) is False
                pruned = sum(1 for ev in gap_negatives if not fn(ev))
                if pruned > 0:
                    candidates.append(
                        CandidatePredicate(
                            name=f"feat_false_{k}",
                            direction="necessary",
                            expression=f"{k} == False",
                            check_fn=fn,
                            train_pass_rate=1.0,
                            train_pruning_rate=pruned / len(gap_negatives),
                        )
                    )

        # 2b. Pairwise feature equalities (e.g., des(w) == des(w^-1)) & tight inequalities
        for i, k1 in enumerate(numeric_keys):
            for k2 in numeric_keys[i + 1 :]:
                if all(ev.features[k1] == ev.features[k2] for ev in positives):
                    fn = lambda ev, a=k1, b=k2: ev.features.get(a) == ev.features.get(b)
                    pruned = sum(1 for ev in gap_negatives if not fn(ev))
                    if pruned > 0:
                        candidates.append(
                            CandidatePredicate(
                                name=f"eq_{k1}_{k2}",
                                direction="necessary",
                                expression=f"{k1} == {k2}",
                                check_fn=fn,
                                train_pass_rate=1.0,
                                train_pruning_rate=pruned / len(gap_negatives),
                            )
                        )
                elif all(ev.features[k1] <= ev.features[k2] for ev in positives):
                    fn = lambda ev, a=k1, b=k2: (
                        ev.features.get(a, math.inf) <= ev.features.get(b, -math.inf)
                    )
                    pruned = sum(1 for ev in gap_negatives if not fn(ev))
                    if pruned > 0:
                        candidates.append(
                            CandidatePredicate(
                                name=f"le_{k1}_{k2}",
                                direction="necessary",
                                expression=f"{k1} <= {k2}",
                                check_fn=fn,
                                train_pass_rate=1.0,
                                train_pruning_rate=pruned / len(gap_negatives),
                            )
                        )
                elif all(ev.features[k1] >= ev.features[k2] for ev in positives):
                    fn = lambda ev, a=k1, b=k2: (
                        ev.features.get(a, -math.inf) >= ev.features.get(b, math.inf)
                    )
                    pruned = sum(1 for ev in gap_negatives if not fn(ev))
                    if pruned > 0:
                        candidates.append(
                            CandidatePredicate(
                                name=f"ge_{k1}_{k2}",
                                direction="necessary",
                                expression=f"{k1} >= {k2}",
                                check_fn=fn,
                                train_pass_rate=1.0,
                                train_pruning_rate=pruned / len(gap_negatives),
                            )
                        )

        # 2c. Exact constant upper/lower bounds on individual numeric invariants
        for k in numeric_keys:
            lo = min(ev.features[k] for ev in positives)
            hi = max(ev.features[k] for ev in positives)
            fn_lo = lambda ev, key=k, bound=lo: ev.features.get(key, -math.inf) >= bound
            pruned_lo = sum(1 for ev in gap_negatives if not fn_lo(ev))
            if pruned_lo > 0:
                candidates.append(
                    CandidatePredicate(
                        name=f"lb_{k}",
                        direction="necessary",
                        expression=f"{k} >= {lo}",
                        check_fn=fn_lo,
                        train_pass_rate=1.0,
                        train_pruning_rate=pruned_lo / len(gap_negatives),
                    )
                )
            fn_hi = lambda ev, key=k, bound=hi: ev.features.get(key, math.inf) <= bound
            pruned_hi = sum(1 for ev in gap_negatives if not fn_hi(ev))
            if pruned_hi > 0:
                candidates.append(
                    CandidatePredicate(
                        name=f"ub_{k}",
                        direction="necessary",
                        expression=f"{k} <= {hi}",
                        check_fn=fn_hi,
                        train_pass_rate=1.0,
                        train_pruning_rate=pruned_hi / len(gap_negatives),
                    )
                )

        # Deduplicate against existing/excluded names and rank by pruning rate on G_t
        existing_names = {c.name for c in existing} | excluded
        fresh = [c for c in candidates if c.name not in existing_names]
        fresh.sort(key=lambda c: (-c.train_pruning_rate, len(c.expression)))
        return fresh


class AttributionProbe:
    """Lightweight Davies-et-al.-style statistical attribution probe (Upgrade #6).

    When preset CEGAR features fail to separate the necessity gap G_t from P,
    ranks raw structural motif features by standardized effect size + best
    1D decision-stump information gain so Gemini 4 Neon can invent new invariants.
    """

    @staticmethod
    def _entropy(p_cnt: int, n_cnt: int) -> float:
        tot = p_cnt + n_cnt
        if tot == 0 or p_cnt == 0 or n_cnt == 0:
            return 0.0
        p = p_cnt / tot
        q = n_cnt / tot
        return -(p * math.log2(p) + q * math.log2(q))

    def rank_discriminative_motifs(
        self,
        positives: list[EvalResult],
        gap_negatives: list[EvalResult],
        top_k: int = 8,
        strip_leakage: bool = True,
    ) -> list[dict[str, Any]]:
        if not positives or not gap_negatives:
            return []
        keys = sorted(
            {k for ev in positives for k in ev.raw_vector.keys()}
            & {k for ev in gap_negatives for k in ev.raw_vector.keys()}
        )
        base_ent = self._entropy(len(positives), len(gap_negatives))
        scored: list[dict[str, Any]] = []
        self.last_leakage_warnings: list[dict[str, Any]] = []

        for k in keys:
            pos_vals = [float(ev.raw_vector[k]) for ev in positives if k in ev.raw_vector]
            neg_vals = [float(ev.raw_vector[k]) for ev in gap_negatives if k in ev.raw_vector]
            if not pos_vals or not neg_vals:
                continue
            mean_p = sum(pos_vals) / len(pos_vals)
            mean_n = sum(neg_vals) / len(neg_vals)
            var_p = sum((v - mean_p) ** 2 for v in pos_vals) / max(1, len(pos_vals))
            var_n = sum((v - mean_n) ** 2 for v in neg_vals) / max(1, len(neg_vals))
            pooled_std = math.sqrt(0.5 * (var_p + var_n)) + 1e-9
            effect_size = (mean_p - mean_n) / pooled_std

            # Best 1D decision stump information gain
            pairs = [(v, 1) for v in pos_vals] + [(v, 0) for v in neg_vals]
            pairs.sort(key=lambda t: t[0])
            best_ig = 0.0
            best_thresh = None
            left_p = 0
            left_n = 0
            tot_p = len(pos_vals)
            tot_n = len(neg_vals)
            tot = tot_p + tot_n
            for idx in range(tot - 1):
                v, lbl = pairs[idx]
                if lbl == 1:
                    left_p += 1
                else:
                    left_n += 1
                if v == pairs[idx + 1][0]:
                    continue
                right_p = tot_p - left_p
                right_n = tot_n - left_n
                w_ent = ((left_p + left_n) / tot) * self._entropy(left_p, left_n) + (
                    (right_p + right_n) / tot
                ) * self._entropy(right_p, right_n)
                ig = base_ent - w_ent
                if ig > best_ig:
                    best_ig = ig
                    best_thresh = 0.5 * (v + pairs[idx + 1][0])

            # Anti-Leakage Audit (P0 Upgrade): flag motifs with >=99% normalized MI when sample >= 8
            norm_ig = (best_ig / base_ent) if base_ent > 1e-9 else 0.0
            if strip_leakage and tot >= 8 and norm_ig >= 0.99:
                self.last_leakage_warnings.append(
                    {
                        "motif": k,
                        "normalized_info_gain": round(norm_ig, 5),
                        "reason": "Potential target definition leakage (>=99% normalized MI)",
                    }
                )
                continue

            scored.append(
                {
                    "motif": k,
                    "info_gain": round(best_ig, 5),
                    "effect_size": round(effect_size, 4),
                    "pos_mean": round(mean_p, 4),
                    "gap_neg_mean": round(mean_n, 4),
                    "best_threshold": round(best_thresh, 4) if best_thresh is not None else None,
                }
            )

        scored.sort(key=lambda d: (-d["info_gain"], -abs(d["effect_size"])))
        return scored[:top_k]
