"""Deterministic Stage Engine powering CLI dry-runs and Antigravity Path A/B.

Includes P0 upgrades:
  - Dynamic hot-loading of `LivingTheoryBase.active_verified_filters` into Round t+1
    residual peeling and CEGAR necessity-gap shrinking;
  - Stage 3.5 `ConjectureVerifierSandbox` empirical grounding;
  - Orthogonal CEGAR / Verifier / Lean metrics & anti-leakage warnings.
"""

from __future__ import annotations

from collections import Counter
from typing import Any

from .adapter import DomainAdapter, EvalResult
from .cegar_miner import AttributionProbe, CEGARMiner, CandidatePredicate, HoldoutGate
from .config import AblationConfig
from .margin_hunter import MAPElitesMarginHunter
from .theory_base import LivingTheoryBase
from .verifier_sandbox import (
    ConjectureVerifierSandbox,
    compile_safe_predicate,
    eval_result_to_sandbox_dict,
)


class DeterministicStageEngine:
    """Runs Stages 1-4 deterministic computations and updates LivingTheoryBase."""

    def __init__(
        self,
        adapter: DomainAdapter,
        theory_base: LivingTheoryBase,
        config: AblationConfig,
    ) -> None:
        self.adapter = adapter
        self.tb = theory_base
        self.cfg = config
        self.cegar = CEGARMiner()
        self.holdout_gate = HoldoutGate()
        self.attribution = AttributionProbe()
        self.hunter = MAPElitesMarginHunter(enable_map_elites=config.enable_map_elites)
        self.verifier = ConjectureVerifierSandbox()

    def _compile_active_filters(self, kind: str) -> list[tuple[str, Any]]:
        """Compile verified filters of `kind` ('sufficient' or 'necessary') from LivingTheoryBase."""
        compiled: list[tuple[str, Any]] = []
        for entry in self.tb.active_verified_filters:
            if entry.get("kind") != kind:
                continue
            fn, err = compile_safe_predicate(str(entry.get("python_predicate", "")))
            if fn is not None and err is None:
                compiled.append((str(entry.get("entry_id", entry.get("name", "verified"))), fn))
        return compiled

    def run_reconnaissance_and_peeling(
        self,
        train_scales: tuple[int, ...],
        holdout_scale: int,
        max_per_scale: int = 5000,
    ) -> dict[str, Any]:
        """Stage 1 & Stage 2: Stratified exact reconnaissance, phase transitions & dynamic peeling."""
        all_train: list[EvalResult] = []
        holdout_evals: list[EvalResult] = []
        scale_summaries: dict[int, dict[str, Any]] = {}
        residual_examples: list[dict[str, Any]] = []

        learned_sufficient = (
            self._compile_active_filters("sufficient") if self.cfg.enable_peeling else []
        )

        def eval_scale(n: int) -> tuple[list[EvalResult], dict[str, Any]]:
            seen: set[Any] = set()
            evals: list[EvalResult] = []
            for obj in self.adapter.enumerate(n):
                canon = self.adapter.canonicalize(obj)
                if canon in seen:
                    continue
                seen.add(canon)
                ev = self.adapter.eval(obj)
                # Dynamically peel positives covered by previously certified sufficient theorems!
                if self.cfg.enable_peeling and ev.target_holds and ev.covered_by_known is None:
                    ev_dict = eval_result_to_sandbox_dict(ev)
                    for label, fn in learned_sufficient:
                        try:
                            if fn(ev_dict):
                                ev.covered_by_known = f"verified:{label}"
                                break
                        except Exception:
                            continue
                evals.append(ev)
                if len(evals) >= max_per_scale:
                    break

            positives = [e for e in evals if e.target_holds]
            if self.cfg.enable_peeling:
                residual = [e for e in positives if e.covered_by_known is None]
                covered_counts = Counter(
                    e.covered_by_known for e in positives if e.covered_by_known is not None
                )
            else:
                residual = list(positives)
                covered_counts = Counter()

            coverage_rate = (
                1.0 - (len(residual) / len(positives)) if positives else 1.0
            )
            sec_counts = {
                k: sum(1 for e in evals if e.secondary_predicates.get(k))
                for k in (evals[0].secondary_predicates.keys() if evals else [])
            }
            summary = {
                "scale": n,
                "canonical_count": len(evals),
                "target_positive_count": len(positives),
                "residual_count": len(residual),
                "coverage_rate": round(coverage_rate, 4),
                "covered_breakdown": dict(covered_counts),
                "secondary_counts": sec_counts,
            }
            return evals, summary

        for n in train_scales:
            evals, summary = eval_scale(n)
            all_train.extend(evals)
            scale_summaries[n] = summary
            res_n = [
                e
                for e in evals
                if e.target_holds and (not self.cfg.enable_peeling or e.covered_by_known is None)
            ]
            for e in res_n[:5]:
                residual_examples.append(e.to_summary_dict())

        holdout_evals, holdout_summary = eval_scale(holdout_scale)
        scale_summaries[holdout_scale] = holdout_summary

        largest_train = max(train_scales)
        tr_sum = scale_summaries[largest_train]
        normalized_gap = (
            tr_sum["residual_count"] / max(1, tr_sum["target_positive_count"])
            if tr_sum["target_positive_count"] > 0
            else 0.0
        )
        self.tb.record_gap(
            round_idx=self.tb.round_index + 1,
            normalized_gap=normalized_gap,
            details={
                "largest_train_scale": largest_train,
                "holdout_scale": holdout_scale,
                "train_residual_count": tr_sum["residual_count"],
                "holdout_residual_count": holdout_summary["residual_count"],
                "active_sufficient_filters": len(learned_sufficient),
            },
        )
        self.tb.add_entry(
            statement=(
                f"Scale reconnaissance on {list(train_scales)} (holdout {holdout_scale}): "
                f"largest train n={largest_train} has {tr_sum['target_positive_count']}/{tr_sum['canonical_count']} "
                f"positives, residual={tr_sum['residual_count']} (coverage={tr_sum['coverage_rate']:.1%})."
            ),
            status="observed",
            kind="threshold",
            evidence={"scale_summaries": scale_summaries},
        )
        self.tb.log_trace("reconnaissance_complete", {"scale_summaries": scale_summaries})

        return {
            "train_evals": all_train,
            "holdout_evals": holdout_evals,
            "scale_summaries": scale_summaries,
            "residual_examples": residual_examples[:12],
            "normalized_gap": normalized_gap,
        }

    def run_cegar_and_holdout(
        self,
        train_evals: list[EvalResult],
        holdout_evals: list[EvalResult],
        target_key: str | None = None,
    ) -> dict[str, Any]:
        """Stage 3-B: CEGAR necessary obstruction mining + Holdout + Dynamic Verified Filters + Attribution."""
        if not self.cfg.enable_cegar:
            return {
                "enabled": False,
                "survivors": [],
                "killed_mirages": [],
                "attribution_motifs": [],
                "leakage_warnings": [],
            }

        # Hot-load verified necessary conditions from earlier rounds so G_t truly shrinks!
        learned_necessary_preds: list[CandidatePredicate] = []
        for label, fn in self._compile_active_filters("necessary"):
            learned_necessary_preds.append(
                CandidatePredicate(
                    name=f"verified_{label}",
                    direction="necessary",
                    expression=f"verified filter {label}",
                    check_fn=lambda ev, f=fn: bool(f(eval_result_to_sandbox_dict(ev))),
                    train_pass_rate=1.0,
                    train_pruning_rate=0.0,
                    holdout_passed=True,
                )
            )

        raw_candidates: list[CandidatePredicate] = self.cegar.mine_necessary_conditions(
            train_evals=train_evals,
            target_key=target_key,
            existing_necessary=learned_necessary_preds,
            extra_primitives=self.adapter.extra_cegar_primitives(),
        )
        self.tb.counters["cegar_candidates_mined"] += len(raw_candidates)
        self.tb.counters["candidates_evaluated"] += len(raw_candidates)

        if self.cfg.enable_holdout:
            survivors, killed = self.holdout_gate.verify(
                raw_candidates, holdout_evals, target_key=target_key
            )
            self.tb.counters["cegar_killed_by_holdout"] += len(killed)
            self.tb.counters["conjectures_killed_by_holdout"] += len(killed)
            for k in killed[:5]:
                self.tb.add_entry(
                    statement=f"Small-n mirage killed by holdout: {k.expression}",
                    status="refuted",
                    kind="nogo",
                    tier="Tier B",
                    evidence={"holdout_counterexamples": k.holdout_counterexamples[:3]},
                )
        else:
            survivors, killed = raw_candidates, []

        all_active_necessary = learned_necessary_preds + survivors

        def is_pos(ev: EvalResult) -> bool:
            return (
                ev.secondary_predicates[target_key]
                if target_key is not None
                else ev.target_holds
            )

        pos_hold = [e for e in holdout_evals if is_pos(e)]
        neg_hold = [e for e in holdout_evals if not is_pos(e)]
        gap_neg = [e for e in neg_hold if all(c.check_fn(e) for c in all_active_necessary)]

        motifs: list[dict[str, Any]] = []
        leakage_warnings: list[dict[str, Any]] = []
        if self.cfg.enable_attribution_probe and pos_hold and gap_neg:
            motifs = self.attribution.rank_discriminative_motifs(
                positives=pos_hold,
                gap_negatives=gap_neg,
                top_k=8,
                strip_leakage=True,
            )
            leakage_warnings = list(getattr(self.attribution, "last_leakage_warnings", []))

        out = {
            "enabled": True,
            "active_verified_necessary_count": len(learned_necessary_preds),
            "candidates_mined": len(raw_candidates),
            "survivors_count": len(survivors),
            "killed_mirages_count": len(killed),
            "survivors": [c.to_dict() for c in survivors[:10]],
            "killed_mirages": [c.to_dict() for c in killed[:5]],
            "holdout_necessity_gap_size": len(gap_neg),
            "holdout_total_negatives": len(neg_hold),
            "holdout_gap_examples": [e.to_summary_dict() for e in gap_neg[:6]],
            "attribution_motifs": motifs,
            "leakage_warnings": leakage_warnings,
        }
        self.tb.log_trace("cegar_holdout_complete", out)
        return out

    def run_conjecture_verification(
        self,
        conjectures: list[dict[str, Any]],
        train_evals: list[EvalResult],
        holdout_evals: list[EvalResult],
    ) -> list[dict[str, Any]]:
        """Stage 3.5: Empirically verify every LLM-proposed conjecture in Python sandbox."""
        results: list[dict[str, Any]] = []
        for conj in conjectures:
            res = self.verifier.verify_conjecture(conj, train_evals, holdout_evals)
            results.append(res)
            if res.get("executable") and not res.get("passed_empirical_gate"):
                self.tb.counters["llm_killed_by_verifier"] += 1
        self.tb.log_trace("stage35_verification_complete", {"results": results})
        return results

    def run_margin_hunting(
        self,
        scales: tuple[int, ...],
        budget_per_slice: int = 150,
        slices: list[str] | None = None,
    ) -> dict[str, Any]:
        """Stage 4: Full-space + symmetry-slice MAP-Elites continuous margin counterexample hunt."""
        if not self.cfg.enable_margin_hunter:
            return {"enabled": False, "hunts": []}

        target_slices = slices or self.adapter.available_slices()
        hunts: list[dict[str, Any]] = []
        for n in scales:
            for sl in target_slices:
                res = self.hunter.hunt(
                    adapter=self.adapter,
                    scale=n,
                    budget=budget_per_slice,
                    slice_name=sl,
                )
                hunts.append(res)
                if res["counterexamples_found"] > 0:
                    self.tb.counters["counterexamples_found"] += res["counterexamples_found"]
                    cex0 = res["counterexamples"][0]
                    self.tb.add_entry(
                        statement=(
                            f"MarginHunter refuted target/margin at n={n} (slice='{sl}'): "
                            f"witness {cex0['obj_id']} with margin={cex0['margin']}"
                        ),
                        status="refuted",
                        kind="nogo",
                        tier="Tier C",
                        evidence=cex0,
                    )

        payload = {"enabled": True, "hunts": hunts}
        self.tb.log_trace("margin_hunting_complete", payload)
        return payload
