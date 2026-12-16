"""Baseline 3: Pure Evolutionary Witness Hunter (PatternBoost / OpenEvolve-style CLI).

Fair baseline for RQ2:
  - Runs continuous violation margin hunting with MAP-Elites quality-diversity archiving
    across all adapter slices with matched (or larger) evaluation budget.
  - Zero LLM concept induction, zero LivingTheoryBase residual peeling, zero CEGAR/Holdout
    abstraction, and zero Lean 4 formalization.
  - Emits the exact same `metrics.json`, `theory_base.json`, `trace.jsonl`, and `summary.json`
    schema so `g_acg.guardrails.experiment_report` tabulates it directly alongside G-ACG.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

PKG_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(PKG_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_REPO_ROOT))

from g_acg.adapters import ADAPTER_REGISTRY, get_adapter
from g_acg.core.margin_hunter import MAPElitesMarginHunter
from g_acg.core.theory_base import LivingTheoryBase


def main() -> None:
    parser = argparse.ArgumentParser(description="Baseline 3: Pure Evolutionary Margin Hunter")
    parser.add_argument("--adapter", choices=sorted(ADAPTER_REGISTRY.keys()), default="peg_solitaire_tree")
    parser.add_argument("--scales", default=None, help="Comma-separated hunt scales, e.g. 8,9")
    parser.add_argument("--budget", type=int, default=200, help="Evaluations per (scale, slice)")
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--run-id", default=None)
    parser.add_argument("--runs-dir", default=None)
    args = parser.parse_args()

    adapter = get_adapter(args.adapter)
    scales = (
        tuple(int(x) for x in args.scales.split(",") if x.strip())
        if args.scales
        else adapter.default_hunter_scales
    )
    run_id = args.run_id or f"baseline_pure_hunter_{args.adapter}_s{args.seed}_{int(time.time())}"
    runs_base = Path(args.runs_dir) if args.runs_dir else (PKG_REPO_ROOT / "runs")
    run_dir = runs_base / run_id

    tb = LivingTheoryBase(run_dir=run_dir, domain_name=adapter.name, problem_type=adapter.problem_type.value)
    hunter = MAPElitesMarginHunter(enable_map_elites=True, seed=args.seed)
    tb.log_trace(
        "run_started",
        {"run_id": run_id, "adapter": args.adapter, "config": {"name": "baseline_pure_hunter"}},
    )

    hunts = []
    total_cex = 0
    for sc in scales:
        for sl in adapter.available_slices():
            res = hunter.hunt(adapter=adapter, scale=sc, budget=args.budget, slice_name=sl)
            hunts.append(
                {
                    "scale": sc,
                    "slice": sl,
                    "evaluations": res["evaluations"],
                    "counterexamples_found": res["counterexamples_found"],
                    "best_margin": res["best_margin"],
                    "best_witness": res["best_witness"]["obj_id"] if res["best_witness"] else None,
                    "map_elites_niches": res["map_elites_niches"],
                }
            )
            total_cex += res["counterexamples_found"]
            for cex in res["counterexamples"][:5]:
                tb.add_entry(
                    statement=f"Counterexample at scale {sc} ({sl}): {cex['obj_id']} (margin={cex['margin']})",
                    status="refuted",
                    kind="nogo",
                    tier="Tier C",
                    evidence=cex,
                )

    tb.counters["counterexamples_found"] = total_cex
    tb.record_gap(round_idx=1, normalized_gap=1.0, details={"baseline": "pure_hunter", "total_cex": total_cex})
    tb.log_trace("pure_hunter_complete", {"hunts": hunts})
    tb.save()

    summary = {
        "mode": "baseline_pure_hunter",
        "run_id": run_id,
        "adapter": args.adapter,
        "ablation": "baseline_pure_hunter",
        "rounds": 1,
        "hunts": hunts,
        "metrics": json.loads(tb.metrics_path.read_text(encoding="utf-8")),
    }
    (run_dir / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(summary, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
