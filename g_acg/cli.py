"""Deterministic CLI runner for G-ACG (Stages 1-4 kernel dry-runs without LLM calls)."""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from g_acg.adapters import ADAPTER_REGISTRY, get_adapter
from g_acg.core.config import load_ablation_preset
from g_acg.core.engine import DeterministicStageEngine
from g_acg.core.theory_base import LivingTheoryBase


def main() -> None:
    parser = argparse.ArgumentParser(description="G-ACG deterministic math kernel CLI")
    parser.add_argument(
        "--adapter",
        choices=sorted(ADAPTER_REGISTRY.keys()),
        default="weak_bruhat_type_d",
    )
    parser.add_argument("--ablation", default="full")
    parser.add_argument("--target-mode", default="rank_symmetric")
    parser.add_argument("--train-scales", default=None, help="Comma-separated ints, e.g. 3,4")
    parser.add_argument("--holdout-scale", type=int, default=None)
    parser.add_argument("--hunter-scales", default=None, help="Comma-separated ints, e.g. 6")
    parser.add_argument("--hunter-budget", type=int, default=120)
    parser.add_argument("--max-per-scale", type=int, default=4000)
    parser.add_argument("--run-id", default=None)
    parser.add_argument("--runs-dir", default=None, help="Output directory for run artifacts")
    args = parser.parse_args()

    kwargs = (
        {"target_mode": args.target_mode}
        if args.adapter in ("weak_bruhat_type_d", "tree_independence_poly")
        else {}
    )
    if args.adapter == "tree_independence_poly" and args.target_mode == "rank_symmetric":
        kwargs = {"target_mode": "log_concave"}
    adapter = get_adapter(args.adapter, **kwargs)
    cfg = load_ablation_preset(args.ablation)
    train_scales = (
        tuple(int(x) for x in args.train_scales.split(","))
        if args.train_scales
        else adapter.default_train_scales
    )
    holdout_scale = args.holdout_scale if args.holdout_scale is not None else adapter.default_holdout_scale
    hunter_scales = (
        tuple(int(x) for x in args.hunter_scales.split(","))
        if args.hunter_scales
        else adapter.default_hunter_scales
    )
    run_id = args.run_id or f"cli_{args.adapter}_{args.ablation}_{int(time.time())}"
    runs_base = Path(args.runs_dir) if args.runs_dir else (REPO_ROOT / "runs")
    run_dir = runs_base / run_id

    tb = LivingTheoryBase(
        run_dir=run_dir,
        domain_name=adapter.name,
        problem_type=adapter.problem_type.value,
    )
    engine = DeterministicStageEngine(adapter=adapter, theory_base=tb, config=cfg)

    recon = engine.run_reconnaissance_and_peeling(
        train_scales=train_scales,
        holdout_scale=holdout_scale,
        max_per_scale=args.max_per_scale,
    )
    cegar = engine.run_cegar_and_holdout(
        train_evals=recon["train_evals"],
        holdout_evals=recon["holdout_evals"],
    )
    hunter = engine.run_margin_hunting(
        scales=hunter_scales,
        budget_per_slice=args.hunter_budget,
    )
    tb.save()

    report = {
        "run_id": run_id,
        "run_dir": str(run_dir),
        "adapter": adapter.name,
        "ablation": cfg.name,
        "scale_summaries": recon["scale_summaries"],
        "cegar_summary": {
            "candidates_mined": cegar.get("candidates_mined", 0),
            "survivors_count": cegar.get("survivors_count", 0),
            "killed_mirages_count": cegar.get("killed_mirages_count", 0),
            "top_survivors": cegar.get("survivors", [])[:5],
            "holdout_necessity_gap_size": cegar.get("holdout_necessity_gap_size", 0),
            "top_attribution_motifs": cegar.get("attribution_motifs", [])[:5],
        },
        "hunter_summary": [
            {
                "scale": h["scale"],
                "slice": h["slice"],
                "counterexamples_found": h["counterexamples_found"],
                "best_margin": h["best_margin"],
                "best_obj": h["best_witness"]["obj_id"] if h["best_witness"] else None,
                "map_elites_niches": h["map_elites_niches"],
            }
            for h in hunter.get("hunts", [])
        ],
    }
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
