"""Multi-Run & Ablation Experiment Report Generator (P2 Upgrade)."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any


def collect_run_metrics(runs_dir: Path, run_ids: list[str] | None = None) -> list[dict[str, Any]]:
    """Load metrics.json from all (or selected) G-ACG runs."""
    runs_dir = Path(runs_dir)
    if not runs_dir.exists():
        return []
    targets = (
        [runs_dir / rid for rid in run_ids]
        if run_ids
        else sorted([p for p in runs_dir.iterdir() if p.is_dir()])
    )
    rows: list[dict[str, Any]] = []
    for rdir in targets:
        mpath = rdir / "metrics.json"
        if not mpath.exists():
            continue
        m = json.loads(mpath.read_text(encoding="utf-8"))
        ablation = "unknown"
        spath = rdir / "summary.json"
        if spath.exists():
            ablation = json.loads(spath.read_text(encoding="utf-8")).get("ablation", ablation)
        orth = m.get("orthogonal_metrics", {})
        tiers = m.get("verified_by_tier", {})
        rows.append(
            {
                "run_id": rdir.name,
                "domain": m.get("domain_name", ""),
                "ablation": ablation,
                "rounds": m.get("rounds_completed", 0),
                "gap_trajectory": m.get("gap_trajectory", []),
                "verified_total": m.get("verified_count", 0),
                "verified_novel_ABC": sum(tiers.get(t, 0) for t in ("Tier A", "Tier B", "Tier C")),
                "verified_tier_D": tiers.get("Tier D", 0),
                "nogo_count": m.get("nogo_count", 0),
                "holdout_cegar_kill": orth.get("holdout_cegar_kill_rate"),
                "verifier_guide_reject": orth.get("verifier_guide_reject_rate"),
                "lean_pass_rate": orth.get("lean_audit_pass_rate"),
                "weighted_cost": m.get("weighted_model_cost", 0.0),
            }
        )
    return rows


def render_markdown_table(rows: list[dict[str, Any]]) -> str:
    """Render paper-ready Markdown comparison table across runs / ablations."""
    header = (
        "| Run ID | Domain | Ablation | Rounds | Gap Trajectory | Verified (A/B/C vs D) | "
        "No-Go | Holdout Kill | Guide/Ver Reject | Lean Pass | Weighted Cost |\n"
        "| :--- | :--- | :--- | ---: | :--- | :---: | ---: | ---: | ---: | ---: | ---: |"
    )
    lines = [header]
    for r in rows:
        gap_str = " -> ".join(f"{g:.2f}" for g in r["gap_trajectory"]) or "-"
        hk = f"{r['holdout_cegar_kill']:.1%}" if r["holdout_cegar_kill"] is not None else "-"
        gr = f"{r['verifier_guide_reject']:.1%}" if r["verifier_guide_reject"] is not None else "-"
        lp = f"{r['lean_pass_rate']:.1%}" if r["lean_pass_rate"] is not None else "-"
        ver_str = f"{r['verified_total']} ({r['verified_novel_ABC']} / {r['verified_tier_D']})"
        lines.append(
            f"| `{r['run_id']}` | `{r['domain']}` | `{r['ablation']}` | {r['rounds']} | "
            f"{gap_str} | {ver_str} | {r['nogo_count']} | {hk} | {gr} | {lp} | {r['weighted_cost']:.2f} |"
        )
    return "\n".join(lines) + "\n"
