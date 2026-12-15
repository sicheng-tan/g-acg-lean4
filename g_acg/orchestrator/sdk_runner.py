"""Path B Orchestrator Skeleton: Standalone `google-antigravity` Python SDK runner.

Requires installing the public Antigravity Python SDK:
    pip install google-antigravity

Exposes the deterministic G-ACG math kernel as strongly-typed custom tools via
`LocalAgentConfig(tools=[...])` and streams both `response.thoughts` and
`response.tool_calls` directly into `LivingTheoryBase`'s `trace.jsonl` for
headless benchmark execution and paper ablation reproducibility.
"""

from __future__ import annotations

import asyncio
import json
import os
import sys
from pathlib import Path
from typing import Any

PKG_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(PKG_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_REPO_ROOT))


def _resolve_lean_project_root() -> Path:
    env = os.environ.get("G_ACG_LEAN_PROJECT_ROOT")
    if env:
        return Path(env)
    for parent in Path(__file__).resolve().parents:
        if (parent / "lakefile.lean").exists() or (parent / "lakefile.toml").exists():
            return parent
    return PKG_REPO_ROOT

from g_acg.adapters import get_adapter
from g_acg.core.config import load_ablation_preset
from g_acg.core.engine import DeterministicStageEngine
from g_acg.core.theory_base import LivingTheoryBase
from g_acg.guardrails.lean_auditor import LeanAuditor


async def run_sdk_session(
    adapter_name: str = "weak_bruhat_type_d",
    ablation_name: str = "full",
    model: str | None = None,
    run_id: str | None = None,
) -> dict[str, Any]:
    """Run a standalone G-ACG discovery session via `google-antigravity` Python SDK."""
    try:
        from google.antigravity import Agent, CapabilitiesConfig, LocalAgentConfig
    except ImportError as exc:
        raise RuntimeError(
            "Path B requires the Antigravity Python SDK (`pip install google-antigravity`). "
            "Use Path A (`orchestrator/workflow_runner.py` via `run_workflow`) for zero-install execution."
        ) from exc

    adapter = get_adapter(adapter_name)
    cfg = load_ablation_preset(ablation_name)
    rid = run_id or f"sdk_{adapter_name}_{ablation_name}"
    run_dir = PKG_REPO_ROOT / "runs" / rid
    tb = LivingTheoryBase(run_dir=run_dir, domain_name=adapter.name, problem_type=adapter.problem_type.value)
    engine = DeterministicStageEngine(adapter=adapter, theory_base=tb, config=cfg)
    auditor = LeanAuditor(project_root=_resolve_lean_project_root())

    # ---- Strongly-typed custom tools exposed to Gemini 4 Neon via SDK ----

    def tool_run_recon_and_cegar(train_scales_csv: str, holdout_scale: int) -> str:
        """Run stratified exact reconnaissance, peeling, CEGAR obstruction mining, and cross-scale holdout.

        Args:
            train_scales_csv: Comma-separated integer scales for training, e.g. '3,4'.
            holdout_scale: Unseen strict holdout scale n_hold, e.g. 5.
        """
        t_scales = tuple(int(s.strip()) for s in train_scales_csv.split(",") if s.strip())
        recon = engine.run_reconnaissance_and_peeling(t_scales, holdout_scale)
        cegar = engine.run_cegar_and_holdout(recon["train_evals"], recon["holdout_evals"])
        tb.save()
        return json.dumps(
            {
                "scale_summaries": recon["scale_summaries"],
                "residual_examples": recon["residual_examples"][:6],
                "cegar": cegar,
            },
            ensure_ascii=False,
        )

    def tool_run_margin_hunter(scale: int, slice_name: str = "full", budget: int = 150) -> str:
        """Run MAP-Elites continuous violation margin search to hunt counterexamples without streetlight bias.

        Args:
            scale: Target scale n to search.
            slice_name: Search slice ('full', 'involution', etc.).
            budget: Number of evaluations.
        """
        res = engine.run_margin_hunting(scales=(scale,), budget_per_slice=budget, slices=[slice_name])
        tb.save()
        return json.dumps(res, ensure_ascii=False)

    def tool_audit_lean_target(lake_target: str, lean_file_paths_csv: str) -> str:
        """Run zero-trust Lean 4 audit (`lake --wfail`, zero sorry/native_decide, standard axioms only).

        Args:
            lake_target: Lake module target name, e.g. 'Frontier.WeakBruhat'.
            lean_file_paths_csv: Comma-separated absolute paths to Lean source files to scan.
        """
        paths = [Path(p.strip()) for p in lean_file_paths_csv.split(",") if p.strip()]
        report = auditor.audit_target(lake_target=lake_target, lean_files=paths)
        tb.log_trace("lean_audit", report.to_dict())
        tb.save()
        return json.dumps(report.to_dict(), ensure_ascii=False)

    config_kwargs: dict[str, Any] = {
        "system_instructions": (
            "You are the G-ACG autonomous mathematical discovery agent. "
            "Always run deterministic tools before proposing conjectures; never bypass holdout or Lean audits."
        ),
        "tools": [tool_run_recon_and_cegar, tool_run_margin_hunter, tool_audit_lean_target],
        "capabilities": CapabilitiesConfig(),
        "save_dir": str(run_dir / "sdk_state"),
    }
    if model:
        config_kwargs["model"] = model

    config = LocalAgentConfig(**config_kwargs)
    prompt = (
        f"Execute one full G-ACG discovery round on domain '{adapter.name}' "
        f"(ablation='{ablation_name}').\n{adapter.domain_context_for_llm()}\n"
        "1. Call `tool_run_recon_and_cegar` on default scales.\n"
        "2. Call `tool_run_margin_hunter` across available slices.\n"
        "3. Synthesize surviving non-trivial conjectures (with Tier A-D novelty classification) "
        "or strategically abstain."
    )

    async with Agent(config) as sdk_agent:
        response = await sdk_agent.chat(prompt)
        async for thought in response.thoughts:
            tb.log_trace("sdk_thought", {"delta": str(thought)})
        async for call in response.tool_calls:
            tb.log_trace("sdk_tool_call", {"name": call.name, "args": call.args})
        final_text = await response.text()
        tb.log_trace("sdk_final_response", {"text": final_text})
        tb.save()
        return {"run_id": rid, "run_dir": str(run_dir), "final_text": final_text}


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="G-ACG Path B (Antigravity Python SDK) runner")
    parser.add_argument("--adapter", default="weak_bruhat_type_d")
    parser.add_argument("--ablation", default="full")
    parser.add_argument("--model", default=None)
    parser.add_argument("--run-id", default=None)
    cli_args = parser.parse_args()
    out = asyncio.run(
        run_sdk_session(
            adapter_name=cli_args.adapter,
            ablation_name=cli_args.ablation,
            model=cli_args.model,
            run_id=cli_args.run_id,
        )
    )
    print(json.dumps(out, indent=2, ensure_ascii=False))
