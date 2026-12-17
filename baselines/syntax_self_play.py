"""Baseline 2: Syntax Self-Play (CPL / SGS-style, Antigravity `run_workflow` script).

Fair baseline for RQ2:
  - Operates purely in the Lean 4 / Mathlib syntax layer: retrieves existing Mathlib
    declarations via `MathlibSearcher`, self-plays new Lean 4 theorem statements & proofs,
    and repairs them with `LeanAuditor`.
  - NO Python empirical reconnaissance, NO residual peeling, NO Cross-Scale Holdout Gate,
    NO CEGAR/Attribution, NO MAP-Elites margin witness hunting.
  - Certified theorems are post-hoc graded (Tier A-D) under the exact same novelty rubric.
"""

from __future__ import annotations

import asyncio
import json
import os
import re
import sys
import time
from pathlib import Path
from typing import Any

PKG_REPO_ROOT = (
    Path(__file__).resolve().parent.parent
    if "__file__" in globals()
    else Path.cwd().resolve()
)
if str(PKG_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_REPO_ROOT))

from g_acg.adapters import get_adapter
from g_acg.core.theory_base import LivingTheoryBase
from g_acg.guardrails.grounding import LocalCorpusSearcher, MathlibSearcher
from g_acg.guardrails.lean_auditor import LeanAuditor
from g_acg.guardrails.model_router import StaticTierRouter
from g_acg.orchestrator.prompts import (
    FORMALIZER_EXEC_SCHEMA,
    GUIDE_FILTER_SCHEMA,
    LEAN_435_CHEATSHEET,
    build_formalizer_repair_prompt,
)


def _resolve_lean_root() -> Path:
    env = os.environ.get("G_ACG_LEAN_PROJECT_ROOT")
    if env:
        return Path(env)
    for parent in (PKG_REPO_ROOT, *PKG_REPO_ROOT.parents):
        if (parent / "lakefile.lean").exists() or (parent / "lakefile.toml").exists():
            return parent
    return PKG_REPO_ROOT


def _module_to_lean_path(lean_root: Path, target_module: str) -> Path:
    parts = [p.strip() for p in target_module.split(".") if p.strip()]
    if not parts or parts[0] != "Frontier":
        parts = ["Frontier", "Generated", "SyntaxSelfPlay"] + parts
    return lean_root.joinpath(*parts[:-1], parts[-1] + ".lean")


async def _call_agent(max_retries: int = 3, **kwargs: Any) -> Any:
    transient = ("tls handshake timeout", "timeout", "connection reset", "eof", "503", "502")
    for attempt in range(1, max_retries + 1):
        try:
            return await agent(**kwargs)
        except Exception as exc:
            if attempt < max_retries and any(m in str(exc).lower() for m in transient):
                await asyncio.sleep(5.0 * attempt)
                continue
            raise


SELFPLAY_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "conjecture_id": {"type": "string"},
        "statement": {"type": "string"},
        "target_module": {"type": "string"},
        "lean_statement": {"type": "string"},
        "mathlib_keywords": {"type": "array", "items": {"type": "string"}},
    },
    "required": ["conjecture_id", "statement", "target_module", "lean_statement", "mathlib_keywords"],
}

DOMAIN_DEFAULT_MATHLIB_KWS: dict[str, list[str]] = {
    "peg_solitaire_tree": ["SimpleGraph", "IsTree", "IsBipartiteWith", "Finset"],
    "weak_bruhat_type_d": ["Equiv.Perm", "Coxeter", "ZMod", "Finset"],
    "near_skolem": ["Finset", "List", "Function.Injective"],
    "tree_independence_poly": ["SimpleGraph", "IsIndepSet", "Polynomial", "IsTree"],
}

wf_args = args if "args" in globals() and isinstance(args, dict) else {}
adapter_name = str(wf_args.get("adapter", "peg_solitaire_tree"))
adapter_kwargs = dict(wf_args.get("adapter_kwargs", {}))
num_rounds = int(wf_args.get("rounds", 1))
max_lean_retries = int(wf_args.get("max_lean_retries", 4))
lean_timeout_sec = int(wf_args.get("lean_timeout_sec", 360))
lean_threads = int(wf_args.get("lean_threads", 6))
run_id = str(wf_args.get("run_id", f"baseline_syntax_sp_{adapter_name}_{int(time.time())}"))

LEAN_ROOT = _resolve_lean_root()
RUNS_DIR = Path(os.environ.get("G_ACG_RUNS_DIR", str(PKG_REPO_ROOT / "runs")))
run_dir = RUNS_DIR / run_id

adapter = get_adapter(adapter_name, **adapter_kwargs)
tb = LivingTheoryBase(run_dir=run_dir, domain_name=adapter.name, problem_type=adapter.problem_type.value)
auditor = LeanAuditor(project_root=LEAN_ROOT, lean_threads=lean_threads)
mathlib_searcher = MathlibSearcher(repo_root=LEAN_ROOT)
corpus_searcher = LocalCorpusSearcher()
router = StaticTierRouter(use_tiered_routing=True)

safe_run = re.sub(r"[^A-Za-z0-9_]", "_", run_id)
allowed_prefix = f"Frontier.Runs.Run_{safe_run}."
ISOLATION_RULES = (
    f"\nSTRICT BENCHMARK ISOLATION PROTOCOL (run_id={run_id}):\n"
    f"- You MUST work completely from scratch using ONLY `Mathlib.*` and modules YOU create under `{allowed_prefix}*`.\n"
    "- You are STRICTLY FORBIDDEN from reading, searching, copying, or importing ANY files under "
    "`Frontier/Runs/` (other than your own `Run_" + safe_run + "`), `Frontier/PegSolitaire/`, `Frontier/WeakBruhat/`, "
    "`Frontier/g-acg-lean4/examples/`, or `Frontier/g-acg-lean4/runs/`.\n"
    "- Any cross-run `import Frontier.*` will automatically FAIL `LeanAuditor`.\n"
)

tb.log_trace(
    "run_started",
    {
        "run_id": run_id,
        "adapter": adapter_name,
        "allowed_frontier_prefix": allowed_prefix,
        "config": {"name": "baseline_syntax_self_play"},
    },
)
log(f"[Baseline: Syntax Self-Play] run_id={run_id} | adapter={adapter_name} | rounds={num_rounds} | isolated={allowed_prefix}")

formalization_results: list[dict[str, Any]] = []

for r in range(1, num_rounds + 1):
    phase(f"Syntax Self-Play R{r} — Mathlib Context & Theorem Generation")
    kws = DOMAIN_DEFAULT_MATHLIB_KWS.get(adapter_name, ["Finset", "SimpleGraph"])
    mhits = mathlib_searcher.search_declarations(kws, max_hits=10)
    proven = [v.statement for v in tb.verified]

    sp_prompt = (
        "You are a Lean 4 Syntax Self-Play Conjecturer (CPL/SGS-style). You have NO Python search engine.\n"
        f"{ISOLATION_RULES}"
        "Using ONLY the domain description, previously proven Lean theorems in THIS run, and Mathlib API context below, "
        f"propose ONE new, non-trivial Lean 4 theorem under `{allowed_prefix}<ModuleName>`.\n"
        f"\n--- DOMAIN ---\n{adapter.domain_context_for_llm()}\n"
        f"\n--- PREVIOUSLY PROVEN THEOREMS ---\n{json.dumps(proven, ensure_ascii=False)}\n"
        f"\n--- MATHLIB DECLARATIONS ---\n{json.dumps(mhits, ensure_ascii=False, indent=2)}\n"
    )
    prop = await _call_agent(
        prompt=sp_prompt,
        schema=SELFPLAY_SCHEMA,
        role=f"SyntaxSP R{r} Conjecturer (inherit)",
        model="inherit",
    )
    tb.weighted_model_cost += router.record("inducer_refiner", "inherit")
    tb.counters["llm_conjectures_proposed"] += 1
    tb.counters["candidates_evaluated"] += 1
    tb.log_trace("syntax_self_play_proposal", {"round": r, "proposal": prop})

    leaf = re.sub(r"[^A-Za-z0-9_]", "_", prop["target_module"].split(".")[-1]) or "Conjecture"
    target_module = f"{allowed_prefix}{leaf}"
    target_file = _module_to_lean_path(LEAN_ROOT, target_module)
    target_file.parent.mkdir(parents=True, exist_ok=True)

    last_audit: dict[str, Any] | None = None
    certified = False
    for attempt in range(1, max_lean_retries + 1):
        phase(f"Syntax Self-Play R{r} — Prove Attempt {attempt}/{max_lean_retries}")
        tier = "inherit" if attempt == 1 else router.select_model("formalizer_syntax_fix")
        if attempt == 1:
            prompt = (
                "Prove the self-play Lean 4 theorem below (zero sorry, zero native_decide, `lake --wfail build`).\n"
                f"{ISOLATION_RULES}"
                f"\n{LEAN_435_CHEATSHEET}\n"
                f"Write the complete Lean 4 file to `{target_file}` with `write_file` (Overwrite: true).\n"
                f"Mathlib hits: {json.dumps(mhits, ensure_ascii=False)}\n"
                f"Target module: `{target_module}`\n"
                f"Theorem: {json.dumps(prop, ensure_ascii=False, indent=2)}\n"
                "Then call `finish` with the strict JSON schema."
            )
        else:
            assert last_audit is not None
            prompt = ISOLATION_RULES + "\n" + build_formalizer_repair_prompt(
                target_module=target_module,
                target_file_path=str(target_file),
                attempt=attempt,
                max_attempts=max_lean_retries,
                audit_report=last_audit,
                formalizer_plan={"target_module": target_module, "lean_statement": prop["lean_statement"]},
                disprover_advice=None,
            )

        exec_out = await _call_agent(
            prompt=prompt,
            schema=FORMALIZER_EXEC_SCHEMA,
            role=f"SyntaxSP R{r} Prover A{attempt} ({tier})",
            model=tier,
        )
        tb.weighted_model_cost += router.record("formalizer_concept" if tier == "inherit" else "formalizer_syntax_fix", tier)
        tb.counters["lean_attempts_total"] += 1
        if exec_out.get("status") == "abstain":
            tb.counters["abstentions"] += 1
            break

        exported = [str(t) for t in exec_out.get("exported_theorems", []) if str(t).strip()]
        report = auditor.audit_target(
            lake_target=target_module,
            lean_files=[target_file],
            theorems_to_check=exported if exported else None,
            timeout_sec=lean_timeout_sec,
            allowed_frontier_prefix=allowed_prefix,
        )
        last_audit = report.to_dict()
        tb.log_trace("lean_audit_attempt", {"round": r, "attempt": attempt, "report": last_audit})
        if report.fully_certified:
            certified = True
            tb.counters["lean_audits_passed"] += 1
            if attempt == 1:
                tb.counters["lean_first_pass_successes"] += 1
            hits = corpus_searcher.search_literature(prop["statement"].split()[:4], max_hits=5)
            grade = await _call_agent(
                prompt=(
                    "Grade the novelty tier (Tier A/B/C/D) of this syntax self-play theorem strictly.\n"
                    f"Domain: {adapter.domain_context_for_llm()}\n"
                    f"Theorem: {prop['statement']}\n"
                    f"Corpus hits: {json.dumps(hits, ensure_ascii=False)}\n"
                ),
                schema=GUIDE_FILTER_SCHEMA,
                role=f"SyntaxSP R{r} Post-Hoc Tier Grader (flash)",
                model="flash",
            )
            tier_label = (grade.get("decisions") or [{}])[0].get("tier", "Unclassified")
            tb.add_entry(
                statement=prop["statement"],
                status="verified",
                kind="self_play",
                tier=tier_label,
                evidence={"attempt": attempt, "lean_audit": last_audit},
                lean_module=target_module,
                lean_theorems=exported,
            )
            break
        tb.counters["lean_audits_failed"] += 1

    formalization_results.append({"round": r, "certified": certified, "target_module": target_module})
    tb.record_gap(round_idx=r, normalized_gap=1.0, details={"baseline": "syntax_self_play"})
    tb.save()

summary = {
    "mode": "baseline_syntax_self_play",
    "run_id": run_id,
    "adapter": adapter_name,
    "ablation": "baseline_syntax_self_play",
    "rounds": num_rounds,
    "formalization_results": formalization_results,
    "model_router": router.summary(),
    "metrics": json.loads(tb.metrics_path.read_text(encoding="utf-8")),
}
(run_dir / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")
print(json.dumps(summary, indent=2, ensure_ascii=False))
