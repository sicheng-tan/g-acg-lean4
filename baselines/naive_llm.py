"""Baseline 1: Naive Frontier LLM (Antigravity `run_workflow` script).

Fair baseline for RQ2:
  - Same underlying frontier model (Gemini 4 Neon / `inherit`), same round & Lean retry budget,
    and the EXACT same zero-trust `LeanAuditor` (`lake --wfail`, zero sorry/native_decide,
    standard 3 axioms only) + post-hoc novelty Tier A-D grading.
  - NO LivingTheoryBase residual peeling, NO Cross-Scale Holdout Gate, NO CEGAR/Attribution,
    NO MAP-Elites margin hunter, NO Stage 3.5 executable verifier, NO Prove-or-Disprove split.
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
from g_acg.guardrails.grounding import LocalCorpusSearcher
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
        parts = ["Frontier", "Generated", "Baselines"] + parts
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


NAIVE_PROPOSE_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "conjecture_id": {"type": "string"},
        "statement": {"type": "string"},
        "kind": {"type": "string", "enum": ["necessary", "sufficient", "equivalence", "extremal"]},
        "target_module": {"type": "string"},
        "lean_statement": {"type": "string"},
        "proof_sketch": {"type": "string"},
    },
    "required": ["conjecture_id", "statement", "kind", "target_module", "lean_statement", "proof_sketch"],
}


wf_args = args if "args" in globals() and isinstance(args, dict) else {}
adapter_name = str(wf_args.get("adapter", "peg_solitaire_tree"))
adapter_kwargs = dict(wf_args.get("adapter_kwargs", {}))
num_rounds = int(wf_args.get("rounds", 1))
max_lean_retries = int(wf_args.get("max_lean_retries", 4))
lean_timeout_sec = int(wf_args.get("lean_timeout_sec", 360))
lean_threads = int(wf_args.get("lean_threads", 6))
run_id = str(wf_args.get("run_id", f"baseline_naive_llm_{adapter_name}_{int(time.time())}"))

LEAN_ROOT = _resolve_lean_root()
RUNS_DIR = Path(os.environ.get("G_ACG_RUNS_DIR", str(PKG_REPO_ROOT / "runs")))
run_dir = RUNS_DIR / run_id

adapter = get_adapter(adapter_name, **adapter_kwargs)
tb = LivingTheoryBase(run_dir=run_dir, domain_name=adapter.name, problem_type=adapter.problem_type.value)
auditor = LeanAuditor(project_root=LEAN_ROOT, lean_threads=lean_threads)
corpus_searcher = LocalCorpusSearcher()
router = StaticTierRouter(use_tiered_routing=False)  # Always strong model (`inherit`)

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
        "config": {"name": "baseline_naive_llm"},
    },
)
log(f"[Baseline: Naive Frontier LLM] run_id={run_id} | adapter={adapter_name} | rounds={num_rounds} | isolated={allowed_prefix}")

formalization_results: list[dict[str, Any]] = []

for r in range(1, num_rounds + 1):
    phase(f"Baseline Naive LLM R{r} — Free Conjecture Proposal")
    prior = [v.statement for v in tb.verified]
    prop_prompt = (
        "You are a mathematical researcher exploring an open problem directly without external search scripts.\n"
        f"{ISOLATION_RULES}"
        f"\n--- DOMAIN ---\n{adapter.domain_context_for_llm()}\n"
        f"\n--- ALREADY VERIFIED IN THIS SESSION ---\n{json.dumps(prior, ensure_ascii=False)}\n"
        "\nPropose ONE concrete, non-trivial new theorem in this domain that you can formalize cleanly "
        f"in Lean 4 under `{allowed_prefix}<ModuleName>` (zero sorry, zero native_decide)."
    )
    proposal = await _call_agent(
        prompt=prop_prompt,
        schema=NAIVE_PROPOSE_SCHEMA,
        role=f"Naive R{r} Propose (inherit)",
        model="inherit",
    )
    tb.weighted_model_cost += router.record("inducer_refiner", "inherit")
    tb.counters["llm_conjectures_proposed"] += 1
    tb.counters["candidates_evaluated"] += 1
    tb.log_trace("naive_proposal", {"round": r, "proposal": proposal})

    leaf = re.sub(r"[^A-Za-z0-9_]", "_", proposal["target_module"].split(".")[-1]) or "Conjecture"
    target_module = f"{allowed_prefix}{leaf}"
    target_file = _module_to_lean_path(LEAN_ROOT, target_module)
    target_file.parent.mkdir(parents=True, exist_ok=True)

    last_audit: dict[str, Any] | None = None
    certified = False
    for attempt in range(1, max_lean_retries + 1):
        phase(f"Baseline Naive LLM R{r} — Lean Attempt {attempt}/{max_lean_retries}")
        if attempt == 1:
            prompt = (
                "Formalize and prove your proposed theorem in Lean 4 (zero sorry, zero native_decide, "
                "must compile cleanly with `lake --wfail build`).\n"
                f"{ISOLATION_RULES}"
                f"\n{LEAN_435_CHEATSHEET}\n"
                f"Write the complete Lean 4 file to `{target_file}` using `write_file` (Overwrite: true).\n"
                f"Target module: `{target_module}`\n"
                f"Proposal: {json.dumps(proposal, ensure_ascii=False, indent=2)}\n"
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
                formalizer_plan={"target_module": target_module, "lean_statement": proposal["lean_statement"]},
                disprover_advice=None,
            )

        exec_out = await _call_agent(
            prompt=prompt,
            schema=FORMALIZER_EXEC_SCHEMA,
            role=f"Naive R{r} Lean A{attempt} (inherit)",
            model="inherit",
        )
        tb.weighted_model_cost += router.record("formalizer_concept", "inherit")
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
            # Post-hoc Tier A-D novelty grading (identical rubric as G-ACG!)
            hits = corpus_searcher.search_literature(proposal["statement"].split()[:4], max_hits=5)
            grade = await _call_agent(
                prompt=(
                    "Grade the novelty tier (Tier A/B/C/D) of this certified theorem strictly.\n"
                    f"Domain: {adapter.domain_context_for_llm()}\n"
                    f"Theorem: {proposal['statement']}\n"
                    f"Corpus hits: {json.dumps(hits, ensure_ascii=False)}\n"
                ),
                schema=GUIDE_FILTER_SCHEMA,
                role=f"Naive R{r} Post-Hoc Tier Grader (flash)",
                model="flash",
            )
            tier = (grade.get("decisions") or [{}])[0].get("tier", "Unclassified")
            tb.add_entry(
                statement=proposal["statement"],
                status="verified",
                kind=proposal["kind"],
                tier=tier,
                evidence={"attempt": attempt, "lean_audit": last_audit},
                lean_module=target_module,
                lean_theorems=exported,
            )
            break
        tb.counters["lean_audits_failed"] += 1

    formalization_results.append({"round": r, "certified": certified, "target_module": target_module})
    tb.record_gap(round_idx=r, normalized_gap=1.0, details={"baseline": "naive_llm"})
    tb.save()

summary = {
    "mode": "baseline_naive_llm",
    "run_id": run_id,
    "adapter": adapter_name,
    "ablation": "baseline_naive_llm",
    "rounds": num_rounds,
    "formalization_results": formalization_results,
    "model_router": router.summary(),
    "metrics": json.loads(tb.metrics_path.read_text(encoding="utf-8")),
}
(run_dir / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")
print(json.dumps(summary, indent=2, ensure_ascii=False))
