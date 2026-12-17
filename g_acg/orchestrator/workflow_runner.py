"""Path A Orchestrator: Native Antigravity `run_workflow` script for G-ACG v1.0 (P0-P2 complete).

Supports two seamless modes via `Args`:
  1. Full multi-round discovery + Stage 3.5 verification + Stage 5B/5C formalization:
     Args={"adapter": "weak_bruhat_type_d", "ablation": "full", "rounds": 2,
           "execute_lean": True, "max_lean_retries": 4, "run_id": "..."}
  2. Resume & formalize an existing run's blueprint (Stage 5B/5C only):
     Args={"formalize_from_run_id": "live_pathA_peg_tree_001", "max_lean_retries": 4}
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
    Path(__file__).resolve().parents[2]
    if "__file__" in globals()
    else Path.cwd().resolve()
)
if str(PKG_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_REPO_ROOT))


def _resolve_lean_project_root() -> Path:
    env = os.environ.get("G_ACG_LEAN_PROJECT_ROOT")
    if env:
        return Path(env)
    for parent in (PKG_REPO_ROOT, *PKG_REPO_ROOT.parents):
        if (parent / "lakefile.lean").exists() or (parent / "lakefile.toml").exists():
            return parent
    return PKG_REPO_ROOT


LEAN_PROJECT_ROOT = _resolve_lean_project_root()
RUNS_DIR = Path(os.environ.get("G_ACG_RUNS_DIR", str(PKG_REPO_ROOT / "runs")))

from g_acg.adapters import get_adapter
from g_acg.core.config import load_ablation_preset
from g_acg.core.engine import DeterministicStageEngine
from g_acg.core.theory_base import LivingTheoryBase
from g_acg.guardrails.grounding import LocalCorpusSearcher, MathlibSearcher
from g_acg.guardrails.lean_auditor import LeanAuditor
from g_acg.guardrails.model_router import StaticTierRouter
from g_acg.orchestrator.prompts import (
    FORMALIZER_EXEC_SCHEMA,
    FORMALIZER_PLAN_SCHEMA,
    GUIDE_FILTER_SCHEMA,
    INDUCER_REFINER_SCHEMA,
    ROUTER_SCOUT_SCHEMA,
    SUBGOAL_DISPROVER_SCHEMA,
    build_formalizer_plan_prompt,
    build_formalizer_repair_prompt,
    build_formalizer_write_prompt,
    build_guide_prompt,
    build_inducer_prompt,
    build_router_prompt,
    build_subgoal_disprover_prompt,
)


def module_to_lean_path(target_module: str) -> Path:
    parts = [p.strip() for p in target_module.split(".") if p.strip()]
    if not parts or parts[0] != "Frontier":
        parts = ["Frontier", "Generated"] + parts
    return LEAN_PROJECT_ROOT.joinpath(*parts[:-1], parts[-1] + ".lean")


def resolve_target_module(proposed_module: str, run_id: str, isolate: bool) -> str:
    """Optionally isolate generated Lean modules under `Frontier.Runs.Run_<run_id>.<Leaf>`."""
    mod = str(proposed_module or "Frontier.Generated.Conjecture").strip()
    parts = [p.strip() for p in mod.split(".") if p.strip()]
    if not parts:
        parts = ["Frontier", "Generated", "Conjecture"]
    if not isolate:
        return mod if parts[0] == "Frontier" else "Frontier.Generated." + ".".join(parts)
    leaf = re.sub(r"[^A-Za-z0-9_]", "_", parts[-1]) or "Conjecture"
    if not leaf[0].isalpha():
        leaf = "M_" + leaf
    safe_run = re.sub(r"[^A-Za-z0-9_]", "_", str(run_id or "default"))
    return f"Frontier.Runs.Run_{safe_run}.{leaf}"


async def call_agent_with_retry(
    *,
    max_retries: int = 3,
    base_delay_sec: float = 5.0,
    **kwargs: Any,
) -> Any:
    """Invoke `agent(...)` with automatic retry on transient network/TLS timeouts."""
    transient_markers = ("tls handshake timeout", "timeout", "connection reset", "eof", "503", "502", "unavailable")
    for attempt in range(1, max_retries + 1):
        try:
            return await agent(**kwargs)
        except Exception as exc:
            msg = str(exc).lower()
            if attempt < max_retries and any(m in msg for m in transient_markers):
                wait_s = base_delay_sec * attempt
                log(f"[retry] Transient agent error on attempt {attempt}/{max_retries} ({exc}); retrying in {wait_s:.0f}s...")
                await asyncio.sleep(wait_s)
                continue
            raise


def load_saved_plan_from_run(run_dir: Path) -> tuple[str, str, dict[str, Any], dict[str, Any]]:
    trace_path = run_dir / "trace.jsonl"
    if not trace_path.exists():
        raise FileNotFoundError(f"No trace.jsonl found in {run_dir}")
    adapter_name = "peg_solitaire_tree"
    ablation_name = "full"
    inducer_conjs: dict[str, dict[str, Any]] = {}
    recommended_id: str | None = None
    formalizer_plan: dict[str, Any] | None = None

    for line in trace_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        ev = rec.get("event")
        payload = rec.get("payload", {})
        if ev == "run_started":
            adapter_name = payload.get("adapter", adapter_name)
            ablation_name = payload.get("config", {}).get("name", ablation_name)
        elif ev == "inducer_output":
            for c in payload.get("output", {}).get("conjectures", []):
                inducer_conjs[c["id"]] = c
        elif ev == "guide_output":
            recommended_id = payload.get("output", {}).get("recommended_next_target_id")
            dec_map = {
                d["conjecture_id"]: d for d in payload.get("output", {}).get("decisions", [])
            }
            for cid, d in dec_map.items():
                if cid in inducer_conjs:
                    inducer_conjs[cid]["guide_decision"] = d
        elif ev == "formalizer_plan":
            formalizer_plan = payload.get("plan")

    if formalizer_plan is None:
        raise ValueError(f"No `formalizer_plan` event found in {trace_path}")
    selected = (
        inducer_conjs.get(recommended_id)
        if recommended_id and recommended_id in inducer_conjs
        else (next(iter(inducer_conjs.values())) if inducer_conjs else {"id": "RESUMED", "statement": formalizer_plan.get("lean_statement", "")})
    )
    return adapter_name, ablation_name, selected, formalizer_plan


async def run_stage_5bc_formalization(
    round_label: str,
    adapter: Any,
    tb: LivingTheoryBase,
    cfg: Any,
    router: StaticTierRouter,
    auditor: LeanAuditor,
    mathlib_searcher: MathlibSearcher,
    selected_conjecture: dict[str, Any],
    formalizer_plan: dict[str, Any],
    run_id: str = "default",
    isolate_lean_by_run_id: bool = True,
    max_lean_retries: int = 4,
    lean_timeout_sec: int = 360,
) -> dict[str, Any]:
    """Execute Stage 5B (Mathlib-grounded Lean writing) + Stage 5C (zero-trust audit, Prove-or-Disprove split, repair & hot-register)."""
    target_module = resolve_target_module(
        str(formalizer_plan.get("target_module", "Frontier.Generated.Conjecture")),
        run_id=run_id,
        isolate=isolate_lean_by_run_id,
    )
    safe_run = re.sub(r"[^A-Za-z0-9_]", "_", str(run_id or "default"))
    allowed_prefix = f"Frontier.Runs.Run_{safe_run}." if isolate_lean_by_run_id else None
    isolation_banner = (
        f"\nSTRICT BENCHMARK ISOLATION PROTOCOL (run_id={run_id}):\n"
        f"- Build strictly from `Mathlib.*` and modules YOU create inside `{allowed_prefix}*`.\n"
        "- NEVER read, inspect, copy, or import ANY files under other `Frontier/Runs/*`, "
        "`Frontier/PegSolitaire/`, `Frontier/WeakBruhat/`, `Frontier/g-acg-lean4/examples/`, or `Frontier/g-acg-lean4/runs/`.\n"
        "- Any cross-run `import Frontier.*` will automatically fail LeanAuditor.\n"
        if allowed_prefix
        else ""
    )
    effective_plan = dict(formalizer_plan)
    effective_plan["target_module"] = target_module
    formalizer_plan = effective_plan
    target_file = module_to_lean_path(target_module)
    target_file.parent.mkdir(parents=True, exist_ok=True)

    # P2 Upgrade: Pre-fetch real Mathlib v4.35 declarations before writing Lean code
    mathlib_hits: list[dict[str, Any]] = []
    if cfg.enable_novelty_grounding:
        kws = list(formalizer_plan.get("mathlib_keywords", [])) or list(
            selected_conjecture.get("literature_keywords", [])
        )
        mathlib_hits = mathlib_searcher.search_declarations(kws, max_hits=10)

    log(
        f"[Stage 5B/5C] Target module={target_module} -> {target_file} "
        f"(max_attempts={max_lean_retries}, mathlib_hits={len(mathlib_hits)})"
    )
    last_audit: dict[str, Any] | None = None
    last_exec: dict[str, Any] | None = None
    disprover_advice: dict[str, Any] | None = None
    certified = False

    for attempt in range(1, max_lean_retries + 1):
        phase(f"{round_label} — Stage 5B/5C Attempt {attempt}/{max_lean_retries}: Formalize & Audit")
        if attempt == 1:
            role_key = "formalizer_concept"
            tier = router.select_model(role_key)
            prompt = build_formalizer_write_prompt(
                domain_context=adapter.domain_context_for_llm() + isolation_banner,
                formalizer_plan=formalizer_plan,
                target_file_path=str(target_file),
                selected_conjecture=selected_conjecture,
                mathlib_hits=mathlib_hits,
            )
            card_role = f"{round_label} Lean Prover A{attempt} ({tier})"
        else:
            assert last_audit is not None
            diag_kinds = {d.get("kind") for d in last_audit.get("diagnostics", [])}
            is_deep = (
                ("unsolved_goals" in diag_kinds)
                or ("axiom_violation" in diag_kinds)
                or (attempt >= max_lean_retries)
            )
            # P1 Upgrade: Prove-or-Disprove Split on stuck unsolved_goals!
            disprover_advice = None
            if cfg.enable_prove_or_disprove_split and ("unsolved_goals" in diag_kinds):
                disp_tier = router.select_model("adversary_obstruction")
                stuck_diags = [
                    d for d in last_audit.get("diagnostics", []) if d.get("kind") == "unsolved_goals"
                ][:4]
                disprover_advice = await call_agent_with_retry(
                    prompt=build_subgoal_disprover_prompt(
                        target_module=target_module,
                        stuck_diagnostics=stuck_diags,
                        formalizer_plan=formalizer_plan,
                    ),
                    schema=SUBGOAL_DISPROVER_SCHEMA,
                    role=f"{round_label} Subgoal Disprover A{attempt} ({disp_tier})",
                    model=disp_tier,
                )
                tb.weighted_model_cost += router.record("adversary_obstruction", disp_tier)
                tb.log_trace("subgoal_disprover", {"attempt": attempt, "advice": disprover_advice})

            role_key = "formalizer_concept" if is_deep else "formalizer_syntax_fix"
            tier = router.select_model(role_key)
            prompt = build_formalizer_repair_prompt(
                target_module=target_module,
                target_file_path=str(target_file),
                attempt=attempt,
                max_attempts=max_lean_retries,
                audit_report=last_audit,
                formalizer_plan=formalizer_plan,
                disprover_advice=disprover_advice,
            )
            card_role = f"{round_label} Lean Repair A{attempt} ({tier})"

        exec_out = await call_agent_with_retry(
            prompt=prompt,
            schema=FORMALIZER_EXEC_SCHEMA,
            role=card_role,
            model=tier,
        )
        last_exec = exec_out
        tb.counters["lean_attempts_total"] += 1
        tb.log_trace(
            "formalizer_exec_attempt",
            {"attempt": attempt, "model_tier": tier, "output": exec_out},
        )

        if exec_out.get("status") == "abstain":
            tb.counters["abstentions"] += 1
            if cfg.enable_failure_feedback:
                tb.push_failure_feedback(
                    {
                        "source": "stage_5bc_abstain",
                        "attempt": attempt,
                        "target_module": target_module,
                        "reason": exec_out.get("abstain_reason"),
                        "blocking_subgoal": exec_out.get("blocking_subgoal"),
                    }
                )
            tb.weighted_model_cost += router.record(role_key, tier)
            log(f"[Stage 5B/5C] Attempt {attempt} ABSTAINED: {exec_out.get('abstain_reason')}")
            break

        exported = [str(t) for t in exec_out.get("exported_theorems", []) if str(t).strip()]
        log(f"[Stage 5C] Running LeanAuditor on {target_module} (theorems={exported})...")
        report = auditor.audit_target(
            lake_target=target_module,
            lean_files=[target_file],
            theorems_to_check=exported if exported else None,
            timeout_sec=lean_timeout_sec,
            allowed_frontier_prefix=allowed_prefix,
        )
        last_audit = report.to_dict()
        tb.log_trace("lean_audit_attempt", {"attempt": attempt, "report": last_audit})

        if report.fully_certified:
            certified = True
            tb.counters["lean_audits_passed"] += 1
            if attempt == 1:
                tb.counters["lean_first_pass_successes"] += 1
            tb.weighted_model_cost += router.record(role_key, tier)
            guide_tier = selected_conjecture.get("guide_decision", {}).get("tier", "Unclassified")
            ver_entry = tb.add_entry(
                statement=selected_conjecture.get("statement", target_module),
                status="verified",
                kind=selected_conjecture.get("kind", "necessary"),
                tier=guide_tier,
                evidence={
                    "conjecture_id": selected_conjecture.get("id"),
                    "attempts": attempt,
                    "lean_audit": last_audit,
                    "notes": exec_out.get("notes", ""),
                },
                lean_module=target_module,
                lean_theorems=exported,
            )
            # P0 Upgrade: Hot-register verified Python predicate so Round t+1 shrinks Delta_{t+1}!
            py_pred = str(selected_conjecture.get("python_predicate", "")).strip()
            if py_pred and selected_conjecture.get("kind") in ("sufficient", "necessary"):
                tb.register_verified_filter(
                    entry_id=ver_entry.entry_id,
                    kind=selected_conjecture["kind"],
                    name=target_module,
                    python_predicate=py_pred,
                )
            log(
                f"[Stage 5C] CERTIFIED ZERO-SORRY! module={target_module}, "
                f"theorems={exported}, attempt={attempt}/{max_lean_retries}"
            )
            break

        tb.counters["lean_audits_failed"] += 1
        tb.weighted_model_cost += router.record(role_key, tier)
        if cfg.enable_failure_feedback:
            tb.push_failure_feedback(
                {
                    "source": "lean_auditor_failure",
                    "attempt": attempt,
                    "target_module": target_module,
                    "build_ok": report.build_ok,
                    "forbidden_hits": report.forbidden_hits,
                    "nonstandard_axioms": report.nonstandard_axioms,
                    "diagnostics": last_audit.get("diagnostics", [])[:5],
                }
            )
        log(
            f"[Stage 5C] Attempt {attempt} FAILED audit: build_ok={report.build_ok}, "
            f"forbidden={len(report.forbidden_hits)}, axioms_ok={report.axioms_ok}, "
            f"diagnostics={len(report.diagnostics)}"
        )

    tb.save()
    return {
        "certified": certified,
        "target_module": target_module,
        "target_file": str(target_file),
        "last_exec": last_exec,
        "last_audit": last_audit,
    }


# =============================================================================
# Main Workflow Entry Point
# =============================================================================
wf_args = args if "args" in globals() and isinstance(args, dict) else {}
formalize_from_run_id = wf_args.get("formalize_from_run_id")
execute_lean = bool(wf_args.get("execute_lean", True))
max_lean_retries = int(wf_args.get("max_lean_retries", 4))
lean_timeout_sec = int(wf_args.get("lean_timeout_sec", 360))
lean_threads = int(wf_args.get("lean_threads", 6))
isolate_lean_by_run_id = bool(wf_args.get("isolate_lean_by_run_id", True))

auditor = LeanAuditor(project_root=LEAN_PROJECT_ROOT, lean_threads=lean_threads)
mathlib_searcher = MathlibSearcher(repo_root=LEAN_PROJECT_ROOT)
corpus_searcher = LocalCorpusSearcher()

if formalize_from_run_id:
    run_id = str(formalize_from_run_id)
    run_dir = RUNS_DIR / run_id
    adapter_name, ablation_name, selected_target, saved_plan = load_saved_plan_from_run(run_dir)
    adapter = get_adapter(adapter_name)
    cfg = load_ablation_preset(ablation_name)
    tb = LivingTheoryBase(
        run_dir=run_dir,
        domain_name=adapter.name,
        problem_type=adapter.problem_type.value,
    )
    # Hydrate Round-1 gap if crashed before first tb.save()
    if not tb.gap_history and (run_dir / "trace.jsonl").exists():
        for line in (run_dir / "trace.jsonl").read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            rec = json.loads(line)
            if rec.get("event") == "reconnaissance_complete":
                ss = rec.get("payload", {}).get("scale_summaries", {})
                if ss:
                    scales_int = sorted(int(k) for k in ss.keys())
                    tr_s = ss[str(scales_int[-2] if len(scales_int) >= 2 else scales_int[-1])]
                    pos_c = max(1, tr_s.get("target_positive_count", 1))
                    tb.record_gap(
                        round_idx=1,
                        normalized_gap=tr_s.get("residual_count", 0) / pos_c,
                        details={"hydrated_from_trace": True, "train_residual_count": tr_s.get("residual_count", 0)},
                    )
                break
    router = StaticTierRouter(use_tiered_routing=cfg.enable_static_tier_routing)
    log(
        f"[G-ACG Path A] Resuming run_id={run_id} for Stage 5B/5C formalization "
        f"of {selected_target.get('id')} -> {saved_plan.get('target_module')}"
    )
    formalization_result = await run_stage_5bc_formalization(
        round_label=f"R{max(1, tb.round_index)}",
        adapter=adapter,
        tb=tb,
        cfg=cfg,
        router=router,
        auditor=auditor,
        mathlib_searcher=mathlib_searcher,
        selected_conjecture=selected_target,
        formalizer_plan=saved_plan,
        run_id=run_id,
        isolate_lean_by_run_id=isolate_lean_by_run_id,
        max_lean_retries=max_lean_retries,
        lean_timeout_sec=lean_timeout_sec,
    )
    formalization_results: list[dict[str, Any]] = [formalization_result]
    continue_rounds = int(wf_args.get("continue_rounds", 0))
    if continue_rounds <= 0:
        summary_payload = {
            "mode": "resume_stage_5bc",
            "run_id": run_id,
            "run_dir": str(run_dir),
            "adapter": adapter_name,
            "ablation": ablation_name,
            "formalization_result": formalization_result,
            "model_router": router.summary(),
            "metrics": json.loads(tb.metrics_path.read_text(encoding="utf-8")),
        }
        (run_dir / "summary.json").write_text(
            json.dumps(summary_payload, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        log(f"[G-ACG Path A] Stage 5B/5C finished! certified={formalization_result['certified']}")
        print(json.dumps(summary_payload, indent=2, ensure_ascii=False))
        num_rounds = 0
        start_round = 1
    else:
        engine = DeterministicStageEngine(adapter=adapter, theory_base=tb, config=cfg)
        train_scales = tuple(wf_args.get("train_scales", adapter.default_train_scales))
        holdout_scale = int(wf_args.get("holdout_scale", adapter.default_holdout_scale))
        hunter_scales = tuple(wf_args.get("hunter_scales", adapter.default_hunter_scales))
        hunter_budget = int(wf_args.get("hunter_budget", 80))
        max_per_scale = int(wf_args.get("max_per_scale", 2500))
        start_round = max(2, tb.round_index + 1)
        num_rounds = start_round + continue_rounds - 1
else:
    adapter_name = str(wf_args.get("adapter", "weak_bruhat_type_d"))
    adapter_kwargs = dict(wf_args.get("adapter_kwargs", {}))
    ablation_name = str(wf_args.get("ablation", "full"))
    num_rounds = int(wf_args.get("rounds", 1))
    start_round = 1
    hunter_budget = int(wf_args.get("hunter_budget", 120))
    max_per_scale = int(wf_args.get("max_per_scale", 4000))
    run_id = str(wf_args.get("run_id", f"{adapter_name}_{ablation_name}_{int(time.time())}"))

    adapter = get_adapter(adapter_name, **adapter_kwargs)
    cfg = load_ablation_preset(ablation_name)
    train_scales = tuple(wf_args.get("train_scales", adapter.default_train_scales))
    holdout_scale = int(wf_args.get("holdout_scale", adapter.default_holdout_scale))
    hunter_scales = tuple(wf_args.get("hunter_scales", adapter.default_hunter_scales))

    run_dir = RUNS_DIR / run_id
    tb = LivingTheoryBase(
        run_dir=run_dir,
        domain_name=adapter.name,
        problem_type=adapter.problem_type.value,
    )
    engine = DeterministicStageEngine(adapter=adapter, theory_base=tb, config=cfg)
    router = StaticTierRouter(use_tiered_routing=cfg.enable_static_tier_routing)

    log(f"[G-ACG Path A v1.0] Starting run_id={run_id} | adapter={adapter_name} | ablation={ablation_name}")
    tb.log_trace("run_started", {"run_id": run_id, "adapter": adapter_name, "config": cfg.to_dict()})

    formalization_results = []

if num_rounds >= start_round:
    for r in range(start_round, num_rounds + 1):
        phase(f"Round {r} — Stage 1-2: Reconnaissance & Dynamic Peeling")
        recon = engine.run_reconnaissance_and_peeling(
            train_scales=train_scales,
            holdout_scale=holdout_scale,
            max_per_scale=max_per_scale,
        )
        log(
            f"Recon done: normalized_gap={recon['normalized_gap']:.4f}, "
            f"active_verified_filters={len(tb.active_verified_filters)}"
        )

        phase(f"Round {r} — Stage 3-B: CEGAR, Cross-Scale Holdout & Anti-Leakage Attribution")
        cegar_report = engine.run_cegar_and_holdout(
            train_evals=recon["train_evals"],
            holdout_evals=recon["holdout_evals"],
        )
        log(
            f"CEGAR done: mined={cegar_report.get('candidates_mined', 0)}, "
            f"survivors={cegar_report.get('survivors_count', 0)}, "
            f"killed={cegar_report.get('killed_mirages_count', 0)}, "
            f"holdout_gap={cegar_report.get('holdout_necessity_gap_size', 0)}, "
            f"leakage_warns={len(cegar_report.get('leakage_warnings', []))}"
        )

        phase(f"Round {r} — Stage 4: MAP-Elites Margin Witness Hunter")
        hunter_report = engine.run_margin_hunting(
            scales=hunter_scales,
            budget_per_slice=hunter_budget,
        )
        total_cex = sum(h["counterexamples_found"] for h in hunter_report.get("hunts", []))
        log(f"MarginHunter done across scales={hunter_scales}: counterexamples_found={total_cex}")

        phase(f"Round {r} — Cognitive Node 1: Router & Representation Scout")
        safe_run_r = re.sub(r"[^A-Za-z0-9_]", "_", str(run_id or "default"))
        iso_ctx = (
            f"\nSTRICT BENCHMARK ISOLATION PROTOCOL (run_id={run_id}): "
            f"Do NOT inspect or read files under other `Frontier/Runs/*` (except `Run_{safe_run_r}`), "
            "`Frontier/PegSolitaire/`, `Frontier/WeakBruhat/`, `Frontier/g-acg-lean4/examples/`, or `Frontier/g-acg-lean4/runs/`.\n"
            if isolate_lean_by_run_id
            else ""
        )
        router_tier = router.select_model("router_scout")
        router_plan = await call_agent_with_retry(
            prompt=build_router_prompt(
                domain_context=adapter.domain_context_for_llm() + iso_ctx,
                tb_snapshot=tb.compact_snapshot_for_llm(),
                recon_summary=recon["scale_summaries"],
            ),
            schema=ROUTER_SCOUT_SCHEMA,
            role=f"R{r} Router & Scout ({router_tier})",
            model=router_tier,
        )
        tb.kill_fast_rules = {
            "kill_fast_test": router_plan["kill_fast_test"],
            "upgrade_trigger": router_plan["upgrade_trigger"],
            "downgrade_trigger": router_plan["downgrade_trigger"],
        }
        tb.weighted_model_cost += router.record("router_scout", router_tier)
        tb.log_trace("router_plan", {"model_tier": router_tier, "plan": router_plan})
        log(f"Router focus: {router_plan['priority_focus']}")

        phase(f"Round {r} — Cognitive Node 2: Inducer & Refiner (Gemini 4 Neon)")
        inducer_tier = router.select_model("inducer_refiner")
        inducer_out = await call_agent_with_retry(
            prompt=build_inducer_prompt(
                domain_context=adapter.domain_context_for_llm() + iso_ctx,
                tb_snapshot=tb.compact_snapshot_for_llm(),
                residual_examples=recon["residual_examples"],
                cegar_report=cegar_report,
                hunter_report=hunter_report,
                router_plan=router_plan,
            ),
            schema=INDUCER_REFINER_SCHEMA,
            role=f"R{r} Inducer & Refiner ({inducer_tier})",
            model=inducer_tier,
        )
        tb.log_trace("inducer_output", {"model_tier": inducer_tier, "output": inducer_out})

        if inducer_out.get("abstain"):
            tb.counters["abstentions"] += 1
            tb.weighted_model_cost += router.record("inducer_refiner", inducer_tier)
            log(f"Inducer strategically ABSTAINED: {inducer_out.get('abstain_reason')}")
            tb.save()
            continue

        conjectures = inducer_out.get("conjectures", [])
        tb.counters["llm_conjectures_proposed"] += len(conjectures)
        tb.counters["candidates_evaluated"] += len(conjectures)
        log(f"Inducer proposed {len(conjectures)} conjecture(s).")

        # P0 Upgrade: Stage 3.5 Deterministic Executable Verifier Sandbox
        if cfg.enable_stage35_verifier:
            phase(f"Round {r} — Stage 3.5: Deterministic Conjecture Verifier Sandbox")
            stage35_results = engine.run_conjecture_verification(
                conjectures=conjectures,
                train_evals=recon["train_evals"],
                holdout_evals=recon["holdout_evals"],
            )
            passed_35 = sum(1 for x in stage35_results if x.get("passed_empirical_gate"))
            log(f"Stage 3.5 Sandbox: {passed_35}/{len(conjectures)} passed empirical gate on D_train & D_hold.")
        else:
            stage35_results = []
            log("Stage 3.5 Sandbox: disabled by ablation preset.")

        # P2 Upgrade: Local Corpus Literature Grounding Lookup for Guide
        corpus_hits: list[dict[str, Any]] = []
        if cfg.enable_novelty_grounding and conjectures:
            all_kws = [
                kw for c in conjectures for kw in c.get("literature_keywords", [])
            ]
            corpus_hits = corpus_searcher.search_literature(all_kws, max_hits=8)

        # Cognitive Node 3: Guide Filter & Novelty Grounding
        accepted_conjectures = list(conjectures)
        selected_target = conjectures[0] if conjectures else None

        if cfg.enable_guide_filter and conjectures:
            phase(f"Round {r} — Cognitive Node 3: Guide Filter & Novelty Grounding")
            guide_tier = router.select_model("guide_filter")
            guide_out = await call_agent_with_retry(
                prompt=build_guide_prompt(
                    domain_context=adapter.domain_context_for_llm(),
                    inducer_output=inducer_out,
                    tb_snapshot=tb.compact_snapshot_for_llm(),
                    stage35_verification=stage35_results,
                    corpus_grounding_hits=corpus_hits,
                ),
                schema=GUIDE_FILTER_SCHEMA,
                role=f"R{r} Guide & Grounding ({guide_tier})",
                model=guide_tier,
            )
            tb.log_trace("guide_output", {"model_tier": guide_tier, "output": guide_out})
            dec_map = {d["conjecture_id"]: d for d in guide_out.get("decisions", [])}
            s35_map = {x["conjecture_id"]: x for x in stage35_results}
            accepted_conjectures = []
            for c in conjectures:
                dec = dec_map.get(c["id"], {"accept": True, "tier": "Unclassified"})
                s35 = s35_map.get(c["id"], {})
                # Hard empirical gate: if Stage 3.5 ran executable code and FAILED, reject unconditionally!
                if s35.get("executable") and not s35.get("passed_empirical_gate"):
                    dec["accept"] = False
                if dec.get("accept"):
                    c_copy = dict(c)
                    c_copy["guide_decision"] = dec
                    c_copy["stage35"] = s35
                    accepted_conjectures.append(c_copy)
                    tb.add_entry(
                        statement=c["statement"],
                        status="hypothesized",
                        kind=c["kind"],
                        tier=dec.get("tier", "Unclassified"),
                        evidence={"formal_sketch": c["formal_sketch"], "guide": dec, "stage35": s35},
                    )
                else:
                    tb.counters["llm_killed_by_guide"] += 1
                    tb.counters["conjectures_killed_by_guide"] += 1
            rec_id = guide_out.get("recommended_next_target_id")
            selected_target = next(
                (c for c in accepted_conjectures if c["id"] == rec_id),
                accepted_conjectures[0] if accepted_conjectures else None,
            )
            tb.weighted_model_cost += router.record("guide_filter", guide_tier)
            tb.weighted_model_cost += router.record("inducer_refiner", inducer_tier)
            log(
                f"Guide accepted {len(accepted_conjectures)}/{len(conjectures)} conjectures; "
                f"recommended target={selected_target['id'] if selected_target else 'NONE'}"
            )
        else:
            tb.weighted_model_cost += router.record("inducer_refiner", inducer_tier)
            for c in conjectures:
                tb.add_entry(
                    statement=c["statement"],
                    status="hypothesized",
                    kind=c["kind"],
                    evidence={"formal_sketch": c["formal_sketch"]},
                )

        # Stage 5A: Dual-Track Formalizer Blueprint
        if selected_target is not None:
            phase(f"Round {r} — Stage 5A: Dual-Track Formalizer Blueprint")
            form_tier = router.select_model("formalizer_concept")
            form_plan = await call_agent_with_retry(
                prompt=build_formalizer_plan_prompt(
                    domain_context=adapter.domain_context_for_llm(),
                    selected_conjecture=selected_target,
                    tb_snapshot=tb.compact_snapshot_for_llm(),
                    enable_dual_track=True,
                ),
                schema=FORMALIZER_PLAN_SCHEMA,
                role=f"R{r} Formalizer Architect ({form_tier})",
                model=form_tier,
            )
            tb.log_trace("formalizer_plan", {"model_tier": form_tier, "plan": form_plan})
            if form_plan.get("track") == "abstain":
                tb.counters["abstentions"] += 1
                if cfg.enable_failure_feedback:
                    tb.push_failure_feedback(
                        {
                            "source": "formalizer_abstain",
                            "target": selected_target["id"],
                            "reason": form_plan.get("abstain_reason"),
                            "subgoals": form_plan.get("prove_or_disprove_subgoals", []),
                        }
                    )
                log(f"Formalizer ABSTAINED: {form_plan.get('abstain_reason')}")
                tb.weighted_model_cost += router.record("formalizer_concept", form_tier)
            else:
                log(
                    f"Formalizer selected track='{form_plan['track']}' -> {form_plan['target_module']} "
                    f"with {len(form_plan.get('prove_or_disprove_subgoals', []))} split subgoals."
                )
                tb.weighted_model_cost += router.record("formalizer_concept", form_tier)
                tb.save()
                if execute_lean:
                    f_res = await run_stage_5bc_formalization(
                        round_label=f"R{r}",
                        adapter=adapter,
                        tb=tb,
                        cfg=cfg,
                        router=router,
                        auditor=auditor,
                        mathlib_searcher=mathlib_searcher,
                        selected_conjecture=selected_target,
                        formalizer_plan=form_plan,
                        run_id=run_id,
                        isolate_lean_by_run_id=isolate_lean_by_run_id,
                        max_lean_retries=max_lean_retries,
                        lean_timeout_sec=lean_timeout_sec,
                    )
                    formalization_results.append(f_res)

        tb.save()

    summary_payload = {
        "mode": "full_loop",
        "run_id": run_id,
        "run_dir": str(run_dir),
        "adapter": adapter_name,
        "ablation": ablation_name,
        "rounds": num_rounds,
        "formalization_results": formalization_results,
        "model_router": router.summary(),
        "metrics": json.loads(tb.metrics_path.read_text(encoding="utf-8")),
    }
    (run_dir / "summary.json").write_text(
        json.dumps(summary_payload, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    log(f"[G-ACG Path A v1.0] Complete! Artifacts saved to {run_dir}")
    print(json.dumps(summary_payload, indent=2, ensure_ascii=False))
