"""Comprehensive mathematical & engineering test suite for G-ACG v1.0 (P0-P2 complete)."""

from __future__ import annotations

import ast
import shutil
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from g_acg.adapters.near_skolem import (
    NearSkolemAdapter,
    near_skolem_validate,
    solve_near_skolem_backtrack,
)
from g_acg.adapters.peg_solitaire_tree import PegSolitaireTreeAdapter, enumerate_unlabeled_trees
from g_acg.adapters.tree_independence_poly import (
    TreeIndependencePolyAdapter,
    normalized_lc_ratio,
    tree_independence_poly,
)
from g_acg.adapters.weak_bruhat_type_d import (
    WeakBruhatTypeDAdapter,
    coxeter_length_d,
    inv_signed,
    lower_interval_poly_d,
    poincare_d,
)
from g_acg.core.cegar_miner import AttributionProbe
from g_acg.core.config import load_ablation_preset
from g_acg.core.engine import DeterministicStageEngine
from g_acg.core.theory_base import LivingTheoryBase
from g_acg.core.verifier_sandbox import ConjectureVerifierSandbox, validate_safe_python
from g_acg.guardrails.experiment_report import collect_run_metrics, render_markdown_table
from g_acg.guardrails.grounding import LocalCorpusSearcher, MathlibSearcher
from g_acg.guardrails.lean_auditor import LeanAuditor, _run_with_pgroup_timeout
from g_acg.guardrails.model_router import StaticTierRouter
from g_acg.plugins.kronecker_replay import (
    generate_kronecker_valley_replay_module,
    kronecker_pack_poly,
    kronecker_unpack_poly,
)
from g_acg.plugins.polynomial import PolyMarginFunctions, PolyUtils
from g_acg.plugins.program_evolver import ProgramEvolutionArchive, ast_structural_fingerprint


def test_core_purity() -> None:
    """Verify `core/` stays strictly domain-agnostic (zero polynomial/domain leaks)."""
    core_dir = REPO_ROOT / "g_acg" / "core"
    forbidden_tokens = ("PolyUtils", "kronecker", "ranksymmetric", "phi2_quotient", "unimodality_margin")
    for py_file in sorted(core_dir.glob("*.py")):
        src = py_file.read_text(encoding="utf-8")
        for tok in forbidden_tokens:
            assert tok not in src, f"Domain leak '{tok}' found in {py_file.name}"
    print("[PASS] test_core_purity")


def test_poly_and_obstructions() -> None:
    p_orb4 = [1, 3, 6, 9, 10, 10, 9, 6, 3, 1]
    assert PolyUtils.is_palindromic(p_orb4)
    assert PolyUtils.eval_at(p_orb4, -1) == 0
    assert PolyUtils.eval_at(p_orb4, 1) == 58
    assert max(PolyUtils.prime_factors(58)) == 29 > PolyUtils.degree(p_orb4) + 1
    is_cyc, _ = PolyUtils.is_cyclotomic_product(p_orb4)
    assert not is_cyc

    p_phi2 = PolyUtils.mul([1, 1], [1, 3, 1])
    assert PolyUtils.eval_at(p_phi2, -1) == 0
    k, q_neg1 = PolyUtils.phi2_quotient_eval_neg_one(p_phi2)
    assert k == 1 and q_neg1 == -1

    assert PolyMarginFunctions.unimodality_margin([1, 5, 19, 18, 19, 5, 1]) == -1.0
    assert PolyMarginFunctions.unimodality_margin([1, 2, 2, 2, 1]) == 0.0
    assert PolyMarginFunctions.unimodality_margin([1, 2, 3, 3, 2, 1]) == 1.0
    print("[PASS] test_poly_and_obstructions")


def test_type_d_algebra() -> None:
    w0_d4 = (-1, -2, -3, -4)
    assert coxeter_length_d(w0_d4) == 12
    poly_w0, sz = lower_interval_poly_d(w0_d4)
    assert sz == 192 and poly_w0 == poincare_d(4)
    w0_d3 = (1, -2, -3)
    assert coxeter_length_d(w0_d3) == 6
    poly_d3, sz3 = lower_interval_poly_d(w0_d3)
    assert sz3 == 24 and poly_d3 == poincare_d(3)
    adapter = WeakBruhatTypeDAdapter()
    all_d3 = list(adapter.enumerate(3))
    assert len(all_d3) == 24
    for w in all_d3:
        assert inv_signed(inv_signed(w)) == w
    print("[PASS] test_type_d_algebra")


def test_peg_solitaire_ground_truth() -> None:
    expected_total = {3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47}
    expected_solvable = {3: 1, 4: 1, 5: 1, 6: 3, 7: 6, 8: 11, 9: 24}
    adapter = PegSolitaireTreeAdapter()
    for n in range(3, 10):
        trees = enumerate_unlabeled_trees(n)
        assert len(trees) == expected_total[n]
        solv = sum(1 for t in trees if adapter.eval((n, t)).target_holds)
        assert solv == expected_solvable[n]
    print("[PASS] test_peg_solitaire_ground_truth")


def test_p0_stage35_dynamic_peeling_and_antileakage() -> None:
    # 1. AST security check blocks imports & dunder access, while allowing defensive try/except + isinstance/next/iter
    assert len(validate_safe_python("import os\ndef check(ev): return True")) > 0
    assert len(validate_safe_python("def check(ev): return ev.__class__ is dict")) > 0
    safe_try = (
        "def check(ev):\n"
        "    try:\n"
        "        x = int(ev['scale'])\n"
        "        return isinstance(x, int) and next(iter({x})) == x\n"
        "    except ValueError:\n"
        "        return False\n"
    )
    assert validate_safe_python(safe_try) == []

    tmp = Path(tempfile.mkdtemp(prefix="g_acg_p0_"))
    try:
        cfg = load_ablation_preset("full")
        adapter = PegSolitaireTreeAdapter()
        tb = LivingTheoryBase(tmp / "peg_p0", adapter.name, adapter.problem_type.value)
        eng = DeterministicStageEngine(adapter, tb, cfg)
        recon1 = eng.run_reconnaissance_and_peeling(train_scales=(4, 5, 6, 7), holdout_scale=8)
        cegar1 = eng.run_cegar_and_holdout(recon1["train_evals"], recon1["holdout_evals"])
        gap_before = cegar1["holdout_necessity_gap_size"]
        assert gap_before == 7

        # 2. Stage 3.5 kills an overclaimed sufficient conjecture (is_caterpillar has FP > 0!)
        bogus_conj = {
            "id": "CONJ-BOGUS",
            "kind": "sufficient",
            "python_predicate": "def check(ev): return ev['features']['is_caterpillar']",
        }
        # 3. Stage 3.5 passes CONJ-0002 (bipartite_leaf_excess <= 0 computed purely from edges!)
        bipartite_code = """
def check(ev):
    n = ev['scale']
    edges = ev['metadata']['edges']
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color = [-1] * n
    color[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if color[v] == -1:
                color[v] = 1 - color[u]
                q.append(v)
    A = [i for i in range(n) if color[i] == 0]
    B = [i for i in range(n) if color[i] == 1]
    LA = [i for i in A if len(adj[i]) == 1]
    LB = [i for i in B if len(adj[i]) == 1]
    return len(LA) <= len(B) and len(LB) <= len(A)
"""
        valid_conj = {
            "id": "CONJ-0002",
            "kind": "necessary",
            "python_predicate": bipartite_code,
        }
        s35 = eng.run_conjecture_verification(
            [bogus_conj, valid_conj], recon1["train_evals"], recon1["holdout_evals"]
        )
        assert s35[0]["passed_empirical_gate"] is False and s35[0]["holdout"]["fp"] > 0
        assert s35[1]["passed_empirical_gate"] is True and s35[1]["holdout"]["fn"] == 0

        # 4. Hot-register VER-0011 -> Round 2 necessity gap MUST drop strictly!
        tb.register_verified_filter("VER-0011", "necessary", "BipartiteLeafBound", bipartite_code)
        cegar2 = eng.run_cegar_and_holdout(recon1["train_evals"], recon1["holdout_evals"])
        gap_after = cegar2["holdout_necessity_gap_size"]
        assert gap_after < gap_before, f"Expected gap drop, got {gap_before} -> {gap_after}"

        # 5. Anti-Leakage Audit catches injected target leakage in AttributionProbe!
        pos = [e for e in recon1["holdout_evals"] if e.target_holds]
        neg = [e for e in recon1["holdout_evals"] if not e.target_holds]
        for e in pos:
            e.raw_vector["secret_target_leak"] = 1.0
        for e in neg:
            e.raw_vector["secret_target_leak"] = 0.0
        probe = AttributionProbe()
        ranked = probe.rank_discriminative_motifs(pos, neg, top_k=5, strip_leakage=True)
        assert all(m["motif"] != "secret_target_leak" for m in ranked)
        assert any(w["motif"] == "secret_target_leak" for w in probe.last_leakage_warnings)
        print(f"[PASS] test_p0_stage35_dynamic_peeling_and_antileakage (gap {gap_before} -> {gap_after})")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def test_p1_near_skolem_program_evolver_and_replay() -> None:
    # 1. Near-Skolem exact counts matching Frontier/main.pdf p. 61: m=2,3 -> 0; m=4 -> 8; m=5 -> 92
    c2, w2 = solve_near_skolem_backtrack(2, count_all=True)
    c3, w3 = solve_near_skolem_backtrack(3, count_all=True)
    c4, w4 = solve_near_skolem_backtrack(4, count_all=True)
    c5, w5 = solve_near_skolem_backtrack(5, count_all=True)
    assert (c2, c3, c4, c5) == (0, 0, 8, 92), f"Got {(c2, c3, c4, c5)}"
    assert w2 is None and w3 is None and w4 is not None and w5 is not None
    ok4, v4, _ = near_skolem_validate(4, w4)
    assert ok4 and v4 == 0
    adapter_sk = NearSkolemAdapter()
    ev6 = adapter_sk.eval(next(iter(adapter_sk.enumerate(6))))
    assert ev6.target_holds and ev6.covered_by_known == "silvesan_shalaby_thm31_mod4_eq_2"

    # 2. ProgramEvolutionArchive + AST novelty rejection sampling
    evo = ProgramEvolutionArchive()
    p1 = "def construct(n):\n    return [i for i in range(n)]\n"
    p1_renamed = "def construct(k):\n    return [x for x in range(k)]\n"
    assert ast_structural_fingerprint(p1) == ast_structural_fingerprint(p1_renamed)
    r1 = evo.evaluate_and_insert("P1", p1, [3, 4], lambda n, obj: (len(obj) == n, float(len(obj))))
    r2 = evo.evaluate_and_insert("P2", p1_renamed, [3, 4], lambda n, obj: (len(obj) == n, float(len(obj))))
    assert r1["status"] == "inserted_elite"
    assert r2["status"] == "rejected_duplicate"

    # 3. Track 2 Kronecker packing + Lean 4 zero-native_decide certificate generator
    coeffs = [1, 5, 19, 18, 19, 5, 1]
    packed = kronecker_pack_poly(coeffs, bits_per_coeff=12)
    assert kronecker_unpack_poly(packed, len(coeffs) - 1, bits_per_coeff=12) == coeffs
    lean_code = generate_kronecker_valley_replay_module(
        module_name="Frontier.Generated.TestValley",
        witness_name="permB8Test",
        coeffs=coeffs,
        valley_triple=(2, 3, 4),
        bits_per_coeff=12,
    )
    assert "module" in lean_code and "native_decide" not in lean_code and "sorry" not in lean_code
    print("[PASS] test_p1_near_skolem_program_evolver_and_replay")


def test_guardrails_router_grounding_lean_and_report() -> None:
    # 1. Deterministic StaticTierRouter cost savings check
    router = StaticTierRouter(use_tiered_routing=True)
    assert router.select_model("guide_filter") == "flash"
    assert router.select_model("inducer_refiner") == "inherit"
    c1 = router.record("guide_filter", "flash")
    c2 = router.record("inducer_refiner", "inherit")
    assert c1 == 1.0 and c2 == 4.0
    assert router.summary()["cost_savings_ratio"] > 0.0

    router_all = StaticTierRouter(use_tiered_routing=False)
    assert router_all.select_model("guide_filter") == "inherit"

    # 2. MathlibSearcher (real local Mathlib if present, plus self-contained fixture for CI) & LocalCorpusSearcher
    ms = MathlibSearcher()
    if ms.mathlib_dir.is_dir():
        mhits = ms.search_declarations(["IsBipartiteWith", "coloringTwo"], subdir="Combinatorics/SimpleGraph", max_hits=6)
        assert len(mhits) >= 1, "Expected Mathlib hits in SimpleGraph"
    else:
        tmp_ml = Path(tempfile.mkdtemp(prefix="g_acg_mathlib_fixture_"))
        try:
            (tmp_ml / "Mathlib").mkdir(parents=True, exist_ok=True)
            (tmp_ml / "Mathlib" / "Demo.lean").write_text(
                "public theorem demo_bipartite_bound : True := trivial\n",
                encoding="utf-8",
            )
            mhits = MathlibSearcher(repo_root=tmp_ml).search_declarations(["demo_bipartite_bound"], max_hits=4)
            assert len(mhits) == 1
        finally:
            shutil.rmtree(tmp_ml, ignore_errors=True)
    cs = LocalCorpusSearcher()
    chits = cs.search_literature(["Skolem", "Bruhat"], max_hits=5)
    assert len(chits) >= 1, "Expected local docs literature hits"

    # 3. Experiment report generator over bundled example runs
    rows = collect_run_metrics(REPO_ROOT / "examples" / "runs")
    md = render_markdown_table(rows)
    assert "| Run ID |" in md

    # 4. LeanAuditor error + warning parser
    sample_err = (
        "warning: Frontier/Foo.lean:10:2: `if_neg` has been deprecated\n"
        "error: Frontier/Foo.lean:42:4: unsolved goals\n"
        "n : Nat\n"
        "⊢ n + 1 = 1 + n\n"
    )
    diags = LeanAuditor.parse_lean_errors(sample_err)
    assert len(diags) == 2 and diags[0].kind == "warning" and diags[1].kind == "unsolved_goals"

    # 5. workflow_runner.py + baseline workflow scripts top-level await syntax check
    for rel in (
        "g_acg/orchestrator/workflow_runner.py",
        "baselines/naive_llm.py",
        "baselines/syntax_self_play.py",
    ):
        src = (REPO_ROOT / rel).read_text(encoding="utf-8")
        compile(src, rel, "exec", flags=ast.PyCF_ALLOW_TOP_LEVEL_AWAIT)

    # 6. Safe subscript deletion allowed; non-subscript deletion blocked
    assert validate_safe_python("def check(ev):\n    d = {'a': 1}\n    del d['a']\n    return len(d) == 0") == []
    assert len(validate_safe_python("def check(ev):\n    x = 1\n    del x\n    return True")) > 0

    # 7. rp_acg_v1 preset check
    cfg_v1 = load_ablation_preset("rp_acg_v1")
    assert cfg_v1.enable_peeling and cfg_v1.enable_holdout and not cfg_v1.enable_stage35_verifier

    # 8. Resource guardrails: Stage 3.5 timeout catches infinite loops, maxHeartbeats scanner, pgroup timeout
    sb = ConjectureVerifierSandbox(timeout_sec=0.25)
    ad_peg = PegSolitaireTreeAdapter()
    dummy_ev = [ad_peg.eval((4, ((0, 1), (1, 2), (2, 3))))]
    t_res = sb.verify_conjecture(
        {"id": "CONJ-LOOP", "kind": "sufficient", "python_predicate": "def check(ev):\n    while True:\n        pass\n"},
        dummy_ev,
        dummy_ev,
    )
    assert t_res["passed_empirical_gate"] is False and t_res.get("verdict") == "timeout"

    tmp_hb = Path(tempfile.mkdtemp(prefix="g_acg_hb_"))
    try:
        bad_lean = tmp_hb / "Bad.lean"
        bad_lean.write_text(
            "public import Mathlib.Data.Finset.Basic\n"
            "public import Frontier.Runs.Run_iso_test.ModFourZero\n"
            "public import Frontier.PegSolitaire.DoublyPointedExtension\n"
            "set_option maxHeartbeats 0\nset_option maxHeartbeats 1000000\nset_option maxHeartbeats 400000\n",
            encoding="utf-8",
        )
        hits = LeanAuditor(project_root=tmp_hb).scan_forbidden_constructs(
            [bad_lean],
            allowed_frontier_prefix="Frontier.Runs.Run_iso_test.",
        )
        tokens = [h["token"] for h in hits]
        assert len(hits) == 3, f"Expected 2 maxHeartbeats + 1 cross_run_import hit, got {hits}"
        assert "cross_run_import:Frontier.PegSolitaire.DoublyPointedExtension" in tokens
    finally:
        shutil.rmtree(tmp_hb, ignore_errors=True)

    rc, _, _, timed_out = _run_with_pgroup_timeout(["python3", "-c", "import time; time.sleep(5)"], str(REPO_ROOT), timeout_sec=1)
    assert timed_out is True and rc == -1
    print(f"[PASS] test_guardrails_router_grounding_lean_and_report (mathlib_hits={len(mhits)}, runs={len(rows)})")


def test_type_iii_tree_independence_poly_and_baselines() -> None:
    # Exact DP ground truth on P_4, P_5, K_{1,4}
    assert tree_independence_poly(4, ((0, 1), (1, 2), (2, 3))) == [1, 4, 3]
    assert tree_independence_poly(5, ((0, 1), (1, 2), (2, 3), (3, 4))) == [1, 5, 6, 1]
    assert tree_independence_poly(5, ((0, 1), (0, 2), (0, 3), (0, 4))) == [1, 5, 6, 4, 1]
    assert normalized_lc_ratio([1, 5, 6, 1]) > 0.0
    assert normalized_lc_ratio([1, 10, 20, 41, 1]) < 0.0

    ad = TreeIndependencePolyAdapter(target_mode="log_concave")
    ev_p5 = ad.eval((5, ((0, 1), (1, 2), (2, 3), (3, 4))))
    assert ev_p5.target_holds and ev_p5.covered_by_known == "path_claw_free_heilmann_lieb"
    ev_k14 = ad.eval((5, ((0, 1), (0, 2), (0, 3), (0, 4))))
    assert ev_k14.target_holds and ev_k14.covered_by_known == "star_binomial"

    tmp = Path(tempfile.mkdtemp(prefix="g_acg_type3_"))
    try:
        tb = LivingTheoryBase(tmp / "t3", ad.name, ad.problem_type.value)
        eng = DeterministicStageEngine(ad, tb, load_ablation_preset("full"))
        recon = eng.run_reconnaissance_and_peeling(train_scales=(5, 6), holdout_scale=7)
        assert recon["scale_summaries"][6]["canonical_count"] == 6
        hunt = eng.run_margin_hunting(scales=(12,), budget_per_slice=25, slices=["full", "broom_star"])
        assert len(hunt["hunts"]) == 2
        print("[PASS] test_type_iii_tree_independence_poly_and_baselines")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def test_api_runner_mock_e2e() -> None:
    import asyncio
    import json
    import os
    from g_acg.orchestrator.api_runner import (
        UsageLedger,
        _exec_tool,
        build_api_agent,
        extract_json,
        run_script_via_api,
    )
    from g_acg.orchestrator.prompts import FORMALIZER_EXEC_SCHEMA

    # 1. Exact Token / Cache-Hit / USD metering
    ledger = UsageLedger(pricing_tier="off_peak")
    ledger.record(
        "Lean Prover",
        "deepseek-flash",
        {
            "prompt_tokens": 100_000,
            "prompt_cache_hit_tokens": 80_000,
            "completion_tokens": 10_000,
            "completion_tokens_details": {"reasoning_tokens": 6_000},
        },
        tools_n=2,
    )
    # 20K miss * 0.15/1M + 80K hit * 0.003/1M + 10K out * 0.60/1M = 0.003 + 0.00024 + 0.006 = 0.00924
    assert abs(ledger.totals["estimated_usd"] - 0.00924) < 1e-6, ledger.totals
    assert ledger.totals["reasoning_tokens"] == 6_000 and ledger.totals["tool_calls"] == 2
    assert extract_json("Sure!\n```json\n{\"ok\": true}\n```")["ok"] is True

    # 2. Tool isolation sandbox & multi-turn tool-call loop
    tmp = Path(tempfile.mkdtemp(prefix="g_acg_api_test_"))
    old_runs_dir = os.environ.get("G_ACG_RUNS_DIR")
    old_lean_root = os.environ.get("G_ACG_LEAN_PROJECT_ROOT")
    try:
        os.environ["G_ACG_RUNS_DIR"] = str(tmp / "runs")
        os.environ["G_ACG_LEAN_PROJECT_ROOT"] = str(tmp)
        allowed_dir = (tmp / "Frontier" / "Runs" / "Run_mock_iso").resolve()
        outside = tmp / "Frontier" / "PegSolitaire" / "Secret.lean"
        outside.parent.mkdir(parents=True, exist_ok=True)
        outside.write_text("-- secret\n", encoding="utf-8")
        aud = LeanAuditor(project_root=tmp)
        assert "blocked" in _exec_tool("read_file", {"path": str(outside)}, allowed_dir, tmp, aud, "Frontier.Runs.Run_mock_iso.")
        assert "blocked" in _exec_tool("write_file", {"path": str(outside), "content": "x"}, allowed_dir, tmp, aud, "Frontier.Runs.Run_mock_iso.")
        own_file = allowed_dir / "Demo.lean"
        assert _exec_tool("write_file", {"path": str(own_file), "content": "theorem a : True := trivial\n"}, allowed_dir, tmp, aud, "Frontier.Runs.Run_mock_iso.").startswith("OK:")
        assert _exec_tool("edit_file", {"path": str(own_file), "target": "theorem a", "replacement": "theorem b"}, allowed_dir, tmp, aud, "Frontier.Runs.Run_mock_iso.").startswith("OK:")
        assert "theorem b" in own_file.read_text(encoding="utf-8")

        class _MockClient:
            url = "https://mock.api/v1/chat/completions"
            temperature = 0.2
            seed = 7
            def __init__(self) -> None:
                self.step = 0
            def chat(self, model, messages, tools=None, json_mode=False):
                self.step += 1
                u = {"prompt_tokens": 1000, "prompt_cache_hit_tokens": 500, "completion_tokens": 200}
                if tools and self.step == 1:
                    return {"choices": [{"message": {"role": "assistant", "content": "", "tool_calls": [{"id": "tc1", "type": "function", "function": {"name": "write_file", "arguments": json.dumps({"path": str(own_file), "content": "theorem c : True := trivial\n"})}}]}}], "usage": u}
                if tools:
                    return {"choices": [{"message": {"role": "assistant", "content": json.dumps({"status": "implemented", "target_module": "Frontier.Runs.Run_mock_iso.Demo", "file_path": str(own_file), "exported_theorems": ["c"], "blocking_subgoal": "", "abstain_reason": "", "notes": "ok"})}}], "usage": u}
                # End-to-end G-ACG Round 1 dry run (Router -> Inducer ABSTAIN)
                if "ROUTER" in messages[1]["content"].upper() or "kill_fast_test" in messages[1]["content"]:
                    payload = {"confirmed_problem_type": "type_II_construction", "kill_fast_test": "test", "upgrade_trigger": "up", "downgrade_trigger": "down", "representation_shift_needed": False, "representation_shift_proposal": "", "priority_focus": "mock"}
                else:
                    payload = {"conjectures": [], "new_invariant_definitions": [], "abstain": True, "abstain_reason": "mock_e2e_ok"}
                return {"choices": [{"message": {"role": "assistant", "content": json.dumps(payload)}}], "usage": u}

        # Verify tool loop
        mc = _MockClient()
        ag = build_api_agent(mc, ledger, "deepseek-flash", "deepseek-flash", "mock_iso", tmp, max_tool_turns=4)
        out = asyncio.run(ag(prompt="Write Demo.lean", schema=FORMALIZER_EXEC_SCHEMA, role="MockProver", model="inherit"))
        assert out["status"] == "implemented" and "theorem c" in own_file.read_text(encoding="utf-8")

        # Verify full workflow_runner.py injection via run_script_via_api
        mc2 = _MockClient()
        mc2.step = 10
        usage = run_script_via_api(
            "g_acg",
            {"adapter": "near_skolem", "ablation": "full", "rounds": 1, "execute_lean": False, "run_id": "mock_api_e2e"},
            mc2,
            strong_model="deepseek-flash",
            fast_model="deepseek-flash",
        )
        assert usage["totals"]["requests"] == 2
        assert (tmp / "runs" / "mock_api_e2e" / "api_usage.json").exists()
        summ = json.loads((tmp / "runs" / "mock_api_e2e" / "summary.json").read_text(encoding="utf-8"))
        assert "api_usage" in summ and summ["api_usage"]["totals"]["requests"] == 2
        print("[PASS] test_api_runner_mock_e2e")
    finally:
        if old_runs_dir is None:
            os.environ.pop("G_ACG_RUNS_DIR", None)
        else:
            os.environ["G_ACG_RUNS_DIR"] = old_runs_dir
        if old_lean_root is None:
            os.environ.pop("G_ACG_LEAN_PROJECT_ROOT", None)
        else:
            os.environ["G_ACG_LEAN_PROJECT_ROOT"] = old_lean_root
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    test_core_purity()
    test_poly_and_obstructions()
    test_type_d_algebra()
    test_peg_solitaire_ground_truth()
    test_p0_stage35_dynamic_peeling_and_antileakage()
    test_p1_near_skolem_program_evolver_and_replay()
    test_guardrails_router_grounding_lean_and_report()
    test_type_iii_tree_independence_poly_and_baselines()
    test_api_runner_mock_e2e()
    print("ALL G-ACG v1.0-frozen (CORE + PLUGINS + GUARDRAILS + 4 ADAPTERS + BASELINES + API RUNNER) TESTS PASSED!")
