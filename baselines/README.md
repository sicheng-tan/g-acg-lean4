# Fair Baselines for Controlled Paper Evaluation (RQ2)

All 4 baselines share the **exact same** model backbone (Gemini 4 Neon), round/retry budget,
zero-trust `LeanAuditor` (`lake --wfail build`, zero `sorry`/`native_decide`, standard 3 axioms),
novelty Tier A–D rubric, and `metrics.json` schema consumed by `g_acg.guardrails.experiment_report`.

| Baseline | Script / Preset | What Is Enabled | What Is Removed |
| :--- | :--- | :--- | :--- |
| **B-1: Naive Frontier LLM** | `baselines/naive_llm.py` (`run_workflow`) | Free-form Gemini 4 Neon conjecturing + Lean 4 proving/repair | Peeling, Holdout, CEGAR, Margin Hunter, Stage 3.5, Guide, Prove-or-Disprove |
| **B-2: Syntax Self-Play** | `baselines/syntax_self_play.py` (`run_workflow`) | Mathlib API lookup + pure Lean 4 syntax self-play | All Python empirical reconnaissance, peeling, holdout, CEGAR & margin hunting |
| **B-3: Pure Evolutionary Hunter** | `baselines/pure_hunter.py` (CLI) | MAP-Elites continuous violation margin search | Living Theory Base, LLM concept induction, CEGAR/Holdout, Lean 4 certification |
| **B-4: RP-ACG 1.0** | `workflow_runner.py` with `ablation="rp_acg_v1"` | Peeling + Holdout + CEGAR + basic failure feedback | Stage 3.5 verifier, MAP-Elites, Attribution, Guide/grounding, Prove-or-Disprove, two-tier routing |

## Quick Commands

```bash
# Deterministic Baseline 3 (Pure Hunter) on Type III Tree Independence Polynomials
python3 baselines/pure_hunter.py --adapter tree_independence_poly --scales 14,20 --budget 120

# Deterministic Stages 1-4 check for Baseline 4 (RP-ACG 1.0 preset)
python3 -m g_acg.cli --adapter peg_solitaire_tree --ablation rp_acg_v1
```
