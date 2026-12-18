# Phase 2 Controlled Baseline Comparison — Benchmark B3 (Near-Skolem Sequences, `main.pdf` #29)

All 5 methods were evaluated under **strict cross-run isolation** (`LeanAuditor` enforces zero cross-run `import Frontier.*`, verified by import audit across all 8 certified Lean 4.35 files), identical underlying model backbone (Gemini 4 Neon), identical 2-round / 4-Lean-retry budget, and identical zero-trust Lean 4.35 audit (`lake --fail-fast --wfail build`, zero `sorry`/`admit`/`native_decide`, standard 3 axioms only).

**Open target spectrum** (Silvesan–Shalaby, DCC 2012 leaves $m \equiv 0, 1, 3 \pmod 4$, $m \ge 4$ open — i.e., **6 open residue classes mod 8**: $\{0, 1, 3, 4, 5, 7\} \pmod 8$):

| Method | Run ID | Zero Contamination? | Rounds | Open Spectrum Closed (mod 8) | Unsolved Classes Remaining | Certified Lean Modules (Lines) | Stage 3.5 / Guide Rejections | Weighted Cost (Savings vs All-Strong) |
| :--- | :--- | :-: | :-: | :---: | :--- | :---: | :-: | :---: |
| **Baseline 3 · Pure Hunter** | `phase2_b3_pure_hunter` | ✅ | 1 (160 evals) | **`0 / 6` (0.0%)** | All $\{0, 1, 3, 4, 5, 7\}$ | 0 (0) | N/A | `0.0` (N/A) |
| **Baseline 1 · Naive Frontier LLM** | `phase2_b3_naive_llm_2r` | ✅ | 2 | **`3 / 6` (50.0%)** | $\{0, 3, 5\} \pmod 8$ | 2 (1,015) | 0 | `16.0` (0.0%) |
| **Baseline 2 · Syntax Self-Play** | `phase2_b3_syntax_sp_2r` | ✅ | 2 | **`4 / 6` (66.7%)** | $\{3, 7\} \pmod 8$ ($m \equiv 3 \bmod 4$) | 2 (443) | 0 | `16.0` (0.0%) |
| **Baseline 4 · RP-ACG 1.0** | `phase2_b3_rp_acg_v1_2r` | ✅ | 2 | **`4 / 6` (66.7%)** | $\{3, 7\} \pmod 8$ ($m \equiv 3 \bmod 4$) | 2 (1,660) | 0 (disabled) | `36.0` (0.0%) |
| **G-ACG v1.0 (`full`)** | `phase1_b3_near_skolem_2r` | ✅ | 2 | **`6 / 6` (100.0%)** | **NONE (0 open classes!)** | 2 (1,762) | **4** (2 Verifier + 2 Guide) | `45.0` (**-25.0%** vs `60.0`) |

## Key Causal Mechanism Observed (RQ2)

1. **Why `Naive Frontier LLM` plateaued at 50.0% (`3/6`)**: Without structured residual tracking or hunter signals, it defaulted to a classical textbook reduction to mid-extended Skolem sequences (which only exist for $k \equiv 0, 3 \pmod 4$), leaving half of the open spectrum ($m \equiv 0, 3, 5 \pmod 8$) untouched.
2. **Why `RP-ACG 1.0` and `Syntax Self-Play` plateaued at 66.7% (`4/6`)**:
   - `RP-ACG 1.0` disabled `MAP-Elites Margin Hunter` at $m = 7$ ($m \equiv 3 \pmod 4$), so its training window $m \in \{2,3,4,5\}$ only exposed $m \equiv 0, 1 \pmod 4$ — reproducing the classic *"streetlight effect"* and leaving $m \equiv 3 \pmod 4$ completely untouched.
   - `Syntax Self-Play` tackled one congruence class per round without empirical unification, likewise leaving $m \equiv 3 \pmod 4$ open.
3. **Why `G-ACG v1.0 (full)` closed 100.0% (`6/6`) in the exact same 2 rounds**:
   - `MAP-Elites Margin Hunter` actively probed $m = 7$ ($m \equiv 3 \pmod 4$), alerting `Router` to target all 3 open classes $m \equiv 0, 1, 3 \pmod 4$ from Round 1;
   - `Stage 3.5` + `Guide` pruned 4 weaker/faulty candidates before formalization, enabling Round 2 to synthesize a **unified odd-spectrum theorem** (`OddSpectrum.lean`) covering both $m \equiv 1$ and $m \equiv 3 \pmod 4$ simultaneously while `StaticTierRouter` cut weighted model cost by **25.0%**.
