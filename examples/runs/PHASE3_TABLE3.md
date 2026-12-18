# Phase 3 Core Ablation Study — Benchmark B3 (Near-Skolem Sequences, `main.pdf` #29)

All runs executed on frozen `v1.0-frozen` under **strict cross-run isolation** (`LeanAuditor` cross-run import ban verified across all 8 Lean 4.35 files), matched 2-round / 4-Lean-retry budget, and identical zero-trust audit (`lake --fail-fast --wfail build`, zero `sorry`/`admit`/`native_decide`, standard 3 axioms only).

| Configuration | Run ID | Zero Contamination? | Open Spectrum Closed (mod 8) | Unsolved Classes | Holdout Kill | Stage 3.5 / Guide Rejections | Hunter Probing ($m=7$) | Certified Modules (Lines) | Weighted Cost (Savings) | Key Observed Degradation |
| :--- | :--- | :-: | :---: | :--- | :-: | :-: | :-: | :---: | :---: | :--- |
| **G-ACG v1.0 (`full`)** | `phase1_b3_near_skolem_2r` | ✅ | **`6 / 6` (100.0%)** | **None (0)** | `16.7%` | **4 / 6 (`66.7%`)** | `120` | 2 (1,762) | `45.0` (**-25.0%**) | Full closed-loop baseline: solves all 3 open classes $m \equiv 0, 1, 3 \pmod 4$ with zero redundant re-proving |
| **Ablation 1 · `no_peeling`** | `phase3_b3_no_peeling_2r` | ✅ | `6 / 6` (100.0%)* | None | `16.7%` | `2 / 6` (`33.3%`) | `120` | 2 (2,103) | `36.0` (-25.0%) | *Redundant work*: R1 re-proved already-known $m \equiv 2 \pmod 4$; with peeling disabled, `normalized_gap` stayed `1.00 -> 1.00` so R2 failed to detect closure and built a redundant syntactic wrapper (`ThreeHookedSequenceEquiv.lean`) |
| **Ablation 2 · `no_falsification`** | `phase3_b3_no_falsification_2r` | ✅ | **`4 / 6` (66.7%)** | $\{3, 7\} \pmod 8$ ($m \equiv 3 \bmod 4$) | `N/A` (disabled) | **`0 / 6` (`0.0%`)** | `120` | 2 (1,658) | `36.0` (-25.0%) | Zero empirical candidate filtering (`0/6` rejected); failed to unify odd spectrum, leaving $m \equiv 3 \pmod 4$ open |
| **Ablation 3 · `no_margin_search`** | `phase3_b3_no_margin_search_2r` | ✅ | **`4 / 6` (66.7%)** | $\{3, 7\} \pmod 8$ ($m \equiv 3 \bmod 4$) | `16.7%` | `2 / 6` (`33.3%`) | **`0`** (disabled) | 2 (1,433) | `35.0` (-20.5%) | Reproduces the *"streetlight effect"*: without $m=7$ hunter signals, focused only on train window $m \in \{4, 5\}$ ($m \equiv 0, 1 \pmod 4$), leaving $m \equiv 3 \pmod 4$ completely untouched |

## Summary of Causal Contributions (RQ3)

1. **Dynamic Peeling (`no_peeling`)** prevents both **redundant re-proving of known baselines** (like Silvesan–Shalaby $m \equiv 2 \pmod 4$) and **multi-round stagnation/wrapper drift** once the open spectrum is closed.
2. **Empirical Falsification (`no_falsification`)** is what filters weak/broken candidates before formalization (`66.7%` rejection in `full` vs `0.0%` without it), steering synthesis toward unified high-leverage constructions rather than piecemeal residue classes (`6/6` vs `4/6`).
3. **Continuous Margin & MAP-Elites Search (`no_margin_search`)** breaks the *"streetlight effect"* of small training windows: disabling it dropped $m=7$ probing to `0` and caused open-spectrum coverage to fall directly from **`100.0% (6/6)`** to **`66.7% (4/6)`** — identically matching `RP-ACG 1.0` in Table 2.
