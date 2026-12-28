# G-ACG (`g-acg-lean4`)

**Generalized Automated Conjecturing, Mathematical Discovery & Zero-Trust Lean 4 Certification**

[![CI](https://github.com/sicheng-tan/g-acg-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/sicheng-tan/g-acg-lean4/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-green.svg)](pyproject.toml)

**G-ACG** is a domain-agnostic framework for **autonomous mathematical discovery** that closes the full scientific loop—from stratified empirical exploration and counterexample hunting to novel concept synthesis and **zero-trust Lean 4 formal certification** (zero `sorry`, zero `admit`, zero `native_decide`, standard three axioms `[propext, Classical.choice, Quot.sound]` only).

Originally distilled from our large-scale Lean 4 research on Coxeter weak Bruhat intervals ([`weak-bruhat-lean4`](https://github.com/sicheng-tan/weak-bruhat-lean4)) and generalized to arbitrary combinatorial/algebraic domains, G-ACG enforces strict **Occam's razor layering**: zero domain-specific code is allowed inside `g_acg/core/`.

---

## Core Methodology (4 Domain-Agnostic Primitives)

```mermaid
flowchart LR
    P1["1. Living Theory & Residual Peeling<br/>(Monotone Gap Δ_t Contraction)"] --> P2["2. Margin Search & Empirical Falsification<br/>(MAP-Elites + Holdout + Stage 3.5 Sandbox)"]
    P2 --> P3["3. LLM Concept Synthesis<br/>(Attribution-Guided Invariant Invention)"]
    P3 --> P4["4. Formal Verification as a Sensor<br/>(Lean 4 Zero-Trust Audit)"]
    P4 -->|"Certified → Hot-load Filter to Shrink Δ_{t+1}"| P1
    P4 -->|"Stuck Goal → Prove-or-Disprove Split"| P2
```

1. **Living Theory Base & Dynamic Residual Peeling (`g_acg/core/theory_base.py`, `engine.py`)**
   Maintains a persistent 3-column theory ledger (*Verified / Hypothesized / No-Go*) and tracks a generalized unknown gap $\Delta_t$ (residual set in Type I, unresolved parameter spectrum in Type II, extremal bound gap in Type III). Newly certified theorems hot-load into Round $t+1$ to peel already-explained objects automatically.
2. **Continuous Violation Margin Search + Dual Empirical Falsification (`margin_hunter.py`, `cegar_miner.py`, `verifier_sandbox.py`)**
   - Eliminates the *"streetlight effect"* by minimizing continuous relaxation margins $\mu(x)$ ($\mu < 0 \implies$ counterexample) across full spaces and symmetry slices with MAP-Elites diversity archiving.
   - Eliminates *"small-$n$ mirages"* and LLM coverage hallucinations via a zero-exception **Cross-Scale Holdout Gate** and **Stage 3.5 AST-sandboxed executable verification**.
3. **LLM Concept Synthesis (`g_acg/orchestrator/`)**
   Combines attribution signals on the necessity gap $\mathcal{G}_t$ with frontier reasoning models to invent new mathematical invariants, formulate general conjectures, and explicitly `ABSTAIN` when evidence is insufficient.
4. **Formal Verification as a Sensor (`g_acg/guardrails/lean_auditor.py`, `workflow_runner.py`)**
   Treats Lean 4 not merely as a terminal checker, but as an active discovery sensor: verified theorems shrink $\Delta_{t+1}$, while `unsolved_goals` trigger a parallel **Prove-or-Disprove split** to catch over-strong intermediate lemmas immediately.

---

## Repository Structure (Strict 3-Layer Separation)

```text
g-acg-lean4/
├── g_acg/
│   ├── core/                    # Layer 1: 4 domain-agnostic primitives (zero polynomial/domain code)
│   │   ├── adapter.py           #   Minimal 4-interface DomainAdapter protocol
│   │   ├── theory_base.py       #   LivingTheoryBase, dynamic filters & orthogonal metrics
│   │   ├── cegar_miner.py       #   HoldoutGate, CEGARMiner (pluggable hooks), AttributionProbe
│   │   ├── margin_hunter.py     #   Domain-agnostic MAP-Elites continuous margin hunter
│   │   ├── verifier_sandbox.py  #   Stage 3.5 safe-AST executable conjecture verifier
│   │   ├── engine.py            #   Deterministic Stages 1-4 driver
│   │   └── config.py            #   4-core ablation configuration loader
│   ├── plugins/                 # Layer 2: Optional domain & search plugins (outside core/)
│   │   ├── polynomial.py        #   Exact integer PolyUtils, cyclotomic/Phi_2 obstructions & margins
│   │   ├── kronecker_replay.py  #   Track-2 base-2^B Kronecker packing & Lean `decide` replay template
│   │   └── program_evolver.py   #   Type II/III constructive program evolution + AST novelty filter
│   ├── guardrails/              # Layer 3: Engineering hygiene & evaluation tooling
│   │   ├── lean_auditor.py      #   Zero-trust Lean 4 audit (`lake --wfail`, `#print axioms`, diagnostics)
│   │   ├── model_router.py      #   Deterministic static two-tier router (`flash` vs strong) + cost ledger
│   │   ├── grounding.py         #   Local Mathlib declaration lookup & literature corpus grounding
│   │   └── experiment_report.py #   Markdown ablation & run comparison report generator
│   ├── adapters/                # 4 cross-domain, cross-archetype thin adapters (Type I/II/III)
│   │   ├── weak_bruhat_type_d.py    # B1 · Type I (Algebraic Combinatorics): Coxeter Type D_n weak intervals
│   │   ├── peg_solitaire_tree.py    # B2 · Type I (Pure Graph Theory): Peg Solitaire solvable trees
│   │   ├── near_skolem.py           # B3 · Type II (Combinatorial Designs): 3-hook Near-Skolem sequences
│   │   └── tree_independence_poly.py # B4 · Type III (Extremal Gap): AMSE Tree Independence Polynomials
│   ├── orchestrator/            # Agentic execution frontends
│   │   ├── prompts.py           #   Strict JSON schemas + Prove-or-Disprove prompts
│   │   ├── workflow_runner.py   #   Path A: Native Antigravity `run_workflow` end-to-end orchestrator
│   │   ├── sdk_runner.py        #   Path B: Standalone `google-antigravity` Python SDK runner
│   │   └── api_runner.py        #   Path C: Zero-dependency OpenAI-compatible API runner (exact Token/USD)
│   └── configs/
│       └── ablations.json       # 4 core ablations + `all_strong_model` + `rp_acg_v1` baseline
├── baselines/                   # 4 fair RQ2 paper baselines (matched model/budget/LeanAuditor)
│   ├── README.md
│   ├── naive_llm.py             #   Baseline 1: Naive Frontier LLM
│   ├── syntax_self_play.py      #   Baseline 2: Syntax Self-Play (CPL / SGS-style)
│   ├── pure_hunter.py           #   Baseline 3: Pure Evolutionary Margin Hunter
│   └── rp_acg_v1.py             #   Baseline 4: RP-ACG 1.0 Predecessor preset wrapper
├── examples/
│   ├── lean/
│   │   ├── WeakBruhat/TypeD_Isolated/        # B1 (zero-contamination v1.0-frozen): 2 modules (5,242 lines)
│   │   ├── PegSolitaire_Isolated/            # B2 (zero-contamination v1.0-frozen): 2 modules (2,304 lines)
│   │   ├── NearSkolem/                       # B3 (zero-contamination v1.0-frozen): 2 modules (1,762 lines)
│   │   ├── TreeIndependencePoly/             # B4 (zero-contamination v1.0-frozen): 1 module  (1,153 lines)
│   │   ├── Phase2_Baselines/                 # RQ2 fair baseline Lean outputs on B3
│   │   └── Phase3_Ablations/                 # RQ3 core ablation Lean outputs on B3
│   └── runs/
│       ├── REPORT.md                         # Consolidated Phase 1 Table 1 report (100% zero-contamination)
│       ├── PHASE2_TABLE2.md                  # RQ2 fair baselines comparison on B3 (zero contamination)
│       ├── PHASE3_TABLE3.md                  # RQ3 core ablations comparison on B3 (zero contamination)
│       ├── phase1_b1_type_d_2r_iso/          # B1 (pure Mathlib.*): 100% D_3/D_4, 92.6% D_5 holdout (0 FP)
│       ├── phase1_b2_peg_tree_2r_iso/        # B2 (pure Mathlib.*): Δ: 0.83 -> 0.00, 100% n=8, 95.8% n=9
│       ├── phase1_b3_near_skolem_2r/         # B3 (pure Mathlib.*): Resolves all 3 open residue classes m ≡ 0,1,3 (mod 4)
│       ├── phase1_b4_tree_indep_2r/          # B4 (pure Mathlib.*): R1 strategic ABSTAIN + R2 certification
│       └── ...                               # Legacy pilots, Phase 2 baselines & Phase 3 ablations
├── tests/
│   └── test_smoke.py            # Unit tests including `test_core_purity` domain-leak guard
└── docs/
    ├── methodology_g_acg.md                 # Full G-ACG methodology analysis
    ├── related_work_and_novelty.md          # 2024-2026 literature survey & novelty positioning
    └── v1_architecture_and_experiments.md   # Streamlined 4-core architecture & controlled experiment plan
```

---

## Phase 1 Autonomous Results Across All 4 Benchmarks (100% Pure-`Mathlib.*`, Zero-Contamination, 10,461 Lines of Zero-`sorry` Lean 4.35)

Across **4 distinct mathematical domains and all 3 problem archetypes (Type I / II / III)**, frozen G-ACG (`v1.0-frozen`, unified 2-round protocol, strictly isolated from all prior runs) has autonomously discovered, empirically verified, and formally certified **7 pure-`Mathlib.*` Lean 4.35 modules (10,461 lines total)** with zero `sorry`, zero `admit`, zero `native_decide`, zero warnings (`lake --fail-fast --wfail build`), and `#print axioms` strictly limited to `[propext, Classical.choice, Quot.sound]`. See [`examples/runs/REPORT.md`](examples/runs/REPORT.md), [`examples/runs/PHASE2_TABLE2.md`](examples/runs/PHASE2_TABLE2.md), and [`examples/runs/PHASE3_TABLE3.md`](examples/runs/PHASE3_TABLE3.md) for full `trace.jsonl` archives.

| Benchmark | Archetype | Run | Certified Lean 4.35 Module | Tier | Lines | Empirical Impact |
| :--- | :---: | :--- | :--- | :-: | ---: | :--- |
| **B1 · Coxeter Type $D_n$** | Type I | [`phase1_b1_type_d_2r_iso`](examples/runs/phase1_b1_type_d_2r_iso/summary.json) (R1+R2) | [`StabilizedParabolic.lean`](examples/lean/WeakBruhat/TypeD_Isolated/StabilizedParabolic.lean) + [`ExtendedStabilizedParabolic.lean`](examples/lean/WeakBruhat/TypeD_Isolated/ExtendedStabilizedParabolic.lean) | **Tier A** | 5,242 | **Pure `Mathlib.*`**: from-scratch Type $D_n$ engine (`matsumotoD`, parabolic splits, twisted involutions) + infinite all-odd-$n$ non-self-dual fork-split Coxeter family; closes **100% $D_3/D_4$** & **92.6% $D_5$ holdout (252/272, 0 FP)** |
| **B2 · Peg Solitaire Trees** | Type I | [`phase1_b2_peg_tree_2r_iso`](examples/runs/phase1_b2_peg_tree_2r_iso/summary.json) (R1) | [`LocalPurgeClosure.lean`](examples/lean/PegSolitaire_Isolated/LocalPurgeClosure.lean) | **Tier A** | 1,070 | **Pure `Mathlib.*`**: 4-op local-purge closure from $\{P_2,P_3\}$; collapses $n=7$ gap **83.3% → 0.0% in 1 round** ($n=8$: 10/11) |
| **B2 · Peg Solitaire Trees** | Type I | [`phase1_b2_peg_tree_2r_iso`](examples/runs/phase1_b2_peg_tree_2r_iso/summary.json) (R2) | [`RefinedLocalPurgeClosure.lean`](examples/lean/PegSolitaire_Isolated/RefinedLocalPurgeClosure.lean) | **Tier A** | 1,234 | **Pure `Mathlib.*` + R1**: strictly subsumes R1; closes **11/11 (100%) $n=8$ holdout** & **23/24 (95.8%) unseen $n=9$** (0 FP) |
| **B3 · Near-Skolem (#29)** | Type II | [`phase1_b3_near_skolem_2r`](examples/runs/phase1_b3_near_skolem_2r/summary.json) (R1) | [`ModFourZero.lean`](examples/lean/NearSkolem/ModFourZero.lean) | **Tier A** | 586 | **Pure `Mathlib.*`**: uniform affine-ladder construction + round-trip engine resolving ALL $m \equiv 0 \pmod 4$ ($m \ge 4$) |
| **B3 · Near-Skolem (#29)** | Type II | [`phase1_b3_near_skolem_2r`](examples/runs/phase1_b3_near_skolem_2r/summary.json) (R2) | [`OddSpectrum.lean`](examples/lean/NearSkolem/OddSpectrum.lean) | **Tier A** | 1,176 | **Pure `Mathlib.*` + R1**: resolves ALL odd $m \ge 5$ ($m \equiv 1, 3 \pmod 4$), completing all 3 open residue classes |
| **B4 · Tree Indep. Poly** | Type III | [`phase1_b4_tree_indep_2r`](examples/runs/phase1_b4_tree_indep_2r/summary.json) (R2) | [`DiameterLeThree.lean`](examples/lean/TreeIndependencePoly/DiameterLeThree.lean) | Tier D | 1,153 | **Pure `Mathlib.*`**: R1 strategic `ABSTAIN` (6 counterexamples) $\to$ R2 certifies `diam ≤ 3` log-concavity (honestly graded `Tier D`) |

---

## Quickstart

Zero external Python dependencies (pure Python 3.10+ standard library):

```bash
# 1. Run full test suite (including `test_core_purity` & Round-2 dynamic peeling check)
python3 tests/test_smoke.py

# 2. Deterministic CLI dry-runs across all 4 benchmarks & archetypes (Type I/II/III)
python3 -m g_acg.cli --adapter weak_bruhat_type_d --train-scales 3 --holdout-scale 4 --hunter-scales 5 --hunter-budget 60
python3 -m g_acg.cli --adapter peg_solitaire_tree --train-scales 4,5,6,7 --holdout-scale 8 --hunter-scales 9 --hunter-budget 80
python3 -m g_acg.cli --adapter near_skolem --train-scales 2,3,4,5 --holdout-scale 6 --hunter-scales 7 --hunter-budget 40
python3 -m g_acg.cli --adapter tree_independence_poly --train-scales 5,6 --holdout-scale 7 --hunter-scales 14,20 --hunter-budget 80

# 3. Run Baseline 3 (Pure Hunter) or render Markdown experiment comparison table
python3 baselines/pure_hunter.py --adapter tree_independence_poly --scales 14,20 --budget 80
python3 -c "from pathlib import Path; from g_acg.guardrails import collect_run_metrics, render_markdown_table; print(render_markdown_table(collect_run_metrics(Path('examples/runs'))))"
```

### Connecting to a Local Lean 4 / Mathlib4 Workspace

When running full Stage 5B/5C Lean 4 formalization (`g_acg/orchestrator/workflow_runner.py`), set:

```bash
export G_ACG_LEAN_PROJECT_ROOT=/path/to/your/mathlib4
export G_ACG_CORPUS_DIR=/path/to/your/docs_or_corpus   # optional
```

(If this repository is cloned directly inside a `mathlib4` workspace, `G_ACG_LEAN_PROJECT_ROOT` is auto-detected.)

### Running via Standard OpenAI-Compatible API (Path C, Zero External Dependencies)

For fully transparent, API-key-reproducible experiments with exact token, cache-hit, reasoning-token, and USD cost tracking (without modifying any `v1.0-frozen` core or workflow files), use `g_acg/orchestrator/api_runner.py` (178 lines of pure Python stdlib). It works with DeepSeek (`deepseek-flash` / `deepseek-v4-pro`), Gemini OpenAI-compatible endpoints, OpenAI, OpenRouter, or local vLLM servers, and enforces the same strict cross-run sandbox isolation across G-ACG and all baselines:

```bash
export DEEPSEEK_API_KEY="your_api_key"
# Optional for other providers: export G_ACG_API_BASE="https://api.openai.com/v1"

# 1. Run G-ACG (`full` or any ablation preset) with `deepseek-flash` (V4.1-Flash-1214)
python3 -m g_acg.orchestrator.api_runner \
  --script g_acg --adapter near_skolem --ablation full --rounds 2 \
  --strong-model deepseek-flash --fast-model deepseek-flash \
  --pricing-tier off_peak --seed 42 --run-id api_b3_flash_s42

# 2. Run two-tier routing (`deepseek-v4-pro` strong + `deepseek-flash` fast)
python3 -m g_acg.orchestrator.api_runner \
  --script g_acg --adapter near_skolem --ablation full --rounds 2 \
  --strong-model deepseek-v4-pro --fast-model deepseek-flash \
  --pricing-tier off_peak --seed 42

# 3. Run fair baselines (`naive_llm`, `syntax_self_play`) or ablations (`rp_acg_v1`, `no_peeling`, ...)
python3 -m g_acg.orchestrator.api_runner --script naive_llm --adapter near_skolem --rounds 2 --seed 42
python3 -m g_acg.orchestrator.api_runner --script g_acg --adapter near_skolem --ablation no_margin_search --rounds 2 --seed 42
```

Every API run writes a detailed per-role token & USD ledger to `runs/<run_id>/api_usage.json` and merges it into `runs/<run_id>/summary.json`.

---

## Controlled Ablation Presets (`g_acg/configs/ablations.json`)

| Preset | Purpose |
| :--- | :--- |
| `full` | Full G-ACG v1.0 (all 4 core primitives + static two-tier routing) |
| `no_peeling` | Ablation 1: disables Living Theory residual peeling & verified-filter hot-loading |
| `no_falsification` / `no_holdout` | Ablation 2: disables empirical CEGAR / cross-scale holdout falsification |
| `no_margin_search` | Ablation 3: disables continuous violation margin & MAP-Elites search |
| `no_sensor_feedback` | Ablation 4: disables formal failure feedback & Prove-or-Disprove split |
| `all_strong_model` | Cost baseline: disables static two-tier routing (runs every role on the strongest tier) |

---

## Documentation

- [Methodology Analysis (`docs/methodology_g_acg.md`)](docs/methodology_g_acg.md)
- [2024–2026 Related Work & Novelty Assessment (`docs/related_work_and_novelty.md`)](docs/related_work_and_novelty.md)
- [v1.0 Streamlined Architecture & Controlled Experiment Plan (`docs/v1_architecture_and_experiments.md`)](docs/v1_architecture_and_experiments.md)

## License

Released under the [Apache 2.0 License](LICENSE).
