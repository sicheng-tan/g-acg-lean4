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
│   │   └── sdk_runner.py        #   Path B: Standalone `google-antigravity` Python SDK runner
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
│   │   ├── PegSolitaire/                     # B2: 3 certified modules (2,967 lines)
│   │   ├── WeakBruhat/TypeD/                 # B1: DescentGraphSymmetry.lean (2,166 lines)
│   │   ├── NearSkolem/                       # B3: ModFourZero.lean + OddSpectrum.lean (1,762 lines)
│   │   └── TreeIndependencePoly/             # B4: DiameterLeThree.lean (1,153 lines)
│   └── runs/
│       ├── REPORT.md                         # Consolidated Phase 1 report across all archived runs
│       ├── pilot1_peg_tree_2r/               # B2: 2-round closed-loop trace (Δ: 0.83 -> 0.33 -> 0.00)
│       ├── pilot2_type_d_r1b/                # B1: Coxeter Type D_n certified run trace
│       ├── phase1_b3_near_skolem_2r/         # B3: Resolves all 3 open residue classes m ≡ 0,1,3 (mod 4)
│       ├── phase1_b4_tree_indep_2r/          # B4: R1 strategic ABSTAIN (6 counterexamples) + R2 certification
│       └── ...                               # Earlier pilot traces & deterministic CLI baselines
├── tests/
│   └── test_smoke.py            # Unit tests including `test_core_purity` domain-leak guard
└── docs/
    ├── methodology_g_acg.md                 # Full G-ACG methodology analysis
    ├── related_work_and_novelty.md          # 2024-2026 literature survey & novelty positioning
    └── v1_architecture_and_experiments.md   # Streamlined 4-core architecture & controlled experiment plan
```

---

## Phase 1 Autonomous Results Across All 4 Benchmarks (7 Modules, 8,048 Lines of Zero-`sorry` Lean 4.35)

Across **4 distinct mathematical domains and all 3 problem archetypes (Type I / II / III)**, frozen G-ACG (`v1.0-frozen`) has autonomously discovered, empirically verified, and formally certified **7 Lean 4.35 modules (8,048 lines total)** with zero `sorry`, zero `admit`, zero `native_decide`, zero warnings (`lake --fail-fast --wfail build`), and `#print axioms` strictly limited to `[propext, Classical.choice, Quot.sound]`. See [`examples/runs/REPORT.md`](examples/runs/REPORT.md) for full `trace.jsonl` archives.

| Benchmark | Archetype | Run | Certified Lean 4.35 Module | Tier | Lines | Empirical Impact |
| :--- | :---: | :--- | :--- | :-: | ---: | :--- |
| **B1 · Coxeter Type $D_n$** | Type I | [`pilot2_type_d_r1b`](examples/runs/pilot2_type_d_r1b/summary.json) | [`DescentGraphSymmetry.lean`](examples/lean/WeakBruhat/TypeD/DescentGraphSymmetry.lean) | Tier B | 2,166 | From-scratch `PermD n` engine + exact rank-1/2 symmetry (89.5% $D_5$ pruning, 0 FN; 22 exported theorems) |
| **B2 · Peg Solitaire Trees** | Type I | [`live_pathA_peg_tree_001`](examples/runs/live_pathA_peg_tree_001/summary.json) | [`BipartiteLeafBound.lean`](examples/lean/PegSolitaire/BipartiteLeafBound.lean) | Tier B | 412 | Universal bipartite obstruction $\|L_B\| + \mathbf{1}[h\in A] + \mathbf{1}[f\in A] \le \|A\|$ |
| **B2 · Peg Solitaire Trees** | Type I | [`pilot1_peg_tree_2r`](examples/runs/pilot1_peg_tree_2r/summary.json) (R1) | [`SpiderCharacterization.lean`](examples/lean/PegSolitaire/SpiderCharacterization.lean) | **Tier A** | 2,055 | Exact iff characterization of $S(2^a, 1^b)$ & $S(3, 2^a, 1^b)$; hot-loading dropped $\Delta_1 = 0.833 \to \Delta_2 = 0.333$ |
| **B2 · Peg Solitaire Trees** | Type I | [`pilot1_peg_tree_2r`](examples/runs/pilot1_peg_tree_2r/summary.json) (R2) | [`DoublyPointedExtension.lean`](examples/lean/PegSolitaire/DoublyPointedExtension.lean) | **Tier A** | 500 | Builds atop R1 module; doubly-pointed calculus drove $\Delta_2 = 0.333 \to \Delta_3 = 0.000$ (**100% holdout $n=8$ coverage**) |
| **B3 · Near-Skolem (#29)** | Type II | [`phase1_b3_near_skolem_2r`](examples/runs/phase1_b3_near_skolem_2r/summary.json) (R1) | [`ModFourZero.lean`](examples/lean/NearSkolem/ModFourZero.lean) | **Tier A** | 586 | Uniform affine-ladder construction + round-trip engine resolving ALL $m \equiv 0 \pmod 4$ ($m \ge 4$) |
| **B3 · Near-Skolem (#29)** | Type II | [`phase1_b3_near_skolem_2r`](examples/runs/phase1_b3_near_skolem_2r/summary.json) (R2) | [`OddSpectrum.lean`](examples/lean/NearSkolem/OddSpectrum.lean) | **Tier A** | 1,176 | Reuses R1 engine to resolve ALL odd $m \ge 5$ ($m \equiv 1, 3 \pmod 4$), completing all 3 open residue classes |
| **B4 · Tree Indep. Poly** | Type III | [`phase1_b4_tree_indep_2r`](examples/runs/phase1_b4_tree_indep_2r/summary.json) (R2) | [`DiameterLeThree.lean`](examples/lean/TreeIndependencePoly/DiameterLeThree.lean) | Tier D | 1,153 | R1 strategic `ABSTAIN` (6 explicit counterexamples to naive invariants) $\to$ R2 certifies `diam ≤ 3` log-concavity (honestly graded `Tier D`) |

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
