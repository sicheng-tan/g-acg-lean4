"""Structured Prompts and strict JSON Schemas for G-ACG v1.0 (P0-P2 complete)."""

from __future__ import annotations

import json
from typing import Any


LEAN_435_CHEATSHEET = """\
LEAN 4.35 / MATHLIB v4.35 STYLE & DEPRECATION CHEATSHEET (--wfail is STRICT!):
- Module header MUST be: `module` -> `public import ...` -> `@[expose] public section` ... `end`.
- Use `ite_eq_left h` / `ite_eq_right h` (NOT deprecated `if_pos` / `if_neg`).
- Use `Finset.card_insert_of_notMem` / `notMem` naming (NOT deprecated `not_mem`).
- Never leave trailing `; omega` or `; simp` after a tactic that already closed the goal (`No goals to be solved`).
- Prefix unused binder variables with `_` to prevent unused-variable warnings under `--wfail`.
- Prefer `Finset.sum_boole`, `Finset.add_sum_erase`, `Finset.sum_sub_distrib`, `omega`, `linarith`, `ring`.
- ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `unsafe`.
"""


ROUTER_SCOUT_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "confirmed_problem_type": {"type": "string"},
        "kill_fast_test": {"type": "string"},
        "upgrade_trigger": {"type": "string"},
        "downgrade_trigger": {"type": "string"},
        "representation_shift_needed": {"type": "boolean"},
        "representation_shift_proposal": {"type": "string"},
        "priority_focus": {"type": "string"},
    },
    "required": [
        "confirmed_problem_type",
        "kill_fast_test",
        "upgrade_trigger",
        "downgrade_trigger",
        "representation_shift_needed",
        "representation_shift_proposal",
        "priority_focus",
    ],
}


INDUCER_REFINER_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "conjectures": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "id": {"type": "string"},
                    "kind": {
                        "type": "string",
                        "enum": ["sufficient", "necessary", "formula", "threshold", "nogo"],
                    },
                    "statement": {"type": "string"},
                    "formal_sketch": {"type": "string"},
                    "refinement_parameter": {"type": "string"},
                    "expected_gap_impact": {"type": "string"},
                    "falsification_test": {"type": "string"},
                    "python_predicate": {
                        "type": "string",
                        "description": (
                            "Pure Python (NO imports!) `def check(ev): ...` returning bool using only "
                            "ev['scale'], ev['poly'], ev['features'], ev['metadata'] (NEVER target_holds). "
                            "Executed in Stage 3.5 sandbox on D_train & D_hold to measure ground-truth FP/FN!"
                        ),
                    },
                    "literature_keywords": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "2-4 keywords for local corpus & Mathlib grounding lookup.",
                    },
                },
                "required": [
                    "id",
                    "kind",
                    "statement",
                    "formal_sketch",
                    "refinement_parameter",
                    "expected_gap_impact",
                    "falsification_test",
                    "python_predicate",
                    "literature_keywords",
                ],
            },
        },
        "new_invariant_definitions": {
            "type": "array",
            "items": {"type": "string"},
        },
        "abstain": {"type": "boolean"},
        "abstain_reason": {"type": "string"},
    },
    "required": ["conjectures", "new_invariant_definitions", "abstain", "abstain_reason"],
}


GUIDE_FILTER_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "decisions": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "conjecture_id": {"type": "string"},
                    "accept": {"type": "boolean"},
                    "tier": {
                        "type": "string",
                        "enum": ["Tier A", "Tier B", "Tier C", "Tier D"],
                    },
                    "cleanliness_score": {"type": "number"},
                    "relevance_score": {"type": "number"},
                    "trivial_risk": {"type": "boolean"},
                    "literature_note": {"type": "string"},
                    "rationale": {"type": "string"},
                },
                "required": [
                    "conjecture_id",
                    "accept",
                    "tier",
                    "cleanliness_score",
                    "relevance_score",
                    "trivial_risk",
                    "literature_note",
                    "rationale",
                ],
            },
        },
        "recommended_next_target_id": {"type": "string"},
    },
    "required": ["decisions", "recommended_next_target_id"],
}


FORMALIZER_PLAN_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "track": {"type": "string", "enum": ["concept_proof", "kernel_replay", "abstain"]},
        "target_module": {"type": "string"},
        "lean_statement": {"type": "string"},
        "reusable_engine_needed": {"type": "string"},
        "mathlib_keywords": {"type": "array", "items": {"type": "string"}},
        "proof_outline": {"type": "array", "items": {"type": "string"}},
        "prove_or_disprove_subgoals": {"type": "array", "items": {"type": "string"}},
        "abstain_reason": {"type": "string"},
    },
    "required": [
        "track",
        "target_module",
        "lean_statement",
        "reusable_engine_needed",
        "mathlib_keywords",
        "proof_outline",
        "prove_or_disprove_subgoals",
        "abstain_reason",
    ],
}


FORMALIZER_EXEC_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "status": {"type": "string", "enum": ["implemented", "abstain"]},
        "target_module": {"type": "string"},
        "file_path": {"type": "string"},
        "exported_theorems": {
            "type": "array",
            "items": {"type": "string"},
            "description": "Fully-qualified Lean theorem names to audit with `#print axioms`.",
        },
        "notes": {"type": "string"},
        "abstain_reason": {"type": "string"},
        "blocking_subgoal": {"type": "string"},
    },
    "required": [
        "status",
        "target_module",
        "file_path",
        "exported_theorems",
        "notes",
        "abstain_reason",
        "blocking_subgoal",
    ],
}


SUBGOAL_DISPROVER_SCHEMA: dict[str, Any] = {
    "type": "object",
    "properties": {
        "verdict": {
            "type": "string",
            "enum": ["likely_true_continue_proof", "false_subgoal_refuted", "missing_hypothesis"],
        },
        "counterexample_or_diagnosis": {"type": "string"},
        "suggested_fix": {"type": "string"},
    },
    "required": ["verdict", "counterexample_or_diagnosis", "suggested_fix"],
}


def build_router_prompt(
    domain_context: str, tb_snapshot: dict[str, Any], recon_summary: dict[str, Any]
) -> str:
    return (
        "You are the G-ACG Router & Representation Scout.\n"
        "Review the domain specification, Living Theory Base snapshot, and latest scale reconnaissance.\n"
        "1. Define a crisp Kill-Fast test, explicit upgrade trigger, and downgrade trigger.\n"
        "2. Check `stagnant_trigger_representation_shift`: if true, propose a concrete cross-domain "
        "representation shift (e.g., algebraic/spectral/cohomological/poset reformulation) that avoids "
        "heavy formalization dependencies.\n"
        f"\n--- DOMAIN ---\n{domain_context}\n"
        f"\n--- LIVING THEORY BASE ---\n{json.dumps(tb_snapshot, ensure_ascii=False, indent=2)}\n"
        f"\n--- RECONNAISSANCE ---\n{json.dumps(recon_summary, ensure_ascii=False, indent=2)}\n"
        "\nCall `finish` with the strict JSON schema."
    )


def build_inducer_prompt(
    domain_context: str,
    tb_snapshot: dict[str, Any],
    residual_examples: list[dict[str, Any]],
    cegar_report: dict[str, Any],
    hunter_report: dict[str, Any],
    router_plan: dict[str, Any],
) -> str:
    return (
        "You are the G-ACG Inducer, Refiner & Obstruction Synthesizer (powered by Gemini 4 Neon).\n"
        "Analyze the residual unexplained positives, the CEGAR holdout-verified necessary conditions, "
        "the AttributionProbe top discriminative raw motifs on the necessity gap G_t, and the "
        "MAP-Elites MarginHunter witnesses.\n"
        "RULES:\n"
        "- NEVER propose conjectures contradicting any holdout-killed mirage or nogo_bank item.\n"
        "- Actively consider INVARIANT REFINEMENT (slicing / auxiliary parameters) and LOCAL SHELL-CORE PEELING.\n"
        "- CRITICAL (Stage 3.5 Sandbox): For EVERY conjecture, provide a pure-Python (NO imports; `math`, "
        "`Counter`, `deque` are pre-imported) `def check(ev): ...` predicate in `python_predicate` so the "
        "deterministic sandbox can measure EXACT TP/FP/TN/FN on D_train and D_hold!\n"
        "- If the data does not support a clean, non-trivial conjecture, set `abstain: true` (Strategic Abstention).\n"
        "- Propose at most 3 high-value, falsifiable conjectures and up to 2 new candidate invariants.\n"
        f"\n--- DOMAIN ---\n{domain_context}\n"
        f"\n--- ROUTER PLAN ---\n{json.dumps(router_plan, ensure_ascii=False, indent=2)}\n"
        f"\n--- LIVING THEORY BASE ---\n{json.dumps(tb_snapshot, ensure_ascii=False, indent=2)}\n"
        f"\n--- RESIDUAL KERNEL EXAMPLES ---\n{json.dumps(residual_examples[:8], ensure_ascii=False, indent=2)}\n"
        f"\n--- CEGAR + ATTRIBUTION PROBE ---\n{json.dumps(cegar_report, ensure_ascii=False, indent=2)}\n"
        f"\n--- MAP-ELITES MARGIN HUNTER ---\n{json.dumps(hunter_report, ensure_ascii=False, indent=2)}\n"
        "\nCall `finish` with the strict JSON schema."
    )


def build_guide_prompt(
    domain_context: str,
    inducer_output: dict[str, Any],
    tb_snapshot: dict[str, Any],
    stage35_verification: list[dict[str, Any]] | None = None,
    corpus_grounding_hits: list[dict[str, Any]] | None = None,
) -> str:
    return (
        "You are the G-ACG Guide & Novelty Grounding Gate (SGS + Aletheia style).\n"
        "Critically audit every proposed conjecture from the Inducer using the HARD EMPIRICAL "
        "Stage 3.5 sandbox metrics and local literature corpus hits below.\n"
        "STRICT REJECTION RULES (accept=false):\n"
        "  (a) If Stage 3.5 empirical verification shows `passed_empirical_gate == false` (e.g., FP > 0 "
        "for a sufficient conjecture, FN > 0 for a necessary conjecture, or large overclaim vs measured coverage);\n"
        "  (b) Trivial reformulation or tautology (set trivial_risk=true);\n"
        "  (c) Convoluted / reward-hacked statement (cleanliness_score < 0.6).\n"
        "Assign academic novelty Tier (use `corpus_grounding_hits` + known literature):\n"
        "  Tier A = genuinely new structure / family / threshold;\n"
        "  Tier B = structural No-Go / general obstruction;\n"
        "  Tier C = compact counterexample / tightened witness;\n"
        "  Tier D = known classical literature baseline (DO NOT claim as novel).\n"
        f"\n--- DOMAIN ---\n{domain_context}\n"
        f"\n--- LIVING THEORY BASE ---\n{json.dumps(tb_snapshot, ensure_ascii=False, indent=2)}\n"
        f"\n--- STAGE 3.5 DETERMINISTIC SANDBOX VERIFICATION (GROUND TRUTH) ---\n"
        f"{json.dumps(stage35_verification or [], ensure_ascii=False, indent=2)}\n"
        f"\n--- LOCAL CORPUS LITERATURE GROUNDING HITS ---\n"
        f"{json.dumps(corpus_grounding_hits or [], ensure_ascii=False, indent=2)}\n"
        f"\n--- PROPOSED CONJECTURES ---\n{json.dumps(inducer_output, ensure_ascii=False, indent=2)}\n"
        "\nCall `finish` with the strict JSON schema."
    )


def build_formalizer_plan_prompt(
    domain_context: str,
    selected_conjecture: dict[str, Any],
    tb_snapshot: dict[str, Any],
    enable_dual_track: bool,
) -> str:
    track_note = (
        "Choose `concept_proof` (abstract structural engine + arbitrary n) or "
        "`kernel_replay` (untrusted solver + Kronecker bit-packed table + zero-native_decide Lean kernel check), "
        "or `abstain` if premature."
        if enable_dual_track
        else "Dual-track replay is DISABLED by ablation. Choose only `concept_proof` or `abstain`."
    )
    return (
        "You are the G-ACG Dual-Track Lean 4 Formalizer Architect.\n"
        "Design a zero-sorry, zero-native_decide Lean 4 formalization blueprint for the selected conjecture.\n"
        f"{track_note}\n"
        "Include 2-4 `mathlib_keywords` so Stage 5B can pre-fetch exact Mathlib v4.35 declarations.\n"
        "Identify 2-4 critical intermediate subgoals (`prove_or_disprove_subgoals`) for bidirectional testing.\n"
        f"\n--- DOMAIN ---\n{domain_context}\n"
        f"\n--- SELECTED CONJECTURE ---\n{json.dumps(selected_conjecture, ensure_ascii=False, indent=2)}\n"
        f"\n--- LIVING THEORY BASE ---\n{json.dumps(tb_snapshot, ensure_ascii=False, indent=2)}\n"
        "\nCall `finish` with the strict JSON schema."
    )


def build_formalizer_write_prompt(
    domain_context: str,
    formalizer_plan: dict[str, Any],
    target_file_path: str,
    selected_conjecture: dict[str, Any],
    mathlib_hits: list[dict[str, Any]] | None = None,
) -> str:
    return (
        "You are the G-ACG Stage 5B Lean 4 Formalizer Prover.\n"
        "Write a complete, self-contained, zero-sorry Lean 4 module that compiles cleanly under "
        "`lake --wfail build` in the configured Lean 4 / Mathlib workspace.\n"
        f"\n{LEAN_435_CHEATSHEET}\n"
        "INSTRUCTIONS:\n"
        "1. You MAY inspect local Mathlib files under `Mathlib/` with `read_file` to verify APIs.\n"
        "2. Do NOT run `lake` outside the sandbox; the deterministic orchestrator runs `LeanAuditor` immediately.\n"
        f"3. Write the complete Lean 4 file to: `{target_file_path}` using `write_file` (with `Overwrite: true`).\n"
        "4. List exact fully-qualified theorem names in `exported_theorems` for `#print axioms` audit.\n"
        "5. Only set `status: \"abstain\"` if you discover a genuine mathematical flaw in the statement.\n"
        f"\n--- PRE-FETCHED MATHLIB v4.35 DECLARATIONS ---\n"
        f"{json.dumps(mathlib_hits or [], ensure_ascii=False, indent=2)}\n"
        f"\n--- DOMAIN ---\n{domain_context}\n"
        f"\n--- TARGET CONJECTURE ---\n{json.dumps(selected_conjecture, ensure_ascii=False, indent=2)}\n"
        f"\n--- FORMALIZER BLUEPRINT ---\n{json.dumps(formalizer_plan, ensure_ascii=False, indent=2)}\n"
        "\nWrite the file, then call `finish` with the strict JSON schema."
    )


def build_subgoal_disprover_prompt(
    target_module: str,
    stuck_diagnostics: list[dict[str, Any]],
    formalizer_plan: dict[str, Any],
) -> str:
    return (
        "You are the G-ACG Stage 5C Prove-or-Disprove Subgoal Diagnostician (Goedel-V2 / Lean Disprove style).\n"
        f"Formalization of `{target_module}` hit `unsolved_goals`. Before blindly retrying proof tactics, "
        "analyze the stuck goal(s) carefully:\n"
        "1. Is the intermediate subgoal actually FALSE (over-strengthened, missing a hypothesis like `n >= 4` "
        "or `Disjoint A B`)? If so, return `false_subgoal_refuted` or `missing_hypothesis` with a concrete small counterexample.\n"
        "2. If mathematically TRUE, return `likely_true_continue_proof` with the exact algebraic/tactic bridge needed.\n"
        f"\n--- STUCK LEAN DIAGNOSTICS ---\n{json.dumps(stuck_diagnostics, ensure_ascii=False, indent=2)}\n"
        f"\n--- ORIGINAL BLUEPRINT ---\n{json.dumps(formalizer_plan, ensure_ascii=False, indent=2)}\n"
        "\nCall `finish` with the strict JSON schema."
    )


def build_formalizer_repair_prompt(
    target_module: str,
    target_file_path: str,
    attempt: int,
    max_attempts: int,
    audit_report: dict[str, Any],
    formalizer_plan: dict[str, Any],
    disprover_advice: dict[str, Any] | None = None,
) -> str:
    return (
        f"You are the G-ACG Stage 5C Lean 4 Repair Agent (Attempt {attempt}/{max_attempts}).\n"
        f"The deterministic zero-trust `LeanAuditor` REJECTED `{target_module}` (`{target_file_path}`).\n"
        f"\n{LEAN_435_CHEATSHEET}\n"
        "Read the current file with `read_file`, fix every diagnostic/warning below using `edit_file` or `write_file`, "
        "and call `finish`. Do NOT run `lake` directly.\n"
        "- If the Prove-or-Disprove diagnostician found a genuinely false main statement, set `status: \"abstain\"` "
        "and record `blocking_subgoal`.\n"
        f"\n--- PROVE-OR-DISPROVE DIAGNOSTICIAN ADVICE ---\n"
        f"{json.dumps(disprover_advice or {}, ensure_ascii=False, indent=2)}\n"
        f"\n--- DETERMINISTIC LEAN AUDIT REPORT ---\n{json.dumps(audit_report, ensure_ascii=False, indent=2)}\n"
        f"\n--- ORIGINAL BLUEPRINT ---\n{json.dumps(formalizer_plan, ensure_ascii=False, indent=2)}\n"
        "\nFix the file and call `finish` with the strict JSON schema."
    )
