"""G-ACG v1.0: Generalized Automated Conjecturing, Discovery & Certification.

Three-layer architecture:
  - `g_acg.core`: 4 domain-agnostic methodological primitives
  - `g_acg.plugins`: optional domain & search plugins (polynomials, Kronecker replay, program evolution)
  - `g_acg.guardrails`: engineering hygiene & tooling (Lean auditor, Mathlib/corpus grounding, static tier routing, reports)
"""

__version__ = "1.0.0"
