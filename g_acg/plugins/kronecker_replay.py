"""Optional Domain Plugin: Kronecker Base-2^B Packing & Lean 4 Valley Replay Generator.

Encapsulates the Weak Bruhat PR #2 verified-computation pattern as a domain-specific
Track-2 replay plugin rather than part of G-ACG's domain-agnostic core.
"""

from __future__ import annotations


def kronecker_pack_poly(coeffs: list[int], bits_per_coeff: int = 16) -> int:
    """Pack nonnegative polynomial coefficients [c_0, ..., c_d] into a single Nat via base 2^B."""
    if any(c < 0 for c in coeffs):
        raise ValueError("kronecker_pack_poly requires nonnegative integer coefficients.")
    base = 1 << bits_per_coeff
    if any(c >= base for c in coeffs):
        raise ValueError(f"Coefficient exceeds 2^{bits_per_coeff} - 1; increase bits_per_coeff.")
    acc = 0
    for i, c in enumerate(coeffs):
        acc |= c << (i * bits_per_coeff)
    return acc


def kronecker_unpack_poly(packed: int, degree: int, bits_per_coeff: int = 16) -> list[int]:
    """Inverse of kronecker_pack_poly."""
    mask = (1 << bits_per_coeff) - 1
    return [(packed >> (i * bits_per_coeff)) & mask for i in range(degree + 1)]


def generate_kronecker_valley_replay_module(
    module_name: str,
    witness_name: str,
    coeffs: list[int],
    valley_triple: tuple[int, int, int],
    bits_per_coeff: int = 16,
    comment: str = "",
) -> str:
    """Generate a self-contained, kernel-checked Lean 4 replay certificate via `decide`."""
    i, j, k = valley_triple
    if not (0 <= i < j < k < len(coeffs)):
        raise ValueError(f"Invalid valley indices {(i, j, k)} for length {len(coeffs)}")
    if not (coeffs[i] > coeffs[j] and coeffs[j] < coeffs[k]):
        raise ValueError(
            f"Coefficients at {(i, j, k)} are {(coeffs[i], coeffs[j], coeffs[k])}, not a strict valley!"
        )
    packed = kronecker_pack_poly(coeffs, bits_per_coeff=bits_per_coeff)
    deg = len(coeffs) - 1
    ns = module_name
    return f"""/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.Omega

/-!
# Track-2 Kernel Replay Certificate: `{witness_name}`

{comment or "Auto-generated kernel-checked Kronecker replay certificate using decide."}
-/

@[expose] public section

namespace {ns}

/-- Base-2^{bits_per_coeff} Kronecker-packed rank coefficient sequence of `{witness_name}`. -/
def {witness_name}Packed : Nat := {packed}

/-- Extract the `idx`-th coefficient from a base-2^{bits_per_coeff} packed Nat. -/
def unpackCoeff (packed idx : Nat) : Nat :=
  (packed >>> (idx * {bits_per_coeff})) % (1 <<< {bits_per_coeff})

/-- Exact decoded coefficient list of degree `{deg}`. -/
def {witness_name}Coeffs : List Nat :=
  (List.range {len(coeffs)}).map (unpackCoeff {witness_name}Packed)

/-- Kernel-certified valley inequality `c[{i}] > c[{j}] ∧ c[{j}] < c[{k}]` via `decide`. -/
theorem {witness_name}_has_strict_valley :
    unpackCoeff {witness_name}Packed {i} > unpackCoeff {witness_name}Packed {j} ∧
    unpackCoeff {witness_name}Packed {j} < unpackCoeff {witness_name}Packed {k} := by
  decide

/-- Kernel-certified coefficient values at the valley triple `({i}, {j}, {k})`. -/
theorem {witness_name}_valley_values :
    unpackCoeff {witness_name}Packed {i} = {coeffs[i]} ∧
    unpackCoeff {witness_name}Packed {j} = {coeffs[j]} ∧
    unpackCoeff {witness_name}Packed {k} = {coeffs[k]} := by
  decide

end {ns}

end
"""
