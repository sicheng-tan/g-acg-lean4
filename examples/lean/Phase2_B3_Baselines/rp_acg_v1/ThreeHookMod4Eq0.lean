module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Frontier.Runs.Run_phase2_b3_rp_acg_v1_2r.ThreeHookMod4Eq1

/-!
# Three-Hook Near-Skolem Sequences for `m ≡ 0 (mod 4)`

This module proves the existence of an order-`(2m - 1)` `m`-near Skolem sequence with three hooks
at positions `(m, 2m, 3m)` for every `m ≥ 4` satisfying `m % 4 = 0`.

## Main results

* `exists_smallOddSubTiling0`: Standalone normalized sub-tiling of odd differences in `[3, 2k - 1]`
  mapping `[0, k - 1] \ {1}` to `([k + 1, 2k - 1] \ {k + 4}) ∪ {2k + 2}` for every even `k ≥ 6`.
* `pairing4`, `pairing8`, `pairingGen0`: Explicit `ThreeHookNearSkolemPairing` instances for
  `m = 4`, `m = 8`, and `m = 2k` (`k ≥ 6` even).
* `exists_threeHookNearSkolem_mod_four_eq_zero`: Main existence theorem for all `m ≥ 4` with
  `m % 4 = 0`.
-/

@[expose] public section

open Finset

/-! ### Base case `m = 4` -/

/-- Explicit difference-indexed left endpoints for `m = 4`. -/
def left4 (d : ℕ) : ℕ :=
  match d with
  | 1 => 14
  | 2 => 11
  | 3 => 3
  | 5 => 5
  | 6 => 1
  | 7 => 2
  | _ => 0

/-- Explicit three-hook near-Skolem pairing for `m = 4`. -/
def pairing4 : ThreeHookNearSkolemPairing 4 :=
  ThreeHookNearSkolemPairing.of_surj (by omega) left4
    (by
      intro d hd
      rw [mem_validDiffs_iff] at hd
      rw [mem_validPositions_iff]
      have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show left4 1 = 14 from rfl]; omega
      · rw [show left4 2 = 11 from rfl]; omega
      · rw [show left4 3 = 3 from rfl]; omega
      · rw [show left4 5 = 5 from rfl]; omega
      · rw [show left4 6 = 1 from rfl]; omega
      · rw [show left4 7 = 2 from rfl]; omega)
    (by
      intro d hd
      rw [mem_validDiffs_iff] at hd
      rw [mem_validPositions_iff]
      have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show left4 1 = 14 from rfl]; omega
      · rw [show left4 2 = 11 from rfl]; omega
      · rw [show left4 3 = 3 from rfl]; omega
      · rw [show left4 5 = 5 from rfl]; omega
      · rw [show left4 6 = 1 from rfl]; omega
      · rw [show left4 7 = 2 from rfl]; omega)
    (by
      intro p hp
      rw [mem_validPositions_iff] at hp
      have hcases :
          p = 1 ∨ p = 2 ∨ p = 3 ∨
          p = 5 ∨ p = 6 ∨ p = 7 ∨
          p = 9 ∨ p = 10 ∨ p = 11 ∨
          p = 13 ∨ p = 14 ∨ p = 15 := by omega
      rcases hcases with
        rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨6, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨7, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨3, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨5, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨3, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨6, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨7, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨5, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨2, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨2, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨1, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨1, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩)

/-! ### Base case `m = 8` -/

/-- Explicit difference-indexed left endpoints for `m = 8`. -/
def left8 (d : ℕ) : ℕ :=
  match d with
  | 1 => 30
  | 2 => 7
  | 3 => 20
  | 4 => 6
  | 5 => 21
  | 6 => 5
  | 7 => 22
  | 9 => 18
  | 10 => 3
  | 11 => 17
  | 12 => 2
  | 13 => 12
  | 14 => 1
  | 15 => 4
  | _ => 0

/-- Explicit three-hook near-Skolem pairing for `m = 8`. -/
def pairing8 : ThreeHookNearSkolemPairing 8 :=
  ThreeHookNearSkolemPairing.of_surj (by omega) left8
    (by
      intro d hd
      rw [mem_validDiffs_iff] at hd
      rw [mem_validPositions_iff]
      have hcases :
          d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
          d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
      rcases hcases with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show left8 1 = 30 from rfl]; omega
      · rw [show left8 2 = 7 from rfl]; omega
      · rw [show left8 3 = 20 from rfl]; omega
      · rw [show left8 4 = 6 from rfl]; omega
      · rw [show left8 5 = 21 from rfl]; omega
      · rw [show left8 6 = 5 from rfl]; omega
      · rw [show left8 7 = 22 from rfl]; omega
      · rw [show left8 9 = 18 from rfl]; omega
      · rw [show left8 10 = 3 from rfl]; omega
      · rw [show left8 11 = 17 from rfl]; omega
      · rw [show left8 12 = 2 from rfl]; omega
      · rw [show left8 13 = 12 from rfl]; omega
      · rw [show left8 14 = 1 from rfl]; omega
      · rw [show left8 15 = 4 from rfl]; omega)
    (by
      intro d hd
      rw [mem_validDiffs_iff] at hd
      rw [mem_validPositions_iff]
      have hcases :
          d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
          d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
      rcases hcases with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show left8 1 = 30 from rfl]; omega
      · rw [show left8 2 = 7 from rfl]; omega
      · rw [show left8 3 = 20 from rfl]; omega
      · rw [show left8 4 = 6 from rfl]; omega
      · rw [show left8 5 = 21 from rfl]; omega
      · rw [show left8 6 = 5 from rfl]; omega
      · rw [show left8 7 = 22 from rfl]; omega
      · rw [show left8 9 = 18 from rfl]; omega
      · rw [show left8 10 = 3 from rfl]; omega
      · rw [show left8 11 = 17 from rfl]; omega
      · rw [show left8 12 = 2 from rfl]; omega
      · rw [show left8 13 = 12 from rfl]; omega
      · rw [show left8 14 = 1 from rfl]; omega
      · rw [show left8 15 = 4 from rfl]; omega)
    (by
      intro p hp
      rw [mem_validPositions_iff] at hp
      have hcases :
          p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
          p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨
          p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨
          p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 ∨ p = 30 ∨ p = 31 := by omega
      rcases hcases with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨14, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨12, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨10, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨15, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨6, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨4, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨2, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨2, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨4, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨6, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨13, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨10, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨12, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨14, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨11, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨9, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨15, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨3, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨5, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨7, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨3, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨13, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨5, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨9, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨11, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨7, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨1, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨1, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩)

/-! ### Normalized small-odd sub-tiling for even `k ≥ 6` -/

/-- Shifted-coordinate left endpoint map on odd differences `d ∈ [3, 2k - 1]` for even `k ≥ 6`,
mapping onto `[0, k - 1] \ {1}` with right endpoints `subLeft0 k d + d` covering
`([k + 1, 2k - 1] \ {k + 4}) ∪ {2k + 2}`. -/
def subLeft0 (k d : ℕ) : ℕ :=
  if k = 6 then
    if d = 3 then 4
    else if d = 5 then 3
    else if d = 7 then 2
    else if d = 9 then 5
    else 0
  else if d = 3 then
    k - 2
  else if d = 5 then
    k - 3
  else if d = 7 then
    k - 1
  else if d = 9 then
    k - 4
  else if d ≤ 8 * (k / 4) - 7 then
    if (d - 11) % 8 = 0 then k - 8 - 4 * ((d - 11) / 8)
    else if (d - 11) % 8 = 2 then k - 5 - 4 * ((d - 11) / 8)
    else if (d - 11) % 8 = 4 then k - 6 - 4 * ((d - 11) / 8)
    else k - 7 - 4 * ((d - 11) / 8)
  else if k % 4 = 0 then
    if d = 2 * k - 5 then 0
    else if d = 2 * k - 3 then 2
    else 3
  else
    if d = 2 * k - 9 then 2
    else if d = 2 * k - 7 then 4
    else if d = 2 * k - 5 then 3
    else if d = 2 * k - 3 then 5
    else 0

lemma subLeft0_six_three : subLeft0 6 3 = 4 := rfl
lemma subLeft0_six_five : subLeft0 6 5 = 3 := rfl
lemma subLeft0_six_seven : subLeft0 6 7 = 2 := rfl
lemma subLeft0_six_nine : subLeft0 6 9 = 5 := rfl
lemma subLeft0_six_eleven : subLeft0 6 11 = 0 := rfl

lemma subLeft0_three {k : ℕ} (hk : 8 ≤ k) : subLeft0 k 3 = k - 2 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : (3 : ℕ) = 3 := rfl
  rw [ite_eq_right h1, ite_eq_left h2]

lemma subLeft0_five {k : ℕ} (hk : 8 ≤ k) : subLeft0 k 5 = k - 3 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : (5 : ℕ) ≠ 3 := by omega
  have h3 : (5 : ℕ) = 5 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

lemma subLeft0_seven {k : ℕ} (hk : 8 ≤ k) : subLeft0 k 7 = k - 1 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : (7 : ℕ) ≠ 3 := by omega
  have h3 : (7 : ℕ) ≠ 5 := by omega
  have h4 : (7 : ℕ) = 7 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]

lemma subLeft0_nine {k : ℕ} (hk : 8 ≤ k) : subLeft0 k 9 = k - 4 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : (9 : ℕ) ≠ 3 := by omega
  have h3 : (9 : ℕ) ≠ 5 := by omega
  have h4 : (9 : ℕ) ≠ 7 := by omega
  have h5 : (9 : ℕ) = 9 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]

lemma subLeft0_tile0 {k t : ℕ} (ht : t + 3 ≤ k / 4) :
    subLeft0 k (11 + 8 * t) = k - 8 - 4 * t := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 11 + 8 * t ≠ 3 := by omega
  have h3 : 11 + 8 * t ≠ 5 := by omega
  have h4 : 11 + 8 * t ≠ 7 := by omega
  have h5 : 11 + 8 * t ≠ 9 := by omega
  have h6 : 11 + 8 * t ≤ 8 * (k / 4) - 7 := by omega
  have h7 : (11 + 8 * t - 11) % 8 = 0 := by omega
  have h8 : (11 + 8 * t - 11) / 8 = t := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left h6, ite_eq_left h7, h8]

lemma subLeft0_tile2 {k t : ℕ} (ht : t + 3 ≤ k / 4) :
    subLeft0 k (13 + 8 * t) = k - 5 - 4 * t := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 13 + 8 * t ≠ 3 := by omega
  have h3 : 13 + 8 * t ≠ 5 := by omega
  have h4 : 13 + 8 * t ≠ 7 := by omega
  have h5 : 13 + 8 * t ≠ 9 := by omega
  have h6 : 13 + 8 * t ≤ 8 * (k / 4) - 7 := by omega
  have h7 : (13 + 8 * t - 11) % 8 ≠ 0 := by omega
  have h8 : (13 + 8 * t - 11) % 8 = 2 := by omega
  have h9 : (13 + 8 * t - 11) / 8 = t := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left h6, ite_eq_right h7, ite_eq_left h8, h9]

lemma subLeft0_tile4 {k t : ℕ} (ht : t + 3 ≤ k / 4) :
    subLeft0 k (15 + 8 * t) = k - 6 - 4 * t := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 15 + 8 * t ≠ 3 := by omega
  have h3 : 15 + 8 * t ≠ 5 := by omega
  have h4 : 15 + 8 * t ≠ 7 := by omega
  have h5 : 15 + 8 * t ≠ 9 := by omega
  have h6 : 15 + 8 * t ≤ 8 * (k / 4) - 7 := by omega
  have h7 : (15 + 8 * t - 11) % 8 ≠ 0 := by omega
  have h8 : (15 + 8 * t - 11) % 8 ≠ 2 := by omega
  have h9 : (15 + 8 * t - 11) % 8 = 4 := by omega
  have h10 : (15 + 8 * t - 11) / 8 = t := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left h6, ite_eq_right h7, ite_eq_right h8, ite_eq_left h9, h10]

lemma subLeft0_tile6 {k t : ℕ} (ht : t + 3 ≤ k / 4) :
    subLeft0 k (17 + 8 * t) = k - 7 - 4 * t := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 17 + 8 * t ≠ 3 := by omega
  have h3 : 17 + 8 * t ≠ 5 := by omega
  have h4 : 17 + 8 * t ≠ 7 := by omega
  have h5 : 17 + 8 * t ≠ 9 := by omega
  have h6 : 17 + 8 * t ≤ 8 * (k / 4) - 7 := by omega
  have h7 : (17 + 8 * t - 11) % 8 ≠ 0 := by omega
  have h8 : (17 + 8 * t - 11) % 8 ≠ 2 := by omega
  have h9 : (17 + 8 * t - 11) % 8 ≠ 4 := by omega
  have h10 : (17 + 8 * t - 11) / 8 = t := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, h10]

lemma subLeft0_tail0_a {k : ℕ} (hk : 8 ≤ k) (hr : k % 4 = 0) :
    subLeft0 k (2 * k - 5) = 0 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 2 * k - 5 ≠ 3 := by omega
  have h3 : 2 * k - 5 ≠ 5 := by omega
  have h4 : 2 * k - 5 ≠ 7 := by omega
  have h5 : 2 * k - 5 ≠ 9 := by omega
  have h6 : ¬(2 * k - 5 ≤ 8 * (k / 4) - 7) := by omega
  have h7 : 2 * k - 5 = 2 * k - 5 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_left hr, ite_eq_left h7]

lemma subLeft0_tail0_b {k : ℕ} (hk : 8 ≤ k) (hr : k % 4 = 0) :
    subLeft0 k (2 * k - 3) = 2 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 2 * k - 3 ≠ 3 := by omega
  have h3 : 2 * k - 3 ≠ 5 := by omega
  have h4 : 2 * k - 3 ≠ 7 := by omega
  have h5 : 2 * k - 3 ≠ 9 := by omega
  have h6 : ¬(2 * k - 3 ≤ 8 * (k / 4) - 7) := by omega
  have h7 : 2 * k - 3 ≠ 2 * k - 5 := by omega
  have h8 : 2 * k - 3 = 2 * k - 3 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_left hr, ite_eq_right h7, ite_eq_left h8]

lemma subLeft0_tail0_c {k : ℕ} (hk : 8 ≤ k) (hr : k % 4 = 0) :
    subLeft0 k (2 * k - 1) = 3 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 2 * k - 1 ≠ 3 := by omega
  have h3 : 2 * k - 1 ≠ 5 := by omega
  have h4 : 2 * k - 1 ≠ 7 := by omega
  have h5 : 2 * k - 1 ≠ 9 := by omega
  have h6 : ¬(2 * k - 1 ≤ 8 * (k / 4) - 7) := by omega
  have h7 : 2 * k - 1 ≠ 2 * k - 5 := by omega
  have h8 : 2 * k - 1 ≠ 2 * k - 3 := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_left hr, ite_eq_right h7, ite_eq_right h8]

lemma subLeft0_tail2_a {k : ℕ} (hk : 8 ≤ k) (hr : k % 4 = 2) :
    subLeft0 k (2 * k - 9) = 2 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 2 * k - 9 ≠ 3 := by omega
  have h3 : 2 * k - 9 ≠ 5 := by omega
  have h4 : 2 * k - 9 ≠ 7 := by omega
  have h5 : 2 * k - 9 ≠ 9 := by omega
  have h6 : ¬(2 * k - 9 ≤ 8 * (k / 4) - 7) := by omega
  have h7 : k % 4 ≠ 0 := by omega
  have h8 : 2 * k - 9 = 2 * k - 9 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_left h8]

lemma subLeft0_tail2_b {k : ℕ} (hk : 8 ≤ k) (hr : k % 4 = 2) :
    subLeft0 k (2 * k - 7) = 4 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 2 * k - 7 ≠ 3 := by omega
  have h3 : 2 * k - 7 ≠ 5 := by omega
  have h4 : 2 * k - 7 ≠ 7 := by omega
  have h5 : 2 * k - 7 ≠ 9 := by omega
  have h6 : ¬(2 * k - 7 ≤ 8 * (k / 4) - 7) := by omega
  have h7 : k % 4 ≠ 0 := by omega
  have h8 : 2 * k - 7 ≠ 2 * k - 9 := by omega
  have h9 : 2 * k - 7 = 2 * k - 7 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_left h9]

lemma subLeft0_tail2_c {k : ℕ} (hk : 8 ≤ k) (hr : k % 4 = 2) :
    subLeft0 k (2 * k - 5) = 3 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 2 * k - 5 ≠ 3 := by omega
  have h3 : 2 * k - 5 ≠ 5 := by omega
  have h4 : 2 * k - 5 ≠ 7 := by omega
  have h5 : 2 * k - 5 ≠ 9 := by omega
  have h6 : ¬(2 * k - 5 ≤ 8 * (k / 4) - 7) := by omega
  have h7 : k % 4 ≠ 0 := by omega
  have h8 : 2 * k - 5 ≠ 2 * k - 9 := by omega
  have h9 : 2 * k - 5 ≠ 2 * k - 7 := by omega
  have h10 : 2 * k - 5 = 2 * k - 5 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_left h10]

lemma subLeft0_tail2_d {k : ℕ} (hk : 8 ≤ k) (hr : k % 4 = 2) :
    subLeft0 k (2 * k - 3) = 5 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 2 * k - 3 ≠ 3 := by omega
  have h3 : 2 * k - 3 ≠ 5 := by omega
  have h4 : 2 * k - 3 ≠ 7 := by omega
  have h5 : 2 * k - 3 ≠ 9 := by omega
  have h6 : ¬(2 * k - 3 ≤ 8 * (k / 4) - 7) := by omega
  have h7 : k % 4 ≠ 0 := by omega
  have h8 : 2 * k - 3 ≠ 2 * k - 9 := by omega
  have h9 : 2 * k - 3 ≠ 2 * k - 7 := by omega
  have h10 : 2 * k - 3 ≠ 2 * k - 5 := by omega
  have h11 : 2 * k - 3 = 2 * k - 3 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10,
    ite_eq_left h11]

lemma subLeft0_tail2_e {k : ℕ} (hk : 8 ≤ k) (hr : k % 4 = 2) :
    subLeft0 k (2 * k - 1) = 0 := by
  unfold subLeft0
  have h1 : k ≠ 6 := by omega
  have h2 : 2 * k - 1 ≠ 3 := by omega
  have h3 : 2 * k - 1 ≠ 5 := by omega
  have h4 : 2 * k - 1 ≠ 7 := by omega
  have h5 : 2 * k - 1 ≠ 9 := by omega
  have h6 : ¬(2 * k - 1 ≤ 8 * (k / 4) - 7) := by omega
  have h7 : k % 4 ≠ 0 := by omega
  have h8 : 2 * k - 1 ≠ 2 * k - 9 := by omega
  have h9 : 2 * k - 1 ≠ 2 * k - 7 := by omega
  have h10 : 2 * k - 1 ≠ 2 * k - 5 := by omega
  have h11 : 2 * k - 1 ≠ 2 * k - 3 := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10,
    ite_eq_right h11]

/-- Range bounds for `subLeft0 k d` and `subLeft0 k d + d` on odd `d ∈ [3, 2k - 1]`. -/
lemma subLeft0_bounds {k d : ℕ} (hk : 6 ≤ k) (heven : k % 2 = 0)
    (hodd : d % 2 = 1) (hlo : 3 ≤ d) (hhi : d ≤ 2 * k - 1) :
    (subLeft0 k d ≤ k - 1 ∧ subLeft0 k d ≠ 1) ∧
    ((k + 1 ≤ subLeft0 k d + d ∧ subLeft0 k d + d ≤ 2 * k - 1 ∧
      subLeft0 k d + d ≠ k + 4) ∨ subLeft0 k d + d = 2 * k + 2) := by
  by_cases hk6 : k = 6
  · subst hk6
    have hd : d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · rw [subLeft0_six_three]; omega
    · rw [subLeft0_six_five]; omega
    · rw [subLeft0_six_seven]; omega
    · rw [subLeft0_six_nine]; omega
    · rw [subLeft0_six_eleven]; omega
  · have hk8 : 8 ≤ k := by omega
    by_cases hd3 : d = 3
    · subst hd3; rw [subLeft0_three hk8]; omega
    · by_cases hd5 : d = 5
      · subst hd5; rw [subLeft0_five hk8]; omega
      · by_cases hd7 : d = 7
        · subst hd7; rw [subLeft0_seven hk8]; omega
        · by_cases hd9 : d = 9
          · subst hd9; rw [subLeft0_nine hk8]; omega
          · by_cases htile : d ≤ 8 * (k / 4) - 7
            · let t := (d - 11) / 8
              have ht : t + 3 ≤ k / 4 := by omega
              have hrem : (d - 11) % 8 = 0 ∨ (d - 11) % 8 = 2 ∨
                  (d - 11) % 8 = 4 ∨ (d - 11) % 8 = 6 := by omega
              rcases hrem with hr | hr | hr | hr
              · have hd_eq : d = 11 + 8 * t := by omega
                rw [hd_eq, subLeft0_tile0 ht]; omega
              · have hd_eq : d = 13 + 8 * t := by omega
                rw [hd_eq, subLeft0_tile2 ht]; omega
              · have hd_eq : d = 15 + 8 * t := by omega
                rw [hd_eq, subLeft0_tile4 ht]; omega
              · have hd_eq : d = 17 + 8 * t := by omega
                rw [hd_eq, subLeft0_tile6 ht]; omega
            · have hmod4 : k % 4 = 0 ∨ k % 4 = 2 := by omega
              rcases hmod4 with hr | hr
              · have hd : d = 2 * k - 5 ∨ d = 2 * k - 3 ∨ d = 2 * k - 1 := by omega
                rcases hd with rfl | rfl | rfl
                · rw [subLeft0_tail0_a hk8 hr]; omega
                · rw [subLeft0_tail0_b hk8 hr]; omega
                · rw [subLeft0_tail0_c hk8 hr]; omega
              · have hd : d = 2 * k - 9 ∨ d = 2 * k - 7 ∨ d = 2 * k - 5 ∨
                    d = 2 * k - 3 ∨ d = 2 * k - 1 := by omega
                rcases hd with rfl | rfl | rfl | rfl | rfl
                · rw [subLeft0_tail2_a hk8 hr]; omega
                · rw [subLeft0_tail2_b hk8 hr]; omega
                · rw [subLeft0_tail2_c hk8 hr]; omega
                · rw [subLeft0_tail2_d hk8 hr]; omega
                · rw [subLeft0_tail2_e hk8 hr]; omega

/-- Surjectivity of `subLeft0 k` onto `[0, k - 1] \ {1}`. -/
lemma subLeft0_surj_left {k x : ℕ} (hk : 6 ≤ k) (heven : k % 2 = 0)
    (hx : x ≤ k - 1) (hx1 : x ≠ 1) :
    ∃ d, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 2 * k - 1 ∧ subLeft0 k d = x := by
  by_cases hk6 : k = 6
  · subst hk6
    have hcases : x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by omega, by omega, by omega, subLeft0_six_eleven⟩
    · exact ⟨7, by omega, by omega, by omega, subLeft0_six_seven⟩
    · exact ⟨5, by omega, by omega, by omega, subLeft0_six_five⟩
    · exact ⟨3, by omega, by omega, by omega, subLeft0_six_three⟩
    · exact ⟨9, by omega, by omega, by omega, subLeft0_six_nine⟩
  · have hk8 : 8 ≤ k := by omega
    by_cases hxm1 : x = k - 1
    · exact ⟨7, by omega, by omega, by omega, by rw [subLeft0_seven hk8, hxm1]⟩
    · by_cases hxm2 : x = k - 2
      · exact ⟨3, by omega, by omega, by omega, by rw [subLeft0_three hk8, hxm2]⟩
      · by_cases hxm3 : x = k - 3
        · exact ⟨5, by omega, by omega, by omega, by rw [subLeft0_five hk8, hxm3]⟩
        · by_cases hxm4 : x = k - 4
          · exact ⟨9, by omega, by omega, by omega, by rw [subLeft0_nine hk8, hxm4]⟩
          · by_cases hmid : k % 4 + 4 ≤ x
            · let t := (k - 5 - x) / 4
              have ht : t + 3 ≤ k / 4 := by omega
              have hrem : (k - 5 - x) % 4 = 0 ∨ (k - 5 - x) % 4 = 1 ∨
                  (k - 5 - x) % 4 = 2 ∨ (k - 5 - x) % 4 = 3 := by omega
              rcases hrem with hr | hr | hr | hr
              · exact ⟨13 + 8 * t, by omega, by omega, by omega,
                  by rw [subLeft0_tile2 ht]; omega⟩
              · exact ⟨15 + 8 * t, by omega, by omega, by omega,
                  by rw [subLeft0_tile4 ht]; omega⟩
              · exact ⟨17 + 8 * t, by omega, by omega, by omega,
                  by rw [subLeft0_tile6 ht]; omega⟩
              · exact ⟨11 + 8 * t, by omega, by omega, by omega,
                  by rw [subLeft0_tile0 ht]; omega⟩
            · have hmod4 : k % 4 = 0 ∨ k % 4 = 2 := by omega
              rcases hmod4 with hr | hr
              · have hcases : x = 0 ∨ x = 2 ∨ x = 3 := by omega
                rcases hcases with rfl | rfl | rfl
                · exact ⟨2 * k - 5, by omega, by omega, by omega, subLeft0_tail0_a hk8 hr⟩
                · exact ⟨2 * k - 3, by omega, by omega, by omega, subLeft0_tail0_b hk8 hr⟩
                · exact ⟨2 * k - 1, by omega, by omega, by omega, subLeft0_tail0_c hk8 hr⟩
              · have hcases : x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
                rcases hcases with rfl | rfl | rfl | rfl | rfl
                · exact ⟨2 * k - 1, by omega, by omega, by omega, subLeft0_tail2_e hk8 hr⟩
                · exact ⟨2 * k - 9, by omega, by omega, by omega, subLeft0_tail2_a hk8 hr⟩
                · exact ⟨2 * k - 5, by omega, by omega, by omega, subLeft0_tail2_c hk8 hr⟩
                · exact ⟨2 * k - 7, by omega, by omega, by omega, subLeft0_tail2_b hk8 hr⟩
                · exact ⟨2 * k - 3, by omega, by omega, by omega, subLeft0_tail2_d hk8 hr⟩

/-- Shared periodic-tile right-endpoint inverse for `subLeft0_surj_right`. -/
lemma subLeft0_surj_right_tile {k y : ℕ}
    (h0 : (y - k) % 4 = 0 → k + 8 ≤ y ∧ y + 4 ≤ k + 4 * (k / 4))
    (h1 : (y - k) % 4 = 1 → k + 9 ≤ y ∧ y + 3 ≤ k + 4 * (k / 4))
    (h2 : (y - k) % 4 = 2 → k + 10 ≤ y ∧ y + 2 ≤ k + 4 * (k / 4))
    (h3 : (y - k) % 4 = 3 → k + 3 ≤ y ∧ y + 9 ≤ k + 4 * (k / 4)) :
    ∃ d, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 2 * k - 1 ∧ subLeft0 k d + d = y := by
  have hrem : (y - k) % 4 = 0 ∨ (y - k) % 4 = 1 ∨
      (y - k) % 4 = 2 ∨ (y - k) % 4 = 3 := by omega
  rcases hrem with hr | hr | hr | hr
  · have hb := h0 hr
    let t := (y - (k + 8)) / 4
    have ht : t + 3 ≤ k / 4 := by omega
    exact ⟨13 + 8 * t, by omega, by omega, by omega, by rw [subLeft0_tile2 ht]; omega⟩
  · have hb := h1 hr
    let t := (y - (k + 9)) / 4
    have ht : t + 3 ≤ k / 4 := by omega
    exact ⟨15 + 8 * t, by omega, by omega, by omega, by rw [subLeft0_tile4 ht]; omega⟩
  · have hb := h2 hr
    let t := (y - (k + 10)) / 4
    have ht : t + 3 ≤ k / 4 := by omega
    exact ⟨17 + 8 * t, by omega, by omega, by omega, by rw [subLeft0_tile6 ht]; omega⟩
  · have hb := h3 hr
    let t := (y - (k + 3)) / 4
    have ht : t + 3 ≤ k / 4 := by omega
    exact ⟨11 + 8 * t, by omega, by omega, by omega, by rw [subLeft0_tile0 ht]; omega⟩

/-- Surjectivity of `d ↦ subLeft0 k d + d` onto `([k + 1, 2k - 1] \ {k + 4}) ∪ {2k + 2}`. -/
lemma subLeft0_surj_right {k y : ℕ} (hk : 6 ≤ k) (heven : k % 2 = 0)
    (hy : (k + 1 ≤ y ∧ y ≤ 2 * k - 1 ∧ y ≠ k + 4) ∨ y = 2 * k + 2) :
    ∃ d, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 2 * k - 1 ∧ subLeft0 k d + d = y := by
  by_cases hk6 : k = 6
  · subst hk6
    have hcases : y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 11 ∨ y = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, by omega, by omega, by omega, rfl⟩
    · exact ⟨5, by omega, by omega, by omega, rfl⟩
    · exact ⟨7, by omega, by omega, by omega, rfl⟩
    · exact ⟨11, by omega, by omega, by omega, rfl⟩
    · exact ⟨9, by omega, by omega, by omega, rfl⟩
  · have hk8 : 8 ≤ k := by omega
    by_cases hy1 : y = k + 1
    · exact ⟨3, by omega, by omega, by omega, by rw [subLeft0_three hk8]; omega⟩
    · by_cases hy2 : y = k + 2
      · exact ⟨5, by omega, by omega, by omega, by rw [subLeft0_five hk8]; omega⟩
      · by_cases hy5 : y = k + 5
        · exact ⟨9, by omega, by omega, by omega, by rw [subLeft0_nine hk8]; omega⟩
        · by_cases hy6 : y = k + 6
          · exact ⟨7, by omega, by omega, by omega, by rw [subLeft0_seven hk8]; omega⟩
          · have hmod4 : k % 4 = 0 ∨ k % 4 = 2 := by omega
            rcases hmod4 with hr | hr
            · by_cases hy2m5 : y = 2 * k - 5
              · exact ⟨2 * k - 5, by omega, by omega, by omega,
                  by rw [subLeft0_tail0_a hk8 hr]; omega⟩
              · by_cases hy2m1 : y = 2 * k - 1
                · exact ⟨2 * k - 3, by omega, by omega, by omega,
                    by rw [subLeft0_tail0_b hk8 hr]; omega⟩
                · by_cases hy2p2 : y = 2 * k + 2
                  · exact ⟨2 * k - 1, by omega, by omega, by omega,
                      by rw [subLeft0_tail0_c hk8 hr]; omega⟩
                  · exact subLeft0_surj_right_tile
                      (fun h => by omega) (fun h => by omega)
                      (fun h => by omega) (fun h => by omega)
            · by_cases hy2m7 : y = 2 * k - 7
              · exact ⟨2 * k - 9, by omega, by omega, by omega,
                  by rw [subLeft0_tail2_a hk8 hr]; omega⟩
              · by_cases hy2m3 : y = 2 * k - 3
                · exact ⟨2 * k - 7, by omega, by omega, by omega,
                    by rw [subLeft0_tail2_b hk8 hr]; omega⟩
                · by_cases hy2m2 : y = 2 * k - 2
                  · exact ⟨2 * k - 5, by omega, by omega, by omega,
                      by rw [subLeft0_tail2_c hk8 hr]; omega⟩
                  · by_cases hy2m1 : y = 2 * k - 1
                    · exact ⟨2 * k - 1, by omega, by omega, by omega,
                        by rw [subLeft0_tail2_e hk8 hr]; omega⟩
                    · by_cases hy2p2 : y = 2 * k + 2
                      · exact ⟨2 * k - 3, by omega, by omega, by omega,
                          by rw [subLeft0_tail2_d hk8 hr]; omega⟩
                      · exact subLeft0_surj_right_tile
                          (fun h => by omega) (fun h => by omega)
                          (fun h => by omega) (fun h => by omega)

/-- Standalone normalized small-odd sub-tiling theorem for all even `k ≥ 6`. -/
theorem exists_smallOddSubTiling0 (k : ℕ) (hk : 6 ≤ k) (heven : k % 2 = 0) :
    ∃ f : ℕ → ℕ,
      (∀ d, d % 2 = 1 → 3 ≤ d → d ≤ 2 * k - 1 →
        (f d ≤ k - 1 ∧ f d ≠ 1) ∧
        ((k + 1 ≤ f d + d ∧ f d + d ≤ 2 * k - 1 ∧ f d + d ≠ k + 4) ∨ f d + d = 2 * k + 2)) ∧
      (∀ x, x ≤ k - 1 → x ≠ 1 →
        ∃ d, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 2 * k - 1 ∧ f d = x) ∧
      (∀ y, ((k + 1 ≤ y ∧ y ≤ 2 * k - 1 ∧ y ≠ k + 4) ∨ y = 2 * k + 2) →
        ∃ d, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 2 * k - 1 ∧ f d + d = y) := by
  refine ⟨subLeft0 k, ?_, ?_, ?_⟩
  · intro d hodd hlo hhi
    exact subLeft0_bounds hk heven hodd hlo hhi
  · intro x hx hx1
    exact subLeft0_surj_left hk heven hx hx1
  · intro y hy
    exact subLeft0_surj_right hk heven hy

/-! ### General construction for `m = 2k` with `k ≥ 6` even -/

/-- Difference-indexed left endpoints for `m = 2k` (`k ≥ 6` even). -/
def leftGen0 (k d : ℕ) : ℕ :=
  if d % 2 = 0 then
    2 * k - d / 2
  else if d = 1 then
    7 * k
  else if d ≤ 2 * k - 1 then
    5 * k + subLeft0 k d
  else if d = 2 * k + 1 then
    3 * k
  else if d = 2 * k + 3 then
    4 * k + 1
  else if d ≤ 4 * k - 3 then
    5 * k - 2 - (d - (2 * k + 5)) / 2
  else
    k

lemma leftGen0_even {k d : ℕ} (hd : d % 2 = 0) :
    leftGen0 k d = 2 * k - d / 2 := by
  unfold leftGen0
  rw [ite_eq_left hd]

lemma leftGen0_one (k : ℕ) : leftGen0 k 1 = 7 * k := by
  unfold leftGen0
  have h1 : (1 : ℕ) % 2 ≠ 0 := by omega
  have h2 : (1 : ℕ) = 1 := rfl
  rw [ite_eq_right h1, ite_eq_left h2]

lemma leftGen0_small_odd {k d : ℕ} (hodd : d % 2 = 1) (h3 : 3 ≤ d) (hhi : d ≤ 2 * k - 1) :
    leftGen0 k d = 5 * k + subLeft0 k d := by
  unfold leftGen0
  have h1 : d % 2 ≠ 0 := by omega
  have h2 : d ≠ 1 := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hhi]

lemma leftGen0_mid_lo {k : ℕ} (hk : 6 ≤ k) : leftGen0 k (2 * k + 1) = 3 * k := by
  unfold leftGen0
  have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
  have h2 : 2 * k + 1 ≠ 1 := by omega
  have h3 : ¬(2 * k + 1 ≤ 2 * k - 1) := by omega
  have h4 : 2 * k + 1 = 2 * k + 1 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]

lemma leftGen0_mid_hi (k : ℕ) : leftGen0 k (2 * k + 3) = 4 * k + 1 := by
  unfold leftGen0
  have h1 : (2 * k + 3) % 2 ≠ 0 := by omega
  have h2 : 2 * k + 3 ≠ 1 := by omega
  have h3 : ¬(2 * k + 3 ≤ 2 * k - 1) := by omega
  have h4 : 2 * k + 3 ≠ 2 * k + 1 := by omega
  have h5 : 2 * k + 3 = 2 * k + 3 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]

lemma leftGen0_large_odd {k d : ℕ} (hodd : d % 2 = 1)
    (hlo : 2 * k + 5 ≤ d) (hhi : d ≤ 4 * k - 3) :
    leftGen0 k d = 5 * k - 2 - (d - (2 * k + 5)) / 2 := by
  unfold leftGen0
  have h1 : d % 2 ≠ 0 := by omega
  have h2 : d ≠ 1 := by omega
  have h3 : ¬(d ≤ 2 * k - 1) := by omega
  have h4 : d ≠ 2 * k + 1 := by omega
  have h5 : d ≠ 2 * k + 3 := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left hhi]

lemma leftGen0_top {k : ℕ} (hk : 6 ≤ k) : leftGen0 k (4 * k - 1) = k := by
  unfold leftGen0
  have h1 : (4 * k - 1) % 2 ≠ 0 := by omega
  have h2 : 4 * k - 1 ≠ 1 := by omega
  have h3 : ¬(4 * k - 1 ≤ 2 * k - 1) := by omega
  have h4 : 4 * k - 1 ≠ 2 * k + 1 := by omega
  have h5 : 4 * k - 1 ≠ 2 * k + 3 := by omega
  have h6 : ¬(4 * k - 1 ≤ 4 * k - 3) := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6]

lemma leftGen0_mem {k d : ℕ} (hk : 6 ≤ k) (heven : k % 2 = 0)
    (hd : d ∈ validDiffs (2 * k)) :
    leftGen0 k d ∈ validPositions (2 * k) ∧ leftGen0 k d + d ∈ validPositions (2 * k) := by
  rw [mem_validDiffs_iff] at hd
  rw [mem_validPositions_iff, mem_validPositions_iff]
  by_cases hpar : d % 2 = 0
  · rw [leftGen0_even hpar]
    omega
  · have hodd : d % 2 = 1 := by omega
    by_cases h1 : d = 1
    · subst h1
      rw [leftGen0_one]
      omega
    · by_cases hsmall : d ≤ 2 * k - 1
      · rw [leftGen0_small_odd hodd (by omega) hsmall]
        have hb := subLeft0_bounds hk heven hodd (by omega) hsmall
        omega
      · by_cases hmlo : d = 2 * k + 1
        · subst hmlo
          rw [leftGen0_mid_lo hk]
          omega
        · by_cases hmhi : d = 2 * k + 3
          · subst hmhi
            rw [leftGen0_mid_hi]
            omega
          · by_cases hlarge : d ≤ 4 * k - 3
            · rw [leftGen0_large_odd hodd (by omega) hlarge]
              omega
            · have htop : d = 4 * k - 1 := by omega
              subst htop
              rw [leftGen0_top hk]
              omega

lemma leftGen0_surj {k p : ℕ} (hk : 6 ≤ k) (heven : k % 2 = 0)
    (hp : p ∈ validPositions (2 * k)) :
    ∃ d ∈ validDiffs (2 * k), leftGen0 k d = p ∨ leftGen0 k d + d = p := by
  rw [mem_validPositions_iff] at hp
  -- Block I0: [1, 2k - 1]
  by_cases hI0 : p ≤ 2 * k - 1
  · by_cases hpk : p = k
    · refine ⟨4 * k - 1, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
      rw [leftGen0_top hk, hpk]
    · refine ⟨2 * (2 * k - p), by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
      rw [leftGen0_even (by omega)]; omega
  -- Block I1: [2k + 1, 4k - 1]
  · by_cases hI1 : p ≤ 4 * k - 1
    · by_cases hp3k : p = 3 * k
      · refine ⟨2 * k + 1, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
        rw [leftGen0_mid_lo hk, hp3k]
      · refine ⟨2 * (p - 2 * k), by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
        rw [leftGen0_even (by omega)]; omega
    -- Block I2: [4k + 1, 6k - 1]
    · by_cases hI2 : p ≤ 6 * k - 1
      · by_cases hp41 : p = 4 * k + 1
        · refine ⟨2 * k + 3, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
          rw [leftGen0_mid_hi, hp41]
        · by_cases hI2a : p ≤ 5 * k - 2
          · refine ⟨2 * k + 5 + 2 * (5 * k - 2 - p), by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
            rw [leftGen0_large_odd (by omega) (by omega) (by omega)]; omega
          · by_cases hp5m1 : p = 5 * k - 1
            · refine ⟨4 * k - 1, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
              rw [leftGen0_top hk]; omega
            · by_cases hp5p1 : p = 5 * k + 1
              · refine ⟨2 * k + 1, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
                rw [leftGen0_mid_lo hk]; omega
              · rcases subLeft0_surj_left (k := k) (x := p - 5 * k)
                  hk heven (by omega) (by omega) with
                  ⟨d, hodd, h3, hhi, hval⟩
                refine ⟨d, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
                rw [leftGen0_small_odd hodd h3 hhi, hval]
                omega
      -- Block I3: [6k + 1, 8k - 1]
      · by_cases hp64 : p = 6 * k + 4
        · refine ⟨2 * k + 3, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
          rw [leftGen0_mid_hi]; omega
        · by_cases hI3a : p ≤ 7 * k - 1
          · rcases subLeft0_surj_right (k := k) (y := p - 5 * k)
              hk heven (Or.inl (by omega)) with
              ⟨d, hodd, h3, hhi, hval⟩
            refine ⟨d, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
            rw [leftGen0_small_odd hodd h3 hhi]
            omega
          · by_cases hp70 : p = 7 * k
            · refine ⟨1, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
              rw [leftGen0_one, hp70]
            · by_cases hp71 : p = 7 * k + 1
              · refine ⟨1, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
                rw [leftGen0_one]; omega
              · by_cases hp72 : p = 7 * k + 2
                · rcases subLeft0_surj_right (k := k) (y := 2 * k + 2)
                    hk heven (Or.inr rfl) with
                    ⟨d, hodd, h3, hhi, hval⟩
                  refine ⟨d, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
                  rw [leftGen0_small_odd hodd h3 hhi]
                  omega
                · refine ⟨2 * k + 5 + 2 * (p - (7 * k + 3)),
                    by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
                  rw [leftGen0_large_odd (by omega) (by omega) (by omega)]; omega

/-- Explicit three-hook near-Skolem pairing for every `m = 2k` with `k ≥ 6` even. -/
def pairingGen0 (k : ℕ) (hk : 6 ≤ k) (heven : k % 2 = 0) :
    ThreeHookNearSkolemPairing (2 * k) :=
  ThreeHookNearSkolemPairing.of_surj (by omega) (leftGen0 k)
    (fun _ hd => (leftGen0_mem hk heven hd).1)
    (fun _ hd => (leftGen0_mem hk heven hd).2)
    (fun _ hp => leftGen0_surj hk heven hp)

/-! ### Main existence theorem -/

/-- For every integer `m ≥ 4` with `m ≡ 0 (mod 4)`, there exists a pairing representing an
order-`(2m - 1)` `m`-near Skolem sequence with three hooks at `(m, 2m, 3m)`. -/
theorem exists_threeHookNearSkolem_mod_four_eq_zero
    (m : ℕ) (hm : 4 ≤ m) (hmod : m % 4 = 0) :
    ∃ (left right : ℕ → ℕ),
      let D := (Finset.Icc 1 (2 * m - 1)).erase m
      let V := Finset.Icc 1 (4 * m - 1) \ ({m, 2 * m, 3 * m} : Finset ℕ)
      (∀ d ∈ D, right d = left d + d) ∧
      (∀ d ∈ D, left d ∈ V) ∧
      (∀ d ∈ D, right d ∈ V) ∧
      Set.InjOn left (D : Set ℕ) ∧
      Set.InjOn right (D : Set ℕ) ∧
      Disjoint (D.image left) (D.image right) ∧
      D.image left ∪ D.image right = V := by
  have hpair : Nonempty (ThreeHookNearSkolemPairing m) := by
    by_cases hm4 : m = 4
    · subst hm4
      exact ⟨pairing4⟩
    · by_cases hm8 : m = 8
      · subst hm8
        exact ⟨pairing8⟩
      · have hk_eq : 2 * (m / 2) = m := by omega
        have hk6 : 6 ≤ m / 2 := by omega
        have hkeven : (m / 2) % 2 = 0 := by omega
        rw [← hk_eq]
        exact ⟨pairingGen0 (m / 2) hk6 hkeven⟩
  rcases hpair with ⟨P⟩
  exact ⟨P.left, P.right, P.diff_eq, P.left_mem, P.right_mem,
    P.left_injOn, P.right_injOn, P.disjoint_lr, P.union_eq⟩

end
