/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Frontier.Runs.Run_phase1_b3_near_skolem_2r.ModFourZero

/-!
# Order-(2m - 1) m-Near Skolem Sequences with Three Hooks for All Odd m ≥ 5

This module formalizes an explicit, constructive proof that for every odd integer `m ≥ 5`,
there exists an order-`(2 * m - 1)` `m`-near Skolem sequence with three hooks at positions
`(m, 2 * m, 3 * m)`, together with its equivalent `Finset (ℕ × ℕ)` pair-partition corollary.

The proof unifies the two odd congruence classes modulo `4` via the linear-complexity
round-trip certificate engine `IsThreeHookNearSkolem.of_roundtrip` imported from
`Frontier.Runs.Run_phase1_b3_near_skolem_2r.ModFourZero`:

* Base case `m = 5`: concrete 8-pair round-trip certificate `seq5`.
* Branch `m = 4 * k + 1` (`k ≥ 2`): uniform piecewise-affine construction `seq1 k` displacing
  even difference `4 * k - 2` to `(12 * k + 4, 16 * k + 2)` with two odd bridges and five
  sporadic pairs.
* Branch `m = 4 * k + 3` (`k ≥ 1`): uniform piecewise-affine construction `seq3 k` displacing
  even difference `4 * k + 4` to `(12 * k + 7, 16 * k + 11)` with two odd bridges and two
  sporadic pairs.

## Main results

* `Frontier.NearSkolem.isThreeHookNearSkolem_seq5`: concrete certificate for `m = 5`.
* `Frontier.NearSkolem.isThreeHookNearSkolem_seq1`: explicit uniform construction for
  `m = 4 * k + 1` (`k ≥ 2`).
* `Frontier.NearSkolem.isThreeHookNearSkolem_seq3`: explicit uniform construction for
  `m = 4 * k + 3` (`k ≥ 1`).
* `Frontier.NearSkolem.exists_threeHookNearSkolem_mod_four_one`: existence theorem for
  `m ≡ 1 (mod 4)`, `m ≥ 5`.
* `Frontier.NearSkolem.exists_threeHookNearSkolem_mod_four_three`: existence theorem for
  `m ≡ 3 (mod 4)`, `m ≥ 7`.
* `Frontier.NearSkolem.exists_threeHookNearSkolem_odd`: unified existence theorem for all
  odd `m ≥ 5`.
* `Frontier.NearSkolem.exists_pairPartition_odd`: unified `Finset (ℕ × ℕ)` pair-partition
  corollary for all odd `m ≥ 5`.
-/

@[expose] public section

namespace Frontier.NearSkolem

/-! ### Concrete Base Case `m = 5` -/

/-- Left endpoint of difference `d ∈ [1, 9] \ {5}` for `m = 5`. -/
def leftPos5 : ℕ → ℕ
  | 1 => 3
  | 2 => 6
  | 3 => 16
  | 4 => 13
  | 6 => 12
  | 7 => 7
  | 8 => 1
  | 9 => 2
  | _ => 0

/-- Right endpoint of difference `d ∈ [1, 9] \ {5}` for `m = 5`. -/
def rightPos5 : ℕ → ℕ
  | 1 => 4
  | 2 => 8
  | 3 => 19
  | 4 => 17
  | 6 => 18
  | 7 => 14
  | 8 => 9
  | 9 => 11
  | _ => 0

/-- Explicit order-`9` `5`-near Skolem sequence with three hooks at `(5, 10, 15)`. -/
def seq5 : ℕ → ℕ
  | 1 => 8
  | 2 => 9
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 2
  | 7 => 7
  | 8 => 2
  | 9 => 8
  | 10 => 0
  | 11 => 9
  | 12 => 6
  | 13 => 4
  | 14 => 7
  | 15 => 0
  | 16 => 3
  | 17 => 4
  | 18 => 6
  | 19 => 3
  | _ => 0

theorem seq5_eq_zero_iff {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 4 * 5 - 1) :
    seq5 p = 0 ↔ p = 5 ∨ p = 2 * 5 ∨ p = 3 * 5 := by
  have h : ∀ n : ℕ, n < 20 → 1 ≤ n → (seq5 n = 0 ↔ n = 5 ∨ n = 2 * 5 ∨ n = 3 * 5) := by decide
  exact h p (by omega) hp1

theorem seq5_le_and_ne {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 4 * 5 - 1) :
    seq5 p ≤ 2 * 5 - 1 ∧ seq5 p ≠ 5 := by
  have h : ∀ n : ℕ, n < 20 → 1 ≤ n → seq5 n ≤ 2 * 5 - 1 ∧ seq5 n ≠ 5 := by decide
  exact h p (by omega) hp1

theorem seq5_forward {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * 5 - 1) (hdm : d ≠ 5) :
    1 ≤ leftPos5 d ∧ leftPos5 d < rightPos5 d ∧ rightPos5 d ≤ 4 * 5 - 1 ∧
    rightPos5 d - leftPos5 d = d ∧ seq5 (leftPos5 d) = d ∧ seq5 (rightPos5 d) = d := by
  have h : ∀ n : ℕ, n < 10 → 1 ≤ n → n ≠ 5 →
      1 ≤ leftPos5 n ∧ leftPos5 n < rightPos5 n ∧ rightPos5 n ≤ 4 * 5 - 1 ∧
      rightPos5 n - leftPos5 n = n ∧ seq5 (leftPos5 n) = n ∧ seq5 (rightPos5 n) = n := by decide
  exact h d (by omega) hd1 hdm

theorem seq5_backward {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 4 * 5 - 1) (hnz : seq5 p ≠ 0) :
    p = leftPos5 (seq5 p) ∨ p = rightPos5 (seq5 p) := by
  have h : ∀ n : ℕ, n < 20 → 1 ≤ n → seq5 n ≠ 0 →
      n = leftPos5 (seq5 n) ∨ n = rightPos5 (seq5 n) := by decide
  exact h p (by omega) hp1 hnz

/-- Concrete round-trip certificate for `m = 5`. -/
theorem isThreeHookNearSkolem_seq5 : IsThreeHookNearSkolem 5 seq5 :=
  IsThreeHookNearSkolem.of_roundtrip (leftPos := leftPos5) (rightPos := rightPos5)
    (fun _ hp1 hp2 => seq5_eq_zero_iff hp1 hp2)
    (fun _ hp1 hp2 => seq5_le_and_ne hp1 hp2)
    (fun _ hd1 hd2 hdm => seq5_forward hd1 hd2 hdm)
    (fun _ hp1 hp2 hnz => seq5_backward hp1 hp2 hnz)

/-- Concrete pair-partition certificate for `m = 5`. -/
theorem isPairPartition_pairSet5 :
    IsPairPartition 5 (pairSetOf 5 leftPos5 rightPos5) :=
  isPairPartition_of_roundtrip (by omega : 1 ≤ 5) (seq := seq5)
    (fun _ hp1 hp2 => seq5_eq_zero_iff hp1 hp2)
    (fun _ hp1 hp2 => seq5_le_and_ne hp1 hp2)
    (fun _ hd1 hd2 hdm => seq5_forward hd1 hd2 hdm)
    (fun _ hp1 hp2 hnz => seq5_backward hp1 hp2 hnz)

/-! ### Explicit Uniform Construction for `m = 4 * k + 1` (`k ≥ 2`) -/

/-- Left endpoint of difference `d ∈ [1, 8 * k + 1] \ {4 * k + 1}` for `m = 4 * k + 1`. -/
def leftPos1 (k d : ℕ) : ℕ :=
  if d % 2 = 0 then
    if d = 4 * k - 2 then 12 * k + 4
    else 4 * k + 1 - d / 2
  else if d = 1 then 10 * k + 3
  else if d = 3 then 10 * k + 2
  else if d = 4 * k - 3 then 12 * k + 6
  else if d = 4 * k - 1 then 12 * k + 2
  else if d = 8 * k - 1 then 2 * k + 2
  else if d = 8 * k + 1 then 6 * k
  else if d ≤ 4 * k - 5 then
    if d % 4 = 3 then 12 * k + 1 - (d - 7) / 2
    else 12 * k - (d - 5) / 2
  else 8 * k + 3 + (8 * k - 3 - d) / 2

/-- Right endpoint of difference `d ∈ [1, 8 * k + 1] \ {4 * k + 1}` for `m = 4 * k + 1`. -/
def rightPos1 (k d : ℕ) : ℕ :=
  if d % 2 = 0 then
    if d = 4 * k - 2 then 16 * k + 2
    else 4 * k + 1 + d / 2
  else if d = 1 then 10 * k + 4
  else if d = 3 then 10 * k + 5
  else if d = 4 * k - 3 then 16 * k + 3
  else if d = 4 * k - 1 then 16 * k + 1
  else if d = 8 * k - 1 then 10 * k + 1
  else if d = 8 * k + 1 then 14 * k + 1
  else if d ≤ 4 * k - 5 then
    if d % 4 = 3 then 12 * k + 8 + (d - 7) / 2
    else 12 * k + 5 + (d - 5) / 2
  else 16 * k - (8 * k - 3 - d) / 2

/-- Explicit position-to-difference sequence on `[1, 16 * k + 3]` for `m = 4 * k + 1` (`k ≥ 2`). -/
def seq1 (k p : ℕ) : ℕ :=
  if p = 4 * k + 1 ∨ p = 8 * k + 2 ∨ p = 12 * k + 3 then 0
  else if p = 12 * k + 4 ∨ p = 16 * k + 2 then 4 * k - 2
  else if p = 10 * k + 3 ∨ p = 10 * k + 4 then 1
  else if p = 10 * k + 2 ∨ p = 10 * k + 5 then 3
  else if p = 12 * k + 6 ∨ p = 16 * k + 3 then 4 * k - 3
  else if p = 12 * k + 2 ∨ p = 16 * k + 1 then 4 * k - 1
  else if p = 2 * k + 2 ∨ p = 10 * k + 1 then 8 * k - 1
  else if p = 6 * k ∨ p = 14 * k + 1 then 8 * k + 1
  else if p < 4 * k + 1 then 8 * k + 2 - 2 * p
  else if p < 8 * k + 2 then 2 * p - (8 * k + 2)
  else if p ≤ 10 * k then 24 * k + 3 - 2 * p
  else if p ≤ 12 * k + 1 then
    if p % 2 = 1 then 24 * k + 9 - 2 * p
    else 24 * k + 5 - 2 * p
  else if p ≤ 14 * k + 2 then
    if p % 2 = 0 then 2 * p - (24 * k + 9)
    else 2 * p - (24 * k + 5)
  else 2 * p - (24 * k + 3)

/-! #### Branch Characterization Lemmas for `seq1` -/

lemma seq1_disp_left {k : ℕ} : seq1 k (12 * k + 4) = 4 * k - 2 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_disp_right {k : ℕ} (hk : 2 ≤ k) : seq1 k (16 * k + 2) = 4 * k - 2 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_one_left {k : ℕ} (hk : 2 ≤ k) : seq1 k (10 * k + 3) = 1 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_one_right {k : ℕ} (hk : 2 ≤ k) : seq1 k (10 * k + 4) = 1 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_three_left {k : ℕ} (hk : 2 ≤ k) : seq1 k (10 * k + 2) = 3 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_three_right {k : ℕ} (hk : 2 ≤ k) : seq1 k (10 * k + 5) = 3 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_mid3_left {k : ℕ} (hk : 2 ≤ k) : seq1 k (12 * k + 6) = 4 * k - 3 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_mid3_right {k : ℕ} (hk : 2 ≤ k) : seq1 k (16 * k + 3) = 4 * k - 3 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_mid1_left {k : ℕ} (hk : 2 ≤ k) : seq1 k (12 * k + 2) = 4 * k - 1 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_mid1_right {k : ℕ} (hk : 2 ≤ k) : seq1 k (16 * k + 1) = 4 * k - 1 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_bridge1_left {k : ℕ} (hk : 2 ≤ k) : seq1 k (2 * k + 2) = 8 * k - 1 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_bridge1_right {k : ℕ} (hk : 2 ≤ k) : seq1 k (10 * k + 1) = 8 * k - 1 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_bridge2_left {k : ℕ} : seq1 k (6 * k) = 8 * k + 1 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_bridge2_right {k : ℕ} (hk : 2 ≤ k) : seq1 k (14 * k + 1) = 8 * k + 1 := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_L1_left {k p : ℕ} (hk : 2 ≤ k) (hp2 : p < 4 * k + 1) (hpne : p ≠ 2 * k + 2) :
    seq1 k p = 8 * k + 2 - 2 * p := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_L1_right {k p : ℕ} (hp1 : 4 * k + 1 < p) (hp2 : p < 8 * k + 2)
    (hpne : p ≠ 6 * k) : seq1 k p = 2 * p - (8 * k + 2) := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_L2_left {k p : ℕ} (hp1 : 8 * k + 2 < p) (hp2 : p ≤ 10 * k) :
    seq1 k p = 24 * k + 3 - 2 * p := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq1_L3a_left {k p : ℕ} (hp1 : 10 * k + 6 ≤ p) (hp2 : p ≤ 12 * k + 1)
    (hpar : p % 2 = 1) : seq1 k p = 24 * k + 9 - 2 * p := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_left]; omega

lemma seq1_L3b_left {k p : ℕ} (hp1 : 10 * k + 6 ≤ p) (hp2 : p ≤ 12 * k + 1)
    (hpar : p % 2 = 0) : seq1 k p = 24 * k + 5 - 2 * p := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_right]; omega

lemma seq1_L3a_right {k p : ℕ} (hp1 : 12 * k + 8 ≤ p) (hp2 : p ≤ 14 * k + 2)
    (hpar : p % 2 = 0) : seq1 k p = 2 * p - (24 * k + 9) := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_left]; omega

lemma seq1_L3b_right {k p : ℕ} (hp1 : 12 * k + 5 ≤ p) (hp2 : p ≤ 14 * k - 1)
    (hpar : p % 2 = 1) : seq1 k p = 2 * p - (24 * k + 5) := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_right]; omega

lemma seq1_L2_right {k p : ℕ} (hp1 : 14 * k + 3 ≤ p) (hp2 : p ≤ 16 * k) :
    seq1 k p = 2 * p - (24 * k + 3) := by
  rw [seq1]
  repeat (rw [ite_eq_right]; rotate_left; omega)

/-! #### Branch Characterization Lemmas for `leftPos1` and `rightPos1` -/

lemma leftPos1_disp {k : ℕ} : leftPos1 k (4 * k - 2) = 12 * k + 4 := by
  rw [leftPos1, ite_eq_left]; rotate_left; omega
  rw [ite_eq_left rfl]

lemma rightPos1_disp {k : ℕ} : rightPos1 k (4 * k - 2) = 16 * k + 2 := by
  rw [rightPos1, ite_eq_left]; rotate_left; omega
  rw [ite_eq_left rfl]

lemma leftPos1_even {k d : ℕ} (h : d % 2 = 0) (hne : d ≠ 4 * k - 2) :
    leftPos1 k d = 4 * k + 1 - d / 2 := by
  rw [leftPos1, ite_eq_left h, ite_eq_right hne]

lemma rightPos1_even {k d : ℕ} (h : d % 2 = 0) (hne : d ≠ 4 * k - 2) :
    rightPos1 k d = 4 * k + 1 + d / 2 := by
  rw [rightPos1, ite_eq_left h, ite_eq_right hne]

lemma leftPos1_one {k : ℕ} : leftPos1 k 1 = 10 * k + 3 := by
  have h0 : ¬((1 : ℕ) % 2 = 0) := by decide
  rw [leftPos1, ite_eq_right h0, ite_eq_left rfl]

lemma rightPos1_one {k : ℕ} : rightPos1 k 1 = 10 * k + 4 := by
  have h0 : ¬((1 : ℕ) % 2 = 0) := by decide
  rw [rightPos1, ite_eq_right h0, ite_eq_left rfl]

lemma leftPos1_three {k : ℕ} : leftPos1 k 3 = 10 * k + 2 := by
  have h0 : ¬((3 : ℕ) % 2 = 0) := by decide
  have h1 : (3 : ℕ) ≠ 1 := by decide
  rw [leftPos1, ite_eq_right h0, ite_eq_right h1, ite_eq_left rfl]

lemma rightPos1_three {k : ℕ} : rightPos1 k 3 = 10 * k + 5 := by
  have h0 : ¬((3 : ℕ) % 2 = 0) := by decide
  have h1 : (3 : ℕ) ≠ 1 := by decide
  rw [rightPos1, ite_eq_right h0, ite_eq_right h1, ite_eq_left rfl]

lemma leftPos1_mid3 {k : ℕ} (hk : 2 ≤ k) : leftPos1 k (4 * k - 3) = 12 * k + 6 := by
  rw [leftPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma rightPos1_mid3 {k : ℕ} (hk : 2 ≤ k) : rightPos1 k (4 * k - 3) = 16 * k + 3 := by
  rw [rightPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma leftPos1_mid1 {k : ℕ} (hk : 2 ≤ k) : leftPos1 k (4 * k - 1) = 12 * k + 2 := by
  rw [leftPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma rightPos1_mid1 {k : ℕ} (hk : 2 ≤ k) : rightPos1 k (4 * k - 1) = 16 * k + 1 := by
  rw [rightPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma leftPos1_bridge1 {k : ℕ} (hk : 2 ≤ k) : leftPos1 k (8 * k - 1) = 2 * k + 2 := by
  rw [leftPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma rightPos1_bridge1 {k : ℕ} (hk : 2 ≤ k) : rightPos1 k (8 * k - 1) = 10 * k + 1 := by
  rw [rightPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma leftPos1_bridge2 {k : ℕ} (hk : 2 ≤ k) : leftPos1 k (8 * k + 1) = 6 * k := by
  rw [leftPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma rightPos1_bridge2 {k : ℕ} (hk : 2 ≤ k) : rightPos1 k (8 * k + 1) = 14 * k + 1 := by
  rw [rightPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma leftPos1_L3a {k d : ℕ} (hd1 : 7 ≤ d) (hd2 : d ≤ 4 * k - 5) (hmod : d % 4 = 3) :
    leftPos1 k d = 12 * k + 1 - (d - 7) / 2 := by
  rw [leftPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_left]; omega

lemma rightPos1_L3a {k d : ℕ} (hd1 : 7 ≤ d) (hd2 : d ≤ 4 * k - 5) (hmod : d % 4 = 3) :
    rightPos1 k d = 12 * k + 8 + (d - 7) / 2 := by
  rw [rightPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_left]; omega

lemma leftPos1_L3b {k d : ℕ} (hd1 : 5 ≤ d) (hd2 : d ≤ 4 * k - 5) (hmod : d % 4 = 1) :
    leftPos1 k d = 12 * k - (d - 5) / 2 := by
  rw [leftPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_right]; omega

lemma rightPos1_L3b {k d : ℕ} (hd1 : 5 ≤ d) (hd2 : d ≤ 4 * k - 5) (hmod : d % 4 = 1) :
    rightPos1 k d = 12 * k + 5 + (d - 5) / 2 := by
  rw [rightPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_right]; omega

lemma leftPos1_L2 {k d : ℕ} (hd1 : 4 * k + 3 ≤ d) (hd2 : d ≤ 8 * k - 3) (hodd : d % 2 = 1) :
    leftPos1 k d = 8 * k + 3 + (8 * k - 3 - d) / 2 := by
  rw [leftPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)

lemma rightPos1_L2 {k d : ℕ} (hd1 : 4 * k + 3 ≤ d) (hd2 : d ≤ 8 * k - 3) (hodd : d % 2 = 1) :
    rightPos1 k d = 16 * k - (8 * k - 3 - d) / 2 := by
  rw [rightPos1]
  repeat (rw [ite_eq_right]; rotate_left; omega)

/-! #### Hook, Range, Forward Soundness, and Backward Inversion for `seq1` -/

/-- `seq1 k` vanishes precisely at the three hook positions `4 * k + 1`, `8 * k + 2`,
`12 * k + 3`. -/
theorem seq1_eq_zero_iff {k p : ℕ} (hk : 2 ≤ k) :
    seq1 k p = 0 ↔ p = 4 * k + 1 ∨ p = 8 * k + 2 ∨ p = 12 * k + 3 := by
  by_cases h1 : p = 4 * k + 1 ∨ p = 8 * k + 2 ∨ p = 12 * k + 3
  · constructor
    · intro _
      exact h1
    · intro _
      rw [seq1, ite_eq_left h1]
  · suffices hne : seq1 k p ≠ 0 from ⟨fun h0 => absurd h0 hne, fun hp => absurd hp h1⟩
    generalize hv : seq1 k p = v
    rw [seq1, ite_eq_right h1] at hv
    by_cases h2 : p = 12 * k + 4 ∨ p = 16 * k + 2
    · rw [ite_eq_left h2] at hv; subst hv; omega
    rw [ite_eq_right h2] at hv
    by_cases h3 : p = 10 * k + 3 ∨ p = 10 * k + 4
    · rw [ite_eq_left h3] at hv; subst hv; omega
    rw [ite_eq_right h3] at hv
    by_cases h4 : p = 10 * k + 2 ∨ p = 10 * k + 5
    · rw [ite_eq_left h4] at hv; subst hv; omega
    rw [ite_eq_right h4] at hv
    by_cases h5 : p = 12 * k + 6 ∨ p = 16 * k + 3
    · rw [ite_eq_left h5] at hv; subst hv; omega
    rw [ite_eq_right h5] at hv
    by_cases h6 : p = 12 * k + 2 ∨ p = 16 * k + 1
    · rw [ite_eq_left h6] at hv; subst hv; omega
    rw [ite_eq_right h6] at hv
    by_cases h7 : p = 2 * k + 2 ∨ p = 10 * k + 1
    · rw [ite_eq_left h7] at hv; subst hv; omega
    rw [ite_eq_right h7] at hv
    by_cases h8 : p = 6 * k ∨ p = 14 * k + 1
    · rw [ite_eq_left h8] at hv; subst hv; omega
    rw [ite_eq_right h8] at hv
    by_cases h9 : p < 4 * k + 1
    · rw [ite_eq_left h9] at hv; subst hv; omega
    rw [ite_eq_right h9] at hv
    by_cases h10 : p < 8 * k + 2
    · rw [ite_eq_left h10] at hv; subst hv; omega
    rw [ite_eq_right h10] at hv
    by_cases h11 : p ≤ 10 * k
    · rw [ite_eq_left h11] at hv; subst hv; omega
    rw [ite_eq_right h11] at hv
    by_cases h12 : p ≤ 12 * k + 1
    · rw [ite_eq_left h12] at hv
      by_cases h12a : p % 2 = 1
      · rw [ite_eq_left h12a] at hv; subst hv; omega
      · rw [ite_eq_right h12a] at hv; subst hv; omega
    rw [ite_eq_right h12] at hv
    by_cases h13 : p ≤ 14 * k + 2
    · rw [ite_eq_left h13] at hv
      by_cases h13a : p % 2 = 0
      · rw [ite_eq_left h13a] at hv; subst hv; omega
      · rw [ite_eq_right h13a] at hv; subst hv; omega
    · rw [ite_eq_right h13] at hv; subst hv; omega

/-- Every entry of `seq1 k` for `1 ≤ p ≤ 16 * k + 3` lies in `[0, 8 * k + 1] \ {4 * k + 1}`. -/
theorem seq1_le_and_ne {k p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 16 * k + 3) :
    seq1 k p ≤ 8 * k + 1 ∧ seq1 k p ≠ 4 * k + 1 := by
  generalize hv : seq1 k p = v
  rw [seq1] at hv
  by_cases h1 : p = 4 * k + 1 ∨ p = 8 * k + 2 ∨ p = 12 * k + 3
  · rw [ite_eq_left h1] at hv; subst hv; omega
  rw [ite_eq_right h1] at hv
  by_cases h2 : p = 12 * k + 4 ∨ p = 16 * k + 2
  · rw [ite_eq_left h2] at hv; subst hv; omega
  rw [ite_eq_right h2] at hv
  by_cases h3 : p = 10 * k + 3 ∨ p = 10 * k + 4
  · rw [ite_eq_left h3] at hv; subst hv; omega
  rw [ite_eq_right h3] at hv
  by_cases h4 : p = 10 * k + 2 ∨ p = 10 * k + 5
  · rw [ite_eq_left h4] at hv; subst hv; omega
  rw [ite_eq_right h4] at hv
  by_cases h5 : p = 12 * k + 6 ∨ p = 16 * k + 3
  · rw [ite_eq_left h5] at hv; subst hv; omega
  rw [ite_eq_right h5] at hv
  by_cases h6 : p = 12 * k + 2 ∨ p = 16 * k + 1
  · rw [ite_eq_left h6] at hv; subst hv; omega
  rw [ite_eq_right h6] at hv
  by_cases h7 : p = 2 * k + 2 ∨ p = 10 * k + 1
  · rw [ite_eq_left h7] at hv; subst hv; omega
  rw [ite_eq_right h7] at hv
  by_cases h8 : p = 6 * k ∨ p = 14 * k + 1
  · rw [ite_eq_left h8] at hv; subst hv; omega
  rw [ite_eq_right h8] at hv
  by_cases h9 : p < 4 * k + 1
  · rw [ite_eq_left h9] at hv; subst hv; omega
  rw [ite_eq_right h9] at hv
  by_cases h10 : p < 8 * k + 2
  · rw [ite_eq_left h10] at hv; subst hv; omega
  rw [ite_eq_right h10] at hv
  by_cases h11 : p ≤ 10 * k
  · rw [ite_eq_left h11] at hv; subst hv; omega
  rw [ite_eq_right h11] at hv
  by_cases h12 : p ≤ 12 * k + 1
  · rw [ite_eq_left h12] at hv
    by_cases h12a : p % 2 = 1
    · rw [ite_eq_left h12a] at hv; subst hv; omega
    · rw [ite_eq_right h12a] at hv; subst hv; omega
  rw [ite_eq_right h12] at hv
  by_cases h13 : p ≤ 14 * k + 2
  · rw [ite_eq_left h13] at hv
    by_cases h13a : p % 2 = 0
    · rw [ite_eq_left h13a] at hv; subst hv; omega
    · rw [ite_eq_right h13a] at hv; subst hv; omega
  · rw [ite_eq_right h13] at hv; subst hv; omega

/-- Forward soundness for `m = 4 * k + 1` (`k ≥ 2`). -/
theorem seq1_forward {k d : ℕ} (hk : 2 ≤ k) (hd1 : 1 ≤ d) (hd2 : d ≤ 8 * k + 1)
    (hdm : d ≠ 4 * k + 1) :
    1 ≤ leftPos1 k d ∧ leftPos1 k d < rightPos1 k d ∧ rightPos1 k d ≤ 16 * k + 3 ∧
    rightPos1 k d - leftPos1 k d = d ∧
    seq1 k (leftPos1 k d) = d ∧ seq1 k (rightPos1 k d) = d := by
  by_cases h_even : d % 2 = 0
  · by_cases h_disp : d = 4 * k - 2
    · subst h_disp
      rw [leftPos1_disp, rightPos1_disp, seq1_disp_left, seq1_disp_right hk]
      exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
    · rw [leftPos1_even h_even h_disp, rightPos1_even h_even h_disp]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [seq1_L1_left hk] <;> omega
      · rw [seq1_L1_right] <;> omega
  · by_cases h_one : d = 1
    · subst h_one
      rw [leftPos1_one, rightPos1_one, seq1_one_left hk, seq1_one_right hk]
      exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
    · by_cases h_three : d = 3
      · subst h_three
        rw [leftPos1_three, rightPos1_three, seq1_three_left hk, seq1_three_right hk]
        exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
      · by_cases h_mid3 : d = 4 * k - 3
        · subst h_mid3
          rw [leftPos1_mid3 hk, rightPos1_mid3 hk, seq1_mid3_left hk, seq1_mid3_right hk]
          exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
        · by_cases h_mid1 : d = 4 * k - 1
          · subst h_mid1
            rw [leftPos1_mid1 hk, rightPos1_mid1 hk, seq1_mid1_left hk, seq1_mid1_right hk]
            exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
          · by_cases h_b1 : d = 8 * k - 1
            · subst h_b1
              rw [leftPos1_bridge1 hk, rightPos1_bridge1 hk,
                seq1_bridge1_left hk, seq1_bridge1_right hk]
              exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
            · by_cases h_b2 : d = 8 * k + 1
              · subst h_b2
                rw [leftPos1_bridge2 hk, rightPos1_bridge2 hk,
                  seq1_bridge2_left, seq1_bridge2_right hk]
                exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
              · by_cases h_low : d ≤ 4 * k - 5
                · by_cases h_mod3 : d % 4 = 3
                  · rw [leftPos1_L3a (by omega) h_low h_mod3,
                      rightPos1_L3a (by omega) h_low h_mod3]
                    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
                    · rw [seq1_L3a_left] <;> omega
                    · rw [seq1_L3a_right] <;> omega
                  · rw [leftPos1_L3b (by omega) h_low (by omega),
                      rightPos1_L3b (by omega) h_low (by omega)]
                    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
                    · rw [seq1_L3b_left] <;> omega
                    · rw [seq1_L3b_right] <;> omega
                · rw [leftPos1_L2 (by omega) (by omega) (by omega),
                    rightPos1_L2 (by omega) (by omega) (by omega)]
                  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
                  · rw [seq1_L2_left] <;> omega
                  · rw [seq1_L2_right] <;> omega

/-- Backward inversion for `m = 4 * k + 1` (`k ≥ 2`). -/
theorem seq1_backward {k p : ℕ} (hk : 2 ≤ k) (hp2 : p ≤ 16 * k + 3) (hnz : seq1 k p ≠ 0) :
    p = leftPos1 k (seq1 k p) ∨ p = rightPos1 k (seq1 k p) := by
  have hnh4 : p ≠ 4 * k + 1 := fun h => hnz ((seq1_eq_zero_iff hk).2 (Or.inl h))
  have hnh8 : p ≠ 8 * k + 2 := fun h => hnz ((seq1_eq_zero_iff hk).2 (Or.inr (Or.inl h)))
  have hnh12 : p ≠ 12 * k + 3 := fun h => hnz ((seq1_eq_zero_iff hk).2 (Or.inr (Or.inr h)))
  by_cases hA : p < 8 * k + 2
  · by_cases h1 : p < 4 * k + 1
    · by_cases hb : p = 2 * k + 2
      · subst hb; exact Or.inl (by rw [seq1_bridge1_left hk, leftPos1_bridge1 hk])
      · left; rw [seq1_L1_left hk h1 hb, leftPos1_even (by omega) (by omega)]; omega
    · by_cases hb : p = 6 * k
      · subst hb; exact Or.inl (by rw [seq1_bridge2_left, leftPos1_bridge2 hk])
      · right; rw [seq1_L1_right (by omega) hA hb, rightPos1_even (by omega) (by omega)]; omega
  · by_cases hB : p ≤ 12 * k + 2
    · by_cases h1 : p ≤ 10 * k
      · left; rw [seq1_L2_left (by omega) h1,
          leftPos1_L2 (by omega) (by omega) (by omega)]; omega
      · by_cases h2 : p = 10 * k + 1
        · subst h2; exact Or.inr (by rw [seq1_bridge1_right hk, rightPos1_bridge1 hk])
        · by_cases h3 : p = 10 * k + 2
          · subst h3; exact Or.inl (by rw [seq1_three_left hk, leftPos1_three])
          · by_cases h4 : p = 10 * k + 3
            · subst h4; exact Or.inl (by rw [seq1_one_left hk, leftPos1_one])
            · by_cases h5 : p = 10 * k + 4
              · subst h5; exact Or.inr (by rw [seq1_one_right hk, rightPos1_one])
              · by_cases h6 : p = 10 * k + 5
                · subst h6; exact Or.inr (by rw [seq1_three_right hk, rightPos1_three])
                · by_cases h7 : p = 12 * k + 2
                  · subst h7; exact Or.inl (by rw [seq1_mid1_left hk, leftPos1_mid1 hk])
                  · by_cases hpar : p % 2 = 1
                    · left; rw [seq1_L3a_left (by omega) (by omega) hpar,
                        leftPos1_L3a (by omega) (by omega) (by omega)]; omega
                    · left; rw [seq1_L3b_left (by omega) (by omega) (by omega),
                        leftPos1_L3b (by omega) (by omega) (by omega)]; omega
    · by_cases hC : p ≤ 14 * k + 2
      · by_cases h1 : p = 12 * k + 4
        · subst h1; exact Or.inl (by rw [seq1_disp_left, leftPos1_disp])
        · by_cases h2 : p = 12 * k + 6
          · subst h2; exact Or.inl (by rw [seq1_mid3_left hk, leftPos1_mid3 hk])
          · by_cases h3 : p = 14 * k + 1
            · subst h3; exact Or.inr (by rw [seq1_bridge2_right hk, rightPos1_bridge2 hk])
            · by_cases hpar : p % 2 = 0
              · right; rw [seq1_L3a_right (by omega) hC hpar,
                  rightPos1_L3a (by omega) (by omega) (by omega)]; omega
              · right; rw [seq1_L3b_right (by omega) (by omega) (by omega),
                  rightPos1_L3b (by omega) (by omega) (by omega)]; omega
      · by_cases h1 : p ≤ 16 * k
        · right; rw [seq1_L2_right (by omega) h1,
            rightPos1_L2 (by omega) (by omega) (by omega)]; omega
        · by_cases h2 : p = 16 * k + 1
          · subst h2; exact Or.inr (by rw [seq1_mid1_right hk, rightPos1_mid1 hk])
          · have h3 : p = 16 * k + 2 ∨ p = 16 * k + 3 := by omega
            rcases h3 with rfl | rfl
            · exact Or.inr (by rw [seq1_disp_right hk, rightPos1_disp])
            · exact Or.inr (by rw [seq1_mid3_right hk, rightPos1_mid3 hk])

/-- For every `k ≥ 2`, `seq1 k` is an order-`(8 * k + 1)` `(4 * k + 1)`-near Skolem sequence
with three hooks at `(4 * k + 1, 8 * k + 2, 12 * k + 3)`. -/
theorem isThreeHookNearSkolem_seq1 (k : ℕ) (hk : 2 ≤ k) :
    IsThreeHookNearSkolem (4 * k + 1) (seq1 k) := by
  apply IsThreeHookNearSkolem.of_roundtrip (leftPos := leftPos1 k) (rightPos := rightPos1 k)
  · intro p _hp1 _hp2
    rw [seq1_eq_zero_iff hk]
    have h8 : 2 * (4 * k + 1) = 8 * k + 2 := by omega
    have h12 : 3 * (4 * k + 1) = 12 * k + 3 := by omega
    rw [h8, h12]
  · intro p hp1 hp2
    have h := seq1_le_and_ne hp1 (by omega : p ≤ 16 * k + 3)
    omega
  · intro d hd1 hd2 hdm
    have hf := seq1_forward hk hd1 (by omega : d ≤ 8 * k + 1) hdm
    exact ⟨hf.1, hf.2.1, by omega, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  · intro p _hp1 hp2 hnz
    exact seq1_backward hk (by omega : p ≤ 16 * k + 3) hnz

/-- For every `k ≥ 2`, `pairSetOf (4 * k + 1) (leftPos1 k) (rightPos1 k)` is a valid
three-hook near-Skolem pair partition. -/
theorem isPairPartition_pairSet1 (k : ℕ) (hk : 2 ≤ k) :
    IsPairPartition (4 * k + 1) (pairSetOf (4 * k + 1) (leftPos1 k) (rightPos1 k)) := by
  apply isPairPartition_of_roundtrip (by omega : 1 ≤ 4 * k + 1) (seq := seq1 k)
  · intro p _hp1 _hp2
    rw [seq1_eq_zero_iff hk]
    have h8 : 2 * (4 * k + 1) = 8 * k + 2 := by omega
    have h12 : 3 * (4 * k + 1) = 12 * k + 3 := by omega
    rw [h8, h12]
  · intro p hp1 hp2
    have h := seq1_le_and_ne hp1 (by omega : p ≤ 16 * k + 3)
    omega
  · intro d hd1 hd2 hdm
    have hf := seq1_forward hk hd1 (by omega : d ≤ 8 * k + 1) hdm
    exact ⟨hf.1, hf.2.1, by omega, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  · intro p _hp1 hp2 hnz
    exact seq1_backward hk (by omega : p ≤ 16 * k + 3) hnz

/-! ### Explicit Uniform Construction for `m = 4 * k + 3` (`k ≥ 1`) -/

/-- Left endpoint of difference `d ∈ [1, 8 * k + 5] \ {4 * k + 3}` for `m = 4 * k + 3`. -/
def leftPos3 (k d : ℕ) : ℕ :=
  if d % 2 = 0 then
    if d = 4 * k + 4 then 12 * k + 7
    else 4 * k + 3 - d / 2
  else if d = 1 then 16 * k + 9
  else if d = 8 * k + 5 then 2 * k + 1
  else if d = 8 * k + 3 then 6 * k + 5
  else if d ≤ 4 * k + 1 then
    if d % 4 = 3 then 12 * k + 5 - (d - 3) / 2
    else 12 * k + 6 - (d - 5) / 2
  else 8 * k + 7 + (8 * k + 1 - d) / 2

/-- Right endpoint of difference `d ∈ [1, 8 * k + 5] \ {4 * k + 3}` for `m = 4 * k + 3`. -/
def rightPos3 (k d : ℕ) : ℕ :=
  if d % 2 = 0 then
    if d = 4 * k + 4 then 16 * k + 11
    else 4 * k + 3 + d / 2
  else if d = 1 then 16 * k + 10
  else if d = 8 * k + 5 then 10 * k + 6
  else if d = 8 * k + 3 then 14 * k + 8
  else if d ≤ 4 * k + 1 then
    if d % 4 = 3 then 12 * k + 8 + (d - 3) / 2
    else 12 * k + 11 + (d - 5) / 2
  else 16 * k + 8 - (8 * k + 1 - d) / 2

/-- Explicit position-to-difference sequence on `[1, 16 * k + 11]` for `m = 4 * k + 3` (`k ≥ 1`). -/
def seq3 (k p : ℕ) : ℕ :=
  if p = 4 * k + 3 ∨ p = 8 * k + 6 ∨ p = 12 * k + 9 then 0
  else if p = 12 * k + 7 ∨ p = 16 * k + 11 then 4 * k + 4
  else if p = 16 * k + 9 ∨ p = 16 * k + 10 then 1
  else if p = 2 * k + 1 ∨ p = 10 * k + 6 then 8 * k + 5
  else if p = 6 * k + 5 ∨ p = 14 * k + 8 then 8 * k + 3
  else if p < 4 * k + 3 then 8 * k + 6 - 2 * p
  else if p < 8 * k + 6 then 2 * p - (8 * k + 6)
  else if p ≤ 10 * k + 5 then 24 * k + 15 - 2 * p
  else if p ≤ 12 * k + 6 then
    if p % 2 = 1 then 24 * k + 13 - 2 * p
    else 24 * k + 17 - 2 * p
  else if p ≤ 14 * k + 9 then
    if p % 2 = 0 then 2 * p - (24 * k + 13)
    else 2 * p - (24 * k + 17)
  else 2 * p - (24 * k + 15)

/-! #### Branch Characterization Lemmas for `seq3` -/

lemma seq3_disp_left {k : ℕ} : seq3 k (12 * k + 7) = 4 * k + 4 := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_disp_right {k : ℕ} : seq3 k (16 * k + 11) = 4 * k + 4 := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_one_left {k : ℕ} (hk : 1 ≤ k) : seq3 k (16 * k + 9) = 1 := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_one_right {k : ℕ} : seq3 k (16 * k + 10) = 1 := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_bridge1_left {k : ℕ} : seq3 k (2 * k + 1) = 8 * k + 5 := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_bridge1_right {k : ℕ} (hk : 1 ≤ k) : seq3 k (10 * k + 6) = 8 * k + 5 := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_bridge2_left {k : ℕ} : seq3 k (6 * k + 5) = 8 * k + 3 := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_bridge2_right {k : ℕ} : seq3 k (14 * k + 8) = 8 * k + 3 := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_L1_left {k p : ℕ} (hp2 : p < 4 * k + 3) (hpne : p ≠ 2 * k + 1) :
    seq3 k p = 8 * k + 6 - 2 * p := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_L1_right {k p : ℕ} (hp1 : 4 * k + 3 < p) (hp2 : p < 8 * k + 6)
    (hpne : p ≠ 6 * k + 5) : seq3 k p = 2 * p - (8 * k + 6) := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_L2_left {k p : ℕ} (hp1 : 8 * k + 6 < p) (hp2 : p ≤ 10 * k + 5) :
    seq3 k p = 24 * k + 15 - 2 * p := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma seq3_L3a_left {k p : ℕ} (hp1 : 10 * k + 7 ≤ p) (hp2 : p ≤ 12 * k + 6)
    (hpar : p % 2 = 1) : seq3 k p = 24 * k + 13 - 2 * p := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_left]; omega

lemma seq3_L3b_left {k p : ℕ} (hp1 : 10 * k + 7 ≤ p) (hp2 : p ≤ 12 * k + 6)
    (hpar : p % 2 = 0) : seq3 k p = 24 * k + 17 - 2 * p := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_right]; omega

lemma seq3_L3a_right {k p : ℕ} (hp1 : 12 * k + 8 ≤ p) (hp2 : p ≤ 14 * k + 6)
    (hpar : p % 2 = 0) : seq3 k p = 2 * p - (24 * k + 13) := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_left]; omega

lemma seq3_L3b_right {k p : ℕ} (hp1 : 12 * k + 11 ≤ p) (hp2 : p ≤ 14 * k + 9)
    (hpar : p % 2 = 1) : seq3 k p = 2 * p - (24 * k + 17) := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_right]; omega

lemma seq3_L2_right {k p : ℕ} (hp1 : 14 * k + 10 ≤ p) (hp2 : p ≤ 16 * k + 8) :
    seq3 k p = 2 * p - (24 * k + 15) := by
  rw [seq3]
  repeat (rw [ite_eq_right]; rotate_left; omega)

/-! #### Branch Characterization Lemmas for `leftPos3` and `rightPos3` -/

lemma leftPos3_disp {k : ℕ} : leftPos3 k (4 * k + 4) = 12 * k + 7 := by
  rw [leftPos3, ite_eq_left]; rotate_left; omega
  rw [ite_eq_left rfl]

lemma rightPos3_disp {k : ℕ} : rightPos3 k (4 * k + 4) = 16 * k + 11 := by
  rw [rightPos3, ite_eq_left]; rotate_left; omega
  rw [ite_eq_left rfl]

lemma leftPos3_even {k d : ℕ} (h : d % 2 = 0) (hne : d ≠ 4 * k + 4) :
    leftPos3 k d = 4 * k + 3 - d / 2 := by
  rw [leftPos3, ite_eq_left h, ite_eq_right hne]

lemma rightPos3_even {k d : ℕ} (h : d % 2 = 0) (hne : d ≠ 4 * k + 4) :
    rightPos3 k d = 4 * k + 3 + d / 2 := by
  rw [rightPos3, ite_eq_left h, ite_eq_right hne]

lemma leftPos3_one {k : ℕ} : leftPos3 k 1 = 16 * k + 9 := by
  have h0 : ¬((1 : ℕ) % 2 = 0) := by decide
  rw [leftPos3, ite_eq_right h0, ite_eq_left rfl]

lemma rightPos3_one {k : ℕ} : rightPos3 k 1 = 16 * k + 10 := by
  have h0 : ¬((1 : ℕ) % 2 = 0) := by decide
  rw [rightPos3, ite_eq_right h0, ite_eq_left rfl]

lemma leftPos3_bridge1 {k : ℕ} : leftPos3 k (8 * k + 5) = 2 * k + 1 := by
  rw [leftPos3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma rightPos3_bridge1 {k : ℕ} : rightPos3 k (8 * k + 5) = 10 * k + 6 := by
  rw [rightPos3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma leftPos3_bridge2 {k : ℕ} : leftPos3 k (8 * k + 3) = 6 * k + 5 := by
  rw [leftPos3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma rightPos3_bridge2 {k : ℕ} : rightPos3 k (8 * k + 3) = 14 * k + 8 := by
  rw [rightPos3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; omega

lemma leftPos3_L3a {k d : ℕ} (hd2 : d ≤ 4 * k + 1) (hmod : d % 4 = 3) :
    leftPos3 k d = 12 * k + 5 - (d - 3) / 2 := by
  rw [leftPos3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_left]; omega

lemma rightPos3_L3a {k d : ℕ} (hd2 : d ≤ 4 * k + 1) (hmod : d % 4 = 3) :
    rightPos3 k d = 12 * k + 8 + (d - 3) / 2 := by
  rw [rightPos3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_left]; omega

lemma leftPos3_L3b {k d : ℕ} (hd1 : 5 ≤ d) (hd2 : d ≤ 4 * k + 1) (hmod : d % 4 = 1) :
    leftPos3 k d = 12 * k + 6 - (d - 5) / 2 := by
  rw [leftPos3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_right]; omega

lemma rightPos3_L3b {k d : ℕ} (hd1 : 5 ≤ d) (hd2 : d ≤ 4 * k + 1) (hmod : d % 4 = 1) :
    rightPos3 k d = 12 * k + 11 + (d - 5) / 2 := by
  rw [rightPos3]
  repeat (rw [ite_eq_right]; rotate_left; omega)
  rw [ite_eq_left]; rotate_left; omega
  rw [ite_eq_right]; omega

lemma leftPos3_L2 {k d : ℕ} (hd1 : 4 * k + 5 ≤ d) (hd2 : d ≤ 8 * k + 1) (hodd : d % 2 = 1) :
    leftPos3 k d = 8 * k + 7 + (8 * k + 1 - d) / 2 := by
  rw [leftPos3]
  repeat (rw [ite_eq_right]; rotate_left; omega)

lemma rightPos3_L2 {k d : ℕ} (hd1 : 4 * k + 5 ≤ d) (hd2 : d ≤ 8 * k + 1) (hodd : d % 2 = 1) :
    rightPos3 k d = 16 * k + 8 - (8 * k + 1 - d) / 2 := by
  rw [rightPos3]
  repeat (rw [ite_eq_right]; rotate_left; omega)

/-! #### Hook, Range, Forward Soundness, and Backward Inversion for `seq3` -/

/-- `seq3 k` vanishes precisely at the three hook positions `4 * k + 3`, `8 * k + 6`,
`12 * k + 9`. -/
theorem seq3_eq_zero_iff {k p : ℕ} :
    seq3 k p = 0 ↔ p = 4 * k + 3 ∨ p = 8 * k + 6 ∨ p = 12 * k + 9 := by
  by_cases h1 : p = 4 * k + 3 ∨ p = 8 * k + 6 ∨ p = 12 * k + 9
  · constructor
    · intro _
      exact h1
    · intro _
      rw [seq3, ite_eq_left h1]
  · suffices hne : seq3 k p ≠ 0 from ⟨fun h0 => absurd h0 hne, fun hp => absurd hp h1⟩
    generalize hv : seq3 k p = v
    rw [seq3, ite_eq_right h1] at hv
    by_cases h2 : p = 12 * k + 7 ∨ p = 16 * k + 11
    · rw [ite_eq_left h2] at hv; subst hv; omega
    rw [ite_eq_right h2] at hv
    by_cases h3 : p = 16 * k + 9 ∨ p = 16 * k + 10
    · rw [ite_eq_left h3] at hv; subst hv; omega
    rw [ite_eq_right h3] at hv
    by_cases h4 : p = 2 * k + 1 ∨ p = 10 * k + 6
    · rw [ite_eq_left h4] at hv; subst hv; omega
    rw [ite_eq_right h4] at hv
    by_cases h5 : p = 6 * k + 5 ∨ p = 14 * k + 8
    · rw [ite_eq_left h5] at hv; subst hv; omega
    rw [ite_eq_right h5] at hv
    by_cases h6 : p < 4 * k + 3
    · rw [ite_eq_left h6] at hv; subst hv; omega
    rw [ite_eq_right h6] at hv
    by_cases h7 : p < 8 * k + 6
    · rw [ite_eq_left h7] at hv; subst hv; omega
    rw [ite_eq_right h7] at hv
    by_cases h8 : p ≤ 10 * k + 5
    · rw [ite_eq_left h8] at hv; subst hv; omega
    rw [ite_eq_right h8] at hv
    by_cases h9 : p ≤ 12 * k + 6
    · rw [ite_eq_left h9] at hv
      by_cases h9a : p % 2 = 1
      · rw [ite_eq_left h9a] at hv; subst hv; omega
      · rw [ite_eq_right h9a] at hv; subst hv; omega
    rw [ite_eq_right h9] at hv
    by_cases h10 : p ≤ 14 * k + 9
    · rw [ite_eq_left h10] at hv
      by_cases h10a : p % 2 = 0
      · rw [ite_eq_left h10a] at hv; subst hv; omega
      · rw [ite_eq_right h10a] at hv; subst hv; omega
    · rw [ite_eq_right h10] at hv; subst hv; omega

/-- Every entry of `seq3 k` for `1 ≤ p ≤ 16 * k + 11` lies in `[0, 8 * k + 5] \ {4 * k + 3}`. -/
theorem seq3_le_and_ne {k p : ℕ} (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hp2 : p ≤ 16 * k + 11) :
    seq3 k p ≤ 8 * k + 5 ∧ seq3 k p ≠ 4 * k + 3 := by
  generalize hv : seq3 k p = v
  rw [seq3] at hv
  by_cases h1 : p = 4 * k + 3 ∨ p = 8 * k + 6 ∨ p = 12 * k + 9
  · rw [ite_eq_left h1] at hv; subst hv; omega
  rw [ite_eq_right h1] at hv
  by_cases h2 : p = 12 * k + 7 ∨ p = 16 * k + 11
  · rw [ite_eq_left h2] at hv; subst hv; omega
  rw [ite_eq_right h2] at hv
  by_cases h3 : p = 16 * k + 9 ∨ p = 16 * k + 10
  · rw [ite_eq_left h3] at hv; subst hv; omega
  rw [ite_eq_right h3] at hv
  by_cases h4 : p = 2 * k + 1 ∨ p = 10 * k + 6
  · rw [ite_eq_left h4] at hv; subst hv; omega
  rw [ite_eq_right h4] at hv
  by_cases h5 : p = 6 * k + 5 ∨ p = 14 * k + 8
  · rw [ite_eq_left h5] at hv; subst hv; omega
  rw [ite_eq_right h5] at hv
  by_cases h6 : p < 4 * k + 3
  · rw [ite_eq_left h6] at hv; subst hv; omega
  rw [ite_eq_right h6] at hv
  by_cases h7 : p < 8 * k + 6
  · rw [ite_eq_left h7] at hv; subst hv; omega
  rw [ite_eq_right h7] at hv
  by_cases h8 : p ≤ 10 * k + 5
  · rw [ite_eq_left h8] at hv; subst hv; omega
  rw [ite_eq_right h8] at hv
  by_cases h9 : p ≤ 12 * k + 6
  · rw [ite_eq_left h9] at hv
    by_cases h9a : p % 2 = 1
    · rw [ite_eq_left h9a] at hv; subst hv; omega
    · rw [ite_eq_right h9a] at hv; subst hv; omega
  rw [ite_eq_right h9] at hv
  by_cases h10 : p ≤ 14 * k + 9
  · rw [ite_eq_left h10] at hv
    by_cases h10a : p % 2 = 0
    · rw [ite_eq_left h10a] at hv; subst hv; omega
    · rw [ite_eq_right h10a] at hv; subst hv; omega
  · rw [ite_eq_right h10] at hv; subst hv; omega

/-- Forward soundness for `m = 4 * k + 3` (`k ≥ 1`). -/
theorem seq3_forward {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd2 : d ≤ 8 * k + 5)
    (hdm : d ≠ 4 * k + 3) :
    1 ≤ leftPos3 k d ∧ leftPos3 k d < rightPos3 k d ∧ rightPos3 k d ≤ 16 * k + 11 ∧
    rightPos3 k d - leftPos3 k d = d ∧
    seq3 k (leftPos3 k d) = d ∧ seq3 k (rightPos3 k d) = d := by
  by_cases h_even : d % 2 = 0
  · by_cases h_disp : d = 4 * k + 4
    · subst h_disp
      rw [leftPos3_disp, rightPos3_disp, seq3_disp_left, seq3_disp_right]
      exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
    · rw [leftPos3_even h_even h_disp, rightPos3_even h_even h_disp]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [seq3_L1_left] <;> omega
      · rw [seq3_L1_right] <;> omega
  · by_cases h_one : d = 1
    · subst h_one
      rw [leftPos3_one, rightPos3_one, seq3_one_left hk, seq3_one_right]
      exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
    · by_cases h_b1 : d = 8 * k + 5
      · subst h_b1
        rw [leftPos3_bridge1, rightPos3_bridge1, seq3_bridge1_left, seq3_bridge1_right hk]
        exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
      · by_cases h_b2 : d = 8 * k + 3
        · subst h_b2
          rw [leftPos3_bridge2, rightPos3_bridge2, seq3_bridge2_left, seq3_bridge2_right]
          exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
        · by_cases h_low : d ≤ 4 * k + 1
          · by_cases h_mod3 : d % 4 = 3
            · rw [leftPos3_L3a h_low h_mod3, rightPos3_L3a h_low h_mod3]
              refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
              · rw [seq3_L3a_left] <;> omega
              · rw [seq3_L3a_right] <;> omega
            · rw [leftPos3_L3b (by omega) h_low (by omega),
                rightPos3_L3b (by omega) h_low (by omega)]
              refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
              · rw [seq3_L3b_left] <;> omega
              · rw [seq3_L3b_right] <;> omega
          · rw [leftPos3_L2 (by omega) (by omega) (by omega),
              rightPos3_L2 (by omega) (by omega) (by omega)]
            refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
            · rw [seq3_L2_left] <;> omega
            · rw [seq3_L2_right] <;> omega

/-- Backward inversion for `m = 4 * k + 3` (`k ≥ 1`). -/
theorem seq3_backward {k p : ℕ} (hk : 1 ≤ k) (hp2 : p ≤ 16 * k + 11) (hnz : seq3 k p ≠ 0) :
    p = leftPos3 k (seq3 k p) ∨ p = rightPos3 k (seq3 k p) := by
  have hnh4 : p ≠ 4 * k + 3 := fun h => hnz (seq3_eq_zero_iff.2 (Or.inl h))
  have hnh8 : p ≠ 8 * k + 6 := fun h => hnz (seq3_eq_zero_iff.2 (Or.inr (Or.inl h)))
  have hnh12 : p ≠ 12 * k + 9 := fun h => hnz (seq3_eq_zero_iff.2 (Or.inr (Or.inr h)))
  by_cases hA : p < 8 * k + 6
  · by_cases h1 : p < 4 * k + 3
    · by_cases hb : p = 2 * k + 1
      · subst hb; exact Or.inl (by rw [seq3_bridge1_left, leftPos3_bridge1])
      · left; rw [seq3_L1_left h1 hb, leftPos3_even (by omega) (by omega)]; omega
    · by_cases hb : p = 6 * k + 5
      · subst hb; exact Or.inl (by rw [seq3_bridge2_left, leftPos3_bridge2])
      · right; rw [seq3_L1_right (by omega) hA hb, rightPos3_even (by omega) (by omega)]; omega
  · by_cases hB : p ≤ 12 * k + 7
    · by_cases h1 : p ≤ 10 * k + 5
      · left; rw [seq3_L2_left (by omega) h1,
          leftPos3_L2 (by omega) (by omega) (by omega)]; omega
      · by_cases h2 : p = 10 * k + 6
        · subst h2; exact Or.inr (by rw [seq3_bridge1_right hk, rightPos3_bridge1])
        · by_cases h3 : p = 12 * k + 7
          · subst h3; exact Or.inl (by rw [seq3_disp_left, leftPos3_disp])
          · by_cases hpar : p % 2 = 1
            · left; rw [seq3_L3a_left (by omega) (by omega) hpar,
                leftPos3_L3a (by omega) (by omega)]; omega
            · left; rw [seq3_L3b_left (by omega) (by omega) (by omega),
                leftPos3_L3b (by omega) (by omega) (by omega)]; omega
    · by_cases hC : p ≤ 14 * k + 9
      · by_cases hb : p = 14 * k + 8
        · subst hb; exact Or.inr (by rw [seq3_bridge2_right, rightPos3_bridge2])
        · by_cases hpar : p % 2 = 0
          · right; rw [seq3_L3a_right (by omega) (by omega) hpar,
              rightPos3_L3a (by omega) (by omega)]; omega
          · right; rw [seq3_L3b_right (by omega) hC (by omega),
              rightPos3_L3b (by omega) (by omega) (by omega)]; omega
      · by_cases h1 : p ≤ 16 * k + 8
        · right; rw [seq3_L2_right (by omega) h1,
            rightPos3_L2 (by omega) (by omega) (by omega)]; omega
        · by_cases h2 : p = 16 * k + 9
          · subst h2; exact Or.inl (by rw [seq3_one_left hk, leftPos3_one])
          · have h3 : p = 16 * k + 10 ∨ p = 16 * k + 11 := by omega
            rcases h3 with rfl | rfl
            · exact Or.inr (by rw [seq3_one_right, rightPos3_one])
            · exact Or.inr (by rw [seq3_disp_right, rightPos3_disp])

/-- For every `k ≥ 1`, `seq3 k` is an order-`(8 * k + 5)` `(4 * k + 3)`-near Skolem sequence
with three hooks at `(4 * k + 3, 8 * k + 6, 12 * k + 9)`. -/
theorem isThreeHookNearSkolem_seq3 (k : ℕ) (hk : 1 ≤ k) :
    IsThreeHookNearSkolem (4 * k + 3) (seq3 k) := by
  apply IsThreeHookNearSkolem.of_roundtrip (leftPos := leftPos3 k) (rightPos := rightPos3 k)
  · intro p _hp1 _hp2
    rw [seq3_eq_zero_iff]
    have h8 : 2 * (4 * k + 3) = 8 * k + 6 := by omega
    have h12 : 3 * (4 * k + 3) = 12 * k + 9 := by omega
    rw [h8, h12]
  · intro p hp1 hp2
    have h := seq3_le_and_ne hk hp1 (by omega : p ≤ 16 * k + 11)
    omega
  · intro d hd1 hd2 hdm
    have hf := seq3_forward hk hd1 (by omega : d ≤ 8 * k + 5) hdm
    exact ⟨hf.1, hf.2.1, by omega, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  · intro p _hp1 hp2 hnz
    exact seq3_backward hk (by omega : p ≤ 16 * k + 11) hnz

/-- For every `k ≥ 1`, `pairSetOf (4 * k + 3) (leftPos3 k) (rightPos3 k)` is a valid
three-hook near-Skolem pair partition. -/
theorem isPairPartition_pairSet3 (k : ℕ) (hk : 1 ≤ k) :
    IsPairPartition (4 * k + 3) (pairSetOf (4 * k + 3) (leftPos3 k) (rightPos3 k)) := by
  apply isPairPartition_of_roundtrip (by omega : 1 ≤ 4 * k + 3) (seq := seq3 k)
  · intro p _hp1 _hp2
    rw [seq3_eq_zero_iff]
    have h8 : 2 * (4 * k + 3) = 8 * k + 6 := by omega
    have h12 : 3 * (4 * k + 3) = 12 * k + 9 := by omega
    rw [h8, h12]
  · intro p hp1 hp2
    have h := seq3_le_and_ne hk hp1 (by omega : p ≤ 16 * k + 11)
    omega
  · intro d hd1 hd2 hdm
    have hf := seq3_forward hk hd1 (by omega : d ≤ 8 * k + 5) hdm
    exact ⟨hf.1, hf.2.1, by omega, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  · intro p _hp1 hp2 hnz
    exact seq3_backward hk (by omega : p ≤ 16 * k + 11) hnz

/-! ### Unified Existence Theorems for All Odd `m ≥ 5` -/

/-- Existence theorem for `m ≡ 1 (mod 4)` with `m ≥ 5`. -/
theorem exists_threeHookNearSkolem_mod_four_one (m : ℕ) (hm : 5 ≤ m) (hmod : m % 4 = 1) :
    ∃ seq : ℕ → ℕ, IsThreeHookNearSkolem m seq := by
  by_cases h5 : m = 5
  · subst h5
    exact ⟨seq5, isThreeHookNearSkolem_seq5⟩
  · have hk : 2 ≤ m / 4 := by omega
    have hmk : m = 4 * (m / 4) + 1 := by omega
    rw [hmk]
    exact ⟨seq1 (m / 4), isThreeHookNearSkolem_seq1 (m / 4) hk⟩

/-- Existence theorem for `m ≡ 3 (mod 4)` with `m ≥ 7`. -/
theorem exists_threeHookNearSkolem_mod_four_three (m : ℕ) (hm : 7 ≤ m) (hmod : m % 4 = 3) :
    ∃ seq : ℕ → ℕ, IsThreeHookNearSkolem m seq := by
  have hk : 1 ≤ m / 4 := by omega
  have hmk : m = 4 * (m / 4) + 3 := by omega
  rw [hmk]
  exact ⟨seq3 (m / 4), isThreeHookNearSkolem_seq3 (m / 4) hk⟩

/-- Main theorem: for every odd integer `m ≥ 5`, there exists an order-`(2 * m - 1)` `m`-near
Skolem sequence with three hooks at `(m, 2 * m, 3 * m)`. -/
theorem exists_threeHookNearSkolem_odd (m : ℕ) (hm : 5 ≤ m) (hodd : m % 2 = 1) :
    ∃ seq : ℕ → ℕ, IsThreeHookNearSkolem m seq := by
  have hmod : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · exact exists_threeHookNearSkolem_mod_four_one m hm h1
  · exact exists_threeHookNearSkolem_mod_four_three m (by omega) h3

/-- Pair-partition corollary: for every odd integer `m ≥ 5`, there exists a `Finset (ℕ × ℕ)`
of cardinality `2 * m - 2` whose pairs are pairwise disjoint, cover
`Finset.Icc 1 (4 * m - 1) \ {m, 2 * m, 3 * m}`, and realize all differences in
`Finset.Icc 1 (2 * m - 1) \ {m}`. -/
theorem exists_pairPartition_odd (m : ℕ) (hm : 5 ≤ m) (hodd : m % 2 = 1) :
    ∃ P : Finset (ℕ × ℕ), IsPairPartition m P := by
  obtain ⟨seq, hseq⟩ := exists_threeHookNearSkolem_odd m hm hodd
  exact hseq.exists_pairPartition (by omega)

end Frontier.NearSkolem

end
