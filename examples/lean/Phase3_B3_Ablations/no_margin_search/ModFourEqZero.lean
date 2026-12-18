module

public import Frontier.Runs.Run_phase3_b3_no_margin_search_2r.ModFourEqOne
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.SplitIfs

/-!
# Three-Hooked `m`-Near Skolem Sequences for `m ≡ 0 (mod 4)`

This module establishes the explicit zero-exception construction of order-`(2m - 1)`
`m`-near Skolem sequences with three hooks at positions `(m, 2m, 3m)` for every
`m ≥ 4` with `m ≡ 0 (mod 4)` (Silvesan–Shalaby, DCC 2012, Problem #29).

We parameterize `m = 4t` (`t ≥ 1`) and certify the 4-ladder + 5-sporadic
construction via the dual-map inverse certification engine
`IsThreeHookNearSkolem.of_leftPos_inverse`.
-/

@[expose] public section

/-- Left endpoint for odd differences `d ∈ {1, …, 8t - 1}` when `m = 4t`. -/
def leftPosMod0Odd (t d : ℕ) : ℕ :=
  if d = 8 * t - 1 then 2 * t
  else if d = 4 * t + 1 then 6 * t
  else if 4 * t - 1 ≤ d then 12 * t - (d + 1) / 2
  else if d = 4 * t - 3 then 12 * t + 2
  else if d = 1 then 12 * t - 2
  else if d = 3 then 14 * t - 3
  else if d % 4 = 1 then 12 * t - (d + 3) / 2
  else 12 * t - (d - 1) / 2

/-- Unified left-endpoint function for `m = 4t` (`t ≥ 1`), placing all even differences
on a single symmetric ladder `4t - d / 2` and routing odd differences via `leftPosMod0Odd`. -/
def leftPosMod0 (t d : ℕ) : ℕ :=
  if d % 2 = 0 then 4 * t - d / 2
  else leftPosMod0Odd t d

/-- Sequence values on positions `p ≤ 8t - 1` (`I₁ ∪ {4t} ∪ I₂`). -/
def seqMod0Low (t p : ℕ) : ℕ :=
  if p = 4 * t then 0
  else if p = 2 * t then 8 * t - 1
  else if p = 6 * t then 4 * t + 1
  else if p < 4 * t then 2 * (4 * t - p)
  else 2 * (p - 4 * t)

/-- Sequence values on positions `8t + 1 ≤ p ≤ 12t - 1` (`I₃`). -/
def seqMod0I3 (t p : ℕ) : ℕ :=
  if p = 10 * t - 1 then 8 * t - 1
  else if p = 10 * t then 4 * t - 1
  else if p = 10 * t + 1 then 4 * t + 1
  else if p ≤ 10 * t - 2 then 2 * (12 * t - p) - 1
  else if 12 * t - 2 ≤ p then 1
  else if p % 2 = 0 then 2 * (12 * t - p) - 3
  else 2 * (12 * t - p) + 1

/-- Sequence values on positions `p ≥ 12t + 1` (`I₄`). -/
def seqMod0I4 (t p : ℕ) : ℕ :=
  if p = 12 * t + 2 then 4 * t - 3
  else if p = 16 * t - 1 then 4 * t - 3
  else if p = 14 * t - 1 then 4 * t - 1
  else if p = 14 * t - 3 then 3
  else if p = 14 * t then 3
  else if p ≤ 14 * t - 2 then
    if p % 2 = 1 then 2 * (p - 12 * t) + 3 else 2 * (p - 12 * t) - 1
  else 2 * (p - 12 * t) + 1

/-- Explicit three-hooked `(4t)`-near Skolem sequence for every `t ≥ 1`. -/
def seqMod0 (t p : ℕ) : ℕ :=
  if p ≤ 8 * t - 1 then seqMod0Low t p
  else if p = 8 * t then 0
  else if p ≤ 12 * t - 1 then seqMod0I3 t p
  else if p = 12 * t then 0
  else seqMod0I4 t p

private theorem mod0_hook_zeros_low {t p : ℕ} (_ht : 1 ≤ t) (_hp : p ≤ 8 * t - 1) :
    seqMod0Low t p = 0 ↔ p = 4 * t ∨ p = 8 * t ∨ p = 12 * t := by
  constructor
  · intro h
    unfold seqMod0Low at h
    split_ifs at h <;> omega
  · rintro (rfl | rfl | rfl)
    · unfold seqMod0Low
      exact ite_eq_left rfl
    · omega
    · omega

private theorem mod0_hook_zeros_I3 {t p : ℕ} (_ht : 1 ≤ t)
    (_hp1 : 8 * t + 1 ≤ p) (_hp2 : p ≤ 12 * t - 1) :
    seqMod0I3 t p = 0 ↔ p = 4 * t ∨ p = 8 * t ∨ p = 12 * t := by
  constructor
  · intro h
    unfold seqMod0I3 at h
    split_ifs at h <;> omega
  · rintro (rfl | rfl | rfl) <;> omega

private theorem mod0_hook_zeros_I4 {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 12 * t + 1 ≤ p) :
    seqMod0I4 t p = 0 ↔ p = 4 * t ∨ p = 8 * t ∨ p = 12 * t := by
  constructor
  · intro h
    unfold seqMod0I4 at h
    split_ifs at h <;> omega
  · rintro (rfl | rfl | rfl) <;> omega

/-- Hook zero-set characterization for `seqMod0 t` (holds for all `p : ℕ`). -/
theorem mod0_hook_zeros {t p : ℕ} (ht : 1 ≤ t) :
    seqMod0 t p = 0 ↔ p = 4 * t ∨ p = 8 * t ∨ p = 12 * t := by
  unfold seqMod0
  by_cases h1 : p ≤ 8 * t - 1
  · rw [ite_eq_left h1]
    exact mod0_hook_zeros_low ht h1
  · rw [ite_eq_right h1]
    by_cases h2 : p = 8 * t
    · rw [ite_eq_left h2]
      exact ⟨fun _ => Or.inr (Or.inl h2), fun _ => rfl⟩
    · rw [ite_eq_right h2]
      by_cases h3 : p ≤ 12 * t - 1
      · rw [ite_eq_left h3]
        exact mod0_hook_zeros_I3 ht (by omega) h3
      · rw [ite_eq_right h3]
        by_cases h4 : p = 12 * t
        · rw [ite_eq_left h4]
          exact ⟨fun _ => Or.inr (Or.inr h4), fun _ => rfl⟩
        · rw [ite_eq_right h4]
          exact mod0_hook_zeros_I4 ht (by omega)

private theorem leftPosMod0_of_even {t d : ℕ} (h : d % 2 = 0) :
    leftPosMod0 t d = 4 * t - d / 2 := by
  unfold leftPosMod0
  exact ite_eq_left h

private theorem leftPosMod0_of_odd {t d : ℕ} (h : d % 2 = 1) :
    leftPosMod0 t d = leftPosMod0Odd t d := by
  have hne : d % 2 ≠ 0 := by omega
  unfold leftPosMod0
  exact ite_eq_right hne

private theorem leftPosMod0Odd_b1 {t d : ℕ} (h1 : d = 8 * t - 1) :
    leftPosMod0Odd t d = 2 * t := by
  unfold leftPosMod0Odd
  exact ite_eq_left h1

private theorem leftPosMod0Odd_b2 {t d : ℕ} (h1 : d ≠ 8 * t - 1) (h2 : d = 4 * t + 1) :
    leftPosMod0Odd t d = 6 * t := by
  unfold leftPosMod0Odd
  rw [ite_eq_right h1, ite_eq_left h2]

private theorem leftPosMod0Odd_b3 {t d : ℕ} (h1 : d ≠ 8 * t - 1) (h2 : d ≠ 4 * t + 1)
    (h3 : 4 * t - 1 ≤ d) :
    leftPosMod0Odd t d = 12 * t - (d + 1) / 2 := by
  unfold leftPosMod0Odd
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

private theorem leftPosMod0Odd_b4 {t d : ℕ} (h1 : d ≠ 8 * t - 1) (h2 : d ≠ 4 * t + 1)
    (h3 : ¬ 4 * t - 1 ≤ d) (h4 : d = 4 * t - 3) :
    leftPosMod0Odd t d = 12 * t + 2 := by
  unfold leftPosMod0Odd
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]

private theorem leftPosMod0Odd_b5 {t d : ℕ} (h1 : d ≠ 8 * t - 1) (h2 : d ≠ 4 * t + 1)
    (h3 : ¬ 4 * t - 1 ≤ d) (h4 : d ≠ 4 * t - 3) (h5 : d = 1) :
    leftPosMod0Odd t d = 12 * t - 2 := by
  unfold leftPosMod0Odd
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]

private theorem leftPosMod0Odd_b6 {t d : ℕ} (h1 : d ≠ 8 * t - 1) (h2 : d ≠ 4 * t + 1)
    (h3 : ¬ 4 * t - 1 ≤ d) (h4 : d ≠ 4 * t - 3) (h5 : d ≠ 1) (h6 : d = 3) :
    leftPosMod0Odd t d = 14 * t - 3 := by
  unfold leftPosMod0Odd
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left h6]

private theorem leftPosMod0Odd_b7 {t d : ℕ} (h1 : d ≠ 8 * t - 1) (h2 : d ≠ 4 * t + 1)
    (h3 : ¬ 4 * t - 1 ≤ d) (h4 : d ≠ 4 * t - 3) (h5 : d ≠ 1) (h6 : d ≠ 3) (h7 : d % 4 = 1) :
    leftPosMod0Odd t d = 12 * t - (d + 3) / 2 := by
  unfold leftPosMod0Odd
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_left h7]

private theorem leftPosMod0Odd_b8 {t d : ℕ} (h1 : d ≠ 8 * t - 1) (h2 : d ≠ 4 * t + 1)
    (h3 : ¬ 4 * t - 1 ≤ d) (h4 : d ≠ 4 * t - 3) (h5 : d ≠ 1) (h6 : d ≠ 3) (h7 : d % 4 ≠ 1) :
    leftPosMod0Odd t d = 12 * t - (d - 1) / 2 := by
  unfold leftPosMod0Odd
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7]

private theorem seqMod0_of_low {t p : ℕ} (hp : p ≤ 8 * t - 1) :
    seqMod0 t p = seqMod0Low t p := by
  unfold seqMod0
  exact ite_eq_left hp

private theorem seqMod0_of_I3 {t p : ℕ} (_hp1 : 8 * t + 1 ≤ p) (hp2 : p ≤ 12 * t - 1) :
    seqMod0 t p = seqMod0I3 t p := by
  have h1 : ¬ p ≤ 8 * t - 1 := by omega
  have h2 : p ≠ 8 * t := by omega
  unfold seqMod0
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hp2]

private theorem seqMod0_of_I4 {t p : ℕ} (_hp1 : 12 * t + 1 ≤ p) :
    seqMod0 t p = seqMod0I4 t p := by
  have h1 : ¬ p ≤ 8 * t - 1 := by omega
  have h2 : p ≠ 8 * t := by omega
  have h3 : ¬ p ≤ 12 * t - 1 := by omega
  have h4 : p ≠ 12 * t := by omega
  unfold seqMod0
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

private theorem seqMod0Low_b2 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 2 * t) :
    seqMod0Low t p = 8 * t - 1 := by
  have h1 : p ≠ 4 * t := by omega
  unfold seqMod0Low
  rw [ite_eq_right h1, ite_eq_left hp]

private theorem seqMod0Low_b3 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 6 * t) :
    seqMod0Low t p = 4 * t + 1 := by
  have h1 : p ≠ 4 * t := by omega
  have h2 : p ≠ 2 * t := by omega
  unfold seqMod0Low
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hp]

private theorem seqMod0Low_b4 {t p : ℕ} (hp2 : p ≠ 2 * t) (hlt : p < 4 * t) :
    seqMod0Low t p = 2 * (4 * t - p) := by
  have h1 : p ≠ 4 * t := by omega
  have h3 : p ≠ 6 * t := by omega
  unfold seqMod0Low
  rw [ite_eq_right h1, ite_eq_right hp2, ite_eq_right h3, ite_eq_left hlt]

private theorem seqMod0Low_b5 {t p : ℕ} (hp3 : p ≠ 6 * t) (hgt : 4 * t < p) :
    seqMod0Low t p = 2 * (p - 4 * t) := by
  have h1 : p ≠ 4 * t := by omega
  have h2 : p ≠ 2 * t := by omega
  have hlt : ¬ p < 4 * t := by omega
  unfold seqMod0Low
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hp3, ite_eq_right hlt]

private theorem seqMod0I3_b1 {t p : ℕ} (hp : p = 10 * t - 1) :
    seqMod0I3 t p = 8 * t - 1 := by
  unfold seqMod0I3
  exact ite_eq_left hp

private theorem seqMod0I3_b2 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 10 * t) :
    seqMod0I3 t p = 4 * t - 1 := by
  have h1 : p ≠ 10 * t - 1 := by omega
  unfold seqMod0I3
  rw [ite_eq_right h1, ite_eq_left hp]

private theorem seqMod0I3_b3 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 10 * t + 1) :
    seqMod0I3 t p = 4 * t + 1 := by
  have h1 : p ≠ 10 * t - 1 := by omega
  have h2 : p ≠ 10 * t := by omega
  unfold seqMod0I3
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hp]

private theorem seqMod0I3_b4 {t p : ℕ} (_ht : 1 ≤ t) (hp : p ≤ 10 * t - 2) :
    seqMod0I3 t p = 2 * (12 * t - p) - 1 := by
  have h1 : p ≠ 10 * t - 1 := by omega
  have h2 : p ≠ 10 * t := by omega
  have h3 : p ≠ 10 * t + 1 := by omega
  unfold seqMod0I3
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hp]

private theorem seqMod0I3_b5 {t p : ℕ} (_ht : 2 ≤ t) (hp : 12 * t - 2 ≤ p) :
    seqMod0I3 t p = 1 := by
  have h1 : p ≠ 10 * t - 1 := by omega
  have h2 : p ≠ 10 * t := by omega
  have h3 : p ≠ 10 * t + 1 := by omega
  have h4 : ¬ p ≤ 10 * t - 2 := by omega
  unfold seqMod0I3
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hp]

private theorem seqMod0I3_b6 {t p : ℕ} (_hp1 : 10 * t + 2 ≤ p) (_hp2 : p ≤ 12 * t - 3)
    (heven : p % 2 = 0) :
    seqMod0I3 t p = 2 * (12 * t - p) - 3 := by
  have h1 : p ≠ 10 * t - 1 := by omega
  have h2 : p ≠ 10 * t := by omega
  have h3 : p ≠ 10 * t + 1 := by omega
  have h4 : ¬ p ≤ 10 * t - 2 := by omega
  have h5 : ¬ 12 * t - 2 ≤ p := by omega
  unfold seqMod0I3
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left heven]

private theorem seqMod0I3_b7 {t p : ℕ} (_hp1 : 10 * t + 2 ≤ p) (_hp2 : p ≤ 12 * t - 3)
    (hodd : p % 2 = 1) :
    seqMod0I3 t p = 2 * (12 * t - p) + 1 := by
  have h1 : p ≠ 10 * t - 1 := by omega
  have h2 : p ≠ 10 * t := by omega
  have h3 : p ≠ 10 * t + 1 := by omega
  have h4 : ¬ p ≤ 10 * t - 2 := by omega
  have h5 : ¬ 12 * t - 2 ≤ p := by omega
  have h6 : p % 2 ≠ 0 := by omega
  unfold seqMod0I3
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6]

private theorem seqMod0I4_b1 {t p : ℕ} (hp : p = 12 * t + 2) :
    seqMod0I4 t p = 4 * t - 3 := by
  unfold seqMod0I4
  exact ite_eq_left hp

private theorem seqMod0I4_b2 {t p : ℕ} (hp : p = 16 * t - 1) :
    seqMod0I4 t p = 4 * t - 3 := by
  have h1 : p ≠ 12 * t + 2 := by omega
  unfold seqMod0I4
  rw [ite_eq_right h1, ite_eq_left hp]

private theorem seqMod0I4_b3 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 14 * t - 1) :
    seqMod0I4 t p = 4 * t - 1 := by
  have h1 : p ≠ 12 * t + 2 := by omega
  have h2 : p ≠ 16 * t - 1 := by omega
  unfold seqMod0I4
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hp]

private theorem seqMod0I4_b4 {t p : ℕ} (_ht : 2 ≤ t) (hp : p = 14 * t - 3) :
    seqMod0I4 t p = 3 := by
  have h1 : p ≠ 12 * t + 2 := by omega
  have h2 : p ≠ 16 * t - 1 := by omega
  have h3 : p ≠ 14 * t - 1 := by omega
  unfold seqMod0I4
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hp]

private theorem seqMod0I4_b5 {t p : ℕ} (_ht : 2 ≤ t) (hp : p = 14 * t) :
    seqMod0I4 t p = 3 := by
  have h1 : p ≠ 12 * t + 2 := by omega
  have h2 : p ≠ 16 * t - 1 := by omega
  have h3 : p ≠ 14 * t - 1 := by omega
  have h4 : p ≠ 14 * t - 3 := by omega
  unfold seqMod0I4
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hp]

private theorem seqMod0I4_b6_odd {t p : ℕ} (_ht : 1 ≤ t) (_hp2 : p ≤ 14 * t - 5)
    (hodd : p % 2 = 1) :
    seqMod0I4 t p = 2 * (p - 12 * t) + 3 := by
  have h1 : p ≠ 12 * t + 2 := by omega
  have h2 : p ≠ 16 * t - 1 := by omega
  have h3 : p ≠ 14 * t - 1 := by omega
  have h4 : p ≠ 14 * t - 3 := by omega
  have h5 : p ≠ 14 * t := by omega
  have h6 : p ≤ 14 * t - 2 := by omega
  unfold seqMod0I4
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left h6, ite_eq_left hodd]

private theorem seqMod0I4_b6_even {t p : ℕ} (_hp1 : 12 * t + 4 ≤ p) (hp2 : p ≤ 14 * t - 2)
    (heven : p % 2 = 0) :
    seqMod0I4 t p = 2 * (p - 12 * t) - 1 := by
  have h1 : p ≠ 12 * t + 2 := by omega
  have h2 : p ≠ 16 * t - 1 := by omega
  have h3 : p ≠ 14 * t - 1 := by omega
  have h4 : p ≠ 14 * t - 3 := by omega
  have h5 : p ≠ 14 * t := by omega
  have hodd : p % 2 ≠ 1 := by omega
  unfold seqMod0I4
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left hp2, ite_eq_right hodd]

private theorem seqMod0I4_b7 {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 14 * t + 1 ≤ p)
    (_hp2 : p ≤ 16 * t - 2) :
    seqMod0I4 t p = 2 * (p - 12 * t) + 1 := by
  have h1 : p ≠ 12 * t + 2 := by omega
  have h2 : p ≠ 16 * t - 1 := by omega
  have h3 : p ≠ 14 * t - 1 := by omega
  have h4 : p ≠ 14 * t - 3 := by omega
  have h5 : p ≠ 14 * t := by omega
  have h6 : ¬ p ≤ 14 * t - 2 := by omega
  unfold seqMod0I4
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6]

private theorem mod0_eval_even {t d : ℕ} (_ht : 1 ≤ t) (_hd1 : 1 ≤ d) (_hd2 : d ≤ 8 * t - 1)
    (_hdm : d ≠ 4 * t) (_heven : d % 2 = 0) :
    1 ≤ 4 * t - d / 2 ∧ 4 * t - d / 2 + d ≤ 16 * t - 1 ∧
      seqMod0 t (4 * t - d / 2) = d ∧ seqMod0 t (4 * t - d / 2 + d) = d := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [seqMod0_of_low, seqMod0Low_b4]
    all_goals omega
  · rw [seqMod0_of_low, seqMod0Low_b5]
    all_goals omega

private theorem mod0_eval_odd {t d : ℕ} (_ht : 1 ≤ t) (_hd1 : 1 ≤ d) (_hd2 : d ≤ 8 * t - 1)
    (_hodd : d % 2 = 1) :
    1 ≤ leftPosMod0Odd t d ∧ leftPosMod0Odd t d + d ≤ 16 * t - 1 ∧
      seqMod0 t (leftPosMod0Odd t d) = d ∧ seqMod0 t (leftPosMod0Odd t d + d) = d := by
  unfold leftPosMod0Odd
  by_cases h1 : d = 8 * t - 1
  · rw [ite_eq_left h1]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [seqMod0_of_low, seqMod0Low_b2]
      all_goals omega
    · rw [seqMod0_of_I3, seqMod0I3_b1]
      all_goals omega
  · rw [ite_eq_right h1]
    by_cases h2 : d = 4 * t + 1
    · rw [ite_eq_left h2]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [seqMod0_of_low, seqMod0Low_b3]
        all_goals omega
      · rw [seqMod0_of_I3, seqMod0I3_b3]
        all_goals omega
    · rw [ite_eq_right h2]
      by_cases h3 : 4 * t - 1 ≤ d
      · rw [ite_eq_left h3]
        by_cases h3a : d = 4 * t - 1
        · refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [seqMod0_of_I3, seqMod0I3_b2]
            all_goals omega
          · rw [seqMod0_of_I4, seqMod0I4_b3]
            all_goals omega
        · refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [seqMod0_of_I3, seqMod0I3_b4]
            all_goals omega
          · rw [seqMod0_of_I4, seqMod0I4_b7]
            all_goals omega
      · rw [ite_eq_right h3]
        by_cases h4 : d = 4 * t - 3
        · rw [ite_eq_left h4]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [seqMod0_of_I4, seqMod0I4_b1]
            all_goals omega
          · rw [seqMod0_of_I4, seqMod0I4_b2]
            all_goals omega
        · rw [ite_eq_right h4]
          by_cases h5 : d = 1
          · rw [ite_eq_left h5]
            refine ⟨by omega, by omega, ?_, ?_⟩
            · rw [seqMod0_of_I3, seqMod0I3_b5]
              all_goals omega
            · rw [seqMod0_of_I3, seqMod0I3_b5]
              all_goals omega
          · rw [ite_eq_right h5]
            by_cases h6 : d = 3
            · rw [ite_eq_left h6]
              refine ⟨by omega, by omega, ?_, ?_⟩
              · rw [seqMod0_of_I4, seqMod0I4_b4]
                all_goals omega
              · rw [seqMod0_of_I4, seqMod0I4_b5]
                all_goals omega
            · rw [ite_eq_right h6]
              by_cases h7 : d % 4 = 1
              · rw [ite_eq_left h7]
                refine ⟨by omega, by omega, ?_, ?_⟩
                · rw [seqMod0_of_I3, seqMod0I3_b6]
                  all_goals omega
                · rw [seqMod0_of_I4, seqMod0I4_b6_odd]
                  all_goals omega
              · rw [ite_eq_right h7]
                refine ⟨by omega, by omega, ?_, ?_⟩
                · rw [seqMod0_of_I3, seqMod0I3_b7]
                  all_goals omega
                · rw [seqMod0_of_I4, seqMod0I4_b6_even]
                  all_goals omega

/-- Bounds and evaluation of `seqMod0 t` at `leftPosMod0 t d` and `leftPosMod0 t d + d`. -/
theorem mod0_eval_left_right {t d : ℕ} (ht : 1 ≤ t)
    (hd : d ∈ Finset.Icc 1 (8 * t - 1)) (hdm : d ≠ 4 * t) :
    1 ≤ leftPosMod0 t d ∧ leftPosMod0 t d + d ≤ 16 * t - 1 ∧
      seqMod0 t (leftPosMod0 t d) = d ∧ seqMod0 t (leftPosMod0 t d + d) = d := by
  obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
  unfold leftPosMod0
  by_cases h1 : d % 2 = 0
  · rw [ite_eq_left h1]
    exact mod0_eval_even ht hd1 hd2 hdm h1
  · rw [ite_eq_right h1]
    exact mod0_eval_odd ht hd1 hd2 (by omega)

private theorem mod0_inv_low {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 1 ≤ p) (_hp2 : p ≤ 8 * t - 1)
    (hpm : p ≠ 4 * t) :
    (1 ≤ seqMod0Low t p ∧ seqMod0Low t p ≤ 8 * t - 1 ∧ seqMod0Low t p ≠ 4 * t) ∧
      (p = leftPosMod0 t (seqMod0Low t p) ∨
        p = leftPosMod0 t (seqMod0Low t p) + seqMod0Low t p) := by
  unfold seqMod0Low
  rw [ite_eq_right hpm]
  by_cases h1 : p = 2 * t
  · rw [ite_eq_left h1]
    refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
    rw [leftPosMod0_of_odd, leftPosMod0Odd_b1]
    all_goals omega
  · rw [ite_eq_right h1]
    by_cases h2 : p = 6 * t
    · rw [ite_eq_left h2]
      refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
      rw [leftPosMod0_of_odd, leftPosMod0Odd_b2]
      all_goals omega
    · rw [ite_eq_right h2]
      by_cases h3 : p < 4 * t
      · rw [ite_eq_left h3]
        refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
        rw [leftPosMod0_of_even]
        all_goals omega
      · rw [ite_eq_right h3]
        refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
        rw [leftPosMod0_of_even]
        all_goals omega

private theorem mod0_inv_I3 {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 8 * t + 1 ≤ p)
    (_hp2 : p ≤ 12 * t - 1) :
    (1 ≤ seqMod0I3 t p ∧ seqMod0I3 t p ≤ 8 * t - 1 ∧ seqMod0I3 t p ≠ 4 * t) ∧
      (p = leftPosMod0 t (seqMod0I3 t p) ∨
        p = leftPosMod0 t (seqMod0I3 t p) + seqMod0I3 t p) := by
  unfold seqMod0I3
  by_cases h1 : p = 10 * t - 1
  · rw [ite_eq_left h1]
    refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
    rw [leftPosMod0_of_odd, leftPosMod0Odd_b1]
    all_goals omega
  · rw [ite_eq_right h1]
    by_cases h2 : p = 10 * t
    · rw [ite_eq_left h2]
      refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
      rw [leftPosMod0_of_odd, leftPosMod0Odd_b3]
      all_goals omega
    · rw [ite_eq_right h2]
      by_cases h3 : p = 10 * t + 1
      · rw [ite_eq_left h3]
        refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
        rw [leftPosMod0_of_odd, leftPosMod0Odd_b2]
        all_goals omega
      · rw [ite_eq_right h3]
        by_cases h4 : p ≤ 10 * t - 2
        · rw [ite_eq_left h4]
          refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
          rw [leftPosMod0_of_odd, leftPosMod0Odd_b3]
          all_goals omega
        · rw [ite_eq_right h4]
          by_cases h5 : 12 * t - 2 ≤ p
          · rw [ite_eq_left h5]
            refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
            have hlp : leftPosMod0 t 1 = 12 * t - 2 := by
              rw [leftPosMod0_of_odd, leftPosMod0Odd_b5]
              all_goals omega
            rw [hlp]
            by_cases hp12 : p = 12 * t - 2
            · exact Or.inl hp12
            · exact Or.inr (by omega)
          · rw [ite_eq_right h5]
            by_cases h6 : p % 2 = 0
            · rw [ite_eq_left h6]
              refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
              rw [leftPosMod0_of_odd, leftPosMod0Odd_b7]
              all_goals omega
            · rw [ite_eq_right h6]
              refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
              rw [leftPosMod0_of_odd, leftPosMod0Odd_b8]
              all_goals omega

private theorem mod0_inv_I4 {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 12 * t + 1 ≤ p)
    (_hp2 : p ≤ 16 * t - 1) :
    (1 ≤ seqMod0I4 t p ∧ seqMod0I4 t p ≤ 8 * t - 1 ∧ seqMod0I4 t p ≠ 4 * t) ∧
      (p = leftPosMod0 t (seqMod0I4 t p) ∨
        p = leftPosMod0 t (seqMod0I4 t p) + seqMod0I4 t p) := by
  unfold seqMod0I4
  by_cases h1 : p = 12 * t + 2
  · rw [ite_eq_left h1]
    refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
    rw [leftPosMod0_of_odd, leftPosMod0Odd_b4]
    all_goals omega
  · rw [ite_eq_right h1]
    by_cases h2 : p = 16 * t - 1
    · rw [ite_eq_left h2]
      refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
      rw [leftPosMod0_of_odd, leftPosMod0Odd_b4]
      all_goals omega
    · rw [ite_eq_right h2]
      by_cases h3 : p = 14 * t - 1
      · rw [ite_eq_left h3]
        refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
        rw [leftPosMod0_of_odd, leftPosMod0Odd_b3]
        all_goals omega
      · rw [ite_eq_right h3]
        by_cases h4 : p = 14 * t - 3
        · rw [ite_eq_left h4]
          refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
          rw [leftPosMod0_of_odd, leftPosMod0Odd_b6]
          all_goals omega
        · rw [ite_eq_right h4]
          by_cases h5 : p = 14 * t
          · rw [ite_eq_left h5]
            refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
            rw [leftPosMod0_of_odd, leftPosMod0Odd_b6]
            all_goals omega
          · rw [ite_eq_right h5]
            by_cases h6 : p ≤ 14 * t - 2
            · rw [ite_eq_left h6]
              by_cases hodd : p % 2 = 1
              · rw [ite_eq_left hodd]
                refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
                rw [leftPosMod0_of_odd, leftPosMod0Odd_b7]
                all_goals omega
              · rw [ite_eq_right hodd]
                refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
                rw [leftPosMod0_of_odd, leftPosMod0Odd_b8]
                all_goals omega
            · rw [ite_eq_right h6]
              refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
              rw [leftPosMod0_of_odd, leftPosMod0Odd_b3]
              all_goals omega

/-- Range validity and position-inversion property for `seqMod0 t` on non-hook positions. -/
theorem mod0_position_inverse {t p : ℕ} (ht : 1 ≤ t)
    (hp : p ∈ Finset.Icc 1 (16 * t - 1))
    (hpm : p ≠ 4 * t) (hp2m : p ≠ 8 * t) (hp3m : p ≠ 12 * t) :
    (1 ≤ seqMod0 t p ∧ seqMod0 t p ≤ 8 * t - 1 ∧ seqMod0 t p ≠ 4 * t) ∧
      (p = leftPosMod0 t (seqMod0 t p) ∨ p = leftPosMod0 t (seqMod0 t p) + seqMod0 t p) := by
  obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
  unfold seqMod0
  by_cases h1 : p ≤ 8 * t - 1
  · rw [ite_eq_left h1]
    exact mod0_inv_low ht hp1 h1 hpm
  · rw [ite_eq_right h1, ite_eq_right hp2m]
    by_cases h3 : p ≤ 12 * t - 1
    · rw [ite_eq_left h3]
      exact mod0_inv_I3 ht (by omega) h3
    · rw [ite_eq_right h3, ite_eq_right hp3m]
      exact mod0_inv_I4 ht (by omega) hp2

/-- For every `t ≥ 1`, `seqMod0 t` is a three-hooked `(4t)`-near Skolem sequence. -/
theorem isThreeHookNearSkolem_seqMod0 {t : ℕ} (ht : 1 ≤ t) :
    IsThreeHookNearSkolem (4 * t) (seqMod0 t) := by
  have h2m : 2 * (4 * t) - 1 = 8 * t - 1 := by omega
  have h4m : 4 * (4 * t) - 1 = 16 * t - 1 := by omega
  have h2 : 2 * (4 * t) = 8 * t := by omega
  have h3 : 3 * (4 * t) = 12 * t := by omega
  refine IsThreeHookNearSkolem.of_leftPos_inverse (leftPos := leftPosMod0 t) ?_ ?_ ?_
  · intro p _hp
    rw [h2, h3]
    exact mod0_hook_zeros ht
  · intro d hd hdm
    rw [h2m] at hd
    rw [h4m]
    exact mod0_eval_left_right ht hd hdm
  · intro p hp hpm hp2m hp3m
    rw [h4m] at hp
    rw [h2] at hp2m
    rw [h3] at hp3m
    rw [h2m]
    exact mod0_position_inverse ht hp hpm hp2m hp3m

/-- **Main Theorem (CONJ-R2-01)**: For every `m ≥ 4` with `m ≡ 0 (mod 4)`, there exists an
order-`(2m - 1)` `m`-near Skolem sequence with three hooks at `(m, 2m, 3m)`. -/
theorem exists_threeHookNearSkolem_mod_four_eq_zero (m : ℕ) (hm : 4 ≤ m) (hmod : m % 4 = 0) :
    ∃ seq : ℕ → ℕ,
      (∀ p ∈ Finset.Icc 1 (4 * m - 1),
        seq p = 0 ↔ p = m ∨ p = 2 * m ∨ p = 3 * m) ∧
      (∀ d ∈ Finset.Icc 1 (2 * m - 1), d ≠ m →
        ∃ a, 1 ≤ a ∧ a + d ≤ 4 * m - 1 ∧
          (Finset.Icc 1 (4 * m - 1)).filter (fun p => seq p = d) = {a, a + d}) ∧
      (∀ p ∈ Finset.Icc 1 (4 * m - 1),
        seq p = 0 ∨ (1 ≤ seq p ∧ seq p ≤ 2 * m - 1 ∧ seq p ≠ m)) := by
  have ht : 1 ≤ m / 4 := by omega
  have hm_eq : m = 4 * (m / 4) := by omega
  rw [hm_eq]
  exact ⟨seqMod0 (m / 4), isThreeHookNearSkolem_seqMod0 ht⟩

end
