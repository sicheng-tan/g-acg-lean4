module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.SplitIfs

/-!
# Three-Hooked `m`-Near Skolem Sequences for `m ≡ 1 (mod 4)`

This module establishes the explicit zero-exception construction of order-`(2m - 1)`
`m`-near Skolem sequences with three hooks at positions `(m, 2m, 3m)` for every
`m ≥ 5` with `m ≡ 1 (mod 4)` (Silvesan–Shalaby, DCC 2012, Problem #29).

We parameterize `m = 4t + 1` (`t ≥ 1`) and certify the 5-ladder + 5-sporadic
construction via the dual-map inverse certification engine
`IsThreeHookNearSkolem.of_leftPos_inverse`.
-/

@[expose] public section

/-- A function `seq : ℕ → ℕ` is a three-hooked `m`-near Skolem sequence of order `2m - 1`
(with hooks at `m`, `2m`, `3m`) if on `1, …, 4m - 1`:
1. `seq p = 0` iff `p ∈ {m, 2m, 3m}`,
2. every `d ∈ {1, …, 2m - 1} \ {m}` occurs at an exact pair `{a, a + d} ⊆ {1, …, 4m - 1}`,
3. every position takes value `0` or lies in `{1, …, 2m - 1} \ {m}`. -/
def IsThreeHookNearSkolem (m : ℕ) (seq : ℕ → ℕ) : Prop :=
  (∀ p ∈ Finset.Icc 1 (4 * m - 1),
    seq p = 0 ↔ p = m ∨ p = 2 * m ∨ p = 3 * m) ∧
  (∀ d ∈ Finset.Icc 1 (2 * m - 1), d ≠ m →
    ∃ a, 1 ≤ a ∧ a + d ≤ 4 * m - 1 ∧
      (Finset.Icc 1 (4 * m - 1)).filter (fun p => seq p = d) = {a, a + d}) ∧
  (∀ p ∈ Finset.Icc 1 (4 * m - 1),
    seq p = 0 ∨ (1 ≤ seq p ∧ seq p ≤ 2 * m - 1 ∧ seq p ≠ m))

/-- Dual-map inverse certification engine: to prove `IsThreeHookNearSkolem m seq`,
it suffices to supply a left-endpoint map `leftPos : ℕ → ℕ` satisfying three
pointwise arithmetic conditions (`h_hook`, `h_eval`, `h_inv`). -/
theorem IsThreeHookNearSkolem.of_leftPos_inverse
    {m : ℕ} {seq leftPos : ℕ → ℕ}
    (h_hook : ∀ p ∈ Finset.Icc 1 (4 * m - 1),
      seq p = 0 ↔ p = m ∨ p = 2 * m ∨ p = 3 * m)
    (h_eval : ∀ d ∈ Finset.Icc 1 (2 * m - 1), d ≠ m →
      1 ≤ leftPos d ∧ leftPos d + d ≤ 4 * m - 1 ∧
        seq (leftPos d) = d ∧ seq (leftPos d + d) = d)
    (h_inv : ∀ p ∈ Finset.Icc 1 (4 * m - 1),
      p ≠ m → p ≠ 2 * m → p ≠ 3 * m →
      (1 ≤ seq p ∧ seq p ≤ 2 * m - 1 ∧ seq p ≠ m) ∧
        (p = leftPos (seq p) ∨ p = leftPos (seq p) + seq p)) :
    IsThreeHookNearSkolem m seq := by
  refine ⟨h_hook, ?_, ?_⟩
  · intro d hd hdm
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    obtain ⟨ha1, ha2, hs1, hs2⟩ := h_eval d hd hdm
    refine ⟨leftPos d, ha1, ha2, ?_⟩
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hsp⟩
      have hne0 : seq p ≠ 0 := by omega
      have hnot_hook : ¬(p = m ∨ p = 2 * m ∨ p = 3 * m) := by
        intro h
        exact hne0 ((h_hook p (Finset.mem_Icc.mpr ⟨hp1, hp2⟩)).mpr h)
      have hpm : p ≠ m := fun h => hnot_hook (Or.inl h)
      have hp2m : p ≠ 2 * m := fun h => hnot_hook (Or.inr (Or.inl h))
      have hp3m : p ≠ 3 * m := fun h => hnot_hook (Or.inr (Or.inr h))
      have hpos := (h_inv p (Finset.mem_Icc.mpr ⟨hp1, hp2⟩) hpm hp2m hp3m).2
      rwa [hsp] at hpos
    · rintro (rfl | rfl)
      · exact ⟨⟨ha1, by omega⟩, hs1⟩
      · exact ⟨⟨by omega, ha2⟩, hs2⟩
  · intro p hp
    by_cases h : p = m ∨ p = 2 * m ∨ p = 3 * m
    · exact Or.inl ((h_hook p hp).mpr h)
    · have hpm : p ≠ m := fun h1 => h (Or.inl h1)
      have hp2m : p ≠ 2 * m := fun h2 => h (Or.inr (Or.inl h2))
      have hp3m : p ≠ 3 * m := fun h3 => h (Or.inr (Or.inr h3))
      exact Or.inr (h_inv p hp hpm hp2m hp3m).1

/-- Every non-hook symbol `d ∈ {1, …, 2m - 1} \ {m}` occurs with exact multiplicity `2`. -/
theorem IsThreeHookNearSkolem.card_filter_eq_two
    {m : ℕ} {seq : ℕ → ℕ} (h : IsThreeHookNearSkolem m seq)
    {d : ℕ} (hd : d ∈ Finset.Icc 1 (2 * m - 1)) (hdm : d ≠ m) :
    ((Finset.Icc 1 (4 * m - 1)).filter (fun p => seq p = d)).card = 2 := by
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  obtain ⟨a, _, _, hfilter⟩ := h.2.1 d hd hdm
  rw [hfilter]
  exact Finset.card_pair (by omega)

/-- Left endpoint for odd differences `d ∈ {1, …, 8t + 1} \ {4t + 1}` when `m = 4t + 1`. -/
def leftPosMod1Odd (t d : ℕ) : ℕ :=
  if d = 1 then 14 * t + 3
  else if d ≤ 4 * t - 1 then 12 * t + 2 - (d - 1) / 2
  else if d ≤ 8 * t - 1 then 12 * t + 3 - (d - 1) / 2
  else 2

/-- Left endpoint for differences `d ≡ 2 (mod 4)` in `{1, …, 8t + 1}` when `m = 4t + 1`. -/
def leftPosMod1Mod2 (t d : ℕ) : ℕ :=
  if d = 8 * t - 2 then 4 * t + 4
  else if d = 2 then 2 * t + 2
  else if d ≤ 4 * t - 2 then 4 * t + 5 - d / 2
  else if d = 4 * t + 2 then 4
  else 4 * t + 3 - d / 2

/-- Unified left-endpoint function for `m = 4t + 1` (`t ≥ 1`), compiling all 5 AP ladders
and 5 sporadic pairs with zero `t = 1` special-case branch. -/
def leftPosMod1 (t d : ℕ) : ℕ :=
  if d % 2 = 1 then leftPosMod1Odd t d
  else if d % 4 = 0 then 4 * t + 1 - d / 2
  else leftPosMod1Mod2 t d

/-- Sequence values on odd positions `p ≤ 8t + 1`. -/
def seqMod1OddLow (t p : ℕ) : ℕ :=
  if p = 4 * t + 1 then 0
  else if p < 4 * t + 1 then 2 * (4 * t + 1 - p)
  else 2 * (p - (4 * t + 1))

/-- Sequence values on even positions `p ≤ 8t + 1`. -/
def seqMod1EvenLow (t p : ℕ) : ℕ :=
  if p = 2 then 8 * t + 1
  else if p = 4 * t + 4 then 8 * t - 2
  else if p = 2 * t + 2 then 2
  else if p = 2 * t + 4 then 2
  else if p = 4 then 4 * t + 2
  else if p ≤ 2 * t then 2 * (4 * t + 3 - p)
  else if p ≤ 4 * t + 2 then 2 * (4 * t + 5 - p)
  else if p = 4 * t + 6 then 4 * t + 2
  else if p ≤ 6 * t + 4 then 2 * (p - (4 * t + 5))
  else 2 * (p - (4 * t + 3))

/-- Sequence values on positions `p ≥ 8t + 2`. -/
def seqMod1High (t p : ℕ) : ℕ :=
  if p = 8 * t + 2 then 0
  else if p = 8 * t + 3 then 8 * t + 1
  else if p ≤ 10 * t + 2 then 2 * (12 * t + 3 - p) + 1
  else if p ≤ 12 * t + 1 then 2 * (12 * t + 2 - p) + 1
  else if p = 12 * t + 2 then 8 * t - 2
  else if p = 12 * t + 3 then 0
  else if p ≤ 14 * t + 2 then 2 * (p - (12 * t + 3)) + 1
  else if p = 14 * t + 3 then 1
  else if p = 14 * t + 4 then 1
  else 2 * (p - (12 * t + 4)) + 1

/-- Explicit three-hooked `(4t + 1)`-near Skolem sequence for every `t ≥ 1`. -/
def seqMod1 (t p : ℕ) : ℕ :=
  if p ≤ 8 * t + 1 then
    if p % 2 = 1 then seqMod1OddLow t p else seqMod1EvenLow t p
  else seqMod1High t p

private theorem mod1_hook_zeros_oddLow {t p : ℕ} (_hp2 : p ≤ 8 * t + 1) :
    seqMod1OddLow t p = 0 ↔ p = 4 * t + 1 ∨ p = 8 * t + 2 ∨ p = 12 * t + 3 := by
  constructor
  · intro h
    unfold seqMod1OddLow at h
    split_ifs at h <;> omega
  · rintro (rfl | rfl | rfl)
    · unfold seqMod1OddLow
      exact ite_eq_left rfl
    · omega
    · omega

private theorem mod1_hook_zeros_evenLow {t p : ℕ} (_ht : 1 ≤ t)
    (_hp2 : p ≤ 8 * t + 1) (_heven : p % 2 = 0) :
    seqMod1EvenLow t p = 0 ↔ p = 4 * t + 1 ∨ p = 8 * t + 2 ∨ p = 12 * t + 3 := by
  constructor
  · intro h
    unfold seqMod1EvenLow at h
    split_ifs at h <;> omega
  · rintro (rfl | rfl | rfl) <;> omega

private theorem mod1_hook_zeros_high {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 8 * t + 2 ≤ p) :
    seqMod1High t p = 0 ↔ p = 4 * t + 1 ∨ p = 8 * t + 2 ∨ p = 12 * t + 3 := by
  constructor
  · intro h
    unfold seqMod1High at h
    split_ifs at h <;> omega
  · rintro (rfl | rfl | rfl)
    · omega
    · unfold seqMod1High
      exact ite_eq_left rfl
    · unfold seqMod1High
      split_ifs <;> omega

/-- Hook zero-set characterization for `seqMod1 t` (holds for all `p : ℕ`). -/
theorem mod1_hook_zeros {t p : ℕ} (ht : 1 ≤ t) :
    seqMod1 t p = 0 ↔ p = 4 * t + 1 ∨ p = 8 * t + 2 ∨ p = 12 * t + 3 := by
  unfold seqMod1
  by_cases h1 : p ≤ 8 * t + 1
  · rw [ite_eq_left h1]
    by_cases h2 : p % 2 = 1
    · rw [ite_eq_left h2]
      exact mod1_hook_zeros_oddLow h1
    · rw [ite_eq_right h2]
      exact mod1_hook_zeros_evenLow ht h1 (by omega)
  · rw [ite_eq_right h1]
    exact mod1_hook_zeros_high ht (by omega)

private theorem leftPosMod1_of_odd {t d : ℕ} (h : d % 2 = 1) :
    leftPosMod1 t d = leftPosMod1Odd t d := by
  unfold leftPosMod1
  exact ite_eq_left h

private theorem leftPosMod1_of_mod0 {t d : ℕ} (h : d % 4 = 0) :
    leftPosMod1 t d = 4 * t + 1 - d / 2 := by
  have h1 : d % 2 ≠ 1 := by omega
  unfold leftPosMod1
  rw [ite_eq_right h1, ite_eq_left h]

private theorem leftPosMod1_of_mod2 {t d : ℕ} (h : d % 4 = 2) :
    leftPosMod1 t d = leftPosMod1Mod2 t d := by
  have h1 : d % 2 ≠ 1 := by omega
  have h2 : d % 4 ≠ 0 := by omega
  unfold leftPosMod1
  rw [ite_eq_right h1, ite_eq_right h2]

private theorem leftPosMod1Odd_b1 {t d : ℕ} (h1 : d = 1) :
    leftPosMod1Odd t d = 14 * t + 3 := by
  unfold leftPosMod1Odd
  exact ite_eq_left h1

private theorem leftPosMod1Odd_b2 {t d : ℕ} (h1 : d ≠ 1) (h2 : d ≤ 4 * t - 1) :
    leftPosMod1Odd t d = 12 * t + 2 - (d - 1) / 2 := by
  unfold leftPosMod1Odd
  rw [ite_eq_right h1, ite_eq_left h2]

private theorem leftPosMod1Odd_b3 {t d : ℕ} (h1 : d ≠ 1) (h2 : ¬ d ≤ 4 * t - 1)
    (h3 : d ≤ 8 * t - 1) :
    leftPosMod1Odd t d = 12 * t + 3 - (d - 1) / 2 := by
  unfold leftPosMod1Odd
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

private theorem leftPosMod1Odd_b4 {t d : ℕ} (h1 : d ≠ 1) (h2 : ¬ d ≤ 4 * t - 1)
    (h3 : ¬ d ≤ 8 * t - 1) :
    leftPosMod1Odd t d = 2 := by
  unfold leftPosMod1Odd
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private theorem leftPosMod1Mod2_b1 {t d : ℕ} (h1 : d = 8 * t - 2) :
    leftPosMod1Mod2 t d = 4 * t + 4 := by
  unfold leftPosMod1Mod2
  exact ite_eq_left h1

private theorem leftPosMod1Mod2_b2 {t d : ℕ} (h1 : d ≠ 8 * t - 2) (h2 : d = 2) :
    leftPosMod1Mod2 t d = 2 * t + 2 := by
  unfold leftPosMod1Mod2
  rw [ite_eq_right h1, ite_eq_left h2]

private theorem leftPosMod1Mod2_b3 {t d : ℕ} (h1 : d ≠ 8 * t - 2) (h2 : d ≠ 2)
    (h3 : d ≤ 4 * t - 2) :
    leftPosMod1Mod2 t d = 4 * t + 5 - d / 2 := by
  unfold leftPosMod1Mod2
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

private theorem leftPosMod1Mod2_b4 {t d : ℕ} (h1 : d ≠ 8 * t - 2) (h2 : d ≠ 2)
    (h3 : ¬ d ≤ 4 * t - 2) (h4 : d = 4 * t + 2) :
    leftPosMod1Mod2 t d = 4 := by
  unfold leftPosMod1Mod2
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]

private theorem leftPosMod1Mod2_b5 {t d : ℕ} (h1 : d ≠ 8 * t - 2) (h2 : d ≠ 2)
    (h3 : ¬ d ≤ 4 * t - 2) (h4 : d ≠ 4 * t + 2) :
    leftPosMod1Mod2 t d = 4 * t + 3 - d / 2 := by
  unfold leftPosMod1Mod2
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

private theorem seqMod1_of_oddLow {t p : ℕ} (hp : p ≤ 8 * t + 1) (hodd : p % 2 = 1) :
    seqMod1 t p = seqMod1OddLow t p := by
  unfold seqMod1
  rw [ite_eq_left hp, ite_eq_left hodd]

private theorem seqMod1_of_evenLow {t p : ℕ} (hp : p ≤ 8 * t + 1) (heven : p % 2 = 0) :
    seqMod1 t p = seqMod1EvenLow t p := by
  have hodd : p % 2 ≠ 1 := by omega
  unfold seqMod1
  rw [ite_eq_left hp, ite_eq_right hodd]

private theorem seqMod1_of_high {t p : ℕ} (hp : 8 * t + 2 ≤ p) :
    seqMod1 t p = seqMod1High t p := by
  have hle : ¬ p ≤ 8 * t + 1 := by omega
  unfold seqMod1
  exact ite_eq_right hle

private theorem seqMod1OddLow_lt {t p : ℕ} (hlt : p < 4 * t + 1) :
    seqMod1OddLow t p = 2 * (4 * t + 1 - p) := by
  have hne : p ≠ 4 * t + 1 := by omega
  unfold seqMod1OddLow
  rw [ite_eq_right hne, ite_eq_left hlt]

private theorem seqMod1OddLow_gt {t p : ℕ} (hgt : 4 * t + 1 < p) :
    seqMod1OddLow t p = 2 * (p - (4 * t + 1)) := by
  have hne : p ≠ 4 * t + 1 := by omega
  have hlt : ¬ p < 4 * t + 1 := by omega
  unfold seqMod1OddLow
  rw [ite_eq_right hne, ite_eq_right hlt]

private theorem seqMod1EvenLow_b1 {t p : ℕ} (hp : p = 2) :
    seqMod1EvenLow t p = 8 * t + 1 := by
  unfold seqMod1EvenLow
  exact ite_eq_left hp

private theorem seqMod1EvenLow_b2 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 4 * t + 4) :
    seqMod1EvenLow t p = 8 * t - 2 := by
  have h1 : p ≠ 2 := by omega
  unfold seqMod1EvenLow
  rw [ite_eq_right h1, ite_eq_left hp]

private theorem seqMod1EvenLow_b3 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 2 * t + 2) :
    seqMod1EvenLow t p = 2 := by
  have h1 : p ≠ 2 := by omega
  have h2 : p ≠ 4 * t + 4 := by omega
  unfold seqMod1EvenLow
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hp]

private theorem seqMod1EvenLow_b4 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 2 * t + 4) :
    seqMod1EvenLow t p = 2 := by
  have h1 : p ≠ 2 := by omega
  have h2 : p ≠ 4 * t + 4 := by omega
  have h3 : p ≠ 2 * t + 2 := by omega
  unfold seqMod1EvenLow
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hp]

private theorem seqMod1EvenLow_b5 {t p : ℕ} (_ht : 2 ≤ t) (hp : p = 4) :
    seqMod1EvenLow t p = 4 * t + 2 := by
  have h1 : p ≠ 2 := by omega
  have h2 : p ≠ 4 * t + 4 := by omega
  have h3 : p ≠ 2 * t + 2 := by omega
  have h4 : p ≠ 2 * t + 4 := by omega
  unfold seqMod1EvenLow
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hp]

private theorem seqMod1EvenLow_b6 {t p : ℕ} (_hp1 : 6 ≤ p) (hp2 : p ≤ 2 * t) :
    seqMod1EvenLow t p = 2 * (4 * t + 3 - p) := by
  have h1 : p ≠ 2 := by omega
  have h2 : p ≠ 4 * t + 4 := by omega
  have h3 : p ≠ 2 * t + 2 := by omega
  have h4 : p ≠ 2 * t + 4 := by omega
  have h5 : p ≠ 4 := by omega
  unfold seqMod1EvenLow
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left hp2]

private theorem seqMod1EvenLow_b7 {t p : ℕ} (_hp1 : 2 * t + 6 ≤ p) (hp2 : p ≤ 4 * t + 2) :
    seqMod1EvenLow t p = 2 * (4 * t + 5 - p) := by
  have h1 : p ≠ 2 := by omega
  have h2 : p ≠ 4 * t + 4 := by omega
  have h3 : p ≠ 2 * t + 2 := by omega
  have h4 : p ≠ 2 * t + 4 := by omega
  have h5 : p ≠ 4 := by omega
  have h6 : ¬ p ≤ 2 * t := by omega
  unfold seqMod1EvenLow
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_left hp2]

private theorem seqMod1EvenLow_b8 {t p : ℕ} (_ht : 2 ≤ t) (hp : p = 4 * t + 6) :
    seqMod1EvenLow t p = 4 * t + 2 := by
  have h1 : p ≠ 2 := by omega
  have h2 : p ≠ 4 * t + 4 := by omega
  have h3 : p ≠ 2 * t + 2 := by omega
  have h4 : p ≠ 2 * t + 4 := by omega
  have h5 : p ≠ 4 := by omega
  have h6 : ¬ p ≤ 2 * t := by omega
  have h7 : ¬ p ≤ 4 * t + 2 := by omega
  unfold seqMod1EvenLow
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_left hp]

private theorem seqMod1EvenLow_b9 {t p : ℕ} (_hp1 : 4 * t + 8 ≤ p) (hp2 : p ≤ 6 * t + 4) :
    seqMod1EvenLow t p = 2 * (p - (4 * t + 5)) := by
  have h1 : p ≠ 2 := by omega
  have h2 : p ≠ 4 * t + 4 := by omega
  have h3 : p ≠ 2 * t + 2 := by omega
  have h4 : p ≠ 2 * t + 4 := by omega
  have h5 : p ≠ 4 := by omega
  have h6 : ¬ p ≤ 2 * t := by omega
  have h7 : ¬ p ≤ 4 * t + 2 := by omega
  have h8 : p ≠ 4 * t + 6 := by omega
  unfold seqMod1EvenLow
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_left hp2]

private theorem seqMod1EvenLow_b10 {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 6 * t + 6 ≤ p) :
    seqMod1EvenLow t p = 2 * (p - (4 * t + 3)) := by
  have h1 : p ≠ 2 := by omega
  have h2 : p ≠ 4 * t + 4 := by omega
  have h3 : p ≠ 2 * t + 2 := by omega
  have h4 : p ≠ 2 * t + 4 := by omega
  have h5 : p ≠ 4 := by omega
  have h6 : ¬ p ≤ 2 * t := by omega
  have h7 : ¬ p ≤ 4 * t + 2 := by omega
  have h8 : p ≠ 4 * t + 6 := by omega
  have h9 : ¬ p ≤ 6 * t + 4 := by omega
  unfold seqMod1EvenLow
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9]

private theorem seqMod1High_b2 {t p : ℕ} (hp : p = 8 * t + 3) :
    seqMod1High t p = 8 * t + 1 := by
  have h1 : p ≠ 8 * t + 2 := by omega
  unfold seqMod1High
  rw [ite_eq_right h1, ite_eq_left hp]

private theorem seqMod1High_b3 {t p : ℕ} (_hp1 : 8 * t + 4 ≤ p) (hp2 : p ≤ 10 * t + 2) :
    seqMod1High t p = 2 * (12 * t + 3 - p) + 1 := by
  have h1 : p ≠ 8 * t + 2 := by omega
  have h2 : p ≠ 8 * t + 3 := by omega
  unfold seqMod1High
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hp2]

private theorem seqMod1High_b4 {t p : ℕ} (_hp1 : 10 * t + 3 ≤ p) (hp2 : p ≤ 12 * t + 1) :
    seqMod1High t p = 2 * (12 * t + 2 - p) + 1 := by
  have h1 : p ≠ 8 * t + 2 := by omega
  have h2 : p ≠ 8 * t + 3 := by omega
  have h3 : ¬ p ≤ 10 * t + 2 := by omega
  unfold seqMod1High
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hp2]

private theorem seqMod1High_b5 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 12 * t + 2) :
    seqMod1High t p = 8 * t - 2 := by
  have h1 : p ≠ 8 * t + 2 := by omega
  have h2 : p ≠ 8 * t + 3 := by omega
  have h3 : ¬ p ≤ 10 * t + 2 := by omega
  have h4 : ¬ p ≤ 12 * t + 1 := by omega
  unfold seqMod1High
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hp]

private theorem seqMod1High_b7 {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 12 * t + 4 ≤ p)
    (hp2 : p ≤ 14 * t + 2) :
    seqMod1High t p = 2 * (p - (12 * t + 3)) + 1 := by
  have h1 : p ≠ 8 * t + 2 := by omega
  have h2 : p ≠ 8 * t + 3 := by omega
  have h3 : ¬ p ≤ 10 * t + 2 := by omega
  have h4 : ¬ p ≤ 12 * t + 1 := by omega
  have h5 : p ≠ 12 * t + 2 := by omega
  have h6 : p ≠ 12 * t + 3 := by omega
  unfold seqMod1High
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_left hp2]

private theorem seqMod1High_b8 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 14 * t + 3) :
    seqMod1High t p = 1 := by
  have h1 : p ≠ 8 * t + 2 := by omega
  have h2 : p ≠ 8 * t + 3 := by omega
  have h3 : ¬ p ≤ 10 * t + 2 := by omega
  have h4 : ¬ p ≤ 12 * t + 1 := by omega
  have h5 : p ≠ 12 * t + 2 := by omega
  have h6 : p ≠ 12 * t + 3 := by omega
  have h7 : ¬ p ≤ 14 * t + 2 := by omega
  unfold seqMod1High
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_left hp]

private theorem seqMod1High_b9 {t p : ℕ} (_ht : 1 ≤ t) (hp : p = 14 * t + 4) :
    seqMod1High t p = 1 := by
  have h1 : p ≠ 8 * t + 2 := by omega
  have h2 : p ≠ 8 * t + 3 := by omega
  have h3 : ¬ p ≤ 10 * t + 2 := by omega
  have h4 : ¬ p ≤ 12 * t + 1 := by omega
  have h5 : p ≠ 12 * t + 2 := by omega
  have h6 : p ≠ 12 * t + 3 := by omega
  have h7 : ¬ p ≤ 14 * t + 2 := by omega
  have h8 : p ≠ 14 * t + 3 := by omega
  unfold seqMod1High
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_left hp]

private theorem seqMod1High_b10 {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 14 * t + 5 ≤ p) :
    seqMod1High t p = 2 * (p - (12 * t + 4)) + 1 := by
  have h1 : p ≠ 8 * t + 2 := by omega
  have h2 : p ≠ 8 * t + 3 := by omega
  have h3 : ¬ p ≤ 10 * t + 2 := by omega
  have h4 : ¬ p ≤ 12 * t + 1 := by omega
  have h5 : p ≠ 12 * t + 2 := by omega
  have h6 : p ≠ 12 * t + 3 := by omega
  have h7 : ¬ p ≤ 14 * t + 2 := by omega
  have h8 : p ≠ 14 * t + 3 := by omega
  have h9 : p ≠ 14 * t + 4 := by omega
  unfold seqMod1High
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9]

private theorem mod1_eval_odd {t d : ℕ} (_ht : 1 ≤ t) (_hd1 : 1 ≤ d) (_hd2 : d ≤ 8 * t + 1)
    (_hdm : d ≠ 4 * t + 1) (_hodd : d % 2 = 1) :
    1 ≤ leftPosMod1Odd t d ∧ leftPosMod1Odd t d + d ≤ 16 * t + 3 ∧
      seqMod1 t (leftPosMod1Odd t d) = d ∧ seqMod1 t (leftPosMod1Odd t d + d) = d := by
  unfold leftPosMod1Odd
  by_cases h1 : d = 1
  · rw [ite_eq_left h1]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [seqMod1_of_high, seqMod1High_b8]
      all_goals omega
    · rw [seqMod1_of_high, seqMod1High_b9]
      all_goals omega
  · rw [ite_eq_right h1]
    by_cases h2 : d ≤ 4 * t - 1
    · rw [ite_eq_left h2]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [seqMod1_of_high, seqMod1High_b4]
        all_goals omega
      · rw [seqMod1_of_high, seqMod1High_b7]
        all_goals omega
    · rw [ite_eq_right h2]
      by_cases h3 : d ≤ 8 * t - 1
      · rw [ite_eq_left h3]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [seqMod1_of_high, seqMod1High_b3]
          all_goals omega
        · rw [seqMod1_of_high, seqMod1High_b10]
          all_goals omega
      · rw [ite_eq_right h3]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [seqMod1_of_evenLow, seqMod1EvenLow_b1]
          all_goals omega
        · rw [seqMod1_of_high, seqMod1High_b2]
          all_goals omega

private theorem mod1_eval_mod0 {t d : ℕ} (_ht : 1 ≤ t) (_hd1 : 1 ≤ d) (_hd2 : d ≤ 8 * t + 1)
    (_h0 : d % 4 = 0) :
    1 ≤ 4 * t + 1 - d / 2 ∧ 4 * t + 1 - d / 2 + d ≤ 16 * t + 3 ∧
      seqMod1 t (4 * t + 1 - d / 2) = d ∧ seqMod1 t (4 * t + 1 - d / 2 + d) = d := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [seqMod1_of_oddLow, seqMod1OddLow_lt]
    all_goals omega
  · rw [seqMod1_of_oddLow, seqMod1OddLow_gt]
    all_goals omega

private theorem mod1_eval_mod2 {t d : ℕ} (_ht : 1 ≤ t) (_hd1 : 1 ≤ d) (_hd2 : d ≤ 8 * t + 1)
    (_h2 : d % 4 = 2) :
    1 ≤ leftPosMod1Mod2 t d ∧ leftPosMod1Mod2 t d + d ≤ 16 * t + 3 ∧
      seqMod1 t (leftPosMod1Mod2 t d) = d ∧ seqMod1 t (leftPosMod1Mod2 t d + d) = d := by
  unfold leftPosMod1Mod2
  by_cases h1 : d = 8 * t - 2
  · rw [ite_eq_left h1]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [seqMod1_of_evenLow, seqMod1EvenLow_b2]
      all_goals omega
    · rw [seqMod1_of_high, seqMod1High_b5]
      all_goals omega
  · rw [ite_eq_right h1]
    by_cases h2 : d = 2
    · rw [ite_eq_left h2]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [seqMod1_of_evenLow, seqMod1EvenLow_b3]
        all_goals omega
      · rw [seqMod1_of_evenLow, seqMod1EvenLow_b4]
        all_goals omega
    · rw [ite_eq_right h2]
      by_cases h3 : d ≤ 4 * t - 2
      · rw [ite_eq_left h3]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [seqMod1_of_evenLow, seqMod1EvenLow_b7]
          all_goals omega
        · rw [seqMod1_of_evenLow, seqMod1EvenLow_b9]
          all_goals omega
      · rw [ite_eq_right h3]
        by_cases h4 : d = 4 * t + 2
        · rw [ite_eq_left h4]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [seqMod1_of_evenLow, seqMod1EvenLow_b5]
            all_goals omega
          · rw [seqMod1_of_evenLow, seqMod1EvenLow_b8]
            all_goals omega
        · rw [ite_eq_right h4]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [seqMod1_of_evenLow, seqMod1EvenLow_b6]
            all_goals omega
          · rw [seqMod1_of_evenLow, seqMod1EvenLow_b10]
            all_goals omega

/-- Bounds and evaluation of `seqMod1 t` at `leftPosMod1 t d` and `leftPosMod1 t d + d`. -/
theorem mod1_eval_left_right {t d : ℕ} (ht : 1 ≤ t)
    (hd : d ∈ Finset.Icc 1 (8 * t + 1)) (hdm : d ≠ 4 * t + 1) :
    1 ≤ leftPosMod1 t d ∧ leftPosMod1 t d + d ≤ 16 * t + 3 ∧
      seqMod1 t (leftPosMod1 t d) = d ∧ seqMod1 t (leftPosMod1 t d + d) = d := by
  obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
  unfold leftPosMod1
  by_cases h1 : d % 2 = 1
  · rw [ite_eq_left h1]
    exact mod1_eval_odd ht hd1 hd2 hdm h1
  · rw [ite_eq_right h1]
    by_cases h2 : d % 4 = 0
    · rw [ite_eq_left h2]
      exact mod1_eval_mod0 ht hd1 hd2 h2
    · rw [ite_eq_right h2]
      exact mod1_eval_mod2 ht hd1 hd2 (by omega)

private theorem mod1_inv_oddLow {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 1 ≤ p) (_hp2 : p ≤ 8 * t + 1)
    (_hodd : p % 2 = 1) (hpm : p ≠ 4 * t + 1) :
    (1 ≤ seqMod1OddLow t p ∧ seqMod1OddLow t p ≤ 8 * t + 1 ∧ seqMod1OddLow t p ≠ 4 * t + 1) ∧
      (p = leftPosMod1 t (seqMod1OddLow t p) ∨
        p = leftPosMod1 t (seqMod1OddLow t p) + seqMod1OddLow t p) := by
  unfold seqMod1OddLow
  rw [ite_eq_right hpm]
  by_cases hlt : p < 4 * t + 1
  · rw [ite_eq_left hlt]
    refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
    rw [leftPosMod1_of_mod0]
    all_goals omega
  · rw [ite_eq_right hlt]
    refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
    rw [leftPosMod1_of_mod0]
    all_goals omega

private theorem mod1_inv_evenLow {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 1 ≤ p) (_hp2 : p ≤ 8 * t + 1)
    (_heven : p % 2 = 0) :
    (1 ≤ seqMod1EvenLow t p ∧ seqMod1EvenLow t p ≤ 8 * t + 1 ∧ seqMod1EvenLow t p ≠ 4 * t + 1) ∧
      (p = leftPosMod1 t (seqMod1EvenLow t p) ∨
        p = leftPosMod1 t (seqMod1EvenLow t p) + seqMod1EvenLow t p) := by
  unfold seqMod1EvenLow
  by_cases h1 : p = 2
  · rw [ite_eq_left h1]
    refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
    rw [leftPosMod1_of_odd, leftPosMod1Odd_b4]
    all_goals omega
  · rw [ite_eq_right h1]
    by_cases h2 : p = 4 * t + 4
    · rw [ite_eq_left h2]
      refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
      rw [leftPosMod1_of_mod2, leftPosMod1Mod2_b1]
      all_goals omega
    · rw [ite_eq_right h2]
      by_cases h3 : p = 2 * t + 2
      · rw [ite_eq_left h3]
        refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
        rw [leftPosMod1_of_mod2, leftPosMod1Mod2_b2]
        all_goals omega
      · rw [ite_eq_right h3]
        by_cases h4 : p = 2 * t + 4
        · rw [ite_eq_left h4]
          refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
          rw [leftPosMod1_of_mod2, leftPosMod1Mod2_b2]
          all_goals omega
        · rw [ite_eq_right h4]
          by_cases h5 : p = 4
          · rw [ite_eq_left h5]
            refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
            rw [leftPosMod1_of_mod2, leftPosMod1Mod2_b4]
            all_goals omega
          · rw [ite_eq_right h5]
            by_cases h6 : p ≤ 2 * t
            · rw [ite_eq_left h6]
              refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
              rw [leftPosMod1_of_mod2, leftPosMod1Mod2_b5]
              all_goals omega
            · rw [ite_eq_right h6]
              by_cases h7 : p ≤ 4 * t + 2
              · rw [ite_eq_left h7]
                refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
                rw [leftPosMod1_of_mod2, leftPosMod1Mod2_b3]
                all_goals omega
              · rw [ite_eq_right h7]
                by_cases h8 : p = 4 * t + 6
                · rw [ite_eq_left h8]
                  refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
                  rw [leftPosMod1_of_mod2, leftPosMod1Mod2_b4]
                  all_goals omega
                · rw [ite_eq_right h8]
                  by_cases h9 : p ≤ 6 * t + 4
                  · rw [ite_eq_left h9]
                    refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
                    rw [leftPosMod1_of_mod2, leftPosMod1Mod2_b3]
                    all_goals omega
                  · rw [ite_eq_right h9]
                    refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
                    rw [leftPosMod1_of_mod2, leftPosMod1Mod2_b5]
                    all_goals omega

private theorem mod1_inv_high {t p : ℕ} (_ht : 1 ≤ t) (_hp1 : 8 * t + 2 ≤ p)
    (_hp2 : p ≤ 16 * t + 3) (hp2m : p ≠ 8 * t + 2) (hp3m : p ≠ 12 * t + 3) :
    (1 ≤ seqMod1High t p ∧ seqMod1High t p ≤ 8 * t + 1 ∧ seqMod1High t p ≠ 4 * t + 1) ∧
      (p = leftPosMod1 t (seqMod1High t p) ∨
        p = leftPosMod1 t (seqMod1High t p) + seqMod1High t p) := by
  unfold seqMod1High
  rw [ite_eq_right hp2m]
  by_cases h1 : p = 8 * t + 3
  · rw [ite_eq_left h1]
    refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
    rw [leftPosMod1_of_odd, leftPosMod1Odd_b4]
    all_goals omega
  · rw [ite_eq_right h1]
    by_cases h2 : p ≤ 10 * t + 2
    · rw [ite_eq_left h2]
      refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
      rw [leftPosMod1_of_odd, leftPosMod1Odd_b3]
      all_goals omega
    · rw [ite_eq_right h2]
      by_cases h3 : p ≤ 12 * t + 1
      · rw [ite_eq_left h3]
        refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
        rw [leftPosMod1_of_odd, leftPosMod1Odd_b2]
        all_goals omega
      · rw [ite_eq_right h3]
        by_cases h4 : p = 12 * t + 2
        · rw [ite_eq_left h4]
          refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
          rw [leftPosMod1_of_mod2, leftPosMod1Mod2_b1]
          all_goals omega
        · rw [ite_eq_right h4]
          rw [ite_eq_right hp3m]
          by_cases h5 : p ≤ 14 * t + 2
          · rw [ite_eq_left h5]
            refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
            rw [leftPosMod1_of_odd, leftPosMod1Odd_b2]
            all_goals omega
          · rw [ite_eq_right h5]
            by_cases h6 : p = 14 * t + 3
            · rw [ite_eq_left h6]
              refine ⟨⟨by omega, by omega, by omega⟩, Or.inl ?_⟩
              rw [leftPosMod1_of_odd, leftPosMod1Odd_b1]
              all_goals omega
            · rw [ite_eq_right h6]
              by_cases h7 : p = 14 * t + 4
              · rw [ite_eq_left h7]
                refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
                rw [leftPosMod1_of_odd, leftPosMod1Odd_b1]
                all_goals omega
              · rw [ite_eq_right h7]
                refine ⟨⟨by omega, by omega, by omega⟩, Or.inr ?_⟩
                rw [leftPosMod1_of_odd, leftPosMod1Odd_b3]
                all_goals omega

/-- Range validity and position-inversion property for `seqMod1 t` on non-hook positions. -/
theorem mod1_position_inverse {t p : ℕ} (ht : 1 ≤ t)
    (hp : p ∈ Finset.Icc 1 (16 * t + 3))
    (hpm : p ≠ 4 * t + 1) (hp2m : p ≠ 8 * t + 2) (hp3m : p ≠ 12 * t + 3) :
    (1 ≤ seqMod1 t p ∧ seqMod1 t p ≤ 8 * t + 1 ∧ seqMod1 t p ≠ 4 * t + 1) ∧
      (p = leftPosMod1 t (seqMod1 t p) ∨ p = leftPosMod1 t (seqMod1 t p) + seqMod1 t p) := by
  obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
  unfold seqMod1
  by_cases h1 : p ≤ 8 * t + 1
  · rw [ite_eq_left h1]
    by_cases h2 : p % 2 = 1
    · rw [ite_eq_left h2]
      exact mod1_inv_oddLow ht hp1 h1 h2 hpm
    · rw [ite_eq_right h2]
      exact mod1_inv_evenLow ht hp1 h1 (by omega)
  · rw [ite_eq_right h1]
    exact mod1_inv_high ht (by omega) hp2 hp2m hp3m

/-- For every `t ≥ 1`, `seqMod1 t` is a three-hooked `(4t + 1)`-near Skolem sequence. -/
theorem isThreeHookNearSkolem_seqMod1 {t : ℕ} (ht : 1 ≤ t) :
    IsThreeHookNearSkolem (4 * t + 1) (seqMod1 t) := by
  have h2m : 2 * (4 * t + 1) - 1 = 8 * t + 1 := by omega
  have h4m : 4 * (4 * t + 1) - 1 = 16 * t + 3 := by omega
  have h2 : 2 * (4 * t + 1) = 8 * t + 2 := by omega
  have h3 : 3 * (4 * t + 1) = 12 * t + 3 := by omega
  refine IsThreeHookNearSkolem.of_leftPos_inverse (leftPos := leftPosMod1 t) ?_ ?_ ?_
  · intro p _hp
    rw [h2, h3]
    exact mod1_hook_zeros ht
  · intro d hd hdm
    rw [h2m] at hd
    rw [h4m]
    exact mod1_eval_left_right ht hd hdm
  · intro p hp hpm hp2m hp3m
    rw [h4m] at hp
    rw [h2] at hp2m
    rw [h3] at hp3m
    rw [h2m]
    exact mod1_position_inverse ht hp hpm hp2m hp3m

/-- **Main Theorem (CONJ-0002)**: For every `m ≥ 5` with `m ≡ 1 (mod 4)`, there exists an
order-`(2m - 1)` `m`-near Skolem sequence with three hooks at `(m, 2m, 3m)`. -/
theorem exists_threeHookNearSkolem_mod_four_eq_one (m : ℕ) (hm : 5 ≤ m) (hmod : m % 4 = 1) :
    ∃ seq : ℕ → ℕ,
      (∀ p ∈ Finset.Icc 1 (4 * m - 1),
        seq p = 0 ↔ p = m ∨ p = 2 * m ∨ p = 3 * m) ∧
      (∀ d ∈ Finset.Icc 1 (2 * m - 1), d ≠ m →
        ∃ a, 1 ≤ a ∧ a + d ≤ 4 * m - 1 ∧
          (Finset.Icc 1 (4 * m - 1)).filter (fun p => seq p = d) = {a, a + d}) ∧
      (∀ p ∈ Finset.Icc 1 (4 * m - 1),
        seq p = 0 ∨ (1 ≤ seq p ∧ seq p ≤ 2 * m - 1 ∧ seq p ≠ m)) := by
  have ht : 1 ≤ (m - 1) / 4 := by omega
  have hm_eq : m = 4 * ((m - 1) / 4) + 1 := by omega
  rw [hm_eq]
  exact ⟨seqMod1 ((m - 1) / 4), isThreeHookNearSkolem_seqMod1 ht⟩

end
