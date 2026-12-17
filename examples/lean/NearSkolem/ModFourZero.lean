/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.SplitIfs

/-!
# Order-(2m - 1) m-Near Skolem Sequences with Three Hooks for m ≡ 0 (mod 4)

This module formalizes an explicit, uniform constructive proof that for every integer
`m ≥ 4` with `m ≡ 0 (mod 4)`, there exists an order-`(2 * m - 1)` `m`-near Skolem sequence
with three hooks at positions `(m, 2 * m, 3 * m)`.

## Main definitions and results

* `Frontier.NearSkolem.IsThreeHookNearSkolem`: sequence specification of an order-`(2 * m - 1)`
  `m`-near Skolem sequence with three hooks at `m`, `2 * m`, `3 * m`.
* `Frontier.NearSkolem.IsPairPartition`: equivalent `Finset (ℕ × ℕ)` pair-partition specification
  covering `Finset.Icc 1 (4 * m - 1) \ {m, 2 * m, 3 * m}` with exact differences
  `Finset.Icc 1 (2 * m - 1) \ {m}`.
* `Frontier.NearSkolem.IsThreeHookNearSkolem.of_roundtrip` and
  `Frontier.NearSkolem.isPairPartition_of_roundtrip`: reusable linear-complexity round-trip
  certificate engine reducing quadratic block-disjointness proofs to `omega`-decidable forward
  and backward inversion checks.
* `Frontier.NearSkolem.isThreeHookNearSkolem_seq0`: explicit uniform construction for `m = 4 * k`
  (`k ≥ 1`) using 5 affine ladders (even `L1`, odd `L2`, parity-interleaved `L3a`/`L3b`),
  2 odd bridges, and 2 sporadic odd pairs, with zero mod-8 splitting and zero base-case exceptions.
* `Frontier.NearSkolem.exists_threeHookNearSkolem_mod_four_zero`: main existence theorem for all
  `m ≥ 4` with `m % 4 = 0`.
* `Frontier.NearSkolem.exists_pairPartition_mod_four_zero`: pair-partition corollary for all
  `m ≥ 4` with `m % 4 = 0`.
-/

@[expose] public section

namespace Frontier.NearSkolem

/-! ### Abstract Specification and Round-Trip Certificate Engine -/

/-- An order-`(2 * m - 1)` `m`-near Skolem sequence with three hooks at `(m, 2 * m, 3 * m)`:
positions in `[1, 4 * m - 1]` are `0` precisely at the three hook positions, all non-hook
entries lie in `[1, 2 * m - 1] \ {m}`, and every `d ∈ [1, 2 * m - 1] \ {m}` appears at
exactly two positions `a < b` in `[1, 4 * m - 1]` satisfying `b - a = d`. -/
def IsThreeHookNearSkolem (m : ℕ) (seq : ℕ → ℕ) : Prop :=
  (∀ p, 1 ≤ p → p ≤ 4 * m - 1 → (seq p = 0 ↔ p = m ∨ p = 2 * m ∨ p = 3 * m)) ∧
  (∀ p, 1 ≤ p → p ≤ 4 * m - 1 → seq p ≤ 2 * m - 1 ∧ seq p ≠ m) ∧
  (∀ d, 1 ≤ d → d ≤ 2 * m - 1 → d ≠ m →
    ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ 4 * m - 1 ∧ b - a = d ∧
      ∀ p, 1 ≤ p → p ≤ 4 * m - 1 → (seq p = d ↔ p = a ∨ p = b))

/-- Equivalent `Finset (ℕ × ℕ)` pair-partition specification for an order-`(2 * m - 1)`
`m`-near Skolem sequence with three hooks at `(m, 2 * m, 3 * m)`. -/
def IsPairPartition (m : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  P.card = 2 * m - 2 ∧
  (∀ pair ∈ P, pair.1 < pair.2) ∧
  (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ →
    Disjoint ({p₁.1, p₁.2} : Finset ℕ) {p₂.1, p₂.2}) ∧
  P.biUnion (fun pair => ({pair.1, pair.2} : Finset ℕ)) =
    Finset.Icc 1 (4 * m - 1) \ {m, 2 * m, 3 * m} ∧
  P.image (fun pair => pair.2 - pair.1) = Finset.Icc 1 (2 * m - 1) \ {m}

/-- The finite set of endpoint pairs indexed by `d ∈ Finset.Icc 1 (2 * m - 1) \ {m}`. -/
def pairSetOf (m : ℕ) (leftPos rightPos : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (2 * m - 1) \ {m}).image (fun d => (leftPos d, rightPos d))

/-- Round-trip certificate engine: if `seq` vanishes exactly on `{m, 2 * m, 3 * m}`, maps
`[1, 4 * m - 1]` into `[0, 2 * m - 1] \ {m}`, evaluates to `d` on valid endpoints
`(leftPos d, rightPos d)` with difference `d`, and every non-hook position `p` equals either
`leftPos (seq p)` or `rightPos (seq p)`, then `IsThreeHookNearSkolem m seq`. -/
theorem IsThreeHookNearSkolem.of_roundtrip {m : ℕ} {seq leftPos rightPos : ℕ → ℕ}
    (h_hooks : ∀ p, 1 ≤ p → p ≤ 4 * m - 1 →
      (seq p = 0 ↔ p = m ∨ p = 2 * m ∨ p = 3 * m))
    (h_range : ∀ p, 1 ≤ p → p ≤ 4 * m - 1 → seq p ≤ 2 * m - 1 ∧ seq p ≠ m)
    (h_forward : ∀ d, 1 ≤ d → d ≤ 2 * m - 1 → d ≠ m →
      1 ≤ leftPos d ∧ leftPos d < rightPos d ∧ rightPos d ≤ 4 * m - 1 ∧
      rightPos d - leftPos d = d ∧ seq (leftPos d) = d ∧ seq (rightPos d) = d)
    (h_backward : ∀ p, 1 ≤ p → p ≤ 4 * m - 1 → seq p ≠ 0 →
      p = leftPos (seq p) ∨ p = rightPos (seq p)) :
    IsThreeHookNearSkolem m seq := by
  refine ⟨h_hooks, h_range, fun d hd1 hd2 hdm => ?_⟩
  obtain ⟨ha1, hab, hb2, hdiff, hseqa, hseqb⟩ := h_forward d hd1 hd2 hdm
  refine ⟨leftPos d, rightPos d, ha1, hab, hb2, hdiff, fun p hp1 hp2 => ⟨fun hseqp => ?_, ?_⟩⟩
  · have hne : seq p ≠ 0 := by omega
    have hback := h_backward p hp1 hp2 hne
    rwa [hseqp] at hback
  · rintro (rfl | rfl)
    · exact hseqa
    · exact hseqb

/-- Any round-trip certificate for `m ≥ 1` induces an explicit `Finset (ℕ × ℕ)` pair partition
of cardinality `2 * m - 2` covering `Finset.Icc 1 (4 * m - 1) \ {m, 2 * m, 3 * m}` with
difference set `Finset.Icc 1 (2 * m - 1) \ {m}`. -/
theorem isPairPartition_of_roundtrip {m : ℕ} (hm : 1 ≤ m)
    {seq leftPos rightPos : ℕ → ℕ}
    (h_hooks : ∀ p, 1 ≤ p → p ≤ 4 * m - 1 →
      (seq p = 0 ↔ p = m ∨ p = 2 * m ∨ p = 3 * m))
    (h_range : ∀ p, 1 ≤ p → p ≤ 4 * m - 1 → seq p ≤ 2 * m - 1 ∧ seq p ≠ m)
    (h_forward : ∀ d, 1 ≤ d → d ≤ 2 * m - 1 → d ≠ m →
      1 ≤ leftPos d ∧ leftPos d < rightPos d ∧ rightPos d ≤ 4 * m - 1 ∧
      rightPos d - leftPos d = d ∧ seq (leftPos d) = d ∧ seq (rightPos d) = d)
    (h_backward : ∀ p, 1 ≤ p → p ≤ 4 * m - 1 → seq p ≠ 0 →
      p = leftPos (seq p) ∨ p = rightPos (seq p)) :
    IsPairPartition m (pairSetOf m leftPos rightPos) := by
  set D : Finset ℕ := Finset.Icc 1 (2 * m - 1) \ {m} with hD_def
  have hmemD : ∀ d, d ∈ D ↔ 1 ≤ d ∧ d ≤ 2 * m - 1 ∧ d ≠ m := by
    intro d
    simp only [hD_def, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hinj : Set.InjOn (fun d => (leftPos d, rightPos d)) (D : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    rw [Finset.mem_coe, hmemD] at hd₁ hd₂
    have h₁ := (h_forward d₁ hd₁.1 hd₁.2.1 hd₁.2.2).2.2.2.1
    have h₂ := (h_forward d₂ hd₂.1 hd₂.2.1 hd₂.2.2).2.2.2.1
    have hfst : leftPos d₁ = leftPos d₂ := congrArg Prod.fst heq
    have hsnd : rightPos d₁ = rightPos d₂ := congrArg Prod.snd heq
    rw [← h₁, ← h₂, hfst, hsnd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold pairSetOf
    rw [← hD_def, Finset.card_image_of_injOn hinj, hD_def, Finset.sdiff_singleton_eq_erase]
    have hm_mem : m ∈ Finset.Icc 1 (2 * m - 1) := by
      rw [Finset.mem_Icc]
      omega
    rw [Finset.card_erase_of_mem hm_mem, Nat.card_Icc]
    omega
  · intro pair hpair
    rw [pairSetOf, ← hD_def, Finset.mem_image] at hpair
    obtain ⟨d, hd, rfl⟩ := hpair
    rw [hmemD] at hd
    exact (h_forward d hd.1 hd.2.1 hd.2.2).2.1
  · intro p₁ hp₁ p₂ hp₂ hne
    rw [pairSetOf, ← hD_def, Finset.mem_image] at hp₁ hp₂
    obtain ⟨d₁, hd₁, rfl⟩ := hp₁
    obtain ⟨d₂, hd₂, rfl⟩ := hp₂
    rw [hmemD] at hd₁ hd₂
    have hne_d : d₁ ≠ d₂ := by
      intro heq
      subst heq
      exact hne rfl
    have hf₁ := h_forward d₁ hd₁.1 hd₁.2.1 hd₁.2.2
    have hf₂ := h_forward d₂ hd₂.1 hd₂.2.1 hd₂.2.2
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    have hseq₁ : seq x = d₁ := by
      rcases hx₁ with rfl | rfl
      · exact hf₁.2.2.2.2.1
      · exact hf₁.2.2.2.2.2
    have hseq₂ : seq x = d₂ := by
      rcases hx₂ with rfl | rfl
      · exact hf₂.2.2.2.2.1
      · exact hf₂.2.2.2.2.2
    exact hne_d (hseq₁.symm.trans hseq₂)
  · ext p
    simp only [Finset.mem_biUnion, pairSetOf, ← hD_def, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl | rfl⟩
      · rw [hmemD] at hd
        have hf := h_forward d hd.1 hd.2.1 hd.2.2
        have hpos : 1 ≤ leftPos d ∧ leftPos d ≤ 4 * m - 1 := by omega
        have hnz : seq (leftPos d) ≠ 0 := by omega
        have hnh := mt (h_hooks (leftPos d) hpos.1 hpos.2).2 hnz
        exact ⟨hpos, hnh⟩
      · rw [hmemD] at hd
        have hf := h_forward d hd.1 hd.2.1 hd.2.2
        have hpos : 1 ≤ rightPos d ∧ rightPos d ≤ 4 * m - 1 := by omega
        have hnz : seq (rightPos d) ≠ 0 := by omega
        have hnh := mt (h_hooks (rightPos d) hpos.1 hpos.2).2 hnz
        exact ⟨hpos, hnh⟩
    · rintro ⟨⟨hp1, hp2⟩, hnh⟩
      have hnz : seq p ≠ 0 := mt (h_hooks p hp1 hp2).1 hnh
      have hr := h_range p hp1 hp2
      have hmem : seq p ∈ D := by
        rw [hmemD]
        exact ⟨by omega, hr.1, hr.2⟩
      exact ⟨(leftPos (seq p), rightPos (seq p)), ⟨seq p, hmem, rfl⟩, h_backward p hp1 hp2 hnz⟩
  · ext d
    simp only [pairSetOf, ← hD_def, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨d', hd', rfl⟩, heq⟩
      dsimp only at heq
      rw [hmemD] at hd'
      have hdiff := (h_forward d' hd'.1 hd'.2.1 hd'.2.2).2.2.2.1
      rw [← heq, hdiff]
      exact (hmemD d').2 hd'
    · intro hd
      rw [hmemD] at hd
      refine ⟨(leftPos d, rightPos d), ⟨d, (hmemD d).2 hd, rfl⟩, ?_⟩
      exact (h_forward d hd.1 hd.2.1 hd.2.2).2.2.2.1

/-- Every three-hook `m`-near Skolem sequence (`m ≥ 1`) induces a `Finset (ℕ × ℕ)` pair
partition. -/
theorem IsThreeHookNearSkolem.exists_pairPartition {m : ℕ} (hm : 1 ≤ m) {seq : ℕ → ℕ}
    (h : IsThreeHookNearSkolem m seq) :
    ∃ P : Finset (ℕ × ℕ), IsPairPartition m P := by
  obtain ⟨h_hooks, h_range, h_diffs⟩ := h
  let leftPos : ℕ → ℕ := fun d =>
    if hd : 1 ≤ d ∧ d ≤ 2 * m - 1 ∧ d ≠ m then
      Classical.choose (h_diffs d hd.1 hd.2.1 hd.2.2)
    else 0
  let rightPos : ℕ → ℕ := fun d =>
    if hd : 1 ≤ d ∧ d ≤ 2 * m - 1 ∧ d ≠ m then
      Classical.choose (Classical.choose_spec (h_diffs d hd.1 hd.2.1 hd.2.2))
    else 0
  refine ⟨pairSetOf m leftPos rightPos,
    isPairPartition_of_roundtrip hm h_hooks h_range ?_ ?_⟩
  · intro d hd1 hd2 hdm
    have hd : 1 ≤ d ∧ d ≤ 2 * m - 1 ∧ d ≠ m := ⟨hd1, hd2, hdm⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (h_diffs d hd1 hd2 hdm))
    have hl : leftPos d = Classical.choose (h_diffs d hd1 hd2 hdm) := by
      dsimp only [leftPos]
      split
      · rfl
      · contradiction
    have hr : rightPos d =
        Classical.choose (Classical.choose_spec (h_diffs d hd1 hd2 hdm)) := by
      dsimp only [rightPos]
      split
      · rfl
      · contradiction
    rw [hl, hr]
    obtain ⟨ha1, hab, hb2, hdiff, hiff⟩ := hspec
    refine ⟨ha1, hab, hb2, hdiff, ?_, ?_⟩
    · exact (hiff _ ha1 (by omega)).2 (Or.inl rfl)
    · exact (hiff _ (by omega) hb2).2 (Or.inr rfl)
  · intro p hp1 hp2 hnz
    have hr := h_range p hp1 hp2
    have hd : 1 ≤ seq p ∧ seq p ≤ 2 * m - 1 ∧ seq p ≠ m := ⟨by omega, hr.1, hr.2⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (h_diffs (seq p) hd.1 hd.2.1 hd.2.2))
    have hl : leftPos (seq p) = Classical.choose (h_diffs (seq p) hd.1 hd.2.1 hd.2.2) := by
      dsimp only [leftPos]
      split
      · rfl
      · contradiction
    have hr' : rightPos (seq p) =
        Classical.choose (Classical.choose_spec (h_diffs (seq p) hd.1 hd.2.1 hd.2.2)) := by
      dsimp only [rightPos]
      split
      · rfl
      · contradiction
    rw [hl, hr']
    exact (hspec.2.2.2.2 p hp1 hp2).1 rfl

/-! ### Explicit Uniform Construction for `m = 4 * k` (`k ≥ 1`) -/

/-- Left endpoint of difference `d ∈ [1, 8 * k - 1] \ {4 * k}` for `m = 4 * k`. -/
def leftPos0 (k d : ℕ) : ℕ :=
  if d % 2 = 0 then 4 * k - d / 2
  else if d = 1 then 16 * k - 2
  else if d = 4 * k - 1 then 12 * k - 2
  else if d = 8 * k - 3 then 6 * k
  else if d = 8 * k - 1 then 2 * k
  else if d ≤ 4 * k - 3 then
    if d % 4 = 3 then 12 * k - 4 - (d - 3) / 2
    else 12 * k - 3 - (d - 5) / 2
  else 8 * k + (8 * k - 3 - d) / 2

/-- Right endpoint of difference `d ∈ [1, 8 * k - 1] \ {4 * k}` for `m = 4 * k`. -/
def rightPos0 (k d : ℕ) : ℕ :=
  if d % 2 = 0 then 4 * k + d / 2
  else if d = 1 then 16 * k - 1
  else if d = 4 * k - 1 then 16 * k - 3
  else if d = 8 * k - 3 then 14 * k - 3
  else if d = 8 * k - 1 then 10 * k - 1
  else if d ≤ 4 * k - 3 then
    if d % 4 = 3 then 12 * k - 1 + (d - 3) / 2
    else 12 * k + 2 + (d - 5) / 2
  else 16 * k - 3 - (8 * k - 3 - d) / 2

/-- Explicit position-to-difference sequence on `[1, 16 * k - 1]` for `m = 4 * k` (`k ≥ 1`). -/
def seq0 (k p : ℕ) : ℕ :=
  if p = 4 * k ∨ p = 8 * k ∨ p = 12 * k then 0
  else if p = 2 * k ∨ p = 10 * k - 1 then 8 * k - 1
  else if p = 6 * k ∨ p = 14 * k - 3 then 8 * k - 3
  else if p < 4 * k then 8 * k - 2 * p
  else if p < 8 * k then 2 * p - 8 * k
  else if p ≤ 10 * k - 2 then 24 * k - 3 - 2 * p
  else if p ≤ 12 * k - 3 then
    if p % 2 = 0 then 24 * k - 5 - 2 * p
    else 24 * k - 1 - 2 * p
  else if p = 12 * k - 2 ∨ p = 16 * k - 3 then 4 * k - 1
  else if p ≤ 14 * k - 2 then
    if p % 2 = 1 then 2 * p + 5 - 24 * k
    else 2 * p + 1 - 24 * k
  else if p ≤ 16 * k - 4 then 2 * p + 3 - 24 * k
  else 1

/-! ### Branch Characterization Lemmas for `seq0` -/

lemma seq0_bridge1_left {k : ℕ} : seq0 k (2 * k) = 8 * k - 1 := by
  unfold seq0; split_ifs <;> omega

lemma seq0_bridge1_right {k : ℕ} : seq0 k (10 * k - 1) = 8 * k - 1 := by
  unfold seq0; split_ifs <;> omega

lemma seq0_bridge2_left {k : ℕ} : seq0 k (6 * k) = 8 * k - 3 := by
  unfold seq0; split_ifs <;> omega

lemma seq0_bridge2_right {k : ℕ} : seq0 k (14 * k - 3) = 8 * k - 3 := by
  unfold seq0; split_ifs <;> omega

lemma seq0_L1_left {k p : ℕ} (hp2 : p < 4 * k) (hpne : p ≠ 2 * k) :
    seq0 k p = 8 * k - 2 * p := by
  unfold seq0; split_ifs <;> omega

lemma seq0_L1_right {k p : ℕ} (hp1 : 4 * k < p) (hp2 : p < 8 * k) (hpne : p ≠ 6 * k) :
    seq0 k p = 2 * p - 8 * k := by
  unfold seq0; split_ifs <;> omega

lemma seq0_L2_left {k p : ℕ} (hp1 : 8 * k < p) (hp2 : p ≤ 10 * k - 2) :
    seq0 k p = 24 * k - 3 - 2 * p := by
  unfold seq0; split_ifs <;> omega

lemma seq0_L3a_left {k p : ℕ} (hp1 : 10 * k ≤ p) (hp2 : p ≤ 12 * k - 3) (hpar : p % 2 = 0) :
    seq0 k p = 24 * k - 5 - 2 * p := by
  unfold seq0; split_ifs <;> omega

lemma seq0_L3b_left {k p : ℕ} (hp1 : 10 * k ≤ p) (hp2 : p ≤ 12 * k - 3) (hpar : p % 2 = 1) :
    seq0 k p = 24 * k - 1 - 2 * p := by
  unfold seq0; split_ifs <;> omega

lemma seq0_mid_left {k : ℕ} : seq0 k (12 * k - 2) = 4 * k - 1 := by
  unfold seq0; split_ifs <;> omega

lemma seq0_mid_right {k : ℕ} : seq0 k (16 * k - 3) = 4 * k - 1 := by
  unfold seq0; split_ifs <;> omega

lemma seq0_L3a_right {k p : ℕ} (hp1 : 12 * k - 1 ≤ p) (hp2 : p ≤ 14 * k - 5) (hpar : p % 2 = 1) :
    seq0 k p = 2 * p + 5 - 24 * k := by
  unfold seq0; split_ifs <;> omega

lemma seq0_L3b_right {k p : ℕ} (hp1 : 12 * k + 2 ≤ p) (hp2 : p ≤ 14 * k - 2) (hpar : p % 2 = 0) :
    seq0 k p = 2 * p + 1 - 24 * k := by
  unfold seq0; split_ifs <;> omega

lemma seq0_L2_right {k p : ℕ} (hk : 1 ≤ k) (hp1 : 14 * k - 1 ≤ p) (hp2 : p ≤ 16 * k - 4) :
    seq0 k p = 2 * p + 3 - 24 * k := by
  unfold seq0; split_ifs <;> omega

lemma seq0_one_left {k : ℕ} (hk : 1 ≤ k) : seq0 k (16 * k - 2) = 1 := by
  unfold seq0; split_ifs <;> omega

lemma seq0_one_right {k : ℕ} (hk : 1 ≤ k) : seq0 k (16 * k - 1) = 1 := by
  unfold seq0; split_ifs <;> omega

/-! ### Branch Characterization Lemmas for `leftPos0` and `rightPos0` -/

lemma leftPos0_even {k d : ℕ} (h : d % 2 = 0) : leftPos0 k d = 4 * k - d / 2 := by
  unfold leftPos0; split
  · rfl
  · contradiction

lemma rightPos0_even {k d : ℕ} (h : d % 2 = 0) : rightPos0 k d = 4 * k + d / 2 := by
  unfold rightPos0; split
  · rfl
  · contradiction

lemma leftPos0_one {k : ℕ} : leftPos0 k 1 = 16 * k - 2 := by
  unfold leftPos0
  split
  · next h => exact absurd h (by decide)
  · split
    · rfl
    · next h => exact absurd rfl h

lemma rightPos0_one {k : ℕ} : rightPos0 k 1 = 16 * k - 1 := by
  unfold rightPos0
  split
  · next h => exact absurd h (by decide)
  · split
    · rfl
    · next h => exact absurd rfl h

lemma leftPos0_mid {k : ℕ} : leftPos0 k (4 * k - 1) = 12 * k - 2 := by
  unfold leftPos0; split_ifs <;> omega

lemma rightPos0_mid {k : ℕ} : rightPos0 k (4 * k - 1) = 16 * k - 3 := by
  unfold rightPos0; split_ifs <;> omega

lemma leftPos0_bridge2 {k : ℕ} : leftPos0 k (8 * k - 3) = 6 * k := by
  unfold leftPos0; split_ifs <;> omega

lemma rightPos0_bridge2 {k : ℕ} : rightPos0 k (8 * k - 3) = 14 * k - 3 := by
  unfold rightPos0; split_ifs <;> omega

lemma leftPos0_bridge1 {k : ℕ} : leftPos0 k (8 * k - 1) = 2 * k := by
  unfold leftPos0; split_ifs <;> omega

lemma rightPos0_bridge1 {k : ℕ} : rightPos0 k (8 * k - 1) = 10 * k - 1 := by
  unfold rightPos0; split_ifs <;> omega

lemma leftPos0_L3a {k d : ℕ} (hd2 : d ≤ 4 * k - 3) (hmod : d % 4 = 3) :
    leftPos0 k d = 12 * k - 4 - (d - 3) / 2 := by
  unfold leftPos0; split_ifs <;> omega

lemma rightPos0_L3a {k d : ℕ} (hd2 : d ≤ 4 * k - 3) (hmod : d % 4 = 3) :
    rightPos0 k d = 12 * k - 1 + (d - 3) / 2 := by
  unfold rightPos0; split_ifs <;> omega

lemma leftPos0_L3b {k d : ℕ} (hd1 : 5 ≤ d) (hd2 : d ≤ 4 * k - 3) (hmod : d % 4 = 1) :
    leftPos0 k d = 12 * k - 3 - (d - 5) / 2 := by
  unfold leftPos0; split_ifs <;> omega

lemma rightPos0_L3b {k d : ℕ} (hd1 : 5 ≤ d) (hd2 : d ≤ 4 * k - 3) (hmod : d % 4 = 1) :
    rightPos0 k d = 12 * k + 2 + (d - 5) / 2 := by
  unfold rightPos0; split_ifs <;> omega

lemma leftPos0_L2 {k d : ℕ} (hd1 : 4 * k + 1 ≤ d) (hd2 : d ≤ 8 * k - 5) (hodd : d % 2 = 1) :
    leftPos0 k d = 8 * k + (8 * k - 3 - d) / 2 := by
  unfold leftPos0; split_ifs <;> omega

lemma rightPos0_L2 {k d : ℕ} (hd1 : 4 * k + 1 ≤ d) (hd2 : d ≤ 8 * k - 5) (hodd : d % 2 = 1) :
    rightPos0 k d = 16 * k - 3 - (8 * k - 3 - d) / 2 := by
  unfold rightPos0; split_ifs <;> omega

/-! ### Hook, Range, Forward Soundness, and Backward Inversion -/

/-- `seq0 k` vanishes precisely at the three hook positions `4 * k`, `8 * k`, `12 * k`. -/
theorem seq0_eq_zero_iff {k p : ℕ} (hk : 1 ≤ k) :
    seq0 k p = 0 ↔ p = 4 * k ∨ p = 8 * k ∨ p = 12 * k := by
  by_cases h : p = 4 * k ∨ p = 8 * k ∨ p = 12 * k
  · constructor
    · intro _
      exact h
    · intro _
      unfold seq0
      split
      · rfl
      · contradiction
  · suffices hne : seq0 k p ≠ 0 from ⟨fun h0 => absurd h0 hne, fun hp => absurd hp h⟩
    unfold seq0
    split_ifs <;> omega

/-- Every entry of `seq0 k` for `p ≥ 1` lies in `[0, 8 * k - 1] \ {4 * k}`. -/
theorem seq0_le_and_ne {k p : ℕ} (hk : 1 ≤ k) (hp1 : 1 ≤ p) :
    seq0 k p ≤ 8 * k - 1 ∧ seq0 k p ≠ 4 * k := by
  unfold seq0
  split_ifs <;> omega

/-- Forward soundness: for every valid difference `d ∈ [1, 8 * k - 1] \ {4 * k}`,
`(leftPos0 k d, rightPos0 k d)` is a valid ordered pair in `[1, 16 * k - 1]` with
difference `d` on which `seq0 k` evaluates to `d`. -/
theorem seq0_forward {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd2 : d ≤ 8 * k - 1)
    (hdm : d ≠ 4 * k) :
    1 ≤ leftPos0 k d ∧ leftPos0 k d < rightPos0 k d ∧ rightPos0 k d ≤ 16 * k - 1 ∧
    rightPos0 k d - leftPos0 k d = d ∧
    seq0 k (leftPos0 k d) = d ∧ seq0 k (rightPos0 k d) = d := by
  unfold leftPos0 rightPos0
  split_ifs with h_even h_one h_mid h_b2 h_b1 h_low h_mod3
  · refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rw [seq0_L1_left] <;> omega
    · rw [seq0_L1_right] <;> omega
  · subst h_one
    exact ⟨by omega, by omega, by omega, by omega, seq0_one_left hk, seq0_one_right hk⟩
  · subst h_mid
    exact ⟨by omega, by omega, by omega, by omega, seq0_mid_left, seq0_mid_right⟩
  · subst h_b2
    exact ⟨by omega, by omega, by omega, by omega, seq0_bridge2_left, seq0_bridge2_right⟩
  · subst h_b1
    exact ⟨by omega, by omega, by omega, by omega, seq0_bridge1_left, seq0_bridge1_right⟩
  · refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rw [seq0_L3a_left] <;> omega
    · rw [seq0_L3a_right] <;> omega
  · refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rw [seq0_L3b_left] <;> omega
    · rw [seq0_L3b_right] <;> omega
  · refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rw [seq0_L2_left] <;> omega
    · rw [seq0_L2_right hk] <;> omega

/-- Backward inversion: every non-hook position `p ≤ 16 * k - 1` is either the left or
right endpoint of its assigned value `seq0 k p`. -/
theorem seq0_backward {k p : ℕ} (hk : 1 ≤ k) (hp2 : p ≤ 16 * k - 1) (hnz : seq0 k p ≠ 0) :
    p = leftPos0 k (seq0 k p) ∨ p = rightPos0 k (seq0 k p) := by
  have hnh4 : p ≠ 4 * k := fun h => hnz ((seq0_eq_zero_iff hk).2 (Or.inl h))
  have hnh8 : p ≠ 8 * k := fun h => hnz ((seq0_eq_zero_iff hk).2 (Or.inr (Or.inl h)))
  have hnh12 : p ≠ 12 * k := fun h => hnz ((seq0_eq_zero_iff hk).2 (Or.inr (Or.inr h)))
  by_cases hA : p < 8 * k
  · by_cases h1 : p < 4 * k
    · by_cases hb : p = 2 * k
      · subst hb; exact Or.inl (by rw [seq0_bridge1_left, leftPos0_bridge1])
      · left; rw [seq0_L1_left h1 hb, leftPos0_even (by omega)]; omega
    · by_cases hb : p = 6 * k
      · subst hb; exact Or.inl (by rw [seq0_bridge2_left, leftPos0_bridge2])
      · right; rw [seq0_L1_right (by omega) hA hb, rightPos0_even (by omega)]; omega
  · by_cases hB : p ≤ 12 * k - 2
    · by_cases h1 : p ≤ 10 * k - 2
      · left; rw [seq0_L2_left (by omega) h1, leftPos0_L2 (by omega) (by omega) (by omega)]; omega
      · by_cases h2 : p = 10 * k - 1
        · subst h2; exact Or.inr (by rw [seq0_bridge1_right, rightPos0_bridge1])
        · by_cases h3 : p = 12 * k - 2
          · subst h3; exact Or.inl (by rw [seq0_mid_left, leftPos0_mid])
          · by_cases hpar : p % 2 = 0
            · left; rw [seq0_L3a_left (by omega) (by omega) hpar,
                leftPos0_L3a (by omega) (by omega)]; omega
            · left; rw [seq0_L3b_left (by omega) (by omega) (by omega),
                leftPos0_L3b (by omega) (by omega) (by omega)]; omega
    · by_cases hC : p ≤ 14 * k - 2
      · by_cases hb : p = 14 * k - 3
        · subst hb; exact Or.inr (by rw [seq0_bridge2_right, rightPos0_bridge2])
        · by_cases hpar : p % 2 = 1
          · right; rw [seq0_L3a_right (by omega) (by omega) hpar,
              rightPos0_L3a (by omega) (by omega)]; omega
          · right; rw [seq0_L3b_right (by omega) hC (by omega),
              rightPos0_L3b (by omega) (by omega) (by omega)]; omega
      · by_cases h1 : p ≤ 16 * k - 4
        · right; rw [seq0_L2_right hk (by omega) h1,
            rightPos0_L2 (by omega) (by omega) (by omega)]; omega
        · by_cases h2 : p = 16 * k - 3
          · subst h2; exact Or.inr (by rw [seq0_mid_right, rightPos0_mid])
          · have h3 : p = 16 * k - 2 ∨ p = 16 * k - 1 := by omega
            rcases h3 with rfl | rfl
            · exact Or.inl (by rw [seq0_one_left hk, leftPos0_one])
            · exact Or.inr (by rw [seq0_one_right hk, rightPos0_one])

/-! ### Main Existence Theorems for `m ≡ 0 (mod 4)` -/

/-- For every `k ≥ 1`, `seq0 k` is an order-`(8 * k - 1)` `(4 * k)`-near Skolem sequence with
three hooks at `(4 * k, 8 * k, 12 * k)`. -/
theorem isThreeHookNearSkolem_seq0 (k : ℕ) (hk : 1 ≤ k) :
    IsThreeHookNearSkolem (4 * k) (seq0 k) := by
  apply IsThreeHookNearSkolem.of_roundtrip (leftPos := leftPos0 k) (rightPos := rightPos0 k)
  · intro p _hp1 _hp2
    rw [seq0_eq_zero_iff hk]
    have h8 : 2 * (4 * k) = 8 * k := by omega
    have h12 : 3 * (4 * k) = 12 * k := by omega
    rw [h8, h12]
  · intro p hp1 _hp2
    have h := seq0_le_and_ne hk hp1
    omega
  · intro d hd1 hd2 hdm
    have hf := seq0_forward hk hd1 (by omega : d ≤ 8 * k - 1) hdm
    exact ⟨hf.1, hf.2.1, by omega, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  · intro p _hp1 hp2 hnz
    exact seq0_backward hk (by omega : p ≤ 16 * k - 1) hnz

/-- For every `k ≥ 1`, the explicit pair set `pairSetOf (4 * k) (leftPos0 k) (rightPos0 k)`
forms a valid three-hook near-Skolem pair partition for `m = 4 * k`. -/
theorem isPairPartition_pairSet0 (k : ℕ) (hk : 1 ≤ k) :
    IsPairPartition (4 * k) (pairSetOf (4 * k) (leftPos0 k) (rightPos0 k)) := by
  apply isPairPartition_of_roundtrip (by omega : 1 ≤ 4 * k) (seq := seq0 k)
  · intro p _hp1 _hp2
    rw [seq0_eq_zero_iff hk]
    have h8 : 2 * (4 * k) = 8 * k := by omega
    have h12 : 3 * (4 * k) = 12 * k := by omega
    rw [h8, h12]
  · intro p hp1 _hp2
    have h := seq0_le_and_ne hk hp1
    omega
  · intro d hd1 hd2 hdm
    have hf := seq0_forward hk hd1 (by omega : d ≤ 8 * k - 1) hdm
    exact ⟨hf.1, hf.2.1, by omega, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  · intro p _hp1 hp2 hnz
    exact seq0_backward hk (by omega : p ≤ 16 * k - 1) hnz

/-- Main theorem: for every integer `m ≥ 4` with `m % 4 = 0`, there exists an order-`(2 * m - 1)`
`m`-near Skolem sequence with three hooks at `(m, 2 * m, 3 * m)`. -/
theorem exists_threeHookNearSkolem_mod_four_zero (m : ℕ) (hm : 4 ≤ m) (hmod : m % 4 = 0) :
    ∃ seq : ℕ → ℕ, IsThreeHookNearSkolem m seq := by
  have hk : 1 ≤ m / 4 := by omega
  have hmk : m = 4 * (m / 4) := by omega
  rw [hmk]
  exact ⟨seq0 (m / 4), isThreeHookNearSkolem_seq0 (m / 4) hk⟩

/-- Pair-partition corollary: for every integer `m ≥ 4` with `m % 4 = 0`, there exists a
`Finset (ℕ × ℕ)` of cardinality `2 * m - 2` whose pairs are pairwise disjoint, cover
`Finset.Icc 1 (4 * m - 1) \ {m, 2 * m, 3 * m}`, and realize all differences in
`Finset.Icc 1 (2 * m - 1) \ {m}`. -/
theorem exists_pairPartition_mod_four_zero (m : ℕ) (hm : 4 ≤ m) (hmod : m % 4 = 0) :
    ∃ P : Finset (ℕ × ℕ), IsPairPartition m P := by
  have hk : 1 ≤ m / 4 := by omega
  have hmk : m = 4 * (m / 4) := by omega
  rw [hmk]
  exact ⟨pairSetOf (4 * (m / 4)) (leftPos0 (m / 4)) (rightPos0 (m / 4)),
    isPairPartition_pairSet0 (m / 4) hk⟩

end Frontier.NearSkolem

end
