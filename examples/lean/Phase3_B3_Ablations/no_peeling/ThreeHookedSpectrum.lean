module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Complete Existence Spectrum of Three-Hooked `m`-Near Skolem Sequences

This file formalizes the complete existence spectrum for order-`(2m - 1)` `m`-near Skolem
sequences with three hooks at positions `(m, 2m, 3m)` (Problem #29, Silvesan–Shalaby,
*Des. Codes Cryptogr.* 2012):

* `Frontier.NearSkolem.exists_threeHookedNearSkolem_of_four_le`: for every `m ≥ 4`, an
  order-`(2m - 1)` `m`-near Skolem sequence with three hooks at `(m, 2m, 3m)` exists.
* `Frontier.NearSkolem.exists_threeHookedNearSkolem_iff`: for every `m ≥ 2`, such a
  sequence exists if and only if `m ≥ 4`.
-/

@[expose] public section

namespace Frontier.NearSkolem

/-- Available positions `{1, ..., 4m - 1} \ {m, 2m, 3m}` for an order-`(2m - 1)` `m`-near Skolem
sequence with three hooks at `(m, 2m, 3m)`. -/
def nearSkolemPositions (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (4 * m - 1)) \ {m, 2 * m, 3 * m}

/-- Target differences `{1, ..., 2m - 1} \ {m}` for an order-`(2m - 1)` `m`-near Skolem sequence. -/
def nearSkolemDiffs (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * m - 1)) \ {m}

/-- A pair list `P : List (ℕ × ℕ)` realizes an order-`(2m - 1)` `m`-near Skolem sequence with
three hooks at `(m, 2m, 3m)` iff every pair `(a, b) ∈ P` satisfies `a < b`, its flattened
endpoints are duplicate-free and equal `nearSkolemPositions m`, and its differences `b - a`
are duplicate-free and equal `nearSkolemDiffs m`. -/
def IsThreeHookedNearSkolem (m : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ P, p.1 < p.2) ∧
  (P.flatMap fun p => [p.1, p.2]).Nodup ∧
  (P.flatMap fun p => [p.1, p.2]).toFinset = nearSkolemPositions m ∧
  (P.map fun p => p.2 - p.1).Nodup ∧
  (P.map fun p => p.2 - p.1).toFinset = nearSkolemDiffs m

/-- Existence of an order-`(2m - 1)` `m`-near Skolem sequence with three hooks at `(m, 2m, 3m)`. -/
def ExistsThreeHookedNearSkolem (m : ℕ) : Prop :=
  ∃ P : List (ℕ × ℕ), IsThreeHookedNearSkolem m P

/-! ### Cardinality and Pigeonhole Surjectivity Engine -/

lemma card_nearSkolemPositions {m : ℕ} (hm : 1 ≤ m) :
    (nearSkolemPositions m).card = 4 * m - 4 := by
  unfold nearSkolemPositions
  have hsub : ({m, 2 * m, 3 * m} : Finset ℕ) ⊆ Finset.Icc 1 (4 * m - 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    rcases hx with rfl | rfl | rfl <;> omega
  have h1 : m ∉ ({2 * m, 3 * m} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have h2 : 2 * m ∉ ({3 * m} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hcard3 : ({m, 2 * m, 3 * m} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, hcard3]
  omega

lemma card_nearSkolemDiffs {m : ℕ} (hm : 1 ≤ m) :
    (nearSkolemDiffs m).card = 2 * m - 2 := by
  unfold nearSkolemDiffs
  have hsub : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2 * m - 1) := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Finset.card_singleton]
  omega

lemma length_flatMap_pair (P : List (ℕ × ℕ)) :
    (P.flatMap fun p => [p.1, p.2]).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup,
    List.toFinset_coe, Multiset.coe_card]
  exact h

/-- Pigeonhole surjectivity engine: to certify `IsThreeHookedNearSkolem m P` for `1 ≤ m`,
it suffices to check `P.length = 2 * m - 2` and surjectivity onto `nearSkolemPositions m`
and `nearSkolemDiffs m`. -/
theorem IsThreeHookedNearSkolem.of_length_and_surj {m : ℕ} (hm : 1 ≤ m) (P : List (ℕ × ℕ))
    (hlen : P.length = 2 * m - 2)
    (hpos : ∀ x ∈ nearSkolemPositions m, ∃ p ∈ P, p.1 = x ∨ p.2 = x)
    (hdiff : ∀ d ∈ nearSkolemDiffs m, ∃ p ∈ P, p.2 - p.1 = d) :
    IsThreeHookedNearSkolem m P := by
  set E : List ℕ := P.flatMap fun p => [p.1, p.2]
  set D : List ℕ := P.map fun p => p.2 - p.1
  have hElen : E.length = 4 * m - 4 := by
    rw [length_flatMap_pair, hlen]
    omega
  have hDlen : D.length = 2 * m - 2 := by
    simp only [D, List.length_map, hlen]
  have hEsub : nearSkolemPositions m ⊆ E.toFinset := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hpos x hx
    rw [List.mem_toFinset]
    refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
    rcases hpx with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hEeq : E.toFinset = nearSkolemPositions m := by
    symm
    apply Finset.eq_of_subset_of_card_le hEsub
    calc
      E.toFinset.card ≤ E.length := List.toFinset_card_le E
      _ = 4 * m - 4 := hElen
      _ = (nearSkolemPositions m).card := (card_nearSkolemPositions hm).symm
  have hEnodup : E.Nodup := by
    apply nodup_of_toFinset_card_eq
    rw [hEeq, card_nearSkolemPositions hm, hElen]
  have hDsub : nearSkolemDiffs m ⊆ D.toFinset := by
    intro d hd
    obtain ⟨p, hp, hpd⟩ := hdiff d hd
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨p, hp, hpd⟩
  have hDeq : D.toFinset = nearSkolemDiffs m := by
    symm
    apply Finset.eq_of_subset_of_card_le hDsub
    calc
      D.toFinset.card ≤ D.length := List.toFinset_card_le D
      _ = 2 * m - 2 := hDlen
      _ = (nearSkolemDiffs m).card := (card_nearSkolemDiffs hm).symm
  have hDnodup : D.Nodup := by
    apply nodup_of_toFinset_card_eq
    rw [hDeq, card_nearSkolemDiffs hm, hDlen]
  have hlt : ∀ p ∈ P, p.1 < p.2 := by
    intro p hp
    have hmem : p.2 - p.1 ∈ nearSkolemDiffs m := by
      rw [← hDeq, List.mem_toFinset]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    simp only [nearSkolemDiffs, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hmem
    omega
  exact ⟨hlt, hEnodup, hEeq, hDnodup, hDeq⟩

/-! ### Computational Checker for Small Base Cases -/

def checkPos (m : ℕ) (P : List (ℕ × ℕ)) : Bool :=
  (List.range' 1 (4 * m - 1)).all fun x =>
    x == m || x == 2 * m || x == 3 * m || P.any fun p => p.1 == x || p.2 == x

def checkDiff (m : ℕ) (P : List (ℕ × ℕ)) : Bool :=
  (List.range' 1 (2 * m - 1)).all fun d =>
    d == m || P.any fun p => p.2 - p.1 == d

lemma of_checkPos {m : ℕ} {P : List (ℕ × ℕ)} (h : checkPos m P = true) :
    ∀ x ∈ nearSkolemPositions m, ∃ p ∈ P, p.1 = x ∨ p.2 = x := by
  intro x hx
  simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hx
  have hmem : x ∈ List.range' 1 (4 * m - 1) := by
    rw [List.mem_range'_1]
    omega
  have hall := List.all_eq_true.mp h x hmem
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hall
  rcases hall with ((h1 | h2) | h3) | h4
  · omega
  · omega
  · omega
  · exact h4

lemma of_checkDiff {m : ℕ} {P : List (ℕ × ℕ)} (h : checkDiff m P = true) :
    ∀ d ∈ nearSkolemDiffs m, ∃ p ∈ P, p.2 - p.1 = d := by
  intro d hd
  simp only [nearSkolemDiffs, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hd
  have hmem : d ∈ List.range' 1 (2 * m - 1) := by
    rw [List.mem_range'_1]
    omega
  have hall := List.all_eq_true.mp h d hmem
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hall
  rcases hall with h1 | h2
  · omega
  · exact h2

lemma IsThreeHookedNearSkolem.of_checks {m : ℕ} (hm : 1 ≤ m) (P : List (ℕ × ℕ))
    (hlen : P.length = 2 * m - 2)
    (hpos : checkPos m P = true)
    (hdiff : checkDiff m P = true) :
    IsThreeHookedNearSkolem m P :=
  IsThreeHookedNearSkolem.of_length_and_surj hm P hlen (of_checkPos hpos) (of_checkDiff hdiff)

/-! ### Signed-Offset Peeling Core Engine -/

/-- Translate a list of signed offset pairs around center `c` into natural-number pairs. -/
def shiftPairs (c : ℕ) (L : List (ℤ × ℤ)) : List (ℕ × ℕ) :=
  L.map fun p => (((c : ℤ) + p.1).toNat, ((c : ℤ) + p.2).toNat)

lemma length_shiftPairs (c : ℕ) (L : List (ℤ × ℤ)) :
    (shiftPairs c L).length = L.length := by
  simp only [shiftPairs, List.length_map]

lemma shiftPairs_pos {c x : ℕ} {L : List (ℤ × ℤ)} {p : ℤ × ℤ}
    (hp : p ∈ L)
    (hx : p.1 = (x : ℤ) - (c : ℤ) ∨ p.2 = (x : ℤ) - (c : ℤ)) :
    ∃ q ∈ shiftPairs c L, q.1 = x ∨ q.2 = x := by
  refine ⟨(((c : ℤ) + p.1).toNat, ((c : ℤ) + p.2).toNat),
    List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
  rcases hx with h1 | h2
  · left
    have hEq : (c : ℤ) + p.1 = (x : ℤ) := by omega
    rw [hEq, Int.toNat_natCast]
  · right
    have hEq : (c : ℤ) + p.2 = (x : ℤ) := by omega
    rw [hEq, Int.toNat_natCast]

lemma shiftPairs_diff {c d : ℕ} {L : List (ℤ × ℤ)} {p : ℤ × ℤ}
    (hp : p ∈ L) (hlo : -(c : ℤ) ≤ p.1) (hd : p.2 - p.1 = (d : ℤ)) :
    ∃ q ∈ shiftPairs c L, q.2 - q.1 = d := by
  refine ⟨(((c : ℤ) + p.1).toNat, ((c : ℤ) + p.2).toNat),
    List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
  have h1 : (((c : ℤ) + p.1).toNat : ℤ) = (c : ℤ) + p.1 := Int.toNat_of_nonneg (by omega)
  have h2 : (((c : ℤ) + p.2).toNat : ℤ) = (c : ℤ) + p.2 := Int.toNat_of_nonneg (by omega)
  omega

/-- Structurally recursive stride-2 peeling core (`k = q + 2`). -/
def coreC0Step : ℕ → List (ℤ × ℤ)
  | 0 => [(-4, -1), (-3, 2)]
  | q + 1 =>
    let m : ℤ := (q : ℤ) + 2
    [(-(2 * m + 1), 2 * m), (-(2 * m + 2), 2 * m - 3)] ++ coreC0Step q

/-- Stride-2 peeling core around `3m` for `m = 4k` (`k ≥ 2`). -/
def coreC0 (k : ℕ) : List (ℤ × ℤ) :=
  coreC0Step (k - 2)

lemma coreC0Step_spec (q : ℕ) :
    (coreC0Step q).length = 2 * (q + 2) - 2 ∧
    (∀ p ∈ coreC0Step q, -(2 * ((q + 2 : ℕ) : ℤ)) ≤ p.1 ∧ p.1 < p.2) ∧
    (∀ x : ℤ, -(2 * ((q + 2 : ℕ) : ℤ)) ≤ x → x ≤ -1 → x ≠ -2 →
      ∃ p ∈ coreC0Step q, p.1 = x ∨ p.2 = x) ∧
    (∀ x : ℤ, 1 ≤ x → x ≤ 2 * ((q + 2 : ℕ) : ℤ) - 2 → x ≠ 2 * ((q + 2 : ℕ) : ℤ) - 3 →
      ∃ p ∈ coreC0Step q, p.1 = x ∨ p.2 = x) ∧
    (∀ d : ℤ, 3 ≤ d → d ≤ 4 * ((q + 2 : ℕ) : ℤ) - 3 → d % 2 = 1 →
      ∃ p ∈ coreC0Step q, p.2 - p.1 = d) := by
  induction q with
  | zero =>
    rw [coreC0Step]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega
    · intro x h1 h2 h3
      by_cases hx1 : x = -4
      · exact ⟨(-4, -1), List.mem_cons_self, Or.inl hx1.symm⟩
      · by_cases hx2 : x = -1
        · exact ⟨(-4, -1), List.mem_cons_self, Or.inr hx2.symm⟩
        · exact ⟨(-3, 2), List.mem_cons_of_mem _ List.mem_cons_self, Or.inl (by omega)⟩
    · intro x h1 h2 h3
      exact ⟨(-3, 2), List.mem_cons_of_mem _ List.mem_cons_self, Or.inr (by omega)⟩
    · intro d h1 h2 h3
      by_cases hd1 : d = 3
      · exact ⟨(-4, -1), List.mem_cons_self, by omega⟩
      · exact ⟨(-3, 2), List.mem_cons_of_mem _ List.mem_cons_self, by omega⟩
  | succ q ih =>
    obtain ⟨ih_len, ih_bnd, ih_neg, ih_pos, ih_diff⟩ := ih
    rw [coreC0Step]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, ih_len]
      omega
    · intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl) | hp
      · omega
      · omega
      · have hpb := ih_bnd p hp
        omega
    · intro x h1 h2 h3
      by_cases hx1 : x = -(2 * ((q : ℤ) + 2) + 1)
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, Or.inl hx1.symm⟩
      · by_cases hx2 : x = -(2 * ((q : ℤ) + 2) + 2)
        · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
            Or.inl hx2.symm⟩
        · obtain ⟨p, hp, hpx⟩ := ih_neg x (by omega) h2 h3
          exact ⟨p, List.mem_append_right _ hp, hpx⟩
    · intro x h1 h2 h3
      by_cases hx1 : x = 2 * ((q : ℤ) + 2)
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, Or.inr hx1.symm⟩
      · by_cases hx2 : x = 2 * ((q : ℤ) + 2) - 3
        · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
            Or.inr hx2.symm⟩
        · obtain ⟨p, hp, hpx⟩ := ih_pos x h1 (by omega) (by omega)
          exact ⟨p, List.mem_append_right _ hp, hpx⟩
    · intro d h1 h2 h3
      by_cases hd1 : d = 4 * ((q : ℤ) + 2) + 1
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, by omega⟩
      · by_cases hd2 : d = 4 * ((q : ℤ) + 2) - 1
        · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), by omega⟩
        · obtain ⟨p, hp, hpd⟩ := ih_diff d h1 (by omega) h3
          exact ⟨p, List.mem_append_right _ hp, hpd⟩

theorem coreC0_spec (k : ℕ) (hk : 2 ≤ k) :
    (coreC0 k).length = 2 * k - 2 ∧
    (∀ p ∈ coreC0 k, -(2 * (k : ℤ)) ≤ p.1 ∧ p.1 < p.2) ∧
    (∀ x : ℤ, -(2 * (k : ℤ)) ≤ x → x ≤ -1 → x ≠ -2 →
      ∃ p ∈ coreC0 k, p.1 = x ∨ p.2 = x) ∧
    (∀ x : ℤ, 1 ≤ x → x ≤ 2 * (k : ℤ) - 2 → x ≠ 2 * (k : ℤ) - 3 →
      ∃ p ∈ coreC0 k, p.1 = x ∨ p.2 = x) ∧
    (∀ d : ℤ, 3 ≤ d → d ≤ 4 * (k : ℤ) - 3 → d % 2 = 1 →
      ∃ p ∈ coreC0 k, p.2 - p.1 = d) := by
  unfold coreC0
  have hspec := coreC0Step_spec (k - 2)
  have hEq : k - 2 + 2 = k := by omega
  rwa [hEq] at hspec

/-- Structurally recursive stride-4 peeling core (`M = b + 4 * q`, `b ∈ {5, 7}`). -/
def coreQStep (b : ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => if b = 5 then [(-2, 1), (-3, 2), (-1, 6)]
         else [(-2, 1), (-1, 4), (-5, 2), (-6, 3), (-3, 8)]
  | q + 1 =>
    let m : ℤ := (b : ℤ) + 4 * (q : ℤ)
    [(-m, m + 5), (-(m + 3), m), (-(m + 2), m - 1), (-(m + 1), m - 2)] ++ coreQStep b q

/-- Stride-4 peeling core around `3m` for `m = 4k + 2` (`M = 2k + 1 ≥ 5`, odd). -/
def coreQ (M : ℕ) : List (ℤ × ℤ) :=
  if (M - 5) % 4 = 0 then coreQStep 5 ((M - 5) / 4)
  else coreQStep 7 ((M - 7) / 4)

lemma coreQStep_spec (b q : ℕ) (hb : b = 5 ∨ b = 7) :
    (coreQStep b q).length = (b + 4 * q) - 2 ∧
    (∀ p ∈ coreQStep b q, -(((b + 4 * q : ℕ) : ℤ) - 1) ≤ p.1 ∧ p.1 < p.2) ∧
    (∀ x : ℤ, -(((b + 4 * q : ℕ) : ℤ) - 1) ≤ x → x ≤ -1 → x ≠ -4 →
      ∃ p ∈ coreQStep b q, p.1 = x ∨ p.2 = x) ∧
    (∀ x : ℤ, 1 ≤ x → x ≤ ((b + 4 * q : ℕ) : ℤ) + 1 →
      x ≠ ((b + 4 * q : ℕ) : ℤ) - 2 → x ≠ ((b + 4 * q : ℕ) : ℤ) - 1 →
      x ≠ ((b + 4 * q : ℕ) : ℤ) →
      ∃ p ∈ coreQStep b q, p.1 = x ∨ p.2 = x) ∧
    (∀ d : ℤ, 3 ≤ d → d ≤ 2 * ((b + 4 * q : ℕ) : ℤ) - 3 → d % 2 = 1 →
      ∃ p ∈ coreQStep b q, p.2 - p.1 = d) := by
  induction q with
  | zero =>
    rcases hb with rfl | rfl
    · rw [coreQStep, ite_eq_left rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> omega
      · intro x h1 h2 h3
        by_cases hx1 : x = -2
        · exact ⟨(-2, 1), List.mem_cons_self, Or.inl hx1.symm⟩
        · by_cases hx2 : x = -3
          · exact ⟨(-3, 2), List.mem_cons_of_mem _ List.mem_cons_self, Or.inl hx2.symm⟩
          · exact ⟨(-1, 6), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
              Or.inl (by omega)⟩
      · intro x h1 h2 h3 h4 h5
        by_cases hx1 : x = 1
        · exact ⟨(-2, 1), List.mem_cons_self, Or.inr hx1.symm⟩
        · by_cases hx2 : x = 2
          · exact ⟨(-3, 2), List.mem_cons_of_mem _ List.mem_cons_self, Or.inr hx2.symm⟩
          · exact ⟨(-1, 6), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
              Or.inr (by omega)⟩
      · intro d h1 h2 h3
        by_cases hd1 : d = 3
        · exact ⟨(-2, 1), List.mem_cons_self, by omega⟩
        · by_cases hd2 : d = 5
          · exact ⟨(-3, 2), List.mem_cons_of_mem _ List.mem_cons_self, by omega⟩
          · exact ⟨(-1, 6), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
              by omega⟩
    · rw [coreQStep, ite_eq_right (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
      · intro x h1 h2 h3
        by_cases hx1 : x = -2
        · exact ⟨(-2, 1), List.mem_cons_self, Or.inl hx1.symm⟩
        · by_cases hx2 : x = -1
          · exact ⟨(-1, 4), List.mem_cons_of_mem _ List.mem_cons_self, Or.inl hx2.symm⟩
          · by_cases hx3 : x = -5
            · exact ⟨(-5, 2), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                Or.inl hx3.symm⟩
            · by_cases hx4 : x = -6
              · exact ⟨(-6, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inl hx4.symm⟩
              · exact ⟨(-3, 8), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                  Or.inl (by omega)⟩
      · intro x h1 h2 h3 h4 h5
        by_cases hx1 : x = 1
        · exact ⟨(-2, 1), List.mem_cons_self, Or.inr hx1.symm⟩
        · by_cases hx2 : x = 4
          · exact ⟨(-1, 4), List.mem_cons_of_mem _ List.mem_cons_self, Or.inr hx2.symm⟩
          · by_cases hx3 : x = 2
            · exact ⟨(-5, 2), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                Or.inr hx3.symm⟩
            · by_cases hx4 : x = 3
              · exact ⟨(-6, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inr hx4.symm⟩
              · exact ⟨(-3, 8), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                  Or.inr (by omega)⟩
      · intro d h1 h2 h3
        by_cases hd1 : d = 3
        · exact ⟨(-2, 1), List.mem_cons_self, by omega⟩
        · by_cases hd2 : d = 5
          · exact ⟨(-1, 4), List.mem_cons_of_mem _ List.mem_cons_self, by omega⟩
          · by_cases hd3 : d = 7
            · exact ⟨(-5, 2), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                by omega⟩
            · by_cases hd4 : d = 9
              · exact ⟨(-6, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), by omega⟩
              · exact ⟨(-3, 8), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                  by omega⟩
  | succ q ih =>
    have hb5 : 5 ≤ b := by
      rcases hb with rfl | rfl <;> omega
    obtain ⟨ih_len, ih_bnd, ih_neg, ih_pos, ih_diff⟩ := ih
    rw [coreQStep]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, ih_len]
      omega
    · intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl) | hp
      · omega
      · omega
      · omega
      · omega
      · have hpb := ih_bnd p hp
        omega
    · intro x h1 h2 h3
      by_cases hx1 : x = -((b : ℤ) + 4 * (q : ℤ))
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, Or.inl hx1.symm⟩
      · by_cases hx2 : x = -(((b : ℤ) + 4 * (q : ℤ)) + 3)
        · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
            Or.inl hx2.symm⟩
        · by_cases hx3 : x = -(((b : ℤ) + 4 * (q : ℤ)) + 2)
          · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inl hx3.symm⟩
          · by_cases hx4 : x = -(((b : ℤ) + 4 * (q : ℤ)) + 1)
            · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                Or.inl hx4.symm⟩
            · obtain ⟨p, hp, hpx⟩ := ih_neg x (by omega) h2 h3
              exact ⟨p, List.mem_append_right _ hp, hpx⟩
    · intro x h1 h2 h3 h4 h5
      by_cases hx1 : x = ((b : ℤ) + 4 * (q : ℤ)) + 5
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, Or.inr hx1.symm⟩
      · by_cases hx2 : x = (b : ℤ) + 4 * (q : ℤ)
        · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
            Or.inr hx2.symm⟩
        · by_cases hx3 : x = ((b : ℤ) + 4 * (q : ℤ)) - 1
          · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inr hx3.symm⟩
          · by_cases hx4 : x = ((b : ℤ) + 4 * (q : ℤ)) - 2
            · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                Or.inr hx4.symm⟩
            · obtain ⟨p, hp, hpx⟩ := ih_pos x h1 (by omega) (by omega) (by omega) (by omega)
              exact ⟨p, List.mem_append_right _ hp, hpx⟩
    · intro d h1 h2 h3
      by_cases hd1 : d = 2 * ((b : ℤ) + 4 * (q : ℤ)) + 5
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, by omega⟩
      · by_cases hd2 : d = 2 * ((b : ℤ) + 4 * (q : ℤ)) + 3
        · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), by omega⟩
        · by_cases hd3 : d = 2 * ((b : ℤ) + 4 * (q : ℤ)) + 1
          · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)), by omega⟩
          · by_cases hd4 : d = 2 * ((b : ℤ) + 4 * (q : ℤ)) - 1
            · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), by omega⟩
            · obtain ⟨p, hp, hpd⟩ := ih_diff d h1 (by omega) h3
              exact ⟨p, List.mem_append_right _ hp, hpd⟩

theorem coreQ_spec (M : ℕ) (hM : 5 ≤ M) (hodd : M % 2 = 1) :
    (coreQ M).length = M - 2 ∧
    (∀ p ∈ coreQ M, -((M : ℤ) - 1) ≤ p.1 ∧ p.1 < p.2) ∧
    (∀ x : ℤ, -((M : ℤ) - 1) ≤ x → x ≤ -1 → x ≠ -4 →
      ∃ p ∈ coreQ M, p.1 = x ∨ p.2 = x) ∧
    (∀ x : ℤ, 1 ≤ x → x ≤ (M : ℤ) + 1 →
      x ≠ (M : ℤ) - 2 → x ≠ (M : ℤ) - 1 → x ≠ (M : ℤ) →
      ∃ p ∈ coreQ M, p.1 = x ∨ p.2 = x) ∧
    (∀ d : ℤ, 3 ≤ d → d ≤ 2 * (M : ℤ) - 3 → d % 2 = 1 →
      ∃ p ∈ coreQ M, p.2 - p.1 = d) := by
  unfold coreQ
  by_cases h : (M - 5) % 4 = 0
  · rw [ite_eq_left h]
    have hspec := coreQStep_spec 5 ((M - 5) / 4) (Or.inl rfl)
    have hEq : 5 + 4 * ((M - 5) / 4) = M := by omega
    rwa [hEq] at hspec
  · rw [ite_eq_right h]
    have hspec := coreQStep_spec 7 ((M - 7) / 4) (Or.inr rfl)
    have hEq : 7 + 4 * ((M - 7) / 4) = M := by omega
    rwa [hEq] at hspec

/-- Structurally recursive stride-3 peeling core (`L = b + 3 * q`, `b ∈ {6, 7, 8}`). -/
def coreSStep (b : ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => if b = 6 then [(-2, 1), (-1, 4), (-5, 2), (-6, 3), (-4, 7)]
         else if b = 7 then [(-1, 2), (-4, 1), (-2, 5), (-6, 3), (-7, 4), (-5, 8)]
         else [(-2, 1), (-1, 4), (-4, 3), (-7, 2), (-5, 6), (-8, 5), (-6, 9)]
  | q + 1 =>
    let m : ℤ := (b : ℤ) + 3 * (q : ℤ)
    [(-(m + 1), m + 4), (-(m + 3), m), (-(m + 2), m - 1)] ++ coreSStep b q

/-- Stride-3 peeling core around `3m` for `m = 4k + 3` (`L = 2k + 1 ≥ 7`). -/
def coreS (L : ℕ) : List (ℤ × ℤ) :=
  if (L - 6) % 3 = 0 then coreSStep 6 ((L - 6) / 3)
  else if (L - 6) % 3 = 1 then coreSStep 7 ((L - 7) / 3)
  else coreSStep 8 ((L - 8) / 3)

lemma coreSStep_spec (b q : ℕ) (hb : b = 6 ∨ b = 7 ∨ b = 8) :
    (coreSStep b q).length = (b + 3 * q) - 1 ∧
    (∀ p ∈ coreSStep b q, -((b + 3 * q : ℕ) : ℤ) ≤ p.1 ∧ p.1 < p.2) ∧
    (∀ x : ℤ, -((b + 3 * q : ℕ) : ℤ) ≤ x → x ≤ -1 → x ≠ -3 →
      ∃ p ∈ coreSStep b q, p.1 = x ∨ p.2 = x) ∧
    (∀ x : ℤ, 1 ≤ x → x ≤ ((b + 3 * q : ℕ) : ℤ) + 1 →
      x ≠ ((b + 3 * q : ℕ) : ℤ) - 1 → x ≠ ((b + 3 * q : ℕ) : ℤ) →
      ∃ p ∈ coreSStep b q, p.1 = x ∨ p.2 = x) ∧
    (∀ d : ℤ, 3 ≤ d → d ≤ 2 * ((b + 3 * q : ℕ) : ℤ) - 1 → d % 2 = 1 →
      ∃ p ∈ coreSStep b q, p.2 - p.1 = d) := by
  induction q with
  | zero =>
    rcases hb with rfl | rfl | rfl
    · rw [coreSStep, ite_eq_left rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
      · intro x h1 h2 h3
        by_cases hx1 : x = -2
        · exact ⟨(-2, 1), List.mem_cons_self, Or.inl hx1.symm⟩
        · by_cases hx2 : x = -1
          · exact ⟨(-1, 4), List.mem_cons_of_mem _ List.mem_cons_self, Or.inl hx2.symm⟩
          · by_cases hx3 : x = -5
            · exact ⟨(-5, 2), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                Or.inl hx3.symm⟩
            · by_cases hx4 : x = -6
              · exact ⟨(-6, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inl hx4.symm⟩
              · exact ⟨(-4, 7), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                  Or.inl (by omega)⟩
      · intro x h1 h2 h3 h4
        by_cases hx1 : x = 1
        · exact ⟨(-2, 1), List.mem_cons_self, Or.inr hx1.symm⟩
        · by_cases hx2 : x = 4
          · exact ⟨(-1, 4), List.mem_cons_of_mem _ List.mem_cons_self, Or.inr hx2.symm⟩
          · by_cases hx3 : x = 2
            · exact ⟨(-5, 2), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                Or.inr hx3.symm⟩
            · by_cases hx4 : x = 3
              · exact ⟨(-6, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inr hx4.symm⟩
              · exact ⟨(-4, 7), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                  Or.inr (by omega)⟩
      · intro d h1 h2 h3
        by_cases hd1 : d = 3
        · exact ⟨(-2, 1), List.mem_cons_self, by omega⟩
        · by_cases hd2 : d = 5
          · exact ⟨(-1, 4), List.mem_cons_of_mem _ List.mem_cons_self, by omega⟩
          · by_cases hd3 : d = 7
            · exact ⟨(-5, 2), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                by omega⟩
            · by_cases hd4 : d = 9
              · exact ⟨(-6, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), by omega⟩
              · exact ⟨(-4, 7), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                  by omega⟩
    · rw [coreSStep, ite_eq_right (by omega), ite_eq_left rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · intro x h1 h2 h3
        by_cases hx1 : x = -1
        · exact ⟨(-1, 2), List.mem_cons_self, Or.inl hx1.symm⟩
        · by_cases hx2 : x = -4
          · exact ⟨(-4, 1), List.mem_cons_of_mem _ List.mem_cons_self, Or.inl hx2.symm⟩
          · by_cases hx3 : x = -2
            · exact ⟨(-2, 5), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                Or.inl hx3.symm⟩
            · by_cases hx4 : x = -6
              · exact ⟨(-6, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inl hx4.symm⟩
              · by_cases hx5 : x = -7
                · exact ⟨(-7, 4), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                    Or.inl hx5.symm⟩
                · exact ⟨(-5, 8), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))), Or.inl (by omega)⟩
      · intro x h1 h2 h3 h4
        by_cases hx1 : x = 2
        · exact ⟨(-1, 2), List.mem_cons_self, Or.inr hx1.symm⟩
        · by_cases hx2 : x = 1
          · exact ⟨(-4, 1), List.mem_cons_of_mem _ List.mem_cons_self, Or.inr hx2.symm⟩
          · by_cases hx3 : x = 5
            · exact ⟨(-2, 5), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                Or.inr hx3.symm⟩
            · by_cases hx4 : x = 3
              · exact ⟨(-6, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inr hx4.symm⟩
              · by_cases hx5 : x = 4
                · exact ⟨(-7, 4), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                    Or.inr hx5.symm⟩
                · exact ⟨(-5, 8), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))), Or.inr (by omega)⟩
      · intro d h1 h2 h3
        by_cases hd1 : d = 3
        · exact ⟨(-1, 2), List.mem_cons_self, by omega⟩
        · by_cases hd2 : d = 5
          · exact ⟨(-4, 1), List.mem_cons_of_mem _ List.mem_cons_self, by omega⟩
          · by_cases hd3 : d = 7
            · exact ⟨(-2, 5), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                by omega⟩
            · by_cases hd4 : d = 9
              · exact ⟨(-6, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), by omega⟩
              · by_cases hd5 : d = 11
                · exact ⟨(-7, 4), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                    by omega⟩
                · exact ⟨(-5, 8), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))), by omega⟩
    · rw [coreSStep, ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · intro x h1 h2 h3
        by_cases hx1 : x = -2
        · exact ⟨(-2, 1), List.mem_cons_self, Or.inl hx1.symm⟩
        · by_cases hx2 : x = -1
          · exact ⟨(-1, 4), List.mem_cons_of_mem _ List.mem_cons_self, Or.inl hx2.symm⟩
          · by_cases hx3 : x = -4
            · exact ⟨(-4, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                Or.inl hx3.symm⟩
            · by_cases hx4 : x = -7
              · exact ⟨(-7, 2), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inl hx4.symm⟩
              · by_cases hx5 : x = -5
                · exact ⟨(-5, 6), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                    Or.inl hx5.symm⟩
                · by_cases hx6 : x = -8
                  · exact ⟨(-8, 5), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self)))), Or.inl hx6.symm⟩
                  · exact ⟨(-6, 9), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))),
                      Or.inl (by omega)⟩
      · intro x h1 h2 h3 h4
        by_cases hx1 : x = 1
        · exact ⟨(-2, 1), List.mem_cons_self, Or.inr hx1.symm⟩
        · by_cases hx2 : x = 4
          · exact ⟨(-1, 4), List.mem_cons_of_mem _ List.mem_cons_self, Or.inr hx2.symm⟩
          · by_cases hx3 : x = 3
            · exact ⟨(-4, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                Or.inr hx3.symm⟩
            · by_cases hx4 : x = 2
              · exact ⟨(-7, 2), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inr hx4.symm⟩
              · by_cases hx5 : x = 6
                · exact ⟨(-5, 6), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                    Or.inr hx5.symm⟩
                · by_cases hx6 : x = 5
                  · exact ⟨(-8, 5), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self)))), Or.inr hx6.symm⟩
                  · exact ⟨(-6, 9), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))),
                      Or.inr (by omega)⟩
      · intro d h1 h2 h3
        by_cases hd1 : d = 3
        · exact ⟨(-2, 1), List.mem_cons_self, by omega⟩
        · by_cases hd2 : d = 5
          · exact ⟨(-1, 4), List.mem_cons_of_mem _ List.mem_cons_self, by omega⟩
          · by_cases hd3 : d = 7
            · exact ⟨(-4, 3), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                by omega⟩
            · by_cases hd4 : d = 9
              · exact ⟨(-7, 2), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)), by omega⟩
              · by_cases hd5 : d = 11
                · exact ⟨(-5, 6), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                    by omega⟩
                · by_cases hd6 : d = 13
                  · exact ⟨(-8, 5), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self)))), by omega⟩
                  · exact ⟨(-6, 9), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))),
                      by omega⟩
  | succ q ih =>
    have hb6 : 6 ≤ b := by
      rcases hb with rfl | rfl | rfl <;> omega
    obtain ⟨ih_len, ih_bnd, ih_neg, ih_pos, ih_diff⟩ := ih
    rw [coreSStep]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, ih_len]
      omega
    · intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl) | hp
      · omega
      · omega
      · omega
      · have hpb := ih_bnd p hp
        omega
    · intro x h1 h2 h3
      by_cases hx1 : x = -(((b : ℤ) + 3 * (q : ℤ)) + 1)
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, Or.inl hx1.symm⟩
      · by_cases hx2 : x = -(((b : ℤ) + 3 * (q : ℤ)) + 3)
        · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
            Or.inl hx2.symm⟩
        · by_cases hx3 : x = -(((b : ℤ) + 3 * (q : ℤ)) + 2)
          · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inl hx3.symm⟩
          · obtain ⟨p, hp, hpx⟩ := ih_neg x (by omega) h2 h3
            exact ⟨p, List.mem_append_right _ hp, hpx⟩
    · intro x h1 h2 h3 h4
      by_cases hx1 : x = ((b : ℤ) + 3 * (q : ℤ)) + 4
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, Or.inr hx1.symm⟩
      · by_cases hx2 : x = (b : ℤ) + 3 * (q : ℤ)
        · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
            Or.inr hx2.symm⟩
        · by_cases hx3 : x = ((b : ℤ) + 3 * (q : ℤ)) - 1
          · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)), Or.inr hx3.symm⟩
          · obtain ⟨p, hp, hpx⟩ := ih_pos x h1 (by omega) (by omega) (by omega)
            exact ⟨p, List.mem_append_right _ hp, hpx⟩
    · intro d h1 h2 h3
      by_cases hd1 : d = 2 * ((b : ℤ) + 3 * (q : ℤ)) + 5
      · exact ⟨_, List.mem_append_left _ List.mem_cons_self, by omega⟩
      · by_cases hd2 : d = 2 * ((b : ℤ) + 3 * (q : ℤ)) + 3
        · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), by omega⟩
        · by_cases hd3 : d = 2 * ((b : ℤ) + 3 * (q : ℤ)) + 1
          · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)), by omega⟩
          · obtain ⟨p, hp, hpd⟩ := ih_diff d h1 (by omega) h3
            exact ⟨p, List.mem_append_right _ hp, hpd⟩

theorem coreS_spec (L : ℕ) (hL : 6 ≤ L) :
    (coreS L).length = L - 1 ∧
    (∀ p ∈ coreS L, -(L : ℤ) ≤ p.1 ∧ p.1 < p.2) ∧
    (∀ x : ℤ, -(L : ℤ) ≤ x → x ≤ -1 → x ≠ -3 →
      ∃ p ∈ coreS L, p.1 = x ∨ p.2 = x) ∧
    (∀ x : ℤ, 1 ≤ x → x ≤ (L : ℤ) + 1 → x ≠ (L : ℤ) - 1 → x ≠ (L : ℤ) →
      ∃ p ∈ coreS L, p.1 = x ∨ p.2 = x) ∧
    (∀ d : ℤ, 3 ≤ d → d ≤ 2 * (L : ℤ) - 1 → d % 2 = 1 →
      ∃ p ∈ coreS L, p.2 - p.1 = d) := by
  unfold coreS
  by_cases h0 : (L - 6) % 3 = 0
  · rw [ite_eq_left h0]
    have hspec := coreSStep_spec 6 ((L - 6) / 3) (Or.inl rfl)
    have hEq : 6 + 3 * ((L - 6) / 3) = L := by omega
    rwa [hEq] at hspec
  · rw [ite_eq_right h0]
    by_cases h1 : (L - 6) % 3 = 1
    · rw [ite_eq_left h1]
      have hspec := coreSStep_spec 7 ((L - 7) / 3) (Or.inr (Or.inl rfl))
      have hEq : 7 + 3 * ((L - 7) / 3) = L := by omega
      rwa [hEq] at hspec
    · rw [ite_eq_right h1]
      have hspec := coreSStep_spec 8 ((L - 8) / 3) (Or.inr (Or.inr rfl))
      have hEq : 8 + 3 * ((L - 8) / 3) = L := by omega
      rwa [hEq] at hspec

/-! ### Branch 0: `m = 4k` (`k ≥ 1`) -/

def pairsMod0 (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * k - 1)).map (fun i => (4 * k - 1 - i, 4 * k + 1 + i)) ++
  ((List.range (2 * k - 1)).map (fun i => (2 * k - 1 - i, 6 * k + 1 + i)) ++
  ([(2 * k, 10 * k - 1), (6 * k, 14 * k - 3), (16 * k - 2, 16 * k - 1),
    (12 * k - 2, 16 * k - 3)] ++
  ((List.range (2 * k - 2)).map (fun i => (8 * k + 1 + i, 16 * k - 4 - i)) ++
  shiftPairs (12 * k) (coreC0 k))))

lemma mem_pairsMod0_A {k : ℕ} (i : ℕ) (hi : i < 2 * k - 1) :
    (4 * k - 1 - i, 4 * k + 1 + i) ∈ pairsMod0 k :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

lemma mem_pairsMod0_B {k : ℕ} (i : ℕ) (hi : i < 2 * k - 1) :
    (2 * k - 1 - i, 6 * k + 1 + i) ∈ pairsMod0 k :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

lemma mem_pairsMod0_F1 {k : ℕ} : (2 * k, 10 * k - 1) ∈ pairsMod0 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))

lemma mem_pairsMod0_F2 {k : ℕ} : (6 * k, 14 * k - 3) ∈ pairsMod0 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_cons_of_mem _ List.mem_cons_self)))

lemma mem_pairsMod0_F3 {k : ℕ} : (16 * k - 2, 16 * k - 1) ∈ pairsMod0 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

lemma mem_pairsMod0_F4 {k : ℕ} : (12 * k - 2, 16 * k - 3) ∈ pairsMod0 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

lemma mem_pairsMod0_U {k : ℕ} (i : ℕ) (hi : i < 2 * k - 2) :
    (8 * k + 1 + i, 16 * k - 4 - i) ∈ pairsMod0 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))))

lemma mem_pairsMod0_C {k : ℕ} {q : ℕ × ℕ} (hq : q ∈ shiftPairs (12 * k) (coreC0 k)) :
    q ∈ pairsMod0 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ hq)))

theorem exists_mod0 (k : ℕ) (hk : 1 ≤ k) : ExistsThreeHookedNearSkolem (4 * k) := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨[(3, 5), (1, 7), (2, 9), (6, 11), (14, 15), (10, 13)], ?_⟩
    exact IsThreeHookedNearSkolem.of_checks (by omega) _ rfl rfl rfl
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨hc_len, hc_bnd, hc_neg, hc_pos, hc_diff⟩ := coreC0_spec k hk2
    refine ⟨pairsMod0 k,
      IsThreeHookedNearSkolem.of_length_and_surj (by omega) (pairsMod0 k) ?_ ?_ ?_⟩
    · simp only [pairsMod0, List.length_append, List.length_map, List.length_range,
        List.length_cons, List.length_nil, length_shiftPairs, hc_len]
      omega
    · intro x hx
      simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hx
      by_cases h1 : x ≤ 2 * k - 1
      · exact ⟨_, mem_pairsMod0_B (2 * k - 1 - x) (by omega), Or.inl (by omega)⟩
      · by_cases h2 : x = 2 * k
        · exact ⟨_, mem_pairsMod0_F1, Or.inl (by omega)⟩
        · by_cases h3 : x ≤ 4 * k - 1
          · exact ⟨_, mem_pairsMod0_A (4 * k - 1 - x) (by omega), Or.inl (by omega)⟩
          · by_cases h4 : x ≤ 6 * k - 1
            · exact ⟨_, mem_pairsMod0_A (x - (4 * k + 1)) (by omega), Or.inr (by omega)⟩
            · by_cases h5 : x = 6 * k
              · exact ⟨_, mem_pairsMod0_F2, Or.inl (by omega)⟩
              · by_cases h6 : x ≤ 8 * k - 1
                · exact ⟨_, mem_pairsMod0_B (x - (6 * k + 1)) (by omega), Or.inr (by omega)⟩
                · by_cases h7 : x ≤ 10 * k - 2
                  · exact ⟨_, mem_pairsMod0_U (x - (8 * k + 1)) (by omega), Or.inl (by omega)⟩
                  · by_cases h8 : x = 10 * k - 1
                    · exact ⟨_, mem_pairsMod0_F1, Or.inr (by omega)⟩
                    · by_cases h9 : x = 12 * k - 2
                      · exact ⟨_, mem_pairsMod0_F4, Or.inl (by omega)⟩
                      · by_cases h10 : x ≤ 12 * k - 1
                        · obtain ⟨p, hp, hpx⟩ :=
                            hc_neg ((x : ℤ) - ((12 * k : ℕ) : ℤ)) (by omega) (by omega) (by omega)
                          obtain ⟨q, hq, hqx⟩ := shiftPairs_pos (c := 12 * k) hp hpx
                          exact ⟨q, mem_pairsMod0_C hq, hqx⟩
                        · by_cases h11 : x = 14 * k - 3
                          · exact ⟨_, mem_pairsMod0_F2, Or.inr (by omega)⟩
                          · by_cases h12 : x ≤ 14 * k - 2
                            · obtain ⟨p, hp, hpx⟩ :=
                                hc_pos ((x : ℤ) - ((12 * k : ℕ) : ℤ)) (by omega) (by omega)
                                  (by omega)
                              obtain ⟨q, hq, hqx⟩ := shiftPairs_pos (c := 12 * k) hp hpx
                              exact ⟨q, mem_pairsMod0_C hq, hqx⟩
                            · by_cases h13 : x ≤ 16 * k - 4
                              · exact ⟨_, mem_pairsMod0_U (16 * k - 4 - x) (by omega),
                                  Or.inr (by omega)⟩
                              · by_cases h14 : x = 16 * k - 3
                                · exact ⟨_, mem_pairsMod0_F4, Or.inr (by omega)⟩
                                · by_cases h15 : x = 16 * k - 2
                                  · exact ⟨_, mem_pairsMod0_F3, Or.inl (by omega)⟩
                                  · exact ⟨_, mem_pairsMod0_F3, Or.inr (by omega)⟩
    · intro d hd
      simp only [nearSkolemDiffs, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hd
      by_cases heven : d % 2 = 0
      · by_cases hlo : d ≤ 4 * k - 2
        · exact ⟨_, mem_pairsMod0_A (d / 2 - 1) (by omega), by omega⟩
        · exact ⟨_, mem_pairsMod0_B (d / 2 - 2 * k - 1) (by omega), by omega⟩
      · by_cases h1 : d = 1
        · exact ⟨_, mem_pairsMod0_F3, by omega⟩
        · by_cases h2 : d ≤ 4 * k - 3
          · obtain ⟨p, hp, hpd⟩ := hc_diff (d : ℤ) (by omega) (by omega) (by omega)
            have hpb := hc_bnd p hp
            obtain ⟨q, hq, hqd⟩ := shiftPairs_diff (c := 12 * k) hp (by omega) hpd
            exact ⟨q, mem_pairsMod0_C hq, hqd⟩
          · by_cases h3 : d = 4 * k - 1
            · exact ⟨_, mem_pairsMod0_F4, by omega⟩
            · by_cases h4 : d ≤ 8 * k - 5
              · exact ⟨_, mem_pairsMod0_U ((8 * k - 5 - d) / 2) (by omega), by omega⟩
              · by_cases h5 : d = 8 * k - 3
                · exact ⟨_, mem_pairsMod0_F2, by omega⟩
                · exact ⟨_, mem_pairsMod0_F1, by omega⟩

/-! ### Branch 1: `m = 4k + 1` (`k ≥ 1`) -/

def pairsMod1 (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * k)).map (fun i => (4 * k - 1 - 2 * i, 4 * k + 3 + 2 * i)) ++
  ([(2, 8 * k + 3), (4 * k + 4, 12 * k + 2), (4 * k + 2, 8 * k), (2 * k + 2, 2 * k + 4),
    (14 * k + 3, 14 * k + 4)] ++
  ((List.range (k - 1)).map (fun i => (4 + 2 * i, 8 * k - 2 - 2 * i)) ++
  ((List.range (k - 2)).map (fun i => (4 * k - 2 * i, 4 * k + 6 + 2 * i)) ++
  ((List.range (2 * k - 1)).map (fun i => (12 * k + 1 - i, 12 * k + 4 + i)) ++
  (List.range (2 * k - 1)).map (fun i => (10 * k + 2 - i, 14 * k + 5 + i))))))

lemma mem_pairsMod1_L1 {k : ℕ} (i : ℕ) (hi : i < 2 * k) :
    (4 * k - 1 - 2 * i, 4 * k + 3 + 2 * i) ∈ pairsMod1 k :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

lemma mem_pairsMod1_F1 {k : ℕ} : (2, 8 * k + 3) ∈ pairsMod1 k :=
  List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)

lemma mem_pairsMod1_F2 {k : ℕ} : (4 * k + 4, 12 * k + 2) ∈ pairsMod1 k :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))

lemma mem_pairsMod1_F3 {k : ℕ} : (4 * k + 2, 8 * k) ∈ pairsMod1 k :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

lemma mem_pairsMod1_F4 {k : ℕ} : (2 * k + 2, 2 * k + 4) ∈ pairsMod1 k :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

lemma mem_pairsMod1_F5 {k : ℕ} : (14 * k + 3, 14 * k + 4) ∈ pairsMod1 k :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))))

lemma mem_pairsMod1_L2 {k : ℕ} (i : ℕ) (hi : i < k - 1) :
    (4 + 2 * i, 8 * k - 2 - 2 * i) ∈ pairsMod1 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))

lemma mem_pairsMod1_L3 {k : ℕ} (i : ℕ) (hi : i < k - 2) :
    (4 * k - 2 * i, 4 * k + 6 + 2 * i) ∈ pairsMod1 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))))

lemma mem_pairsMod1_L4 {k : ℕ} (i : ℕ) (hi : i < 2 * k - 1) :
    (12 * k + 1 - i, 12 * k + 4 + i) ∈ pairsMod1 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))))

lemma mem_pairsMod1_L5 {k : ℕ} (i : ℕ) (hi : i < 2 * k - 1) :
    (10 * k + 2 - i, 14 * k + 5 + i) ∈ pairsMod1 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))))

theorem exists_mod1 (k : ℕ) (hk : 1 ≤ k) : ExistsThreeHookedNearSkolem (4 * k + 1) := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨[(3, 7), (1, 9), (2, 11), (8, 14), (4, 6), (13, 16), (12, 19), (17, 18)], ?_⟩
    exact IsThreeHookedNearSkolem.of_checks (by omega) _ rfl rfl rfl
  · have hk2 : 2 ≤ k := by omega
    refine ⟨pairsMod1 k,
      IsThreeHookedNearSkolem.of_length_and_surj (by omega) (pairsMod1 k) ?_ ?_ ?_⟩
    · simp only [pairsMod1, List.length_append, List.length_map, List.length_range,
        List.length_cons, List.length_nil]
      omega
    · intro x hx
      simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hx
      by_cases hB01 : x ≤ 8 * k + 1
      · by_cases hodd : x % 2 = 1
        · by_cases hlo : x ≤ 4 * k - 1
          · exact ⟨_, mem_pairsMod1_L1 ((4 * k - 1 - x) / 2) (by omega), Or.inl (by omega)⟩
          · exact ⟨_, mem_pairsMod1_L1 ((x - (4 * k + 3)) / 2) (by omega), Or.inr (by omega)⟩
        · by_cases h1 : x = 2
          · exact ⟨_, mem_pairsMod1_F1, Or.inl (by omega)⟩
          · by_cases h2 : x ≤ 2 * k
            · exact ⟨_, mem_pairsMod1_L2 ((x - 4) / 2) (by omega), Or.inl (by omega)⟩
            · by_cases h3a : x = 2 * k + 2
              · exact ⟨_, mem_pairsMod1_F4, Or.inl (by omega)⟩
              · by_cases h3b : x = 2 * k + 4
                · exact ⟨_, mem_pairsMod1_F4, Or.inr (by omega)⟩
                · by_cases h4 : x ≤ 4 * k
                  · exact ⟨_, mem_pairsMod1_L3 ((4 * k - x) / 2) (by omega), Or.inl (by omega)⟩
                  · by_cases h5 : x = 4 * k + 2
                    · exact ⟨_, mem_pairsMod1_F3, Or.inl (by omega)⟩
                    · by_cases h6 : x = 4 * k + 4
                      · exact ⟨_, mem_pairsMod1_F2, Or.inl (by omega)⟩
                      · by_cases h7 : x ≤ 6 * k
                        · exact ⟨_, mem_pairsMod1_L3 ((x - (4 * k + 6)) / 2) (by omega),
                            Or.inr (by omega)⟩
                        · by_cases h8 : x ≤ 8 * k - 2
                          · exact ⟨_, mem_pairsMod1_L2 ((8 * k - 2 - x) / 2) (by omega),
                              Or.inr (by omega)⟩
                          · exact ⟨_, mem_pairsMod1_F3, Or.inr (by omega)⟩
      · by_cases h1 : x = 8 * k + 3
        · exact ⟨_, mem_pairsMod1_F1, Or.inr (by omega)⟩
        · by_cases h2 : x ≤ 10 * k + 2
          · exact ⟨_, mem_pairsMod1_L5 (10 * k + 2 - x) (by omega), Or.inl (by omega)⟩
          · by_cases h3 : x ≤ 12 * k + 1
            · exact ⟨_, mem_pairsMod1_L4 (12 * k + 1 - x) (by omega), Or.inl (by omega)⟩
            · by_cases h4 : x = 12 * k + 2
              · exact ⟨_, mem_pairsMod1_F2, Or.inr (by omega)⟩
              · by_cases h5 : x ≤ 14 * k + 2
                · exact ⟨_, mem_pairsMod1_L4 (x - (12 * k + 4)) (by omega), Or.inr (by omega)⟩
                · by_cases h6a : x = 14 * k + 3
                  · exact ⟨_, mem_pairsMod1_F5, Or.inl (by omega)⟩
                  · by_cases h6b : x = 14 * k + 4
                    · exact ⟨_, mem_pairsMod1_F5, Or.inr (by omega)⟩
                    · exact ⟨_, mem_pairsMod1_L5 (x - (14 * k + 5)) (by omega), Or.inr (by omega)⟩
    · intro d hd
      simp only [nearSkolemDiffs, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hd
      by_cases heven : d % 2 = 0
      · by_cases h4 : d % 4 = 0
        · exact ⟨_, mem_pairsMod1_L1 (d / 4 - 1) (by omega), by omega⟩
        · by_cases h1 : d = 2
          · exact ⟨_, mem_pairsMod1_F4, by omega⟩
          · by_cases h2 : d ≤ 4 * k - 6
            · exact ⟨_, mem_pairsMod1_L3 ((d - 6) / 4) (by omega), by omega⟩
            · by_cases h3 : d = 4 * k - 2
              · exact ⟨_, mem_pairsMod1_F3, by omega⟩
              · by_cases h5 : d ≤ 8 * k - 6
                · exact ⟨_, mem_pairsMod1_L2 ((8 * k - 6 - d) / 4) (by omega), by omega⟩
                · exact ⟨_, mem_pairsMod1_F2, by omega⟩
      · by_cases h1 : d = 1
        · exact ⟨_, mem_pairsMod1_F5, by omega⟩
        · by_cases h2 : d ≤ 4 * k - 1
          · exact ⟨_, mem_pairsMod1_L4 ((d - 3) / 2) (by omega), by omega⟩
          · by_cases h3 : d ≤ 8 * k - 1
            · exact ⟨_, mem_pairsMod1_L5 ((d - (4 * k + 3)) / 2) (by omega), by omega⟩
            · exact ⟨_, mem_pairsMod1_F1, by omega⟩

/-! ### Branch 2: `m = 4k + 2` (`k ≥ 1`) -/

def pairsMod2 (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).map (fun i => (4 * k + 1 - 2 * i, 4 * k + 3 + 2 * i)) ++
  ((List.range k).map (fun i => (2 * k - 1 - 2 * i, 6 * k + 5 + 2 * i)) ++
  ((List.range (k - 1)).map (fun i => (4 * k - 2 * i, 4 * k + 4 + 2 * i)) ++
  ((List.range k).map (fun i => (2 * k - 2 * i, 6 * k + 4 + 2 * i)) ++
  ([(2 * k + 1, 2 * k + 2), (6 * k + 2, 14 * k + 5), (6 * k + 3, 10 * k + 3),
    (12 * k + 2, 16 * k + 7), (10 * k + 4, 14 * k + 7), (10 * k + 5, 14 * k + 6)] ++
  ((List.range (2 * k - 2)).map (fun i => (8 * k + 5 + i, 16 * k + 6 - i)) ++
  shiftPairs (12 * k + 6) (coreQ (2 * k + 1)))))))

lemma mem_pairsMod2_A1 {k : ℕ} (i : ℕ) (hi : i < k) :
    (4 * k + 1 - 2 * i, 4 * k + 3 + 2 * i) ∈ pairsMod2 k :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

lemma mem_pairsMod2_A2 {k : ℕ} (i : ℕ) (hi : i < k) :
    (2 * k - 1 - 2 * i, 6 * k + 5 + 2 * i) ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

lemma mem_pairsMod2_B1 {k : ℕ} (i : ℕ) (hi : i < k - 1) :
    (4 * k - 2 * i, 4 * k + 4 + 2 * i) ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))

lemma mem_pairsMod2_B2 {k : ℕ} (i : ℕ) (hi : i < k) :
    (2 * k - 2 * i, 6 * k + 4 + 2 * i) ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))))

lemma mem_pairsMod2_F1 {k : ℕ} : (2 * k + 1, 2 * k + 2) ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))))

lemma mem_pairsMod2_F2 {k : ℕ} : (6 * k + 2, 14 * k + 5) ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))

lemma mem_pairsMod2_F3 {k : ℕ} : (6 * k + 3, 10 * k + 3) ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))

lemma mem_pairsMod2_F4 {k : ℕ} : (12 * k + 2, 16 * k + 7) ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))))

lemma mem_pairsMod2_F5 {k : ℕ} : (10 * k + 4, 14 * k + 7) ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))

lemma mem_pairsMod2_F6 {k : ℕ} : (10 * k + 5, 14 * k + 6) ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))))))

lemma mem_pairsMod2_U {k : ℕ} (i : ℕ) (hi : i < 2 * k - 2) :
    (8 * k + 5 + i, 16 * k + 6 - i) ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))))))

lemma mem_pairsMod2_C {k : ℕ} {q : ℕ × ℕ} (hq : q ∈ shiftPairs (12 * k + 6) (coreQ (2 * k + 1))) :
    q ∈ pairsMod2 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hq)))))

theorem exists_mod2 (k : ℕ) (hk : 1 ≤ k) : ExistsThreeHookedNearSkolem (4 * k + 2) := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨[(5, 7), (1, 11), (2, 10), (3, 4), (8, 19), (9, 13),
             (17, 20), (16, 21), (15, 22), (14, 23)], ?_⟩
    exact IsThreeHookedNearSkolem.of_checks (by omega) _ rfl rfl rfl
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨hq_len, hq_bnd, hq_neg, hq_pos, hq_diff⟩ :=
      coreQ_spec (2 * k + 1) (by omega) (by omega)
    refine ⟨pairsMod2 k,
      IsThreeHookedNearSkolem.of_length_and_surj (by omega) (pairsMod2 k) ?_ ?_ ?_⟩
    · simp only [pairsMod2, List.length_append, List.length_map, List.length_range,
        List.length_cons, List.length_nil, length_shiftPairs, hq_len]
      omega
    · intro x hx
      simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hx
      by_cases hB01 : x ≤ 8 * k + 3
      · by_cases hodd : x % 2 = 1
        · by_cases h1 : x ≤ 2 * k - 1
          · exact ⟨_, mem_pairsMod2_A2 ((2 * k - 1 - x) / 2) (by omega), Or.inl (by omega)⟩
          · by_cases h2 : x = 2 * k + 1
            · exact ⟨_, mem_pairsMod2_F1, Or.inl (by omega)⟩
            · by_cases h3 : x ≤ 4 * k + 1
              · exact ⟨_, mem_pairsMod2_A1 ((4 * k + 1 - x) / 2) (by omega), Or.inl (by omega)⟩
              · by_cases h4 : x ≤ 6 * k + 1
                · exact ⟨_, mem_pairsMod2_A1 ((x - (4 * k + 3)) / 2) (by omega), Or.inr (by omega)⟩
                · by_cases h5 : x = 6 * k + 3
                  · exact ⟨_, mem_pairsMod2_F3, Or.inl (by omega)⟩
                  · exact ⟨_, mem_pairsMod2_A2 ((x - (6 * k + 5)) / 2) (by omega),
                      Or.inr (by omega)⟩
        · by_cases h1 : x ≤ 2 * k
          · exact ⟨_, mem_pairsMod2_B2 ((2 * k - x) / 2) (by omega), Or.inl (by omega)⟩
          · by_cases h2 : x = 2 * k + 2
            · exact ⟨_, mem_pairsMod2_F1, Or.inr (by omega)⟩
            · by_cases h3 : x ≤ 4 * k
              · exact ⟨_, mem_pairsMod2_B1 ((4 * k - x) / 2) (by omega), Or.inl (by omega)⟩
              · by_cases h4 : x ≤ 6 * k
                · exact ⟨_, mem_pairsMod2_B1 ((x - (4 * k + 4)) / 2) (by omega), Or.inr (by omega)⟩
                · by_cases h5 : x = 6 * k + 2
                  · exact ⟨_, mem_pairsMod2_F2, Or.inl (by omega)⟩
                  · exact ⟨_, mem_pairsMod2_B2 ((x - (6 * k + 4)) / 2) (by omega),
                      Or.inr (by omega)⟩
      · by_cases h1 : x ≤ 10 * k + 2
        · exact ⟨_, mem_pairsMod2_U (x - (8 * k + 5)) (by omega), Or.inl (by omega)⟩
        · by_cases h2 : x = 10 * k + 3
          · exact ⟨_, mem_pairsMod2_F3, Or.inr (by omega)⟩
          · by_cases h3 : x = 10 * k + 4
            · exact ⟨_, mem_pairsMod2_F5, Or.inl (by omega)⟩
            · by_cases h4 : x = 10 * k + 5
              · exact ⟨_, mem_pairsMod2_F6, Or.inl (by omega)⟩
              · by_cases h5 : x = 12 * k + 2
                · exact ⟨_, mem_pairsMod2_F4, Or.inl (by omega)⟩
                · by_cases h6 : x ≤ 12 * k + 5
                  · obtain ⟨p, hp, hpx⟩ :=
                      hq_neg ((x : ℤ) - ((12 * k + 6 : ℕ) : ℤ)) (by omega) (by omega) (by omega)
                    obtain ⟨q, hq, hqx⟩ := shiftPairs_pos (c := 12 * k + 6) hp hpx
                    exact ⟨q, mem_pairsMod2_C hq, hqx⟩
                  · by_cases h7 : x = 14 * k + 5
                    · exact ⟨_, mem_pairsMod2_F2, Or.inr (by omega)⟩
                    · by_cases h8 : x = 14 * k + 6
                      · exact ⟨_, mem_pairsMod2_F6, Or.inr (by omega)⟩
                      · by_cases h9 : x = 14 * k + 7
                        · exact ⟨_, mem_pairsMod2_F5, Or.inr (by omega)⟩
                        · by_cases h10 : x ≤ 14 * k + 8
                          · obtain ⟨p, hp, hpx⟩ :=
                              hq_pos ((x : ℤ) - ((12 * k + 6 : ℕ) : ℤ)) (by omega) (by omega)
                                (by omega) (by omega) (by omega)
                            obtain ⟨q, hq, hqx⟩ := shiftPairs_pos (c := 12 * k + 6) hp hpx
                            exact ⟨q, mem_pairsMod2_C hq, hqx⟩
                          · by_cases h11 : x ≤ 16 * k + 6
                            · exact ⟨_, mem_pairsMod2_U (16 * k + 6 - x) (by omega),
                                Or.inr (by omega)⟩
                            · exact ⟨_, mem_pairsMod2_F4, Or.inr (by omega)⟩
    · intro d hd
      simp only [nearSkolemDiffs, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hd
      by_cases heven : d % 2 = 0
      · by_cases h4 : d % 4 = 2
        · by_cases hlo : d ≤ 4 * k - 2
          · exact ⟨_, mem_pairsMod2_A1 ((d - 2) / 4) (by omega), by omega⟩
          · exact ⟨_, mem_pairsMod2_A2 ((d - (4 * k + 6)) / 4) (by omega), by omega⟩
        · by_cases hlo : d ≤ 4 * k - 4
          · exact ⟨_, mem_pairsMod2_B1 (d / 4 - 1) (by omega), by omega⟩
          · by_cases hmid : d = 4 * k
            · exact ⟨_, mem_pairsMod2_F3, by omega⟩
            · exact ⟨_, mem_pairsMod2_B2 ((d - (4 * k + 4)) / 4) (by omega), by omega⟩
      · by_cases h1 : d = 1
        · exact ⟨_, mem_pairsMod2_F1, by omega⟩
        · by_cases h2 : d ≤ 4 * k - 1
          · obtain ⟨p, hp, hpd⟩ := hq_diff (d : ℤ) (by omega) (by omega) (by omega)
            have hpb := hq_bnd p hp
            obtain ⟨q, hq, hqd⟩ := shiftPairs_diff (c := 12 * k + 6) hp (by omega) hpd
            exact ⟨q, mem_pairsMod2_C hq, hqd⟩
          · by_cases h3 : d = 4 * k + 1
            · exact ⟨_, mem_pairsMod2_F6, by omega⟩
            · by_cases h4 : d = 4 * k + 3
              · exact ⟨_, mem_pairsMod2_F5, by omega⟩
              · by_cases h5 : d = 4 * k + 5
                · exact ⟨_, mem_pairsMod2_F4, by omega⟩
                · by_cases h6 : d ≤ 8 * k + 1
                  · exact ⟨_, mem_pairsMod2_U ((8 * k + 1 - d) / 2) (by omega), by omega⟩
                  · exact ⟨_, mem_pairsMod2_F2, by omega⟩

/-! ### Branch 3: `m = 4k + 3` (`k ≥ 1`) -/

def pairsMod3 (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * k + 1)).map (fun i => (4 * k + 1 - 2 * i, 4 * k + 5 + 2 * i)) ++
  ([(2, 8 * k + 7), (4 * k + 4, 12 * k + 6), (4 * k + 6, 8 * k + 4),
    (2 * k + 4, 2 * k + 6), (14 * k + 9, 14 * k + 10)] ++
  ((List.range k).map (fun i => (4 + 2 * i, 8 * k + 2 - 2 * i)) ++
  ((List.range (k - 2)).map (fun i => (4 * k + 2 - 2 * i, 4 * k + 8 + 2 * i)) ++
  ((List.range (2 * k)).map (fun i => (8 * k + 8 + i, 16 * k + 11 - i)) ++
  shiftPairs (12 * k + 9) (coreS (2 * k + 1))))))

lemma mem_pairsMod3_O {k : ℕ} (i : ℕ) (hi : i < 2 * k + 1) :
    (4 * k + 1 - 2 * i, 4 * k + 5 + 2 * i) ∈ pairsMod3 k :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

lemma mem_pairsMod3_F1 {k : ℕ} : (2, 8 * k + 7) ∈ pairsMod3 k :=
  List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)

lemma mem_pairsMod3_F2 {k : ℕ} : (4 * k + 4, 12 * k + 6) ∈ pairsMod3 k :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))

lemma mem_pairsMod3_F3 {k : ℕ} : (4 * k + 6, 8 * k + 4) ∈ pairsMod3 k :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

lemma mem_pairsMod3_F4 {k : ℕ} : (2 * k + 4, 2 * k + 6) ∈ pairsMod3 k :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

lemma mem_pairsMod3_F5 {k : ℕ} : (14 * k + 9, 14 * k + 10) ∈ pairsMod3 k :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))))

lemma mem_pairsMod3_E1 {k : ℕ} (i : ℕ) (hi : i < k) :
    (4 + 2 * i, 8 * k + 2 - 2 * i) ∈ pairsMod3 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))

lemma mem_pairsMod3_E2 {k : ℕ} (i : ℕ) (hi : i < k - 2) :
    (4 * k + 2 - 2 * i, 4 * k + 8 + 2 * i) ∈ pairsMod3 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))))

lemma mem_pairsMod3_U {k : ℕ} (i : ℕ) (hi : i < 2 * k) :
    (8 * k + 8 + i, 16 * k + 11 - i) ∈ pairsMod3 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))))

lemma mem_pairsMod3_C {k : ℕ} {q : ℕ × ℕ} (hq : q ∈ shiftPairs (12 * k + 9) (coreS (2 * k + 1))) :
    q ∈ pairsMod3 k :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ hq))))

theorem exists_mod3 (k : ℕ) (hk : 1 ≤ k) : ExistsThreeHookedNearSkolem (4 * k + 3) := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨[(6, 8), (5, 9), (4, 10), (2, 12), (1, 13), (3, 16), (11, 19),
             (24, 25), (20, 23), (17, 22), (18, 27), (15, 26)], ?_⟩
    exact IsThreeHookedNearSkolem.of_checks (by omega) _ rfl rfl rfl
  · by_cases hk2 : k = 2
    · subst hk2
      refine ⟨[(9, 13), (7, 15), (5, 17), (3, 19), (1, 21), (2, 23), (12, 30),
               (4, 18), (6, 16), (14, 20), (8, 10), (24, 43), (25, 42), (26, 41),
               (27, 40), (31, 32), (35, 38), (34, 39), (29, 36), (28, 37)], ?_⟩
      exact IsThreeHookedNearSkolem.of_checks (by omega) _ rfl rfl rfl
    · have hk3 : 3 ≤ k := by omega
      obtain ⟨hs_len, hs_bnd, hs_neg, hs_pos, hs_diff⟩ := coreS_spec (2 * k + 1) (by omega)
      refine ⟨pairsMod3 k,
        IsThreeHookedNearSkolem.of_length_and_surj (by omega) (pairsMod3 k) ?_ ?_ ?_⟩
      · simp only [pairsMod3, List.length_append, List.length_map, List.length_range,
          List.length_cons, List.length_nil, length_shiftPairs, hs_len]
        omega
      · intro x hx
        simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hx
        by_cases hB01 : x ≤ 8 * k + 5
        · by_cases hodd : x % 2 = 1
          · by_cases hlo : x ≤ 4 * k + 1
            · exact ⟨_, mem_pairsMod3_O ((4 * k + 1 - x) / 2) (by omega), Or.inl (by omega)⟩
            · exact ⟨_, mem_pairsMod3_O ((x - (4 * k + 5)) / 2) (by omega), Or.inr (by omega)⟩
          · by_cases h1 : x = 2
            · exact ⟨_, mem_pairsMod3_F1, Or.inl (by omega)⟩
            · by_cases h2 : x ≤ 2 * k + 2
              · exact ⟨_, mem_pairsMod3_E1 ((x - 4) / 2) (by omega), Or.inl (by omega)⟩
              · by_cases h3a : x = 2 * k + 4
                · exact ⟨_, mem_pairsMod3_F4, Or.inl (by omega)⟩
                · by_cases h3b : x = 2 * k + 6
                  · exact ⟨_, mem_pairsMod3_F4, Or.inr (by omega)⟩
                  · by_cases h4 : x ≤ 4 * k + 2
                    · exact ⟨_, mem_pairsMod3_E2 ((4 * k + 2 - x) / 2) (by omega),
                        Or.inl (by omega)⟩
                    · by_cases h5 : x = 4 * k + 4
                      · exact ⟨_, mem_pairsMod3_F2, Or.inl (by omega)⟩
                      · by_cases h6 : x = 4 * k + 6
                        · exact ⟨_, mem_pairsMod3_F3, Or.inl (by omega)⟩
                        · by_cases h7 : x ≤ 6 * k + 2
                          · exact ⟨_, mem_pairsMod3_E2 ((x - (4 * k + 8)) / 2) (by omega),
                              Or.inr (by omega)⟩
                          · by_cases h8 : x ≤ 8 * k + 2
                            · exact ⟨_, mem_pairsMod3_E1 ((8 * k + 2 - x) / 2) (by omega),
                                Or.inr (by omega)⟩
                            · exact ⟨_, mem_pairsMod3_F3, Or.inr (by omega)⟩
        · by_cases h1 : x = 8 * k + 7
          · exact ⟨_, mem_pairsMod3_F1, Or.inr (by omega)⟩
          · by_cases h2 : x ≤ 10 * k + 7
            · exact ⟨_, mem_pairsMod3_U (x - (8 * k + 8)) (by omega), Or.inl (by omega)⟩
            · by_cases h3 : x = 12 * k + 6
              · exact ⟨_, mem_pairsMod3_F2, Or.inr (by omega)⟩
              · by_cases h4 : x ≤ 12 * k + 8
                · obtain ⟨p, hp, hpx⟩ :=
                    hs_neg ((x : ℤ) - ((12 * k + 9 : ℕ) : ℤ)) (by omega) (by omega) (by omega)
                  obtain ⟨q, hq, hqx⟩ := shiftPairs_pos (c := 12 * k + 9) hp hpx
                  exact ⟨q, mem_pairsMod3_C hq, hqx⟩
                · by_cases h5a : x = 14 * k + 9
                  · exact ⟨_, mem_pairsMod3_F5, Or.inl (by omega)⟩
                  · by_cases h5b : x = 14 * k + 10
                    · exact ⟨_, mem_pairsMod3_F5, Or.inr (by omega)⟩
                    · by_cases h6 : x ≤ 14 * k + 11
                      · obtain ⟨p, hp, hpx⟩ :=
                          hs_pos ((x : ℤ) - ((12 * k + 9 : ℕ) : ℤ)) (by omega) (by omega)
                            (by omega) (by omega)
                        obtain ⟨q, hq, hqx⟩ := shiftPairs_pos (c := 12 * k + 9) hp hpx
                        exact ⟨q, mem_pairsMod3_C hq, hqx⟩
                      · exact ⟨_, mem_pairsMod3_U (16 * k + 11 - x) (by omega), Or.inr (by omega)⟩
      · intro d hd
        simp only [nearSkolemDiffs, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hd
        by_cases heven : d % 2 = 0
        · by_cases h4 : d % 4 = 0
          · exact ⟨_, mem_pairsMod3_O (d / 4 - 1) (by omega), by omega⟩
          · by_cases h1 : d = 2
            · exact ⟨_, mem_pairsMod3_F4, by omega⟩
            · by_cases h2 : d ≤ 4 * k - 6
              · exact ⟨_, mem_pairsMod3_E2 ((d - 6) / 4) (by omega), by omega⟩
              · by_cases h3 : d = 4 * k - 2
                · exact ⟨_, mem_pairsMod3_F3, by omega⟩
                · by_cases h5 : d ≤ 8 * k - 2
                  · exact ⟨_, mem_pairsMod3_E1 ((8 * k - 2 - d) / 4) (by omega), by omega⟩
                  · exact ⟨_, mem_pairsMod3_F2, by omega⟩
        · by_cases h1 : d = 1
          · exact ⟨_, mem_pairsMod3_F5, by omega⟩
          · by_cases h2 : d ≤ 4 * k + 1
            · obtain ⟨p, hp, hpd⟩ := hs_diff (d : ℤ) (by omega) (by omega) (by omega)
              have hpb := hs_bnd p hp
              obtain ⟨q, hq, hqd⟩ := shiftPairs_diff (c := 12 * k + 9) hp (by omega) hpd
              exact ⟨q, mem_pairsMod3_C hq, hqd⟩
            · by_cases h3 : d ≤ 8 * k + 3
              · exact ⟨_, mem_pairsMod3_U ((8 * k + 3 - d) / 2) (by omega), by omega⟩
              · exact ⟨_, mem_pairsMod3_F1, by omega⟩

/-! ### Necessity for `m ∈ {2, 3}` -/

lemma nodup_flatMap_pair_disjoint {P : List (ℕ × ℕ)}
    (hnd : (P.flatMap fun p => [p.1, p.2]).Nodup)
    {p q : ℕ × ℕ} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  induction P with
  | nil => exact absurd hp List.not_mem_nil
  | cons r rs ih =>
    change (r.1 :: r.2 :: (rs.flatMap fun p => [p.1, p.2])).Nodup at hnd
    rw [List.nodup_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hr1, hr2, hrs⟩
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · exact absurd rfl hne
    · have hq1 : q.1 ∈ rs.flatMap fun p => [p.1, p.2] :=
        List.mem_flatMap.mpr ⟨q, hq', List.mem_cons_self⟩
      have hq2 : q.2 ∈ rs.flatMap fun p => [p.1, p.2] :=
        List.mem_flatMap.mpr ⟨q, hq', List.mem_cons_of_mem _ List.mem_cons_self⟩
      exact ⟨fun h => hr1 (List.mem_cons_of_mem _ (h ▸ hq1)),
             fun h => hr1 (List.mem_cons_of_mem _ (h ▸ hq2)),
             fun h => hr2 (h ▸ hq1),
             fun h => hr2 (h ▸ hq2)⟩
    · have hp1 : p.1 ∈ rs.flatMap fun p => [p.1, p.2] :=
        List.mem_flatMap.mpr ⟨p, hp', List.mem_cons_self⟩
      have hp2 : p.2 ∈ rs.flatMap fun p => [p.1, p.2] :=
        List.mem_flatMap.mpr ⟨p, hp', List.mem_cons_of_mem _ List.mem_cons_self⟩
      exact ⟨fun h => hr1 (List.mem_cons_of_mem _ (h.symm ▸ hp1)),
             fun h => hr2 (h.symm ▸ hp1),
             fun h => hr1 (List.mem_cons_of_mem _ (h.symm ▸ hp2)),
             fun h => hr2 (h.symm ▸ hp2)⟩
    · exact ih hrs hp' hq'

lemma sum_four_mod3_eq1 {a b c d : ℕ}
    (ha : a = 1 ∨ a = 4 ∨ a = 7 ∨ a = 10)
    (hb : b = 1 ∨ b = 4 ∨ b = 7 ∨ b = 10)
    (hc : c = 1 ∨ c = 4 ∨ c = 7 ∨ c = 10)
    (hd : d = 1 ∨ d = 4 ∨ d = 7 ∨ d = 10)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a + b + c + d = 22 := by
  rcases ha with rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl <;>
  rcases hd with rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
        | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
        | rfl

lemma sum_four_mod3_eq2 {a b c d : ℕ}
    (ha : a = 2 ∨ a = 5 ∨ a = 8 ∨ a = 11)
    (hb : b = 2 ∨ b = 5 ∨ b = 8 ∨ b = 11)
    (hc : c = 2 ∨ c = 5 ∨ c = 8 ∨ c = 11)
    (hd : d = 2 ∨ d = 5 ∨ d = 8 ∨ d = 11)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a + b + c + d = 26 := by
  rcases ha with rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl <;>
  rcases hd with rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
        | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
        | rfl

theorem not_exists_two : ¬ ExistsThreeHookedNearSkolem 2 := by
  rintro ⟨P, _, _, hEeq, _, hDeq⟩
  have h1mem : 1 ∈ nearSkolemDiffs 2 := by
    simp only [nearSkolemDiffs, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [← hDeq, List.mem_toFinset, List.mem_map] at h1mem
  obtain ⟨p, hp, hpd⟩ := h1mem
  have hp1 : p.1 ∈ nearSkolemPositions 2 := by
    rw [← hEeq, List.mem_toFinset]
    exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self⟩
  have hp2 : p.2 ∈ nearSkolemPositions 2 := by
    rw [← hEeq, List.mem_toFinset]
    exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_of_mem _ List.mem_cons_self⟩
  simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hp1 hp2
  omega

lemma pos3_mem_cases {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 11)
    (h3 : x ≠ 3) (h6 : x ≠ 6) (h9 : x ≠ 9) :
    x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 7 ∨ x = 8 ∨ x = 10 ∨ x = 11 := by
  match x with
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr (Or.inl rfl)
  | 3 => exact absurd rfl h3
  | 4 => exact Or.inr (Or.inr (Or.inl rfl))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 6 => exact absurd rfl h6
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 8 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 9 => exact absurd rfl h9
  | 10 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 11 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | 0 => exact absurd h1 (by omega)
  | _ + 12 => exact absurd h2 (by omega)

lemma pair3_diff_mod1 {a b : ℕ}
    (ha : 1 ≤ a ∧ a ≤ 11 ∧ a ≠ 3 ∧ a ≠ 6 ∧ a ≠ 9)
    (hb : 1 ≤ b ∧ b ≤ 11 ∧ b ≠ 3 ∧ b ≠ 6 ∧ b ≠ 9)
    (hd : b - a = 1 ∨ b - a = 4) :
    (a = 1 ∨ a = 4 ∨ a = 7 ∨ a = 10) ∧ (b = 2 ∨ b = 5 ∨ b = 8 ∨ b = 11) := by
  have ha' := pos3_mem_cases ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  rcases hd with hd | hd <;>
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma pair3_diff_mod2 {a b : ℕ}
    (ha : 1 ≤ a ∧ a ≤ 11 ∧ a ≠ 3 ∧ a ≠ 6 ∧ a ≠ 9)
    (hb : 1 ≤ b ∧ b ≤ 11 ∧ b ≠ 3 ∧ b ≠ 6 ∧ b ≠ 9)
    (hd : b - a = 2 ∨ b - a = 5) :
    (a = 2 ∨ a = 5 ∨ a = 8 ∨ a = 11) ∧ (b = 1 ∨ b = 4 ∨ b = 7 ∨ b = 10) := by
  have ha' := pos3_mem_cases ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  rcases hd with hd | hd <;>
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem not_exists_three : ¬ ExistsThreeHookedNearSkolem 3 := by
  rintro ⟨P, _, hEnodup, hEeq, _, hDeq⟩
  have get_pair : ∀ d : ℕ, 1 ≤ d → d ≤ 5 → d ≠ 3 → ∃ p ∈ P, p.2 - p.1 = d := by
    intro d h1 h2 h3
    have hd : d ∈ nearSkolemDiffs 3 := by
      simp only [nearSkolemDiffs, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [← hDeq, List.mem_toFinset, List.mem_map] at hd
    exact hd
  obtain ⟨p1, hp1, hd1⟩ := get_pair 1 (by decide) (by decide) (by decide)
  obtain ⟨p2, hp2, hd2⟩ := get_pair 2 (by decide) (by decide) (by decide)
  obtain ⟨p4, hp4, hd4⟩ := get_pair 4 (by decide) (by decide) (by decide)
  obtain ⟨p5, hp5, hd5⟩ := get_pair 5 (by decide) (by decide) (by decide)
  have mem_pos : ∀ p ∈ P,
      (1 ≤ p.1 ∧ p.1 ≤ 11 ∧ p.1 ≠ 3 ∧ p.1 ≠ 6 ∧ p.1 ≠ 9) ∧
      (1 ≤ p.2 ∧ p.2 ≤ 11 ∧ p.2 ≠ 3 ∧ p.2 ≠ 6 ∧ p.2 ≠ 9) := by
    intro p hp
    have h1 : p.1 ∈ nearSkolemPositions 3 := by
      rw [← hEeq, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self⟩
    have h2 : p.2 ∈ nearSkolemPositions 3 := by
      rw [← hEeq, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_of_mem _ List.mem_cons_self⟩
    simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, not_or] at h1 h2
    exact ⟨⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2.1, h1.2.2.2⟩,
           ⟨h2.1.1, h2.1.2, h2.2.1, h2.2.2.1, h2.2.2.2⟩⟩
  have hpos1 := mem_pos p1 hp1
  have hpos2 := mem_pos p2 hp2
  have hpos4 := mem_pos p4 hp4
  have hpos5 := mem_pos p5 hp5
  obtain ⟨hp1a, hp1b⟩ := pair3_diff_mod1 hpos1.1 hpos1.2 (Or.inl hd1)
  obtain ⟨hp4a, hp4b⟩ := pair3_diff_mod1 hpos4.1 hpos4.2 (Or.inr hd4)
  obtain ⟨hp2a, hp2b⟩ := pair3_diff_mod2 hpos2.1 hpos2.2 (Or.inl hd2)
  obtain ⟨hp5a, hp5b⟩ := pair3_diff_mod2 hpos5.1 hpos5.2 (Or.inr hd5)
  have hd12 := nodup_flatMap_pair_disjoint hEnodup hp1 hp2
    (fun h => by have := h ▸ hd1; rw [hd2] at this; exact absurd this (by decide))
  have hd14 := nodup_flatMap_pair_disjoint hEnodup hp1 hp4
    (fun h => by have := h ▸ hd1; rw [hd4] at this; exact absurd this (by decide))
  have hd15 := nodup_flatMap_pair_disjoint hEnodup hp1 hp5
    (fun h => by have := h ▸ hd1; rw [hd5] at this; exact absurd this (by decide))
  have hd24 := nodup_flatMap_pair_disjoint hEnodup hp2 hp4
    (fun h => by have := h ▸ hd2; rw [hd4] at this; exact absurd this (by decide))
  have hd25 := nodup_flatMap_pair_disjoint hEnodup hp2 hp5
    (fun h => by have := h ▸ hd2; rw [hd5] at this; exact absurd this (by decide))
  have hd45 := nodup_flatMap_pair_disjoint hEnodup hp4 hp5
    (fun h => by have := h ▸ hd4; rw [hd5] at this; exact absurd this (by decide))
  have hsum1 : p1.1 + p4.1 + p2.2 + p5.2 = 22 :=
    sum_four_mod3_eq1 hp1a hp4a hp2b hp5b
      hd14.1 hd12.2.1 hd15.2.1 (Ne.symm hd24.2.2.1) hd45.2.1 hd25.2.2.2
  have hsum2 : p1.2 + p4.2 + p2.1 + p5.1 = 26 :=
    sum_four_mod3_eq2 hp1b hp4b hp2a hp5a
      hd14.2.2.2 hd12.2.2.1 hd15.2.2.1 (Ne.symm hd24.2.1) hd45.2.2.1 hd25.1
  clear hpos1 hpos2 hpos4 hpos5 hp1a hp1b hp4a hp4b hp2a hp2b hp5a hp5b
    hd12 hd14 hd15 hd24 hd25 hd45
  omega

/-! ### Complete Existence Spectrum Theorems -/

/-- Sufficiency spectrum theorem (Problem #29, Silvesan–Shalaby DCC 2012):
every `m ≥ 4` admits an order-`(2m - 1)` `m`-near Skolem sequence with three hooks at `(m, 2m, 3m)`. -/
theorem exists_threeHookedNearSkolem_of_four_le (m : ℕ) (hm : 4 ≤ m) :
    ExistsThreeHookedNearSkolem m := by
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hEq : m = 4 * (m / 4) := by omega
    rw [hEq]
    exact exists_mod0 (m / 4) (by omega)
  · have hEq : m = 4 * (m / 4) + 1 := by omega
    rw [hEq]
    exact exists_mod1 (m / 4) (by omega)
  · have hEq : m = 4 * (m / 4) + 2 := by omega
    rw [hEq]
    exact exists_mod2 (m / 4) (by omega)
  · have hEq : m = 4 * (m / 4) + 3 := by omega
    rw [hEq]
    exact exists_mod3 (m / 4) (by omega)

/-- Complete non-degenerate existence spectrum theorem for Problem #29 (Silvesan–Shalaby DCC 2012):
for all `m ≥ 2` (excluding the vacuous degenerate case `m = 1` with empty position and difference sets),
a three-hooked `m`-near Skolem sequence of order `2m - 1` exists iff `m ≥ 4`. -/
theorem exists_threeHookedNearSkolem_iff (m : ℕ) (hm : 2 ≤ m) :
    ExistsThreeHookedNearSkolem m ↔ 4 ≤ m := by
  constructor
  · intro hex
    by_contra hlt
    have hm23 : m = 2 ∨ m = 3 := by omega
    rcases hm23 with rfl | rfl
    · exact not_exists_two hex
    · exact not_exists_three hex
  · exact exists_threeHookedNearSkolem_of_four_le m

end Frontier.NearSkolem

end
