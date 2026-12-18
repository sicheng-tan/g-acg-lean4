module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Three-Hook Near-Skolem Sequences for `m ≡ 1 (mod 4)`

This module proves that for every `m ≥ 5` with `m ≡ 1 (mod 4)`, there exists an
order-`(2m - 1)` `m`-near Skolem sequence with three hooks at positions `(m, 2m, 3m)`.

The construction combines:
1. A lightweight algebraic `PairPartition P D` engine supporting disjoint union,
   affine scaling/translation, three parametric affine-ladder families
   (`palindromeLadder`, `step12Ladder`, `step21Ladder`), and a kernel-decidable
   finite-list constructor (`ofList`).
2. Explicit constructions of standard Skolem sequences (`k ≡ 0, 1 (mod 4)`),
   Langford sequences `L(2, k)` (`k ≡ 3 (mod 4)`), and near-Langford sequences
   `NL_A(k)` (`k ≡ 2 (mod 4), k ≥ 6`).
3. A zero-hole 3-block affine reduction for `m = 4k + 1` (`k ≥ 1`, with explicit
   base table at `m = 9`).
-/

@[expose] public section

/-- An order-`(2m - 1)` `m`-near Skolem sequence with three hooks at `(m, 2m, 3m)`. -/
def IsThreeHookNearSkolem (m : ℕ) (s : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 (4 * m - 1), s i = 0 ↔ i = m ∨ i = 2 * m ∨ i = 3 * m) ∧
  (∀ i ∈ Finset.Icc 1 (4 * m - 1),
    s i = 0 ∨ (1 ≤ s i ∧ s i ≤ 2 * m - 1 ∧ s i ≠ m)) ∧
  (∀ d ∈ (Finset.Icc 1 (2 * m - 1)).erase m,
    ∃ a ∈ Finset.Icc 1 (4 * m - 1),
      a + d ∈ Finset.Icc 1 (4 * m - 1) ∧
      ∀ i ∈ Finset.Icc 1 (4 * m - 1), s i = d ↔ i = a ∨ i = a + d)

namespace NearSkolemMod4Eq1

open Finset

/-! ### Arithmetic-progression and affine-image membership helpers -/

/-- The step-2 arithmetic progression `{a, a + 2, ..., a + 2(n - 1)}`. -/
def arith2 (a n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun i => a + 2 * i)

@[simp]
theorem mem_arith2 {a n x : ℕ} :
    x ∈ arith2 a n ↔ a ≤ x ∧ x < a + 2 * n ∧ x % 2 = a % 2 := by
  simp only [arith2, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(x - a) / 2, by omega, by omega⟩

theorem mem_image_affine2 {S : Finset ℕ} {c x : ℕ} :
    x ∈ S.image (fun y => c + 2 * y) ↔ c ≤ x ∧ x % 2 = c % 2 ∧ (x - c) / 2 ∈ S := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    have hdiv : (c + 2 * y - c) / 2 = y := by omega
    rwa [hdiv]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(x - c) / 2, h3, by omega⟩

theorem mem_image_mul2 {S : Finset ℕ} {x : ℕ} :
    x ∈ S.image (fun y => 2 * y) ↔ x % 2 = 0 ∧ x / 2 ∈ S := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by omega, ?_⟩
    have hdiv : 2 * y / 2 = y := by omega
    rwa [hdiv]
  · rintro ⟨h1, h2⟩
    exact ⟨x / 2, h2, by omega⟩

/-! ### PairPartition combinator library -/

/-- A set of ordered pairs `(a, b)` (`a < b`) whose endpoints partition `P` and whose
differences `b - a` biject onto `D`. -/
structure PairPartition (P D : Finset ℕ) where
  pairs : Finset (ℕ × ℕ)
  lt_of_mem : ∀ p ∈ pairs, p.1 < p.2
  disj_endpoints :
    Set.Pairwise (pairs : Set (ℕ × ℕ))
      (fun p q => Disjoint ({p.1, p.2} : Finset ℕ) {q.1, q.2})
  cover_pos : pairs.biUnion (fun p => ({p.1, p.2} : Finset ℕ)) = P
  inj_diff : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (pairs : Set (ℕ × ℕ))
  cover_diff : pairs.image (fun p => p.2 - p.1) = D

namespace PairPartition

/-- Transport a `PairPartition` along equalities of position and difference finsets. -/
def cast {P P' D D' : Finset ℕ} (hP : P = P') (hD : D = D')
    (X : PairPartition P D) : PairPartition P' D' where
  pairs := X.pairs
  lt_of_mem := X.lt_of_mem
  disj_endpoints := X.disj_endpoints
  cover_pos := X.cover_pos.trans hP
  inj_diff := X.inj_diff
  cover_diff := X.cover_diff.trans hD

/-- The empty `PairPartition`. -/
def empty : PairPartition ∅ ∅ where
  pairs := ∅
  lt_of_mem := by simp
  disj_endpoints := by rw [Finset.coe_empty]; exact Set.pairwise_empty _
  cover_pos := by simp
  inj_diff := by rw [Finset.coe_empty]; exact Set.injOn_empty _
  cover_diff := by simp

/-- A single-pair `PairPartition` for `a < b`. -/
def singleton (a b : ℕ) (hab : a < b) : PairPartition {a, b} {b - a} where
  pairs := {(a, b)}
  lt_of_mem := by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact hab
  disj_endpoints := by rw [Finset.coe_singleton]; exact Set.pairwise_singleton _ _
  cover_pos := by simp
  inj_diff := by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _
  cover_diff := by simp

/-- Disjoint union of two `PairPartition`s with disjoint positions and disjoint differences. -/
def disjUnion {P₁ D₁ P₂ D₂ : Finset ℕ}
    (X : PairPartition P₁ D₁) (Y : PairPartition P₂ D₂)
    (hP : Disjoint P₁ P₂) (hD : Disjoint D₁ D₂) :
    PairPartition (P₁ ∪ P₂) (D₁ ∪ D₂) where
  pairs := X.pairs ∪ Y.pairs
  lt_of_mem := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact X.lt_of_mem p h
    · exact Y.lt_of_mem p h
  disj_endpoints := by
    have subX : ∀ p ∈ X.pairs, ({p.1, p.2} : Finset ℕ) ⊆ P₁ := by
      intro p hp x hx
      rw [← X.cover_pos]
      exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
    have subY : ∀ q ∈ Y.pairs, ({q.1, q.2} : Finset ℕ) ⊆ P₂ := by
      intro q hq x hx
      rw [← Y.cover_pos]
      exact Finset.mem_biUnion.mpr ⟨q, hq, hx⟩
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_union] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact X.disj_endpoints (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) hpq
    · exact Disjoint.mono (subX p hp) (subY q hq) hP
    · exact Disjoint.mono (subY p hp) (subX q hq) hP.symm
    · exact Y.disj_endpoints (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) hpq
  cover_pos := by
    rw [Finset.union_biUnion, X.cover_pos, Y.cover_pos]
  inj_diff := by
    have diffX : ∀ p ∈ X.pairs, p.2 - p.1 ∈ D₁ := by
      intro p hp
      rw [← X.cover_diff]
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have diffY : ∀ q ∈ Y.pairs, q.2 - q.1 ∈ D₂ := by
      intro q hq
      rw [← Y.cover_diff]
      exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_union] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact X.inj_diff (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) heq
    · exfalso
      dsimp only at heq
      have h1 := diffX p hp
      have h2 := diffY q hq
      rw [← heq] at h2
      exact Finset.disjoint_left.mp hD h1 h2
    · exfalso
      dsimp only at heq
      have h1 := diffX q hq
      have h2 := diffY p hp
      rw [heq] at h2
      exact Finset.disjoint_left.mp hD h1 h2
    · exact Y.inj_diff (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) heq
  cover_diff := by
    rw [Finset.image_union, X.cover_diff, Y.cover_diff]

/-- Positive affine transformation `(a, b) ↦ (c + s * a, c + s * b)`. -/
def mapAffine (c s : ℕ) (hs : 0 < s) {P D : Finset ℕ} (X : PairPartition P D) :
    PairPartition (P.image (fun x => c + s * x)) (D.image (fun d => s * d)) where
  pairs := X.pairs.image (fun p => (c + s * p.1, c + s * p.2))
  lt_of_mem := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (X.lt_of_mem q hq) hs) c
  disj_endpoints := by
    have hinj : Function.Injective (fun x : ℕ => c + s * x) := by
      intro x y h
      exact Nat.mul_left_cancel hs (Nat.add_left_cancel h)
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_image] at hp hq
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rcases hq with ⟨q₀, hq₀, rfl⟩
    have hne : p₀ ≠ q₀ := fun h => hpq (by subst h; rfl)
    have hdisj := X.disj_endpoints (Finset.mem_coe.mpr hp₀) (Finset.mem_coe.mpr hq₀) hne
    dsimp only at hdisj
    rw [Finset.disjoint_left] at hdisj ⊢
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with hy | hy
    · exact hdisj (by simp : p₀.1 ∈ ({p₀.1, p₀.2} : Finset ℕ)) (by simp [hinj hy])
    · exact hdisj (by simp : p₀.1 ∈ ({p₀.1, p₀.2} : Finset ℕ)) (by simp [hinj hy])
    · exact hdisj (by simp : p₀.2 ∈ ({p₀.1, p₀.2} : Finset ℕ)) (by simp [hinj hy])
    · exact hdisj (by simp : p₀.2 ∈ ({p₀.1, p₀.2} : Finset ℕ)) (by simp [hinj hy])
  cover_pos := by
    ext x
    conv_rhs => rw [← X.cover_pos]
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
      dsimp only at hx
      rcases hx with rfl | rfl
      · exact ⟨p.1, ⟨p, hp, Or.inl rfl⟩, rfl⟩
      · exact ⟨p.2, ⟨p, hp, Or.inr rfl⟩, rfl⟩
    · rintro ⟨y, ⟨p, hp, hy⟩, rfl⟩
      rcases hy with rfl | rfl
      · exact ⟨(c + s * p.1, c + s * p.2), ⟨p, hp, rfl⟩, Or.inl rfl⟩
      · exact ⟨(c + s * p.1, c + s * p.2), ⟨p, hp, rfl⟩, Or.inr rfl⟩
  inj_diff := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_image] at hp hq
    rcases hp with ⟨p₀, hp₀, rfl⟩
    rcases hq with ⟨q₀, hq₀, rfl⟩
    dsimp only at heq
    rw [Nat.add_sub_add_left, Nat.add_sub_add_left,
      ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib] at heq
    have hd : p₀.2 - p₀.1 = q₀.2 - q₀.1 := Nat.mul_left_cancel hs heq
    have hEq : p₀ = q₀ := X.inj_diff (Finset.mem_coe.mpr hp₀) (Finset.mem_coe.mpr hq₀) hd
    subst hEq
    rfl
  cover_diff := by
    ext d
    conv_rhs => rw [← X.cover_diff]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p.2 - p.1, ⟨p, hp, rfl⟩, ?_⟩
      dsimp only
      rw [Nat.add_sub_add_left, Nat.mul_sub_left_distrib]
    · rintro ⟨d₀, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨(c + s * p.1, c + s * p.2), ⟨p, hp, rfl⟩, ?_⟩
      dsimp only
      rw [Nat.add_sub_add_left, Nat.mul_sub_left_distrib]

/-! ### Three parametric affine-ladder constructors -/

/-- Palindrome ladder `(p₀ + (n - 1 - i), q₀ + i)` for `i ∈ range n`. -/
def palindromeLadder (p₀ q₀ n : ℕ) (hpq : p₀ + n ≤ q₀) :
    PairPartition (Finset.Ico p₀ (p₀ + n) ∪ Finset.Ico q₀ (q₀ + n))
      (arith2 (q₀ + 1 - p₀ - n) n) where
  pairs := (Finset.range n).image (fun i => (p₀ + (n - 1 - i), q₀ + i))
  lt_of_mem := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    simp only [Finset.mem_range] at hi
    dsimp only
    omega
  disj_endpoints := by
    intro p hp q hq hpq'
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hp hq
    rcases hp with ⟨i, _hi, rfl⟩
    rcases hq with ⟨j, _hj, rfl⟩
    have hij : i ≠ j := fun h => hpq' (by subst h; rfl)
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  cover_pos := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_Ico]
    constructor
    · rintro ⟨_, ⟨i, _hi, rfl⟩, hx⟩
      dsimp only at hx
      omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨(x, q₀ + (p₀ + n - 1 - x)),
          ⟨p₀ + n - 1 - x, by omega, Prod.ext (by omega) rfl⟩, Or.inl rfl⟩
      · refine ⟨(p₀ + (n - 1 - (x - q₀)), x),
          ⟨x - q₀, by omega, Prod.ext rfl (by omega)⟩, Or.inr rfl⟩
  inj_diff := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hp hq
    rcases hp with ⟨i, _hi, rfl⟩
    rcases hq with ⟨j, _hj, rfl⟩
    dsimp only at heq
    have hij : i = j := by omega
    subst hij
    rfl
  cover_diff := by
    ext d
    simp only [Finset.mem_image, Finset.mem_range, mem_arith2]
    constructor
    · rintro ⟨_, ⟨i, _hi, rfl⟩, rfl⟩
      dsimp only
      omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(p₀ + (n - 1 - (d - (q₀ + 1 - p₀ - n)) / 2),
        q₀ + (d - (q₀ + 1 - p₀ - n)) / 2),
        ⟨(d - (q₀ + 1 - p₀ - n)) / 2, by omega, rfl⟩, ?_⟩
      dsimp only
      omega

/-- Step-(1, 2) ladder `(a₀ + i, b₀ + 2 * i)` for `i ∈ range n`. -/
def step12Ladder (a₀ b₀ n : ℕ) (hab : a₀ + n ≤ b₀) :
    PairPartition (Finset.Ico a₀ (a₀ + n) ∪ arith2 b₀ n)
      (Finset.Ico (b₀ - a₀) (b₀ - a₀ + n)) where
  pairs := (Finset.range n).image (fun i => (a₀ + i, b₀ + 2 * i))
  lt_of_mem := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _hi, rfl⟩
    simp only [Finset.mem_range] at _hi
    dsimp only
    omega
  disj_endpoints := by
    intro p hp q hq hpq'
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hp hq
    rcases hp with ⟨i, _hi, rfl⟩
    rcases hq with ⟨j, _hj, rfl⟩
    have hij : i ≠ j := fun h => hpq' (by subst h; rfl)
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  cover_pos := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_Ico, mem_arith2]
    constructor
    · rintro ⟨_, ⟨i, _hi, rfl⟩, hx⟩
      dsimp only at hx
      omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · refine ⟨(x, b₀ + 2 * (x - a₀)),
          ⟨x - a₀, by omega, Prod.ext (by omega) rfl⟩, Or.inl rfl⟩
      · refine ⟨(a₀ + (x - b₀) / 2, x),
          ⟨(x - b₀) / 2, by omega, Prod.ext rfl (by omega)⟩, Or.inr rfl⟩
  inj_diff := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hp hq
    rcases hp with ⟨i, _hi, rfl⟩
    rcases hq with ⟨j, _hj, rfl⟩
    dsimp only at heq
    have hij : i = j := by omega
    subst hij
    rfl
  cover_diff := by
    ext d
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, ⟨i, _hi, rfl⟩, rfl⟩
      dsimp only
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨(a₀ + (d - (b₀ - a₀)), b₀ + 2 * (d - (b₀ - a₀))),
        ⟨d - (b₀ - a₀), by omega, rfl⟩, ?_⟩
      dsimp only
      omega

/-- Step-(2, 1) ladder `(a₀ + 2 * i, b₀ + i)` for `i ∈ range n`. -/
def step21Ladder (a₀ b₀ n : ℕ) (hab : a₀ + 2 * n ≤ b₀) :
    PairPartition (arith2 a₀ n ∪ Finset.Ico b₀ (b₀ + n))
      (Finset.Ico (b₀ - a₀ + 1 - n) (b₀ - a₀ + 1)) where
  pairs := (Finset.range n).image (fun i => (a₀ + 2 * i, b₀ + i))
  lt_of_mem := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _hi, rfl⟩
    simp only [Finset.mem_range] at _hi
    dsimp only
    omega
  disj_endpoints := by
    intro p hp q hq hpq'
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hp hq
    rcases hp with ⟨i, _hi, rfl⟩
    rcases hq with ⟨j, _hj, rfl⟩
    have hij : i ≠ j := fun h => hpq' (by subst h; rfl)
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  cover_pos := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_Ico, mem_arith2]
    constructor
    · rintro ⟨_, ⟨i, _hi, rfl⟩, hx⟩
      dsimp only at hx
      omega
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · refine ⟨(x, b₀ + (x - a₀) / 2),
          ⟨(x - a₀) / 2, by omega, Prod.ext (by omega) rfl⟩, Or.inl rfl⟩
      · refine ⟨(a₀ + 2 * (x - b₀), x),
          ⟨x - b₀, by omega, Prod.ext rfl (by omega)⟩, Or.inr rfl⟩
  inj_diff := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hp hq
    rcases hp with ⟨i, _hi, rfl⟩
    rcases hq with ⟨j, _hj, rfl⟩
    dsimp only at heq
    have hij : i = j := by omega
    subst hij
    rfl
  cover_diff := by
    ext d
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, ⟨i, _hi, rfl⟩, rfl⟩
      dsimp only
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨(a₀ + 2 * ((b₀ - a₀) - d), b₀ + ((b₀ - a₀) - d)),
        ⟨(b₀ - a₀) - d, by omega, rfl⟩, ?_⟩
      dsimp only
      omega

/-! ### Kernel-decidable finite-list constructor -/

/-- Simple computable check that every element of a list satisfies a boolean predicate. -/
def allCheck {α : Type*} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: t => if p a then allCheck p t else false

theorem forall_of_allCheck {α : Type*} {p : α → Bool} {l : List α}
    (h : allCheck p l = true) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil =>
    intro _ hx
    cases hx
  | cons a t ih =>
    dsimp only [allCheck] at h
    cases ha : p a with
    | false =>
      rw [ha] at h
      cases h
    | true =>
      rw [ha] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih h x hx

theorem pairwise_disjoint_of_nodup_flatMap {L : List (ℕ × ℕ)}
    (h : (L.flatMap (fun p => [p.1, p.2])).Nodup) :
    ∀ p ∈ L, ∀ q ∈ L, p ≠ q → Disjoint ({p.1, p.2} : Finset ℕ) {q.1, q.2} := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at h
    rcases h with ⟨⟨_, h1⟩, h2, ht⟩
    intro p hp q hq hpq
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · exact absurd rfl hpq
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hxt : x ∈ t.flatMap (fun r => [r.1, r.2]) :=
        List.mem_flatMap.mpr ⟨q, hq', by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact hy⟩
      rcases hx with rfl | rfl
      · exact h1 hxt
      · exact h2 hxt
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hxt : x ∈ t.flatMap (fun r => [r.1, r.2]) :=
        List.mem_flatMap.mpr ⟨p, hp', by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact hx⟩
      rcases hy with rfl | rfl
      · exact h1 hxt
      · exact h2 hxt
    · exact ih ht p hp' q hq' hpq

/-- Decidable validity predicate for a finite list of pairs against position and diff lists. -/
abbrev ValidPairs (L : List (ℕ × ℕ)) (P D : List ℕ) : Prop :=
  allCheck (fun p => decide (p.1 < p.2)) L = true ∧
  (L.flatMap (fun p => [p.1, p.2])).Nodup ∧
  (L.map (fun p => p.2 - p.1)).Nodup ∧
  allCheck (fun x => decide (x ∈ P)) (L.flatMap (fun p => [p.1, p.2])) = true ∧
  allCheck (fun x => decide (x ∈ L.flatMap (fun p => [p.1, p.2]))) P = true ∧
  allCheck (fun d => decide (d ∈ D)) (L.map (fun p => p.2 - p.1)) = true ∧
  allCheck (fun d => decide (d ∈ L.map (fun p => p.2 - p.1))) D = true

/-- Construct a `PairPartition` from a finite list verified by kernel `decide`. -/
def ofList (L : List (ℕ × ℕ)) (P D : List ℕ) {PF DF : Finset ℕ}
    (hcheck : ValidPairs L P D)
    (hP : P.toFinset = PF) (hD : D.toFinset = DF) : PairPartition PF DF := by
  rcases hcheck with ⟨hlt, hpos_nd, hdiff_nd, hpos1, hpos2, hdiff1, hdiff2⟩
  have hlt' : ∀ p ∈ L, p.1 < p.2 := fun p hp =>
    decide_eq_true_eq.mp (forall_of_allCheck hlt p hp)
  have hpos1' : ∀ x ∈ L.flatMap (fun p => [p.1, p.2]), x ∈ P := fun x hx =>
    decide_eq_true_eq.mp (forall_of_allCheck hpos1 x hx)
  have hpos2' : ∀ x ∈ P, x ∈ L.flatMap (fun p => [p.1, p.2]) := fun x hx =>
    decide_eq_true_eq.mp (forall_of_allCheck hpos2 x hx)
  have hdiff1' : ∀ d ∈ L.map (fun p => p.2 - p.1), d ∈ D := fun d hd =>
    decide_eq_true_eq.mp (forall_of_allCheck hdiff1 d hd)
  have hdiff2' : ∀ d ∈ D, d ∈ L.map (fun p => p.2 - p.1) := fun d hd =>
    decide_eq_true_eq.mp (forall_of_allCheck hdiff2 d hd)
  refine
    { pairs := L.toFinset
      lt_of_mem := fun p hp => hlt' p (List.mem_toFinset.mp hp)
      disj_endpoints := ?_
      cover_pos := ?_
      inj_diff := ?_
      cover_diff := ?_ }
  · intro p hp q hq hpq
    rw [Finset.mem_coe, List.mem_toFinset] at hp hq
    exact pairwise_disjoint_of_nodup_flatMap hpos_nd p hp q hq hpq
  · rw [← hP]
    ext x
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, hx⟩
      exact hpos1' x (List.mem_flatMap.mpr ⟨p, hp, by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact hx⟩)
    · intro hx
      rcases List.mem_flatMap.mp (hpos2' x hx) with ⟨p, hp, hxp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
      exact ⟨p, hp, hxp⟩
  · intro p hp q hq heq
    rw [Finset.mem_coe, List.mem_toFinset] at hp hq
    exact List.inj_on_of_nodup_map hdiff_nd hp hq heq
  · rw [← hD]
    ext d
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hdiff1' (p.2 - p.1) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    · intro hd
      exact List.mem_map.mp (hdiff2' d hd)

/-! ### Sequence bridge to `IsThreeHookNearSkolem` -/

/-- Valid positions in `1 .. 4m - 1` avoiding the three hooks `{m, 2m, 3m}`. -/
def targetPositions (m : ℕ) : Finset ℕ :=
  (((Finset.Icc 1 (4 * m - 1)).erase m).erase (2 * m)).erase (3 * m)

/-- Required differences in `1 .. 2m - 1` excluding `m`. -/
def targetDiffs (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * m - 1)).erase m

/-- Convert a `PairPartition` into its indicator sequence `s : ℕ → ℕ`. -/
def toSeq {P D : Finset ℕ} (X : PairPartition P D) (i : ℕ) : ℕ :=
  ∑ p ∈ X.pairs, if i = p.1 ∨ i = p.2 then p.2 - p.1 else 0

theorem toSeq_eq_zero_of_notMem {P D : Finset ℕ} (X : PairPartition P D)
    {i : ℕ} (hi : i ∉ P) : toSeq X i = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  have hnot : ¬ (i = p.1 ∨ i = p.2) := by
    intro h
    apply hi
    rw [← X.cover_pos]
    exact Finset.mem_biUnion.mpr ⟨p, hp, by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h⟩
  exact ite_eq_right hnot

theorem toSeq_eq_diff_of_mem {P D : Finset ℕ} (X : PairPartition P D)
    {p : ℕ × ℕ} (hp : p ∈ X.pairs) {i : ℕ} (hi : i = p.1 ∨ i = p.2) :
    toSeq X i = p.2 - p.1 := by
  unfold toSeq
  rw [Finset.sum_eq_single_of_mem p hp]
  · exact ite_eq_left hi
  · intro q hq hqp
    have hdisj := X.disj_endpoints (Finset.mem_coe.mpr hq) (Finset.mem_coe.mpr hp) hqp
    have hnot : ¬ (i = q.1 ∨ i = q.2) := by
      intro h
      exact Finset.disjoint_left.mp hdisj
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact h)
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hi)
    exact ite_eq_right hnot

theorem isThreeHookNearSkolem_toSeq (m : ℕ)
    (X : PairPartition (targetPositions m) (targetDiffs m)) :
    IsThreeHookNearSkolem m (toSeq X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    constructor
    · intro hzero
      by_contra hnh
      have hip : i ∈ targetPositions m := by
        simp only [targetPositions, Finset.mem_erase]
        refine ⟨?_, ?_, ?_, hi⟩
        · intro h; exact hnh (Or.inr (Or.inr h))
        · intro h; exact hnh (Or.inr (Or.inl h))
        · intro h; exact hnh (Or.inl h)
      rw [← X.cover_pos] at hip
      rcases Finset.mem_biUnion.mp hip with ⟨p, hp, hpi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpi
      have hval := toSeq_eq_diff_of_mem X hp hpi
      have hlt := X.lt_of_mem p hp
      omega
    · intro hhook
      apply toSeq_eq_zero_of_notMem X
      simp only [targetPositions, Finset.mem_erase]
      rintro ⟨h3, h2, h1, _⟩
      rcases hhook with rfl | rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl
  · intro i _hi
    by_cases hip : i ∈ targetPositions m
    · right
      rw [← X.cover_pos] at hip
      rcases Finset.mem_biUnion.mp hip with ⟨p, hp, hpi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpi
      rw [toSeq_eq_diff_of_mem X hp hpi]
      have hd : p.2 - p.1 ∈ targetDiffs m := by
        rw [← X.cover_diff]
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      simp only [targetDiffs, Finset.mem_erase, Finset.mem_Icc] at hd
      omega
    · left
      exact toSeq_eq_zero_of_notMem X hip
  · intro d hd
    have hd' : d ∈ targetDiffs m := hd
    rw [← X.cover_diff] at hd'
    rcases Finset.mem_image.mp hd' with ⟨p, hp, hpd⟩
    have hlt := X.lt_of_mem p hp
    have hp1 : p.1 ∈ targetPositions m := by
      rw [← X.cover_pos]
      exact Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
    have hp2 : p.2 ∈ targetPositions m := by
      rw [← X.cover_pos]
      exact Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
    simp only [targetPositions, Finset.mem_erase] at hp1 hp2
    have hsum : p.1 + d = p.2 := by omega
    refine ⟨p.1, hp1.2.2.2, by rw [hsum]; exact hp2.2.2.2, ?_⟩
    intro i _hi
    constructor
    · intro hsi
      have hdpos : 1 ≤ d := by
        simp only [Finset.mem_erase, Finset.mem_Icc] at hd
        omega
      have hip : i ∈ targetPositions m := by
        by_contra hnot
        have hzero := toSeq_eq_zero_of_notMem X hnot
        omega
      rw [← X.cover_pos] at hip
      rcases Finset.mem_biUnion.mp hip with ⟨q, hq, hqi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqi
      have hval := toSeq_eq_diff_of_mem X hq hqi
      have hqp : q = p :=
        X.inj_diff (Finset.mem_coe.mpr hq) (Finset.mem_coe.mpr hp)
          (hval.symm.trans (hsi.trans hpd.symm))
      subst hqp
      rw [hsum]
      exact hqi
    · intro hi'
      rw [hsum] at hi'
      rw [toSeq_eq_diff_of_mem X hp hi', hpd]

end PairPartition

/-! ### Subgoal 2: Standard Skolem sequences for `k ≡ 0, 1 (mod 4)` -/

open PairPartition

/-- Standard Skolem sequence of order `k = 4s` for `s ≥ 2`. -/
def skolem4s (s : ℕ) (hs : 2 ≤ s) :
    PairPartition (Finset.Icc 1 (2 * (4 * s))) (Finset.Icc 1 (4 * s)) :=
  let L1 := palindromeLadder (4 * s) (6 * s + 1) (2 * s) (by omega)
  let L2 := palindromeLadder 1 (3 * s) (s - 1) (by omega)
  let L3 := palindromeLadder (s + 2) (2 * s + 2) (s - 2) (by omega)
  let S1 := singleton (2 * s + 1) (6 * s) (by omega)
  let S2 := singleton s (s + 1) (by omega)
  let S3 := singleton (2 * s) (4 * s - 1) (by omega)
  let A := cast (P' := Finset.Ico 1 (s + 2) ∪ Finset.Ico (3 * s) (4 * s - 1))
      (D' := {1} ∪ arith2 (2 * s + 1) (s - 1))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion L2 S2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let B := cast (P' := Finset.Ico (s + 2) (2 * s + 1) ∪ Finset.Ico (2 * s + 2) (3 * s) ∪ {4 * s - 1})
      (D' := arith2 3 (s - 1))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion L3 S3
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let AB := cast (P' := Finset.Ico 1 (2 * s + 1) ∪ Finset.Ico (2 * s + 2) (4 * s))
      (D' := arith2 1 (2 * s - 1))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion A B
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let OddPart := cast (P' := Finset.Ico 1 (4 * s) ∪ {6 * s})
      (D' := arith2 1 (2 * s))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion AB S1
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  cast
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_Icc]; omega)
    (disjUnion L1 OddPart
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2] at hx hy; omega))

/-- Standard Skolem sequence of order `k = 4s + 1` for `s ≥ 2`. -/
def skolem4s1 (s : ℕ) (hs : 2 ≤ s) :
    PairPartition (Finset.Icc 1 (2 * (4 * s + 1))) (Finset.Icc 1 (4 * s + 1)) :=
  let L1 := palindromeLadder (4 * s + 2) (6 * s + 3) (2 * s) (by omega)
  let L2 := palindromeLadder 1 (3 * s + 1) s (by omega)
  let L3 := palindromeLadder (s + 3) (2 * s + 3) (s - 2) (by omega)
  let S1 := singleton (2 * s + 1) (6 * s + 2) (by omega)
  let S2 := singleton (s + 1) (s + 2) (by omega)
  let S3 := singleton (2 * s + 2) (4 * s + 1) (by omega)
  let A := cast (P' := Finset.Ico 1 (s + 3) ∪ Finset.Ico (3 * s + 1) (4 * s + 1))
      (D' := {1} ∪ arith2 (2 * s + 1) s)
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion L2 S2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let B := cast (P' := Finset.Ico (s + 3) (2 * s + 1) ∪ Finset.Ico (2 * s + 2) (3 * s + 1) ∪ {4 * s + 1})
      (D' := arith2 3 (s - 1))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion L3 S3
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let AB := cast (P' := Finset.Ico 1 (2 * s + 1) ∪ Finset.Ico (2 * s + 2) (4 * s + 2))
      (D' := arith2 1 (2 * s))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion A B
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let OddPart := cast (P' := Finset.Ico 1 (4 * s + 2) ∪ {6 * s + 2})
      (D' := arith2 1 (2 * s + 1))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion AB S1
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  cast
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_Icc]; omega)
    (disjUnion L1 OddPart
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2] at hx hy; omega))

/-- Standard Skolem sequence for every `k` with `k % 4 = 0 ∨ k % 4 = 1`. -/
def skolem (k : ℕ) (hk : k % 4 = 0 ∨ k % 4 = 1) :
    PairPartition (Finset.Icc 1 (2 * k)) (Finset.Icc 1 k) :=
  if h0 : k = 0 then
    cast (P := ∅) (D := ∅)
      (by
        subst h0
        ext x
        rw [Finset.mem_Icc]
        exact ⟨fun h => absurd h (Finset.notMem_empty x), fun ⟨h1, h2⟩ => False.elim (by omega)⟩)
      (by
        subst h0
        ext x
        rw [Finset.mem_Icc]
        exact ⟨fun h => absurd h (Finset.notMem_empty x), fun ⟨h1, h2⟩ => False.elim (by omega)⟩)
      empty
  else if h1 : k = 1 then
    cast
      (by subst h1; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega)
      (by subst h1; ext x; simp only [Finset.mem_singleton, Finset.mem_Icc]; omega)
      (singleton 1 2 (by omega))
  else if h4 : k = 4 then
    cast (by rw [h4]) (by rw [h4])
      (ofList [(1, 2), (3, 6), (4, 8), (5, 7)]
        (List.range' 1 8) (List.range' 1 4) (by decide)
        (PF := Finset.Icc 1 (2 * 4)) (DF := Finset.Icc 1 4)
        (by ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega)
        (by ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega))
  else if h5 : k = 5 then
    cast (by rw [h5]) (by rw [h5])
      (ofList [(1, 6), (2, 4), (3, 7), (5, 8), (9, 10)]
        (List.range' 1 10) (List.range' 1 5) (by decide)
        (PF := Finset.Icc 1 (2 * 5)) (DF := Finset.Icc 1 5)
        (by ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega)
        (by ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega))
  else if hmod : k % 4 = 0 then
    have heq : 4 * (k / 4) = k := by omega
    cast (by rw [heq]) (by rw [heq]) (skolem4s (k / 4) (by omega))
  else
    have heq : 4 * (k / 4) + 1 = k := by omega
    cast (by rw [heq]) (by rw [heq]) (skolem4s1 (k / 4) (by omega))

/-! ### Subgoal 3: Langford `L(2, k)` and Near-Langford `NL_A(k)` sequences -/

/-- Langford sequence `L(2, k)` of order `k = 4s + 3` for `s ≥ 2`. -/
def langford2_4s3 (s : ℕ) (hs : 2 ≤ s) :
    PairPartition (Finset.Icc 1 (2 * (4 * s + 3))) (Finset.Icc 2 (4 * s + 3 + 1)) :=
  let L1 := palindromeLadder (s + 2) (2 * s + 2) (s - 1) (by omega)
  let L2 := palindromeLadder 1 (3 * s + 4) s (by omega)
  let L3 := palindromeLadder (5 * s + 5) (6 * s + 6) (s - 1) (by omega)
  let L4 := palindromeLadder (4 * s + 4) (7 * s + 6) s (by omega)
  let S1 := singleton (s + 1) (3 * s + 1) (by omega)
  let S2 := singleton (3 * s + 3) (5 * s + 4) (by omega)
  let S3 := singleton (6 * s + 4) (8 * s + 6) (by omega)
  let S4 := singleton (3 * s + 2) (7 * s + 5) (by omega)
  let S5 := singleton (2 * s + 1) (6 * s + 5) (by omega)
  let E1 := cast (P' := Finset.Ico (s + 1) (2 * s + 1) ∪ Finset.Ico (2 * s + 2) (3 * s + 2))
      (D' := arith2 2 s)
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion L1 S1
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let E2 := cast (P' := Finset.Ico 1 (2 * s + 1) ∪ Finset.Ico (2 * s + 2) (3 * s + 2) ∪ Finset.Ico (3 * s + 4) (4 * s + 4))
      (D' := arith2 2 s ∪ arith2 (2 * s + 4) s)
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2]; omega)
    (disjUnion E1 L2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2] at hx hy; omega))
  let S35 := disjUnion S3 S5
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega)
  let EvenPart := cast
      (P' := Finset.Ico 1 (3 * s + 2) ∪ Finset.Ico (3 * s + 4) (4 * s + 4) ∪ {6 * s + 4, 6 * s + 5, 8 * s + 6})
      (D' := arith2 2 (2 * s + 2))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion E2 S35
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let O1 := cast (P' := Finset.Ico (5 * s + 4) (6 * s + 4) ∪ Finset.Ico (6 * s + 6) (7 * s + 5) ∪ {3 * s + 3})
      (D' := arith2 3 s)
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion L3 S2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let O2 := cast (P' := Finset.Ico (4 * s + 4) (5 * s + 4) ∪ Finset.Ico (7 * s + 5) (8 * s + 6) ∪ {3 * s + 2})
      (D' := arith2 (2 * s + 3) (s + 1))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion L4 S4
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let OddPart := cast
      (P' := Finset.Ico (3 * s + 2) (3 * s + 4) ∪ Finset.Ico (4 * s + 4) (6 * s + 4) ∪ Finset.Ico (6 * s + 6) (8 * s + 6))
      (D' := arith2 3 (2 * s + 1))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2]; omega)
    (disjUnion O1 O2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2] at hx hy; omega))
  cast
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_Icc]; omega)
    (disjUnion EvenPart OddPart
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2] at hx hy; omega))

/-- Langford sequence `L(2, k)` for every `k` with `k % 4 = 3`. -/
def langford2 (k : ℕ) (hk : k % 4 = 3) :
    PairPartition (Finset.Icc 1 (2 * k)) (Finset.Icc 2 (k + 1)) :=
  if h3 : k = 3 then
    cast (by rw [h3]) (by rw [h3])
      (ofList [(1, 5), (2, 4), (3, 6)]
        (List.range' 1 6) (List.range' 2 3) (by decide)
        (PF := Finset.Icc 1 (2 * 3)) (DF := Finset.Icc 2 (3 + 1))
        (by ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega)
        (by ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega))
  else if h7 : k = 7 then
    cast (by rw [h7]) (by rw [h7])
      (ofList [(1, 9), (2, 6), (3, 10), (4, 7), (5, 11), (8, 13), (12, 14)]
        (List.range' 1 14) (List.range' 2 7) (by decide)
        (PF := Finset.Icc 1 (2 * 7)) (DF := Finset.Icc 2 (7 + 1))
        (by ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega)
        (by ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega))
  else
    have heq : 4 * (k / 4) + 3 = k := by omega
    cast (by rw [heq]) (by rw [heq]) (langford2_4s3 (k / 4) (by omega))

/-- Near-Langford sequence `NL_A(k)` of order `k = 4s + 2` for `s ≥ 2`. -/
def nearLangfordA_4s2 (s : ℕ) (hs : 2 ≤ s) :
    PairPartition (Finset.Icc 1 (2 * (4 * s + 2)))
      (Finset.Icc 2 (4 * s + 2) ∪ {4 * s + 2 + 2}) :=
  let L1 := palindromeLadder (s + 1) (2 * s + 1) (s - 1) (by omega)
  let L2 := palindromeLadder 1 (3 * s + 3) (s - 1) (by omega)
  let L3 := palindromeLadder (5 * s + 4) (6 * s + 5) (s - 1) (by omega)
  let L4 := palindromeLadder (4 * s + 3) (7 * s + 5) s (by omega)
  let S1 := singleton s (3 * s) (by omega)
  let S2 := singleton (4 * s + 2) (6 * s + 3) (by omega)
  let S3 := singleton (3 * s + 1) (5 * s + 3) (by omega)
  let S4 := singleton (3 * s + 2) (7 * s + 4) (by omega)
  let S5 := singleton (2 * s) (6 * s + 4) (by omega)
  let E1 := cast (P' := Finset.Ico s (2 * s) ∪ Finset.Ico (2 * s + 1) (3 * s + 1))
      (D' := arith2 2 s)
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion L1 S1
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let L2S5 := disjUnion L2 S5
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega)
  let E2 := cast (P' := Finset.Ico 1 (3 * s + 1) ∪ Finset.Ico (3 * s + 3) (4 * s + 2) ∪ {6 * s + 4})
      (D' := arith2 2 s ∪ arith2 (2 * s + 4) (s - 1) ∪ {4 * s + 4})
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion E1 L2S5
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let S34 := disjUnion S3 S4
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega)
  let EvenPart := cast
      (P' := Finset.Ico 1 (4 * s + 2) ∪ {5 * s + 3, 6 * s + 4, 7 * s + 4})
      (D' := arith2 2 (2 * s + 1) ∪ {4 * s + 4})
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion E2 S34
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let O1 := cast (P' := Finset.Ico (5 * s + 4) (6 * s + 4) ∪ Finset.Ico (6 * s + 5) (7 * s + 4) ∪ {4 * s + 2})
      (D' := arith2 3 s)
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion L3 S2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2, Finset.mem_singleton] at hx hy; omega))
  let OddPart := cast
      (P' := Finset.Ico (4 * s + 2) (5 * s + 3) ∪ Finset.Ico (5 * s + 4) (6 * s + 4) ∪
        Finset.Ico (6 * s + 5) (7 * s + 4) ∪ Finset.Ico (7 * s + 5) (8 * s + 5))
      (D' := arith2 3 (2 * s))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2]; omega)
    (disjUnion O1 L4
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2] at hx hy; omega))
  cast
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_Icc, Finset.mem_singleton]; omega)
    (disjUnion EvenPart OddPart
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton] at hx hy; omega))

/-- Near-Langford sequence `NL_A(k)` for every `k ≥ 6` with `k % 4 = 2`. -/
def nearLangfordA (k : ℕ) (hk6 : 6 ≤ k) (hk : k % 4 = 2) :
    PairPartition (Finset.Icc 1 (2 * k)) (Finset.Icc 2 k ∪ {k + 2}) :=
  if h6 : k = 6 then
    cast (by rw [h6]) (by rw [h6])
      (ofList [(1, 9), (2, 7), (3, 6), (4, 8), (5, 11), (10, 12)]
        (List.range' 1 12) [2, 3, 4, 5, 6, 8] (by decide)
        (PF := Finset.Icc 1 (2 * 6)) (DF := Finset.Icc 2 6 ∪ {6 + 2})
        (by ext x; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega)
        (by
          ext x
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
            Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
          omega))
  else
    have heq : 4 * (k / 4) + 2 = k := by omega
    cast (by rw [heq]) (by rw [heq]) (nearLangfordA_4s2 (k / 4) (by omega))

/-! ### Subgoal 4: Outer zero-hole 3-block reduction for `m = 4k + 1` -/

/-- Explicit base partition for `m = 9` (`k = 2`). -/
def baseM9 : PairPartition (targetPositions 9) (targetDiffs 9) :=
  ofList
    [(1, 11), (2, 13), (3, 15), (4, 17),
     (5, 19), (6, 21), (7, 23), (8, 25),
     (10, 16), (12, 14), (20, 28), (22, 26),
     (24, 31), (29, 32), (30, 35), (33, 34)]
    ((List.range' 1 35).filter (fun x => decide (x ≠ 9 ∧ x ≠ 18 ∧ x ≠ 27)))
    ((List.range' 1 17).filter (fun d => decide (d ≠ 9)))
    (by decide)
    (by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1,
        decide_eq_true_eq, targetPositions, Finset.mem_erase, Finset.mem_Icc]
      omega)
    (by
      ext d
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1,
        decide_eq_true_eq, targetDiffs, Finset.mem_erase, Finset.mem_Icc]
      omega)

/-- Shared Blocks 1 & 2 covering `S₀`, odd `S₁`, odd `S₂`, and all large differences `[m+1..2m-1]`. -/
def blocks12 (k : ℕ) :
    PairPartition
      (Finset.Ico 1 (4 * k + 1) ∪ arith2 (4 * k + 3) (2 * k) ∪ arith2 (8 * k + 3) (2 * k))
      (Finset.Ico (4 * k + 2) (8 * k + 2)) :=
  let B1 := step12Ladder 1 (4 * k + 3) (2 * k) (by omega)
  let B2 := step12Ladder (2 * k + 1) (8 * k + 3) (2 * k) (by omega)
  cast
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_Ico]; omega)
    (disjUnion B1 B2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega))

/-- Shared outer assembly combining `blocks12`, scaled `S₁^{even}`, and the `(S₂^{even}, S₃)` block. -/
def assembleOuter (k : ℕ) {D₁ D₂ : Finset ℕ}
    (S1Even : PairPartition (Finset.Icc 1 (2 * k)) D₁)
    (Rest : PairPartition (arith2 (8 * k + 4) (2 * k) ∪ Finset.Ico (12 * k + 4) (16 * k + 4)) D₂)
    (hD1 : Disjoint (Finset.Ico (4 * k + 2) (8 * k + 2)) (D₁.image (fun d => 2 * d)))
    (hD2 : Disjoint (Finset.Ico (4 * k + 2) (8 * k + 2) ∪ D₁.image (fun d => 2 * d)) D₂)
    (hDcov :
      Finset.Ico (4 * k + 2) (8 * k + 2) ∪ D₁.image (fun d => 2 * d) ∪ D₂ =
        targetDiffs (4 * k + 1)) :
    PairPartition (targetPositions (4 * k + 1)) (targetDiffs (4 * k + 1)) :=
  let B12 := blocks12 k
  let E := mapAffine (4 * k) 2 (by omega) S1Even
  let U1 := cast
      (P' := Finset.Ico 1 (4 * k + 1) ∪ Finset.Ico (4 * k + 2) (8 * k + 2) ∪ arith2 (8 * k + 3) (2 * k))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, mem_image_affine2, Finset.mem_Icc]; omega)
    rfl
    (disjUnion B12 E
      (by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, mem_image_affine2, Finset.mem_Icc] at hx hy
        omega)
      hD1)
  cast
    (by
      ext x
      simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2,
        targetPositions, Finset.mem_erase, Finset.mem_Icc]
      omega)
    hDcov
    (disjUnion U1 Rest
      (by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2] at hx hy
        omega)
      hD2)

/-- Outer assembly for `m = 4k + 1` when `k % 4 ∈ {0, 1}`. -/
def outerMod01 (k : ℕ) (hmod : k % 4 = 0 ∨ k % 4 = 1) :
    PairPartition (targetPositions (4 * k + 1)) (targetDiffs (4 * k + 1)) :=
  let B3 := step21Ladder (8 * k + 4) (12 * k + 4) (2 * k) (by omega)
  let B4 := palindromeLadder (14 * k + 4) (15 * k + 4) k (by omega)
  let Rest := cast
      (P' := arith2 (8 * k + 4) (2 * k) ∪ Finset.Ico (12 * k + 4) (16 * k + 4))
      (D' := Finset.Ico (2 * k + 1) (4 * k + 1) ∪ arith2 1 k)
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2]; omega)
    (disjUnion B3 B4
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico, mem_arith2] at hx hy; omega))
  assembleOuter k (skolem k hmod) Rest
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_Ico, mem_image_mul2, Finset.mem_Icc] at hd1 hd2; omega)
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, mem_image_mul2, Finset.mem_Icc] at hd1 hd2; omega)
    (by
      ext d
      simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, mem_image_mul2,
        targetDiffs, Finset.mem_erase, Finset.mem_Icc]
      omega)

/-- Outer assembly for `m = 4k + 1` when `k % 4 = 3`. -/
def outerMod3 (k : ℕ) (hmod : k % 4 = 3) :
    PairPartition (targetPositions (4 * k + 1)) (targetDiffs (4 * k + 1)) :=
  let B3 := step21Ladder (8 * k + 4) (12 * k + 4) (2 * k - 2) (by omega)
  let S0 := singleton (12 * k) (12 * k + 2) (by omega)
  let B3S := cast
      (P' := arith2 (8 * k + 4) (2 * k) ∪ Finset.Ico (12 * k + 4) (14 * k + 2))
      (D' := Finset.Ico (2 * k + 3) (4 * k + 1) ∪ {2})
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega)
    (disjUnion B3 S0
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico, Finset.mem_singleton] at hx hy; omega))
  let B4 := palindromeLadder (14 * k + 2) (15 * k + 3) (k + 1) (by omega)
  let Rest := cast
      (P' := arith2 (8 * k + 4) (2 * k) ∪ Finset.Ico (12 * k + 4) (16 * k + 4))
      (D' := Finset.Ico (2 * k + 3) (4 * k + 1) ∪ {2} ∪ arith2 1 (k + 1))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion B3S B4
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton] at hx hy; omega))
  assembleOuter k (langford2 k hmod) Rest
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_Ico, mem_image_mul2, Finset.mem_Icc] at hd1 hd2; omega)
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton, mem_image_mul2, Finset.mem_Icc] at hd1 hd2; omega)
    (by
      ext d
      simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton,
        mem_image_mul2, targetDiffs, Finset.mem_erase, Finset.mem_Icc]
      omega)

/-- The 5 affine repair pairs for `k % 4 = 2` (`k ≥ 6`), `m = 4k + 1`. -/
def repairMod2 (k : ℕ) (hk6 : 6 ≤ k) :
    PairPartition
      (arith2 (12 * k - 4) 4 ∪ Finset.Ico (14 * k) (14 * k + 4) ∪ Finset.Ico (16 * k + 2) (16 * k + 4))
      ({2, 2 * k - 1} ∪ Finset.Ico (2 * k + 1) (2 * k + 4)) :=
  let R1 := singleton (12 * k - 4) (12 * k - 2) (by omega)
  let R2 := singleton (12 * k) (14 * k + 3) (by omega)
  let R3 := singleton (12 * k + 2) (14 * k + 1) (by omega)
  let R4 := singleton (14 * k) (16 * k + 2) (by omega)
  let R5 := singleton (14 * k + 2) (16 * k + 3) (by omega)
  let U1 := disjUnion R1 R2
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega)
  let U2 := disjUnion U1 R3
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_singleton] at hx hy; omega)
  let U3 := disjUnion U2 R4
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_singleton] at hx hy; omega)
  let U4 := disjUnion U3 R5
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_singleton] at hx hy; omega)
  cast
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    U4

/-- Outer assembly for `m = 4k + 1` when `k ≥ 6` and `k % 4 = 2`. -/
def outerMod2 (k : ℕ) (hk6 : 6 ≤ k) (hmod : k % 4 = 2) :
    PairPartition (targetPositions (4 * k + 1)) (targetDiffs (4 * k + 1)) :=
  let B3 := step21Ladder (8 * k + 4) (12 * k + 4) (2 * k - 4) (by omega)
  let R := repairMod2 k hk6
  let B3R := cast
      (P' := arith2 (8 * k + 4) (2 * k) ∪ Finset.Ico (12 * k + 4) (14 * k + 4) ∪ Finset.Ico (16 * k + 2) (16 * k + 4))
      (D' := Finset.Ico (2 * k + 5) (4 * k + 1) ∪ Finset.Ico (2 * k + 1) (2 * k + 4) ∪ {2, 2 * k - 1})
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion B3 R
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega))
  let B4 := palindromeLadder (14 * k + 4) (15 * k + 3) (k - 1) (by omega)
  let Rest := cast
      (P' := arith2 (8 * k + 4) (2 * k) ∪ Finset.Ico (12 * k + 4) (16 * k + 4))
      (D' := Finset.Ico (2 * k + 5) (4 * k + 1) ∪ Finset.Ico (2 * k + 1) (2 * k + 4) ∪ {2} ∪ arith2 1 k)
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion B3R B4
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega))
  assembleOuter k (nearLangfordA k hk6 hmod) Rest
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_Ico, mem_image_mul2, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hd1 hd2; omega)
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton, mem_image_mul2, Finset.mem_Icc] at hd1 hd2; omega)
    (by
      ext d
      simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton,
        mem_image_mul2, targetDiffs, Finset.mem_erase, Finset.mem_Icc]
      omega)

/-- Full `PairPartition` construction for every `m = 4k + 1`. -/
def threeHookPartition (k : ℕ) :
    PairPartition (targetPositions (4 * k + 1)) (targetDiffs (4 * k + 1)) :=
  if h2 : k = 2 then
    cast (by rw [h2]) (by rw [h2]) baseM9
  else if h01 : k % 4 = 0 ∨ k % 4 = 1 then
    outerMod01 k h01
  else if h3 : k % 4 = 3 then
    outerMod3 k h3
  else
    outerMod2 k (by omega) (by omega)

end NearSkolemMod4Eq1

/-- For every `m ≥ 5` with `m ≡ 1 (mod 4)`, there exists an order-`(2m - 1)` `m`-near Skolem
sequence with three hooks at positions `(m, 2m, 3m)`. -/
theorem exists_threeHookNearSkolem_mod4_eq_one (m : ℕ) (hm : 5 ≤ m) (hmod : m % 4 = 1) :
    ∃ s : ℕ → ℕ, IsThreeHookNearSkolem m s := by
  obtain ⟨k, rfl, _hk⟩ : ∃ k, m = 4 * k + 1 ∧ 1 ≤ k := ⟨m / 4, by omega, by omega⟩
  let P := NearSkolemMod4Eq1.threeHookPartition k
  exact ⟨NearSkolemMod4Eq1.PairPartition.toSeq P,
    NearSkolemMod4Eq1.PairPartition.isThreeHookNearSkolem_toSeq (4 * k + 1) P⟩

end
