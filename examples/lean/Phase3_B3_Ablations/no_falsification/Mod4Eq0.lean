module

public import Frontier.Runs.Run_phase3_b3_no_falsification_2r.Mod4Eq1

/-!
# Three-Hook Near-Skolem Sequences for `m ≡ 0 (mod 4)`

This module proves that for every `m ≥ 4` with `m ≡ 0 (mod 4)`, there exists an
order-`(2m - 1)` `m`-near Skolem sequence with three hooks at positions `(m, 2m, 3m)`.

Building on the `PairPartition` engine and Skolem / Langford / near-Langford
constructors from `Frontier.Runs.Run_phase3_b3_no_falsification_2r.Mod4Eq1`, the
construction adds:
1. A step-4 arithmetic progression `arith4` and two-strand `step42Ladder` constructor.
2. Kernel-verified finite base tables for `m = 4` (`k = 1`) and `m = 8` (`k = 2`).
3. A shared 3-block affine reduction for `m = 4k` (`k ≥ 3`) embedding `skolem k`,
   `langford2 k`, or `nearLangfordA k` onto `S₁^{odd} = {4k+1, 4k+3, ..., 8k-1}`,
   paired with `step12Ladder` outer blocks and two-strand `step42Ladder` +
   `palindromeLadder` blocks on `S₂ ∪ S₃`.
-/

@[expose] public section

namespace NearSkolemMod4Eq0

open Finset
open NearSkolemMod4Eq1
open NearSkolemMod4Eq1.PairPartition

/-! ### Subgoal 1: Step-4 arithmetic progression and `step42Ladder` -/

/-- The step-4 arithmetic progression `{a, a + 4, ..., a + 4(n - 1)}`. -/
def arith4 (a n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun i => a + 4 * i)

@[simp]
theorem mem_arith4 {a n x : ℕ} :
    x ∈ arith4 a n ↔ a ≤ x ∧ x < a + 4 * n ∧ x % 4 = a % 4 := by
  simp only [arith4, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(x - a) / 4, by omega, by omega⟩

/-- Step-(4, 2) ladder `(a₀ + 4 * i, b₀ + 2 * i)` for `i ∈ range n`. -/
def step42Ladder (a₀ b₀ n : ℕ) (hab : a₀ + 4 * n ≤ b₀) :
    PairPartition (arith4 a₀ n ∪ arith2 b₀ n)
      (arith2 (b₀ - a₀ + 2 - 2 * n) n) where
  pairs := (Finset.range n).image (fun i => (a₀ + 4 * i, b₀ + 2 * i))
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
      Finset.mem_singleton, Finset.mem_union, mem_arith4, mem_arith2]
    constructor
    · rintro ⟨_, ⟨i, _hi, rfl⟩, hx⟩
      dsimp only at hx
      omega
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · refine ⟨(x, b₀ + 2 * ((x - a₀) / 4)),
          ⟨(x - a₀) / 4, by omega, Prod.ext (by omega) rfl⟩, Or.inl rfl⟩
      · refine ⟨(a₀ + 4 * ((x - b₀) / 2), x),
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
    simp only [Finset.mem_image, Finset.mem_range, mem_arith2]
    constructor
    · rintro ⟨_, ⟨i, _hi, rfl⟩, rfl⟩
      dsimp only
      omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(a₀ + 4 * ((b₀ - a₀ - d) / 2), b₀ + 2 * ((b₀ - a₀ - d) / 2)),
        ⟨(b₀ - a₀ - d) / 2, by omega, rfl⟩, ?_⟩
      dsimp only
      omega

/-! ### Subgoal 2: Kernel-verified finite base tables (`k = 1, 2`) -/

/-- Explicit base partition for `m = 4` (`k = 1`). -/
def baseM4 : PairPartition (targetPositions 4) (targetDiffs 4) :=
  ofList
    [(1, 7), (2, 9), (3, 6), (5, 10), (11, 13), (14, 15)]
    ((List.range' 1 15).filter (fun x => decide (x ≠ 4 ∧ x ≠ 8 ∧ x ≠ 12)))
    ((List.range' 1 7).filter (fun d => decide (d ≠ 4)))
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

/-- Explicit base partition for `m = 8` (`k = 2`). -/
def baseM8 : PairPartition (targetPositions 8) (targetDiffs 8) :=
  ofList
    [(1, 15), (2, 17), (3, 14), (4, 13), (5, 18), (6, 12), (7, 19),
     (9, 11), (10, 20), (21, 28), (22, 27), (23, 26), (25, 29), (30, 31)]
    ((List.range' 1 31).filter (fun x => decide (x ≠ 8 ∧ x ≠ 16 ∧ x ≠ 24)))
    ((List.range' 1 15).filter (fun d => decide (d ≠ 8)))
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

/-! ### Subgoal 3: Shared `blocks12` and `assembleOuter` for `k ≥ 3` -/

/-- Shared Blocks 1 & 2 covering `S₀`, even `S₁`, `{8k+1, 8k+2, 8k+3}`,
`{8k+6, 8k+8, ..., 12k-2}`, and all large differences `[4k+1 .. 8k-1]`. -/
def blocks12 (k : ℕ) (hk : 3 ≤ k) :
    PairPartition
      (Finset.Ico 1 (4 * k) ∪ arith2 (4 * k + 2) (2 * k - 1) ∪
        Finset.Ico (8 * k + 1) (8 * k + 4) ∪ arith2 (8 * k + 6) (2 * k - 3))
      (Finset.Ico (4 * k + 1) (8 * k)) :=
  let B1 := step12Ladder 1 (4 * k + 2) (2 * k - 1) (by omega)
  let B2 := step12Ladder (2 * k + 3) (8 * k + 6) (2 * k - 3) (by omega)
  let S1 := singleton (2 * k) (8 * k + 1) (by omega)
  let S2 := singleton (2 * k + 1) (8 * k + 3) (by omega)
  let S3 := singleton (2 * k + 2) (8 * k + 2) (by omega)
  let S12 := disjUnion S1 S2
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega)
  let S123 := cast
      (P' := Finset.Ico (2 * k) (2 * k + 3) ∪ Finset.Ico (8 * k + 1) (8 * k + 4))
      (D' := Finset.Ico (6 * k) (6 * k + 3))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega)
    (disjUnion S12 S3
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_singleton] at hx hy; omega))
  let U1 := cast
      (P' := Finset.Ico 1 (2 * k + 3) ∪ arith2 (4 * k + 2) (2 * k - 1) ∪ Finset.Ico (8 * k + 1) (8 * k + 4))
      (D' := Finset.Ico (4 * k + 1) (6 * k + 3))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_Ico]; omega)
    (disjUnion B1 S123
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega))
  cast
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_Ico]; omega)
    (disjUnion U1 B2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega))

/-- Shared outer assembly combining `blocks12`, scaled `S₁^{odd}`, and the `Rest` block on
`{8k+4} ∪ arith2 (8k+5) (2k-2) ∪ Ico (12k+1) (16k)`. -/
def assembleOuter (k : ℕ) (hk : 3 ≤ k) {D₁ D₂ : Finset ℕ}
    (S1Odd : PairPartition (Finset.Icc 1 (2 * k)) D₁)
    (Rest : PairPartition
      ({8 * k + 4} ∪ arith2 (8 * k + 5) (2 * k - 2) ∪ Finset.Ico (12 * k + 1) (16 * k)) D₂)
    (hD1 : Disjoint (Finset.Ico (4 * k + 1) (8 * k)) (D₁.image (fun d => 2 * d)))
    (hD2 : Disjoint (Finset.Ico (4 * k + 1) (8 * k) ∪ D₁.image (fun d => 2 * d)) D₂)
    (hDcov :
      Finset.Ico (4 * k + 1) (8 * k) ∪ D₁.image (fun d => 2 * d) ∪ D₂ =
        targetDiffs (4 * k)) :
    PairPartition (targetPositions (4 * k)) (targetDiffs (4 * k)) :=
  let B12 := blocks12 k hk
  let E := mapAffine (4 * k - 1) 2 (by omega) S1Odd
  let U1 := cast
      (P' := Finset.Ico 1 (4 * k) ∪ Finset.Ico (4 * k + 1) (8 * k) ∪
        Finset.Ico (8 * k + 1) (8 * k + 4) ∪ arith2 (8 * k + 6) (2 * k - 3))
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
      simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton,
        targetPositions, Finset.mem_erase, Finset.mem_Icc]
      omega)
    hDcov
    (disjUnion U1 Rest
      (by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton] at hx hy
        omega)
      hD2)

/-! ### Subgoal 4: Three infinite mod-4 branches for `Rest` -/

/-- Outer assembly for `m = 4k` when `k ≥ 4` and `k % 4 ∈ {0, 1}`. -/
def outerMod01 (k : ℕ) (hk4 : 4 ≤ k) (hmod : k % 4 = 0 ∨ k % 4 = 1) :
    PairPartition (targetPositions (4 * k)) (targetDiffs (4 * k)) :=
  let L1 := step42Ladder (8 * k + 5) (12 * k + 2) (k - 1) (by omega)
  let L2 := step42Ladder (8 * k + 7) (12 * k + 5) (k - 2) (by omega)
  let S1 := singleton (8 * k + 4) (12 * k + 3) (by omega)
  let S2 := singleton (12 * k - 1) (14 * k + 1) (by omega)
  let S3 := singleton (12 * k + 1) (14 * k) (by omega)
  let P := palindromeLadder (14 * k + 2) (15 * k + 1) (k - 1) (by omega)
  let L12 := cast
      (P' := arith4 (8 * k + 5) (k - 1) ∪ arith4 (8 * k + 7) (k - 2) ∪
        arith2 (12 * k + 2) (k - 1) ∪ arith2 (12 * k + 5) (k - 2))
      (D' := arith2 (2 * k + 1) (k - 1) ∪ arith2 (2 * k + 4) (k - 2))
    (by ext x; simp only [Finset.mem_union, mem_arith4, mem_arith2]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2]; omega)
    (disjUnion L1 L2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith4, mem_arith2] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2] at hx hy; omega))
  let S12 := disjUnion S1 S2
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega)
  let S123 := cast
      (P' := {8 * k + 4, 12 * k - 1, 12 * k + 1, 12 * k + 3, 14 * k, 14 * k + 1})
      (D' := {2 * k - 1, 2 * k + 2, 4 * k - 1})
    (by ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion S12 S3
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_singleton] at hx hy; omega))
  let LS := cast
      (P' := {8 * k + 4} ∪ arith2 (8 * k + 5) (2 * k - 2) ∪ Finset.Ico (12 * k + 1) (14 * k + 2))
      (D' := arith2 (2 * k - 1) (k + 1) ∪ arith2 (2 * k + 2) (k - 1))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith4, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion L12 S123
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith4, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega))
  let Rest := cast
      (P' := {8 * k + 4} ∪ arith2 (8 * k + 5) (2 * k - 2) ∪ Finset.Ico (12 * k + 1) (16 * k))
      (D' := arith2 1 (2 * k) ∪ arith2 (2 * k + 2) (k - 1))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2]; omega)
    (disjUnion LS P
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2] at hx hy; omega))
  assembleOuter k (by omega) (skolem k hmod) Rest
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_Ico, mem_image_mul2, Finset.mem_Icc] at hd1 hd2; omega)
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, mem_image_mul2, Finset.mem_Icc] at hd1 hd2; omega)
    (by
      ext d
      simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, mem_image_mul2,
        targetDiffs, Finset.mem_erase, Finset.mem_Icc]
      omega)

/-- Outer assembly for `m = 4k` when `k ≥ 3` and `k % 4 = 3`. -/
def outerMod3 (k : ℕ) (hk3 : 3 ≤ k) (hmod : k % 4 = 3) :
    PairPartition (targetPositions (4 * k)) (targetDiffs (4 * k)) :=
  let L1 := step42Ladder (8 * k + 5) (12 * k + 2) (k - 2) (by omega)
  let L2 := step42Ladder (8 * k + 7) (12 * k + 5) (k - 2) (by omega)
  let S1 := singleton (8 * k + 4) (12 * k + 3) (by omega)
  let S2 := singleton (12 * k - 3) (12 * k - 1) (by omega)
  let S3 := singleton (12 * k + 1) (14 * k) (by omega)
  let S4 := singleton (14 * k - 2) (16 * k - 1) (by omega)
  let P := palindromeLadder (14 * k + 1) (15 * k) (k - 1) (by omega)
  let L12 := cast
      (P' := arith4 (8 * k + 5) (k - 2) ∪ arith4 (8 * k + 7) (k - 2) ∪
        arith2 (12 * k + 2) (k - 2) ∪ arith2 (12 * k + 5) (k - 2))
      (D' := arith2 (2 * k + 3) (k - 2) ∪ arith2 (2 * k + 4) (k - 2))
    (by ext x; simp only [Finset.mem_union, mem_arith4, mem_arith2]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2]; omega)
    (disjUnion L1 L2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith4, mem_arith2] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2] at hx hy; omega))
  let S12 := disjUnion S1 S2
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega)
  let S34 := disjUnion S3 S4
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega)
  let S14 := cast
      (P' := {8 * k + 4, 12 * k - 3, 12 * k - 1, 12 * k + 1, 12 * k + 3, 14 * k - 2, 14 * k, 16 * k - 1})
      (D' := {2, 2 * k - 1, 2 * k + 1, 4 * k - 1})
    (by ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion S12 S34
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_singleton] at hx hy; omega))
  let LS := cast
      (P' := {8 * k + 4} ∪ arith2 (8 * k + 5) (2 * k - 2) ∪ Finset.Ico (12 * k + 1) (14 * k + 1) ∪ {16 * k - 1})
      (D' := arith2 (2 * k - 1) (k + 1) ∪ {2} ∪ arith2 (2 * k + 4) (k - 2))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith4, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion L12 S14
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith4, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega))
  let Rest := cast
      (P' := {8 * k + 4} ∪ arith2 (8 * k + 5) (2 * k - 2) ∪ Finset.Ico (12 * k + 1) (16 * k))
      (D' := arith2 1 (2 * k) ∪ {2} ∪ arith2 (2 * k + 4) (k - 2))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton]; omega)
    (disjUnion LS P
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_singleton] at hx hy; omega))
  assembleOuter k hk3 (langford2 k hmod) Rest
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_Ico, mem_image_mul2, Finset.mem_Icc] at hd1 hd2; omega)
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton, mem_image_mul2, Finset.mem_Icc] at hd1 hd2; omega)
    (by
      ext d
      simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton,
        mem_image_mul2, targetDiffs, Finset.mem_erase, Finset.mem_Icc]
      omega)

/-- The 9 affine repair pairs for `k % 4 = 2` (`k ≥ 6`), `m = 4k`. -/
def repairMod2 (k : ℕ) (hk6 : 6 ≤ k) :
    PairPartition
      ({8 * k + 4, 12 * k + 1, 12 * k + 3} ∪ arith2 (12 * k - 9) 5 ∪
        Finset.Ico (14 * k - 4) (14 * k + 3) ∪ Finset.Ico (16 * k - 3) (16 * k))
      ({2, 2 * k + 2, 2 * k + 6, 4 * k - 1} ∪ arith2 (2 * k - 5) 5) :=
  let R1 := singleton (8 * k + 4) (12 * k + 3) (by omega)
  let R2 := singleton (12 * k - 5) (14 * k + 1) (by omega)
  let R3 := singleton (12 * k - 1) (14 * k + 2) (by omega)
  let R4 := singleton (14 * k - 3) (16 * k - 1) (by omega)
  let R5 := singleton (12 * k - 3) (14 * k - 2) (by omega)
  let R6 := singleton (14 * k - 1) (16 * k - 2) (by omega)
  let R7 := singleton (14 * k) (16 * k - 3) (by omega)
  let R8 := singleton (12 * k + 1) (14 * k - 4) (by omega)
  let R9 := singleton (12 * k - 9) (12 * k - 7) (by omega)
  let G1a := disjUnion R9 R2
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega)
  let G1b := disjUnion R5 R3
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega)
  let G1 := cast
      (P' := arith2 (12 * k - 9) 5 ∪ {14 * k - 2, 14 * k + 1, 14 * k + 2})
      (D' := {2, 2 * k + 1, 2 * k + 3, 2 * k + 6})
    (by ext x; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion G1a G1b
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_singleton] at hx hy; omega))
  let G2a := disjUnion R4 R6
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
    (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega)
  let G2 := cast
      (P' := {14 * k - 3, 14 * k - 1, 14 * k} ∪ Finset.Ico (16 * k - 3) (16 * k))
      (D' := {2 * k - 3, 2 * k - 1, 2 * k + 2})
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion G2a R7
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_singleton] at hx hy; omega))
  let G3 := cast
      (P' := {8 * k + 4, 12 * k + 1, 12 * k + 3, 14 * k - 4})
      (D' := {2 * k - 5, 4 * k - 1})
    (by ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion R1 R8
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_singleton] at hx hy; omega))
  let G23 := cast
      (P' := {8 * k + 4, 12 * k + 1, 12 * k + 3} ∪ Finset.Ico (14 * k - 4) (14 * k - 2) ∪
        Finset.Ico (14 * k - 1) (14 * k + 1) ∪ Finset.Ico (16 * k - 3) (16 * k))
      (D' := {2 * k + 2, 4 * k - 1} ∪ arith2 (2 * k - 5) 3)
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion G2 G3
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; omega))
  cast
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion G1 G23
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega))

/-- Outer assembly for `m = 4k` when `k ≥ 6` and `k % 4 = 2`. -/
def outerMod2 (k : ℕ) (hk6 : 6 ≤ k) (hmod : k % 4 = 2) :
    PairPartition (targetPositions (4 * k)) (targetDiffs (4 * k)) :=
  let L1 := step42Ladder (8 * k + 5) (12 * k + 2) (k - 3) (by omega)
  let L2 := step42Ladder (8 * k + 7) (12 * k + 5) (k - 4) (by omega)
  let R := repairMod2 k hk6
  let P := palindromeLadder (14 * k + 3) (15 * k) (k - 3) (by omega)
  let L12 := cast
      (P' := arith4 (8 * k + 5) (k - 3) ∪ arith4 (8 * k + 7) (k - 4) ∪
        arith2 (12 * k + 2) (k - 3) ∪ arith2 (12 * k + 5) (k - 4))
      (D' := arith2 (2 * k + 5) (k - 3) ∪ arith2 (2 * k + 8) (k - 4))
    (by ext x; simp only [Finset.mem_union, mem_arith4, mem_arith2]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2]; omega)
    (disjUnion L1 L2
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith4, mem_arith2] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [mem_arith2] at hx hy; omega))
  let LR := cast
      (P' := {8 * k + 4} ∪ arith2 (8 * k + 5) (2 * k - 2) ∪
        Finset.Ico (12 * k + 1) (14 * k + 3) ∪ Finset.Ico (16 * k - 3) (16 * k))
      (D' := arith2 (2 * k - 5) (k + 3) ∪ {2, 2 * k + 2, 2 * k + 6} ∪ arith2 (2 * k + 8) (k - 4))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith4, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion L12 R
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith4, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega))
  let Rest := cast
      (P' := {8 * k + 4} ∪ arith2 (8 * k + 5) (2 * k - 2) ∪ Finset.Ico (12 * k + 1) (16 * k))
      (D' := arith2 1 (2 * k) ∪ {2, 2 * k + 2, 2 * k + 6} ∪ arith2 (2 * k + 8) (k - 4))
    (by ext x; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton]; omega)
    (by ext d; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton]; omega)
    (disjUnion LR P
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_singleton] at hx hy; omega)
      (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_union, mem_arith2, Finset.mem_insert, Finset.mem_singleton] at hx hy; omega))
  assembleOuter k (by omega) (nearLangfordA k hk6 hmod) Rest
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_Ico, mem_image_mul2, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hd1 hd2; omega)
    (by rw [Finset.disjoint_left]; intro d hd1 hd2; simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_insert, Finset.mem_singleton, mem_image_mul2, Finset.mem_Icc] at hd1 hd2; omega)
    (by
      ext d
      simp only [Finset.mem_union, Finset.mem_Ico, mem_arith2, Finset.mem_insert, Finset.mem_singleton,
        mem_image_mul2, targetDiffs, Finset.mem_erase, Finset.mem_Icc]
      omega)

/-- Full `PairPartition` construction for every `m = 4k` (`k ≥ 1`). -/
def threeHookPartition (k : ℕ) (hk : 1 ≤ k) :
    PairPartition (targetPositions (4 * k)) (targetDiffs (4 * k)) :=
  if h1 : k = 1 then
    cast (by rw [h1]) (by rw [h1]) baseM4
  else if h2 : k = 2 then
    cast (by rw [h2]) (by rw [h2]) baseM8
  else if h01 : k % 4 = 0 ∨ k % 4 = 1 then
    outerMod01 k (by omega) h01
  else if h3 : k % 4 = 3 then
    outerMod3 k (by omega) h3
  else
    outerMod2 k (by omega) (by omega)

end NearSkolemMod4Eq0

/-- For every `m ≥ 4` with `m ≡ 0 (mod 4)`, there exists an order-`(2m - 1)` `m`-near Skolem
sequence with three hooks at positions `(m, 2m, 3m)`. -/
theorem exists_threeHookNearSkolem_mod4_eq_zero (m : ℕ) (hm : 4 ≤ m) (hmod : m % 4 = 0) :
    ∃ s : ℕ → ℕ, IsThreeHookNearSkolem m s := by
  obtain ⟨k, rfl, hk⟩ : ∃ k, m = 4 * k ∧ 1 ≤ k := ⟨m / 4, by omega, by omega⟩
  let P := NearSkolemMod4Eq0.threeHookPartition k hk
  exact ⟨NearSkolemMod4Eq1.PairPartition.toSeq P,
    NearSkolemMod4Eq1.PairPartition.isThreeHookNearSkolem_toSeq (4 * k) P⟩

end
