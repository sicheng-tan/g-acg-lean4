module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Three-Hook Near-Skolem Sequences for `m ≡ 1 (mod 4)`

This module proves the existence of an order-`(2m - 1)` `m`-near Skolem sequence with three hooks
at positions `(m, 2m, 3m)` for every `m ≥ 5` satisfying `m % 4 = 1`.

## Main results

* `ThreeHookNearSkolemPairing.of_surj`: A residue-class-independent finite pigeonhole engine that
  upgrades a difference-indexed endpoint map `left : ℕ → ℕ` satisfying range/hook avoidance and
  surjectivity onto `validPositions m` into injectivity, left-right disjointness, and exact
  coverage.
* `exists_smallOddSubTiling`: Standalone normalized sub-tiling of odd differences in `[3, 2n + 1]`
  mapping `[0, n + 1] \ {2, n - 1}` to `[n + 3, 2n + 2]` for every even `n ≥ 2`.
* `exists_threeHookNearSkolem_mod_four_eq_one`: Main existence theorem for all `m ≥ 5` with
  `m % 4 = 1`.
-/

@[expose] public section

open Finset

/-! ### Canonical domains and cardinalities -/

/-- The three hook positions `{m, 2m, 3m}`. -/
def hookPositions (m : ℕ) : Finset ℕ :=
  {m, 2 * m, 3 * m}

/-- The `4m - 4` non-hook positions in `[1, 4m - 1]`. -/
def validPositions (m : ℕ) : Finset ℕ :=
  Finset.Icc 1 (4 * m - 1) \ hookPositions m

/-- The `2m - 2` allowed differences `[1, 2m - 1] \ {m}`. -/
def validDiffs (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * m - 1)).erase m

lemma mem_validDiffs_iff {m d : ℕ} :
    d ∈ validDiffs m ↔ 1 ≤ d ∧ d ≤ 2 * m - 1 ∧ d ≠ m := by
  simp only [validDiffs, Finset.mem_erase, Finset.mem_Icc]
  exact ⟨fun ⟨hne, hlo, hhi⟩ => ⟨hlo, hhi, hne⟩, fun ⟨hlo, hhi, hne⟩ => ⟨hne, hlo, hhi⟩⟩

lemma mem_validPositions_iff {m p : ℕ} :
    p ∈ validPositions m ↔ 1 ≤ p ∧ p ≤ 4 * m - 1 ∧ p ≠ m ∧ p ≠ 2 * m ∧ p ≠ 3 * m := by
  simp only [validPositions, hookPositions, Finset.mem_sdiff, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2⟩, h3, h4, h5⟩⟩

theorem card_hookPositions {m : ℕ} (hm : 1 ≤ m) : #(hookPositions m) = 3 := by
  unfold hookPositions
  rw [Finset.card_triple_eq_three_iff]
  omega

theorem hookPositions_subset_Icc {m : ℕ} (hm : 1 ≤ m) :
    hookPositions m ⊆ Finset.Icc 1 (4 * m - 1) := by
  intro x hx
  simp only [hookPositions, Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_Icc]
  omega

theorem card_validDiffs {m : ℕ} (hm : 1 ≤ m) : #(validDiffs m) = 2 * m - 2 := by
  have hmem : m ∈ Finset.Icc 1 (2 * m - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [validDiffs, Finset.card_erase_of_mem hmem, Nat.card_Icc]
  omega

theorem card_validPositions {m : ℕ} (hm : 1 ≤ m) : #(validPositions m) = 4 * m - 4 := by
  rw [validPositions, Finset.card_sdiff_of_subset (hookPositions_subset_Icc hm),
    Nat.card_Icc, card_hookPositions hm]
  omega

/-! ### Reusable finite pigeonhole pairing engine -/

/-- A difference-indexed pairing representing an order-`(2m - 1)` `m`-near Skolem sequence with
three hooks at `(m, 2m, 3m)`. -/
structure ThreeHookNearSkolemPairing (m : ℕ) where
  left : ℕ → ℕ
  right : ℕ → ℕ
  diff_eq : ∀ d ∈ validDiffs m, right d = left d + d
  left_mem : ∀ d ∈ validDiffs m, left d ∈ validPositions m
  right_mem : ∀ d ∈ validDiffs m, right d ∈ validPositions m
  left_injOn : Set.InjOn left (validDiffs m : Set ℕ)
  right_injOn : Set.InjOn right (validDiffs m : Set ℕ)
  disjoint_lr : Disjoint ((validDiffs m).image left) ((validDiffs m).image right)
  union_eq : (validDiffs m).image left ∪ (validDiffs m).image right = validPositions m

/-- Finite pigeonhole engine: range containment and surjectivity onto `validPositions m` imply
injectivity of both endpoint maps and left-right disjointness. -/
def ThreeHookNearSkolemPairing.of_surj {m : ℕ} (hm : 1 ≤ m)
    (left : ℕ → ℕ)
    (hleft : ∀ d ∈ validDiffs m, left d ∈ validPositions m)
    (hright : ∀ d ∈ validDiffs m, left d + d ∈ validPositions m)
    (hsurj : ∀ p ∈ validPositions m, ∃ d ∈ validDiffs m, left d = p ∨ left d + d = p) :
    ThreeHookNearSkolemPairing m := by
  let D := validDiffs m
  let V := validPositions m
  let right : ℕ → ℕ := fun d => left d + d
  have hunion : D.image left ∪ D.image right = V := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
      · exact hleft d hd
      · exact hright d hd
    · intro hp
      rcases hsurj p hp with ⟨d, hd, h | h⟩
      · exact Or.inl ⟨d, hd, h⟩
      · exact Or.inr ⟨d, hd, h⟩
  have hcardD : #D = 2 * m - 2 := card_validDiffs hm
  have hcardV : #V = 4 * m - 4 := card_validPositions hm
  have hleL : #(D.image left) ≤ #D := Finset.card_image_le
  have hleR : #(D.image right) ≤ #D := Finset.card_image_le
  have hadd : #(D.image left ∪ D.image right) + #(D.image left ∩ D.image right) =
      #(D.image left) + #(D.image right) :=
    Finset.card_union_add_card_inter (D.image left) (D.image right)
  have hcardU : #(D.image left ∪ D.image right) = 4 * m - 4 := by
    rw [hunion, hcardV]
  have hcardL : #(D.image left) = #D := by omega
  have hcardR : #(D.image right) = #D := by omega
  have hcardI : #(D.image left ∩ D.image right) = 0 := by omega
  have hinjL : Set.InjOn left (D : Set ℕ) := Finset.card_image_iff.mp hcardL
  have hinjR : Set.InjOn right (D : Set ℕ) := Finset.card_image_iff.mp hcardR
  have hdisj : Disjoint (D.image left) (D.image right) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hcardI)
  exact
    { left := left
      right := right
      diff_eq := fun _ _ => rfl
      left_mem := hleft
      right_mem := hright
      left_injOn := hinjL
      right_injOn := hinjR
      disjoint_lr := hdisj
      union_eq := hunion }

/-! ### Base case `m = 5` -/

/-- Explicit difference-indexed left endpoints for `m = 5`. -/
def left5 (d : ℕ) : ℕ :=
  match d with
  | 1 => 3
  | 2 => 6
  | 3 => 16
  | 4 => 13
  | 6 => 12
  | 7 => 7
  | 8 => 1
  | 9 => 2
  | _ => 0

def pairing5 : ThreeHookNearSkolemPairing 5 :=
  ThreeHookNearSkolemPairing.of_surj (by omega) left5
    (by
      intro d hd
      rw [mem_validDiffs_iff] at hd
      rw [mem_validPositions_iff]
      have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show left5 1 = 3 from rfl]; omega
      · rw [show left5 2 = 6 from rfl]; omega
      · rw [show left5 3 = 16 from rfl]; omega
      · rw [show left5 4 = 13 from rfl]; omega
      · rw [show left5 6 = 12 from rfl]; omega
      · rw [show left5 7 = 7 from rfl]; omega
      · rw [show left5 8 = 1 from rfl]; omega
      · rw [show left5 9 = 2 from rfl]; omega)
    (by
      intro d hd
      rw [mem_validDiffs_iff] at hd
      rw [mem_validPositions_iff]
      have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show left5 1 = 3 from rfl]; omega
      · rw [show left5 2 = 6 from rfl]; omega
      · rw [show left5 3 = 16 from rfl]; omega
      · rw [show left5 4 = 13 from rfl]; omega
      · rw [show left5 6 = 12 from rfl]; omega
      · rw [show left5 7 = 7 from rfl]; omega
      · rw [show left5 8 = 1 from rfl]; omega
      · rw [show left5 9 = 2 from rfl]; omega)
    (by
      intro p hp
      rw [mem_validPositions_iff] at hp
      have hcases :
          p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨
          p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨
          p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨
          p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 := by omega
      rcases hcases with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨8, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨9, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨1, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨1, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨2, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨7, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨2, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨8, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨9, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨6, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨4, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨7, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨3, by rw [mem_validDiffs_iff]; omega, Or.inl rfl⟩
      · exact ⟨4, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨6, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩
      · exact ⟨3, by rw [mem_validDiffs_iff]; omega, Or.inr rfl⟩)

/-! ### Normalized small-odd sub-tiling for even `n ≥ 2` -/

/-- Shifted-coordinate left endpoint map on odd differences `d ∈ [3, 2n + 1]` for even `n ≥ 2`,
mapping onto `[0, n + 1] \ {2, n - 1}` with right endpoints `subLeft n d + d` covering
`[n + 3, 2n + 2]`. -/
def subLeft (n d : ℕ) : ℕ :=
  if n = 2 then
    if d = 3 then 3 else 0
  else if d = 3 then
    n
  else if d = 5 then
    n + 1
  else if d ≤ 8 * (n / 4) - 3 then
    if (d - 7) % 8 = 0 then n - 2 - 4 * ((d - 7) / 8)
    else if (d - 7) % 8 = 2 then n - 5 - 4 * ((d - 7) / 8)
    else if (d - 7) % 8 = 4 then n - 4 - 4 * ((d - 7) / 8)
    else n - 3 - 4 * ((d - 7) / 8)
  else if n % 4 = 0 then
    if d = 2 * n - 1 then 1 else 0
  else
    if d = 2 * n - 5 then 4
    else if d = 2 * n - 3 then 1
    else if d = 2 * n - 1 then 3
    else 0

lemma subLeft_two_three : subLeft 2 3 = 3 := rfl
lemma subLeft_two_five : subLeft 2 5 = 0 := rfl

lemma subLeft_three {n : ℕ} (hn : 4 ≤ n) : subLeft n 3 = n := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : (3 : ℕ) = 3 := rfl
  rw [ite_eq_right h1, ite_eq_left h2]

lemma subLeft_five {n : ℕ} (hn : 4 ≤ n) : subLeft n 5 = n + 1 := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : (5 : ℕ) ≠ 3 := by omega
  have h3 : (5 : ℕ) = 5 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

lemma subLeft_tile0 {n t : ℕ} (ht : t + 2 ≤ n / 4) :
    subLeft n (7 + 8 * t) = n - 2 - 4 * t := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : 7 + 8 * t ≠ 3 := by omega
  have h3 : 7 + 8 * t ≠ 5 := by omega
  have h4 : 7 + 8 * t ≤ 8 * (n / 4) - 3 := by omega
  have h5 : (7 + 8 * t - 7) % 8 = 0 := by omega
  have h6 : (7 + 8 * t - 7) / 8 = t := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, ite_eq_left h5, h6]

lemma subLeft_tile2 {n t : ℕ} (ht : t + 2 ≤ n / 4) :
    subLeft n (9 + 8 * t) = n - 5 - 4 * t := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : 9 + 8 * t ≠ 3 := by omega
  have h3 : 9 + 8 * t ≠ 5 := by omega
  have h4 : 9 + 8 * t ≤ 8 * (n / 4) - 3 := by omega
  have h5 : (9 + 8 * t - 7) % 8 ≠ 0 := by omega
  have h6 : (9 + 8 * t - 7) % 8 = 2 := by omega
  have h7 : (9 + 8 * t - 7) / 8 = t := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
    ite_eq_right h5, ite_eq_left h6, h7]

lemma subLeft_tile4 {n t : ℕ} (ht : t + 2 ≤ n / 4) :
    subLeft n (11 + 8 * t) = n - 4 - 4 * t := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : 11 + 8 * t ≠ 3 := by omega
  have h3 : 11 + 8 * t ≠ 5 := by omega
  have h4 : 11 + 8 * t ≤ 8 * (n / 4) - 3 := by omega
  have h5 : (11 + 8 * t - 7) % 8 ≠ 0 := by omega
  have h6 : (11 + 8 * t - 7) % 8 ≠ 2 := by omega
  have h7 : (11 + 8 * t - 7) % 8 = 4 := by omega
  have h8 : (11 + 8 * t - 7) / 8 = t := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
    ite_eq_right h5, ite_eq_right h6, ite_eq_left h7, h8]

lemma subLeft_tile6 {n t : ℕ} (ht : t + 2 ≤ n / 4) :
    subLeft n (13 + 8 * t) = n - 3 - 4 * t := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : 13 + 8 * t ≠ 3 := by omega
  have h3 : 13 + 8 * t ≠ 5 := by omega
  have h4 : 13 + 8 * t ≤ 8 * (n / 4) - 3 := by omega
  have h5 : (13 + 8 * t - 7) % 8 ≠ 0 := by omega
  have h6 : (13 + 8 * t - 7) % 8 ≠ 2 := by omega
  have h7 : (13 + 8 * t - 7) % 8 ≠ 4 := by omega
  have h8 : (13 + 8 * t - 7) / 8 = t := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
    ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, h8]

lemma subLeft_tail0_a {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) :
    subLeft n (2 * n - 1) = 1 := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : 2 * n - 1 ≠ 3 := by omega
  have h3 : 2 * n - 1 ≠ 5 := by omega
  have h4 : ¬(2 * n - 1 ≤ 8 * (n / 4) - 3) := by omega
  have h5 : 2 * n - 1 = 2 * n - 1 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_left hr, ite_eq_left h5]

lemma subLeft_tail0_b {n : ℕ} (hr : n % 4 = 0) :
    subLeft n (2 * n + 1) = 0 := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : 2 * n + 1 ≠ 3 := by omega
  have h3 : 2 * n + 1 ≠ 5 := by omega
  have h4 : ¬(2 * n + 1 ≤ 8 * (n / 4) - 3) := by omega
  have h5 : 2 * n + 1 ≠ 2 * n - 1 := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_left hr, ite_eq_right h5]

lemma subLeft_tail2_a {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 2) :
    subLeft n (2 * n - 5) = 4 := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : 2 * n - 5 ≠ 3 := by omega
  have h3 : 2 * n - 5 ≠ 5 := by omega
  have h4 : ¬(2 * n - 5 ≤ 8 * (n / 4) - 3) := by omega
  have h5 : n % 4 ≠ 0 := by omega
  have h6 : 2 * n - 5 = 2 * n - 5 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_right h5, ite_eq_left h6]

lemma subLeft_tail2_b {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 2) :
    subLeft n (2 * n - 3) = 1 := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : 2 * n - 3 ≠ 3 := by omega
  have h3 : 2 * n - 3 ≠ 5 := by omega
  have h4 : ¬(2 * n - 3 ≤ 8 * (n / 4) - 3) := by omega
  have h5 : n % 4 ≠ 0 := by omega
  have h6 : 2 * n - 3 ≠ 2 * n - 5 := by omega
  have h7 : 2 * n - 3 = 2 * n - 3 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_right h5, ite_eq_right h6, ite_eq_left h7]

lemma subLeft_tail2_c {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 2) :
    subLeft n (2 * n - 1) = 3 := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : 2 * n - 1 ≠ 3 := by omega
  have h3 : 2 * n - 1 ≠ 5 := by omega
  have h4 : ¬(2 * n - 1 ≤ 8 * (n / 4) - 3) := by omega
  have h5 : n % 4 ≠ 0 := by omega
  have h6 : 2 * n - 1 ≠ 2 * n - 5 := by omega
  have h7 : 2 * n - 1 ≠ 2 * n - 3 := by omega
  have h8 : 2 * n - 1 = 2 * n - 1 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_left h8]

lemma subLeft_tail2_d {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 2) :
    subLeft n (2 * n + 1) = 0 := by
  unfold subLeft
  have h1 : n ≠ 2 := by omega
  have h2 : 2 * n + 1 ≠ 3 := by omega
  have h3 : 2 * n + 1 ≠ 5 := by omega
  have h4 : ¬(2 * n + 1 ≤ 8 * (n / 4) - 3) := by omega
  have h5 : n % 4 ≠ 0 := by omega
  have h6 : 2 * n + 1 ≠ 2 * n - 5 := by omega
  have h7 : 2 * n + 1 ≠ 2 * n - 3 := by omega
  have h8 : 2 * n + 1 ≠ 2 * n - 1 := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8]

/-- Range bounds for `subLeft n d` and `subLeft n d + d` on odd `d ∈ [3, 2n + 1]`. -/
lemma subLeft_bounds {n d : ℕ} (heven : n % 2 = 0)
    (hodd : d % 2 = 1) (hlo : 3 ≤ d) (hhi : d ≤ 2 * n + 1) :
    (subLeft n d ≤ n + 1 ∧ subLeft n d ≠ 2 ∧ subLeft n d ≠ n - 1) ∧
    (n + 3 ≤ subLeft n d + d ∧ subLeft n d + d ≤ 2 * n + 2) := by
  by_cases hn2 : n = 2
  · subst hn2
    have hd : d = 3 ∨ d = 5 := by omega
    rcases hd with rfl | rfl
    · rw [subLeft_two_three]; omega
    · rw [subLeft_two_five]; omega
  · have hn4 : 4 ≤ n := by omega
    by_cases hd3 : d = 3
    · subst hd3; rw [subLeft_three hn4]; omega
    · by_cases hd5 : d = 5
      · subst hd5; rw [subLeft_five hn4]; omega
      · by_cases htile : d ≤ 8 * (n / 4) - 3
        · let t := (d - 7) / 8
          have ht : t + 2 ≤ n / 4 := by omega
          have hrem : (d - 7) % 8 = 0 ∨ (d - 7) % 8 = 2 ∨
              (d - 7) % 8 = 4 ∨ (d - 7) % 8 = 6 := by omega
          rcases hrem with hr | hr | hr | hr
          · have hd_eq : d = 7 + 8 * t := by omega
            rw [hd_eq, subLeft_tile0 ht]; omega
          · have hd_eq : d = 9 + 8 * t := by omega
            rw [hd_eq, subLeft_tile2 ht]; omega
          · have hd_eq : d = 11 + 8 * t := by omega
            rw [hd_eq, subLeft_tile4 ht]; omega
          · have hd_eq : d = 13 + 8 * t := by omega
            rw [hd_eq, subLeft_tile6 ht]; omega
        · have hmod4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
          rcases hmod4 with hr | hr
          · have hd : d = 2 * n - 1 ∨ d = 2 * n + 1 := by omega
            rcases hd with rfl | rfl
            · rw [subLeft_tail0_a hn4 hr]; omega
            · rw [subLeft_tail0_b hr]; omega
          · have hd : d = 2 * n - 5 ∨ d = 2 * n - 3 ∨
                d = 2 * n - 1 ∨ d = 2 * n + 1 := by omega
            rcases hd with rfl | rfl | rfl | rfl
            · rw [subLeft_tail2_a hn4 hr]; omega
            · rw [subLeft_tail2_b hn4 hr]; omega
            · rw [subLeft_tail2_c hn4 hr]; omega
            · rw [subLeft_tail2_d hn4 hr]; omega

/-- Surjectivity of `subLeft n` onto `[0, n + 1] \ {2, n - 1}`. -/
lemma subLeft_surj_left {n x : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0)
    (hx : x ≤ n + 1) (hx2 : x ≠ 2) (hxn : x ≠ n - 1) :
    ∃ d, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 2 * n + 1 ∧ subLeft n d = x := by
  by_cases hn2 : n = 2
  · subst hn2
    have hcases : x = 0 ∨ x = 3 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨5, by omega, by omega, by omega, subLeft_two_five⟩
    · exact ⟨3, by omega, by omega, by omega, subLeft_two_three⟩
  · have hn4 : 4 ≤ n := by omega
    by_cases hxn0 : x = n
    · exact ⟨3, by omega, by omega, by omega, by rw [subLeft_three hn4, hxn0]⟩
    · by_cases hxn1 : x = n + 1
      · exact ⟨5, by omega, by omega, by omega, by rw [subLeft_five hn4, hxn1]⟩
      · by_cases hmid : n % 4 + 3 ≤ x
        · let t := (n - 2 - x) / 4
          have ht : t + 2 ≤ n / 4 := by omega
          have hrem : (n - 2 - x) % 4 = 0 ∨ (n - 2 - x) % 4 = 1 ∨
              (n - 2 - x) % 4 = 2 ∨ (n - 2 - x) % 4 = 3 := by omega
          rcases hrem with hr | hr | hr | hr
          · exact ⟨7 + 8 * t, by omega, by omega, by omega,
              by rw [subLeft_tile0 ht]; omega⟩
          · exact ⟨13 + 8 * t, by omega, by omega, by omega,
              by rw [subLeft_tile6 ht]; omega⟩
          · exact ⟨11 + 8 * t, by omega, by omega, by omega,
              by rw [subLeft_tile4 ht]; omega⟩
          · exact ⟨9 + 8 * t, by omega, by omega, by omega,
              by rw [subLeft_tile2 ht]; omega⟩
        · have hmod4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
          rcases hmod4 with hr | hr
          · have hcases : x = 0 ∨ x = 1 := by omega
            rcases hcases with rfl | rfl
            · exact ⟨2 * n + 1, by omega, by omega, by omega, subLeft_tail0_b hr⟩
            · exact ⟨2 * n - 1, by omega, by omega, by omega, subLeft_tail0_a hn4 hr⟩
          · have hcases : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by omega
            rcases hcases with rfl | rfl | rfl | rfl
            · exact ⟨2 * n + 1, by omega, by omega, by omega, subLeft_tail2_d hn4 hr⟩
            · exact ⟨2 * n - 3, by omega, by omega, by omega, subLeft_tail2_b hn4 hr⟩
            · exact ⟨2 * n - 1, by omega, by omega, by omega, subLeft_tail2_c hn4 hr⟩
            · exact ⟨2 * n - 5, by omega, by omega, by omega, subLeft_tail2_a hn4 hr⟩

/-- Shared periodic-tile right-endpoint inverse for `subLeft_surj_right`. -/
lemma subLeft_surj_right_tile {n y : ℕ}
    (h0 : (y - n) % 4 = 0 → n + 4 ≤ y ∧ y + 4 ≤ n + 4 * (n / 4))
    (h1 : (y - n) % 4 = 1 → n + 5 ≤ y ∧ y + 3 ≤ n + 4 * (n / 4))
    (h2 : (y - n) % 4 = 2 → n + 10 ≤ y ∧ y ≤ n + 4 * (n / 4) + 2)
    (h3 : (y - n) % 4 = 3 → n + 7 ≤ y ∧ y + 1 ≤ n + 4 * (n / 4)) :
    ∃ d, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 2 * n + 1 ∧ subLeft n d + d = y := by
  have hrem : (y - n) % 4 = 0 ∨ (y - n) % 4 = 1 ∨
      (y - n) % 4 = 2 ∨ (y - n) % 4 = 3 := by omega
  rcases hrem with hr | hr | hr | hr
  · have hb := h0 hr
    let t := (y - (n + 4)) / 4
    have ht : t + 2 ≤ n / 4 := by omega
    exact ⟨9 + 8 * t, by omega, by omega, by omega, by rw [subLeft_tile2 ht]; omega⟩
  · have hb := h1 hr
    let t := (y - (n + 5)) / 4
    have ht : t + 2 ≤ n / 4 := by omega
    exact ⟨7 + 8 * t, by omega, by omega, by omega, by rw [subLeft_tile0 ht]; omega⟩
  · have hb := h2 hr
    let t := (y - (n + 10)) / 4
    have ht : t + 2 ≤ n / 4 := by omega
    exact ⟨13 + 8 * t, by omega, by omega, by omega, by rw [subLeft_tile6 ht]; omega⟩
  · have hb := h3 hr
    let t := (y - (n + 7)) / 4
    have ht : t + 2 ≤ n / 4 := by omega
    exact ⟨11 + 8 * t, by omega, by omega, by omega, by rw [subLeft_tile4 ht]; omega⟩

/-- Surjectivity of `d ↦ subLeft n d + d` onto `[n + 3, 2n + 2]`. -/
lemma subLeft_surj_right {n y : ℕ} (heven : n % 2 = 0)
    (hlo : n + 3 ≤ y) (hhi : y ≤ 2 * n + 2) :
    ∃ d, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 2 * n + 1 ∧ subLeft n d + d = y := by
  by_cases hn2 : n = 2
  · subst hn2
    have hcases : y = 5 ∨ y = 6 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨5, by omega, by omega, by omega, rfl⟩
    · exact ⟨3, by omega, by omega, by omega, rfl⟩
  · have hn4 : 4 ≤ n := by omega
    by_cases hy3 : y = n + 3
    · exact ⟨3, by omega, by omega, by omega, by rw [subLeft_three hn4, hy3]⟩
    · by_cases hy6 : y = n + 6
      · exact ⟨5, by omega, by omega, by omega, by rw [subLeft_five hn4]; omega⟩
      · have hmod4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
        rcases hmod4 with hr | hr
        · by_cases hy2n : y = 2 * n
          · exact ⟨2 * n - 1, by omega, by omega, by omega,
              by rw [subLeft_tail0_a hn4 hr]; omega⟩
          · by_cases hy2n1 : y = 2 * n + 1
            · exact ⟨2 * n + 1, by omega, by omega, by omega,
                by rw [subLeft_tail0_b hr]; omega⟩
            · exact subLeft_surj_right_tile
                (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
        · by_cases hy2m1 : y = 2 * n - 1
          · exact ⟨2 * n - 5, by omega, by omega, by omega,
              by rw [subLeft_tail2_a hn4 hr]; omega⟩
          · by_cases hy2m2 : y = 2 * n - 2
            · exact ⟨2 * n - 3, by omega, by omega, by omega,
                by rw [subLeft_tail2_b hn4 hr]; omega⟩
            · by_cases hy2p2 : y = 2 * n + 2
              · exact ⟨2 * n - 1, by omega, by omega, by omega,
                  by rw [subLeft_tail2_c hn4 hr]; omega⟩
              · by_cases hy2p1 : y = 2 * n + 1
                · exact ⟨2 * n + 1, by omega, by omega, by omega,
                    by rw [subLeft_tail2_d hn4 hr]; omega⟩
                · exact subLeft_surj_right_tile
                    (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)

/-- Standalone normalized small-odd sub-tiling theorem for all even `n ≥ 2`. -/
theorem exists_smallOddSubTiling (n : ℕ) (hn : 2 ≤ n) (heven : n % 2 = 0) :
    ∃ f : ℕ → ℕ,
      (∀ d, d % 2 = 1 → 3 ≤ d → d ≤ 2 * n + 1 →
        f d ≤ n + 1 ∧ f d ≠ 2 ∧ f d ≠ n - 1 ∧ n + 3 ≤ f d + d ∧ f d + d ≤ 2 * n + 2) ∧
      (∀ x, x ≤ n + 1 → x ≠ 2 → x ≠ n - 1 →
        ∃ d, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 2 * n + 1 ∧ f d = x) ∧
      (∀ y, n + 3 ≤ y → y ≤ 2 * n + 2 →
        ∃ d, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 2 * n + 1 ∧ f d + d = y) := by
  refine ⟨subLeft n, ?_, ?_, ?_⟩
  · intro d hodd hlo hhi
    have hb := subLeft_bounds heven hodd hlo hhi
    omega
  · intro x hx hx2 hxn
    exact subLeft_surj_left hn heven hx hx2 hxn
  · intro y hlo hhi
    exact subLeft_surj_right heven hlo hhi

/-! ### General construction for `m = 2k + 1` with `k ≥ 4` even -/

/-- Difference-indexed left endpoints for `m = 2k + 1` (`k ≥ 4` even). -/
def leftGen (k d : ℕ) : ℕ :=
  if d % 2 = 0 then
    if d = 2 * k then 3 * k + 1
    else 2 * k + 1 - d / 2
  else if d = 1 then
    7 * k + 2
  else if d ≤ 2 * k - 3 then
    5 * k + 3 + subLeft (k - 2) d
  else if d = 2 * k - 1 then
    5 * k + 5
  else if d = 2 * k + 3 then
    6 * k
  else if d ≤ 4 * k - 1 then
    5 * k - (d - (2 * k + 5)) / 2
  else
    k + 1

lemma leftGen_even_mid (k : ℕ) : leftGen k (2 * k) = 3 * k + 1 := by
  unfold leftGen
  have h1 : (2 * k) % 2 = 0 := by omega
  have h2 : 2 * k = 2 * k := rfl
  rw [ite_eq_left h1, ite_eq_left h2]

lemma leftGen_even_ne {k d : ℕ} (hd : d % 2 = 0) (hne : d ≠ 2 * k) :
    leftGen k d = 2 * k + 1 - d / 2 := by
  unfold leftGen
  rw [ite_eq_left hd, ite_eq_right hne]

lemma leftGen_one (k : ℕ) : leftGen k 1 = 7 * k + 2 := by
  unfold leftGen
  have h1 : (1 : ℕ) % 2 ≠ 0 := by omega
  have h2 : (1 : ℕ) = 1 := rfl
  rw [ite_eq_right h1, ite_eq_left h2]

lemma leftGen_small_odd {k d : ℕ} (hodd : d % 2 = 1) (h3 : 3 ≤ d) (hhi : d ≤ 2 * k - 3) :
    leftGen k d = 5 * k + 3 + subLeft (k - 2) d := by
  unfold leftGen
  have h1 : d % 2 ≠ 0 := by omega
  have h2 : d ≠ 1 := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hhi]

lemma leftGen_mid_lo {k : ℕ} (hk : 4 ≤ k) : leftGen k (2 * k - 1) = 5 * k + 5 := by
  unfold leftGen
  have h1 : (2 * k - 1) % 2 ≠ 0 := by omega
  have h2 : 2 * k - 1 ≠ 1 := by omega
  have h3 : ¬(2 * k - 1 ≤ 2 * k - 3) := by omega
  have h4 : 2 * k - 1 = 2 * k - 1 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]

lemma leftGen_mid_hi (k : ℕ) : leftGen k (2 * k + 3) = 6 * k := by
  unfold leftGen
  have h1 : (2 * k + 3) % 2 ≠ 0 := by omega
  have h2 : 2 * k + 3 ≠ 1 := by omega
  have h3 : ¬(2 * k + 3 ≤ 2 * k - 3) := by omega
  have h4 : 2 * k + 3 ≠ 2 * k - 1 := by omega
  have h5 : 2 * k + 3 = 2 * k + 3 := rfl
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]

lemma leftGen_large_odd {k d : ℕ} (hodd : d % 2 = 1)
    (hlo : 2 * k + 5 ≤ d) (hhi : d ≤ 4 * k - 1) :
    leftGen k d = 5 * k - (d - (2 * k + 5)) / 2 := by
  unfold leftGen
  have h1 : d % 2 ≠ 0 := by omega
  have h2 : d ≠ 1 := by omega
  have h3 : ¬(d ≤ 2 * k - 3) := by omega
  have h4 : d ≠ 2 * k - 1 := by omega
  have h5 : d ≠ 2 * k + 3 := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left hhi]

lemma leftGen_top {k : ℕ} (hk : 4 ≤ k) : leftGen k (4 * k + 1) = k + 1 := by
  unfold leftGen
  have h1 : (4 * k + 1) % 2 ≠ 0 := by omega
  have h2 : 4 * k + 1 ≠ 1 := by omega
  have h3 : ¬(4 * k + 1 ≤ 2 * k - 3) := by omega
  have h4 : 4 * k + 1 ≠ 2 * k - 1 := by omega
  have h5 : 4 * k + 1 ≠ 2 * k + 3 := by omega
  have h6 : ¬(4 * k + 1 ≤ 4 * k - 1) := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h6]

lemma leftGen_mem {k d : ℕ} (hk : 4 ≤ k) (heven : k % 2 = 0)
    (hd : d ∈ validDiffs (2 * k + 1)) :
    leftGen k d ∈ validPositions (2 * k + 1) ∧ leftGen k d + d ∈ validPositions (2 * k + 1) := by
  rw [mem_validDiffs_iff] at hd
  rw [mem_validPositions_iff, mem_validPositions_iff]
  by_cases hpar : d % 2 = 0
  · by_cases hmid : d = 2 * k
    · subst hmid
      rw [leftGen_even_mid]
      omega
    · rw [leftGen_even_ne hpar hmid]
      omega
  · have hodd : d % 2 = 1 := by omega
    by_cases h1 : d = 1
    · subst h1
      rw [leftGen_one]
      omega
    · by_cases hsmall : d ≤ 2 * k - 3
      · rw [leftGen_small_odd hodd (by omega) hsmall]
        have hb := subLeft_bounds (n := k - 2) (d := d) (by omega) hodd
          (by omega) (by omega)
        omega
      · by_cases hmlo : d = 2 * k - 1
        · subst hmlo
          rw [leftGen_mid_lo hk]
          omega
        · by_cases hmhi : d = 2 * k + 3
          · subst hmhi
            rw [leftGen_mid_hi]
            omega
          · by_cases hlarge : d ≤ 4 * k - 1
            · rw [leftGen_large_odd hodd (by omega) hlarge]
              omega
            · have htop : d = 4 * k + 1 := by omega
              subst htop
              rw [leftGen_top hk]
              omega

lemma leftGen_surj {k p : ℕ} (hk : 4 ≤ k) (heven : k % 2 = 0)
    (hp : p ∈ validPositions (2 * k + 1)) :
    ∃ d ∈ validDiffs (2 * k + 1), leftGen k d = p ∨ leftGen k d + d = p := by
  rw [mem_validPositions_iff] at hp
  -- Block I0: [1, 2k]
  by_cases hI0 : p ≤ 2 * k
  · by_cases hpk : p = k + 1
    · refine ⟨4 * k + 1, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
      rw [leftGen_top hk, hpk]
    · refine ⟨2 * (2 * k + 1 - p), by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
      rw [leftGen_even_ne (by omega) (by omega)]; omega
  -- Block I1: [2k + 2, 4k + 1]
  · by_cases hI1 : p ≤ 4 * k + 1
    · by_cases hp3k : p = 3 * k + 1
      · refine ⟨2 * k, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
        rw [leftGen_even_mid, hp3k]
      · refine ⟨2 * (p - (2 * k + 1)), by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
        rw [leftGen_even_ne (by omega) (by omega)]; omega
    -- Block I2: [4k + 3, 6k + 2]
    · by_cases hI2 : p ≤ 6 * k + 2
      · by_cases hI2a : p ≤ 5 * k
        · refine ⟨2 * k + 5 + 2 * (5 * k - p), by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
          rw [leftGen_large_odd (by omega) (by omega) (by omega)]; omega
        · by_cases hp51 : p = 5 * k + 1
          · refine ⟨2 * k, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
            rw [leftGen_even_mid]; omega
          · by_cases hp52 : p = 5 * k + 2
            · refine ⟨4 * k + 1, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
              rw [leftGen_top hk]; omega
            · by_cases hp55 : p = 5 * k + 5
              · refine ⟨2 * k - 1, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
                rw [leftGen_mid_lo hk, hp55]
              · by_cases hp60 : p = 6 * k
                · refine ⟨2 * k + 3, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
                  rw [leftGen_mid_hi, hp60]
                · rcases subLeft_surj_left (n := k - 2) (x := p - (5 * k + 3))
                    (by omega) (by omega) (by omega) (by omega) (by omega) with
                    ⟨d, hodd, h3, hhi, hval⟩
                  refine ⟨d, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
                  rw [leftGen_small_odd hodd h3 (by omega), hval]
                  omega
      -- Block I3: [6k + 4, 8k + 3]
      · by_cases hI3a : p ≤ 7 * k + 1
        · rcases subLeft_surj_right (n := k - 2) (y := p - (5 * k + 3))
            (by omega) (by omega) (by omega) with
            ⟨d, hodd, h3, hhi, hval⟩
          refine ⟨d, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
          rw [leftGen_small_odd hodd h3 (by omega)]
          omega
        · by_cases hp72 : p = 7 * k + 2
          · refine ⟨1, by rw [mem_validDiffs_iff]; omega, Or.inl ?_⟩
            rw [leftGen_one, hp72]
          · by_cases hp73 : p = 7 * k + 3
            · refine ⟨1, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
              rw [leftGen_one]; omega
            · by_cases hp74 : p = 7 * k + 4
              · refine ⟨2 * k - 1, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
                rw [leftGen_mid_lo hk]; omega
              · by_cases hI3b : p ≤ 8 * k + 2
                · refine ⟨2 * k + 5 + 2 * (p - (7 * k + 5)),
                    by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
                  rw [leftGen_large_odd (by omega) (by omega) (by omega)]; omega
                · refine ⟨2 * k + 3, by rw [mem_validDiffs_iff]; omega, Or.inr ?_⟩
                  rw [leftGen_mid_hi]; omega

/-- Explicit three-hook near-Skolem pairing for every `m = 2k + 1` with `k ≥ 4` even. -/
def pairingGen (k : ℕ) (hk : 4 ≤ k) (heven : k % 2 = 0) :
    ThreeHookNearSkolemPairing (2 * k + 1) :=
  ThreeHookNearSkolemPairing.of_surj (by omega) (leftGen k)
    (fun _ hd => (leftGen_mem hk heven hd).1)
    (fun _ hd => (leftGen_mem hk heven hd).2)
    (fun _ hp => leftGen_surj hk heven hp)

/-! ### Main existence theorem -/

/-- For every integer `m ≥ 5` with `m ≡ 1 (mod 4)`, there exists a pairing representing an
order-`(2m - 1)` `m`-near Skolem sequence with three hooks at `(m, 2m, 3m)`. -/
theorem exists_threeHookNearSkolem_mod_four_eq_one
    (m : ℕ) (hm : 5 ≤ m) (hmod : m % 4 = 1) :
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
    by_cases hm5 : m = 5
    · subst hm5
      exact ⟨pairing5⟩
    · have hk_eq : 2 * ((m - 1) / 2) + 1 = m := by omega
      have hk4 : 4 ≤ (m - 1) / 2 := by omega
      have hkeven : ((m - 1) / 2) % 2 = 0 := by omega
      rw [← hk_eq]
      exact ⟨pairingGen ((m - 1) / 2) hk4 hkeven⟩
  rcases hpair with ⟨P⟩
  exact ⟨P.left, P.right, P.diff_eq, P.left_mem, P.right_mem,
    P.left_injOn, P.right_injOn, P.disjoint_lr, P.union_eq⟩

end
