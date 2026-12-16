/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Frontier.WeakBruhat.TypeB.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.ZMod.Basic

/-!
# Type `D_n` Weak Bruhat Order and Exact Rank-1 / Rank-2 Descent-Graph Symmetry

This file builds a self-contained combinatorial Coxeter engine for Type `D_n`
(even-negative signed permutations) atop `Frontier.WeakBruhat.TypeB.Basic` and proves
the exact rank-1 and rank-2 descent-graph symmetry necessary condition for rank symmetry
of right weak Bruhat lower intervals `[1, w]_R` in `W(D_n)`:

* `PermD n` — the index-2 subgroup of `PermB n` with an even number of negative signs,
  defined as the kernel of `negParity : PermB n →* Multiplicative (ZMod 2)`.
* `lengthD w` — the intrinsic Type-`D_n` Coxeter length
  `|(diffInvSetB w.1)| + |(sumInvSetB w.1)|`, proved invariant under inversion and
  characterized by the exact left-step formula for the simple reflections `simpleD`.
* `weakLED u w` — right weak Bruhat order `ℓ_D(u) + ℓ_D(u⁻¹ * w) = ℓ_D(w)`,
  rank slices `intervalRankD w r`, and rank symmetry `IsRankSymmetricD w`.
* Exact rank-1 formula `(intervalRankD w 1).card = (leftDescentsD hn w).card` and
  exact rank-2 formula
  `(intervalRankD w 2).card = (leftDescentsD hn w).card.choose 2 + (descentEdgesD hn w).card +
    (twoStepAdjDescentsD hn w).card`.
* Main theorem `descentGraph_rankOne_rankTwo_symmetry_of_isRankSymmetricD`:
  if `IsRankSymmetricD w`, then `|D_L(w)| = |D_R(w)|` and `c_2(w) = c_2(w⁻¹)`.
-/

@[expose] public section

namespace WeakBruhat

open Equiv

variable {n : ℕ}

/-! ## Section 1: Even-negative signed permutations `PermD n` and length `lengthD` -/

/-- Map a sign bit `Bool` to `ZMod 2` (`true ↦ 1`, `false ↦ 0`). -/
public def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

public lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- Negative-sign parity homomorphism `PermB n →* Multiplicative (ZMod 2)`. -/
public def negParity : PermB n →* Multiplicative (ZMod 2) where
  toFun w := Multiplicative.ofAdd (∑ i : Fin n, boolToZMod2 (w.isNeg i))
  map_one' := by
    change Multiplicative.ofAdd (∑ _ : Fin n, boolToZMod2 false) = Multiplicative.ofAdd 0
    simp [boolToZMod2]
  map_mul' u v := by
    rw [← ofAdd_add]
    congr 1
    simp only [PermB.mul_isNeg, boolToZMod2_xor, Finset.sum_add_distrib]
    congr 1
    exact Equiv.sum_comp v.absPerm (fun i ↦ boolToZMod2 (u.isNeg i))

/-- The Type-`D_n` Weyl group: even-negative signed permutations (`negParity.ker`). -/
public abbrev PermD (n : ℕ) : Subgroup (PermB n) := (negParity (n := n)).ker

public lemma mem_permD_iff (w : PermB n) :
    w ∈ PermD n ↔ (∑ i : Fin n, boolToZMod2 (w.isNeg i)) = 0 :=
  ofAdd_eq_one

public lemma PermB.ext_of_entry {u v : PermB n} (h : ∀ i : Fin n, u.entry i = v.entry i) :
    u = v := by
  apply PermB.ext
  · apply Equiv.ext
    intro i
    have h1 := congrArg Int.natAbs (h i)
    rw [PermB.entry_natAbs, PermB.entry_natAbs] at h1
    exact Fin.ext (by omega)
  · funext i
    have hi := h i
    cases hu : u.isNeg i <;> cases hv : v.isNeg i
    · rfl
    · exfalso
      have h1 : 0 < u.entry i := (PermB.entry_pos_iff u i).mpr hu
      have h2 : v.entry i < 0 := (PermB.entry_lt_zero_iff v i).mpr hv
      omega
    · exfalso
      have h1 : u.entry i < 0 := (PermB.entry_lt_zero_iff u i).mpr hu
      have h2 : 0 < v.entry i := (PermB.entry_pos_iff v i).mpr hv
      omega
    · rfl

public lemma PermB.entry_natAbs_ne (u : PermB n) {i j : Fin n} (hij : i ≠ j) :
    (u.entry i).natAbs ≠ (u.entry j).natAbs := by
  rw [PermB.entry_natAbs, PermB.entry_natAbs]
  intro h
  exact hij (u.absPerm.injective (Fin.ext (by omega)))

public lemma PermB.entry_ne (u : PermB n) {i j : Fin n} (hij : i ≠ j) :
    u.entry i ≠ u.entry j := by
  intro h
  exact u.entry_natAbs_ne hij (congrArg Int.natAbs h)

public lemma PermB.entry_add_ne_zero (u : PermB n) {i j : Fin n} (hij : i ≠ j) :
    u.entry i + u.entry j ≠ 0 := by
  intro h
  have h1 : u.entry i = -u.entry j := by omega
  have h2 := congrArg Int.natAbs h1
  rw [Int.natAbs_neg] at h2
  exact u.entry_natAbs_ne hij h2

/-- Intrinsic Type-`D_n` Coxeter length: `|diffInvSetB w| + |sumInvSetB w|`. -/
public def lengthD (w : PermD n) : ℕ :=
  (diffInvSetB w.1).card + (sumInvSetB w.1).card

public lemma card_shortInvSetB_inv (u : PermB n) :
    (shortInvSetB u⁻¹).card = (shortInvSetB u).card := by
  refine Finset.card_bij (fun i _ ↦ u.absPerm i) ?_ ?_ ?_
  · intro i hi
    rw [mem_shortInvSetB, inv_inv, PermB.entry_lt_zero_iff] at hi
    rw [mem_shortInvSetB, PermB.entry_lt_zero_iff, PermB.inv_isNeg]
    simpa using hi
  · intro i₁ _ i₂ _ h
    exact u.absPerm.injective h
  · intro j hj
    rw [mem_shortInvSetB, PermB.entry_lt_zero_iff, PermB.inv_isNeg] at hj
    refine ⟨u.absPerm⁻¹ j, ?_, u.absPerm.apply_symm_apply j⟩
    rw [mem_shortInvSetB, inv_inv, PermB.entry_lt_zero_iff]
    exact hj

/-- Inversion preserves Type-`D_n` Coxeter length: `ℓ_D(w⁻¹) = ℓ_D(w)`. -/
public theorem lengthD_inv (w : PermD n) : lengthD w⁻¹ = lengthD w := by
  have hB : lengthB w.1⁻¹ = lengthB w.1 := lengthB_inv w.1
  have hS : (shortInvSetB w.1⁻¹).card = (shortInvSetB w.1).card := card_shortInvSetB_inv w.1
  unfold lengthB at hB
  unfold lengthD
  change (diffInvSetB w.1⁻¹).card + (sumInvSetB w.1⁻¹).card =
    (diffInvSetB w.1).card + (sumInvSetB w.1).card
  omega

@[simp] public lemma lengthD_one : lengthD (1 : PermD n) = 0 := by
  unfold lengthD
  change (diffInvSetB (1 : PermB n)).card + (sumInvSetB (1 : PermB n)).card = 0
  have hB : lengthB (1 : PermB n) = 0 := lengthB_one
  unfold lengthB at hB
  omega

/-- `ℓ_D(w) = 0 ↔ w = 1` in `PermD n`. -/
public theorem lengthD_eq_zero_iff (w : PermD n) : lengthD w = 0 ↔ w = 1 := by
  constructor
  · intro hlen
    unfold lengthD at hlen
    have hdiff0 : (diffInvSetB w.1).card = 0 := by omega
    have hsum0 : (sumInvSetB w.1).card = 0 := by omega
    rw [Finset.card_eq_zero] at hsum0
    have hshort_le : (shortInvSetB w.1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      by_contra hij
      have hi' : w.1⁻¹.entry i < 0 := mem_shortInvSetB.mp hi
      have hj' : w.1⁻¹.entry j < 0 := mem_shortInvSetB.mp hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hmem : (i, j) ∈ sumInvSetB w.1 := mem_sumInvSetB_mk.mpr ⟨hlt, by omega⟩
        simp [hsum0] at hmem
      · have hmem : (j, i) ∈ sumInvSetB w.1 := mem_sumInvSetB_mk.mpr ⟨hgt, by omega⟩
        simp [hsum0] at hmem
    have hpar : ((shortInvSetB w.1).card : ZMod 2) = 0 := by
      have hwinv : w.1⁻¹ ∈ PermD n := (w⁻¹).2
      rw [mem_permD_iff] at hwinv
      have hsum_eq : (∑ i : Fin n, boolToZMod2 (w.1⁻¹.isNeg i)) =
          ((shortInvSetB w.1).card : ZMod 2) := by
        have hfilt : shortInvSetB w.1 = Finset.univ.filter fun i ↦ w.1⁻¹.isNeg i = true := by
          ext i
          simp only [mem_shortInvSetB, PermB.entry_lt_zero_iff, Finset.mem_filter,
            Finset.mem_univ, true_and]
        rw [hfilt, Finset.natCast_card_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases w.1⁻¹.isNeg i <;> simp [boolToZMod2]
      rw [← hsum_eq, hwinv]
    have hshort0 : (shortInvSetB w.1).card = 0 := by
      rcases (by omega : (shortInvSetB w.1).card = 0 ∨ (shortInvSetB w.1).card = 1) with h0 | h1
      · exact h0
      · rw [h1, Nat.cast_one] at hpar
        exact absurd hpar (by decide)
    have hlenB : lengthB (1 : PermB n) = lengthB w.1 := by
      rw [lengthB_one, lengthB, hshort0, hdiff0, hsum0, Finset.card_empty]
    have heq : (1 : PermB n) = w.1 :=
      eq_of_weakLEB_of_lengthB_eq (one_weakLEB w.1) hlenB
    exact Subtype.ext heq.symm
  · rintro rfl
    exact lengthD_one

/-- Unified Type-`D_n` root inversion set: `false` indexes difference roots, `true` indexes sum
roots. -/
public def rootInvSetD (w : PermD n) : Finset (Bool × Fin n × Fin n) :=
  Finset.univ.filter fun x ↦
    x.2.1 < x.2.2 ∧
      if x.1 then w.1⁻¹.entry x.2.1 + w.1⁻¹.entry x.2.2 < 0
      else w.1⁻¹.entry x.2.2 < w.1⁻¹.entry x.2.1

@[simp] public lemma mem_rootInvSetD {w : PermD n} {b : Bool} {i j : Fin n} :
    (b, i, j) ∈ rootInvSetD w ↔
      i < j ∧ if b then w.1⁻¹.entry i + w.1⁻¹.entry j < 0 else w.1⁻¹.entry j < w.1⁻¹.entry i := by
  simp [rootInvSetD]

public lemma card_rootInvSetD (w : PermD n) : (rootInvSetD w).card = lengthD w := by
  let Sdiff := (diffInvSetB w.1).image fun p ↦ (false, p)
  let Ssum := (sumInvSetB w.1).image fun p ↦ (true, p)
  have hU : rootInvSetD w = Sdiff ∪ Ssum := by
    ext ⟨b, i, j⟩
    cases b <;> simp [Sdiff, Ssum]
  have hdisj : Disjoint Sdiff Ssum := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨q, _, hq⟩
    exact Bool.false_ne_true (Prod.mk.inj hq).1.symm
  have hc1 : Sdiff.card = (diffInvSetB w.1).card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
  have hc2 : Ssum.card = (sumInvSetB w.1).card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
  rw [hU, Finset.card_union_of_disjoint hdisj, hc1, hc2, lengthD]

/-! ## Section 2: Simple reflections `simpleD`, descents, and the left-step length formula -/

private lemma zero_lt_of_two_le (hn : 2 ≤ n) : 0 < n := by omega
private lemma one_lt_of_two_le (hn : 2 ≤ n) : 1 < n := by omega

/-- The Type-`D_n` simple reflection `s₀` swapping and negating positions `0` and `1`. -/
public def s0D (hn : 2 ≤ n) : PermD n :=
  ⟨⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, fun i ↦ decide (i.val = 0 ∨ i.val = 1)⟩, by
    rw [mem_permD_iff]
    let z0 : Fin n := ⟨0, by omega⟩
    let z1 : Fin n := ⟨1, by omega⟩
    have h01 : z0 ≠ z1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [z0, z1] at this; omega
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.val = 0 ∨ i.val = 1) = {z0, z1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, z0, z1]
    have hsum : (∑ i : Fin n, boolToZMod2 (decide (i.val = 0 ∨ i.val = 1))) =
        (((Finset.univ.filter fun i : Fin n ↦ i.val = 0 ∨ i.val = 1).card : ℕ) : ZMod 2) := by
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : i.val = 0 ∨ i.val = 1 <;> simp [boolToZMod2, h]
    rw [hsum, hfilt, Finset.card_pair h01]
    decide⟩

/-- Type-`A` simple reflection `s_k` (`1 ≤ k < n`) swapping positions `k - 1` and `k`. -/
public def sAdjD (k : Fin n) (_hk : k.val ≠ 0) : PermD n :=
  ⟨PermB.ofPerm (Equiv.swap ⟨k.val - 1, by omega⟩ k), by
    rw [mem_permD_iff]
    simp [PermB.ofPerm, boolToZMod2]⟩

/-- The `n` simple reflections of `W(D_n)` indexed by `Fin n` (for `2 ≤ n`). -/
public def simpleD (hn : 2 ≤ n) (k : Fin n) : PermD n :=
  if hk : k.val = 0 then s0D hn else sAdjD k hk

public lemma simpleD_zero (hn : 2 ≤ n) : simpleD hn ⟨0, by omega⟩ = s0D hn := by
  simp [simpleD]

public lemma simpleD_of_ne_zero (hn : 2 ≤ n) {k : Fin n} (hk : k.val ≠ 0) :
    simpleD hn k = sAdjD k hk := by
  simp [simpleD, hk]

public lemma simpleD_mul_self (hn : 2 ≤ n) (k : Fin n) :
    simpleD hn k * simpleD hn k = 1 := by
  by_cases hk : k.val = 0
  · have hkeq : k = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hk
    subst hkeq
    rw [simpleD_zero]
    let z0 : Fin n := ⟨0, zero_lt_of_two_le hn⟩
    let z1 : Fin n := ⟨1, one_lt_of_two_le hn⟩
    apply Subtype.ext
    apply PermB.ext
    · change Equiv.swap z0 z1 * Equiv.swap z0 z1 = 1
      exact Equiv.swap_mul_self z0 z1
    · funext i
      change xor (decide ((Equiv.swap z0 z1 i).val = 0 ∨ (Equiv.swap z0 z1 i).val = 1))
        (decide (i.val = 0 ∨ i.val = 1)) = false
      by_cases h0 : i = z0
      · rw [h0]; simp [z0, z1]
      · by_cases h1 : i = z1
        · rw [h1]; simp [z0, z1]
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
          simp
  · rw [simpleD_of_ne_zero hn hk]
    apply Subtype.ext
    change PermB.ofPerm (Equiv.swap ⟨k.val - 1, by omega⟩ k) *
      PermB.ofPerm (Equiv.swap ⟨k.val - 1, by omega⟩ k) = 1
    rw [← PermB.ofPerm_mul, Equiv.swap_mul_self, PermB.ofPerm_one]

public lemma simpleD_inv (hn : 2 ≤ n) (k : Fin n) :
    (simpleD hn k)⁻¹ = simpleD hn k :=
  inv_eq_of_mul_eq_one_left (simpleD_mul_self hn k)

/-- Right multiplication of a signed permutation by `s₀`: swaps and negates entries `0` and `1`. -/
public lemma entry_mul_s0D (hn : 2 ≤ n) (u : PermB n) (m : Fin n) :
    (u * (s0D hn).1).entry m =
      if m.val = 0 then -u.entry ⟨1, by omega⟩
      else if m.val = 1 then -u.entry ⟨0, by omega⟩
      else u.entry m := by
  let z0 : Fin n := ⟨0, zero_lt_of_two_le hn⟩
  let z1 : Fin n := ⟨1, one_lt_of_two_le hn⟩
  unfold PermB.entry
  simp only [PermB.mul_absPerm, PermB.mul_isNeg, Perm.mul_apply, s0D]
  by_cases h0 : m.val = 0
  · have hm : m = z0 := Fin.ext h0
    subst hm
    have hsw : Equiv.swap z0 z1 z0 = z1 := Equiv.swap_apply_left z0 z1
    change (if xor (u.isNeg (Equiv.swap z0 z1 z0)) (decide (z0.val = 0 ∨ z0.val = 1)) then _ else _) = _
    rw [hsw]
    cases u.isNeg z1 <;> simp [z0, z1]
  · by_cases h1 : m.val = 1
    · have hm : m = z1 := Fin.ext h1
      subst hm
      have hsw : Equiv.swap z0 z1 z1 = z0 := Equiv.swap_apply_right z0 z1
      change (if xor (u.isNeg (Equiv.swap z0 z1 z1)) (decide (z1.val = 0 ∨ z1.val = 1)) then _ else _) = _
      rw [hsw]
      cases u.isNeg z0 <;> simp [z0, z1]
    · have hm0 : m ≠ z0 := fun h ↦ h0 (congrArg Fin.val h)
      have hm1 : m ≠ z1 := fun h ↦ h1 (congrArg Fin.val h)
      change (if xor (u.isNeg (Equiv.swap z0 z1 m)) (decide (m.val = 0 ∨ m.val = 1)) then _ else _) = _
      rw [Equiv.swap_apply_of_ne_of_ne hm0 hm1]
      simp [h0, h1]

/-- Right multiplication of a signed permutation by `s_k` (`k ≥ 1`): swaps entries `k - 1` and `k`. -/
public lemma entry_mul_sAdjD (u : PermB n) {k : Fin n} (hk : k.val ≠ 0) (m : Fin n) :
    (u * (sAdjD k hk).1).entry m =
      if m.val = k.val - 1 then u.entry k
      else if m.val = k.val then u.entry ⟨k.val - 1, by omega⟩
      else u.entry m := by
  let km : Fin n := ⟨k.val - 1, by omega⟩
  unfold PermB.entry
  simp only [PermB.mul_absPerm, PermB.mul_isNeg, Perm.mul_apply, sAdjD, PermB.ofPerm,
    Bool.xor_false]
  by_cases h1 : m.val = k.val - 1
  · have hm : m = km := Fin.ext h1
    subst hm
    change (if u.isNeg (Equiv.swap km k km) then _ else _) = _
    rw [Equiv.swap_apply_left]
    simp [km]
  · by_cases h2 : m.val = k.val
    · have hm : m = k := Fin.ext h2
      rw [hm]
      change (if u.isNeg (Equiv.swap km k k) then _ else _) = _
      rw [Equiv.swap_apply_right]
      have hne : k.val ≠ k.val - 1 := by omega
      rw [ite_eq_right hne, ite_eq_left rfl]
    · have hm1 : m ≠ km := fun h ↦ h1 (congrArg Fin.val h)
      have hm2 : m ≠ k := fun h ↦ h2 (congrArg Fin.val h)
      change (if u.isNeg (Equiv.swap km k m) then _ else _) = _
      rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2]
      simp [h1, h2]

public lemma entry_s0D (hn : 2 ≤ n) (m : Fin n) :
    (s0D hn).1.entry m =
      if m.val = 0 then -2
      else if m.val = 1 then -1
      else (m.val + 1 : ℤ) := by
  have h := entry_mul_s0D hn 1 m
  rw [one_mul, PermB.entry_one, PermB.entry_one, PermB.entry_one] at h
  rw [h]
  split_ifs <;> dsimp only <;> omega

public lemma entry_sAdjD {k : Fin n} (hk : k.val ≠ 0) (m : Fin n) :
    (sAdjD k hk).1.entry m =
      if m.val = k.val - 1 then (k.val + 1 : ℤ)
      else if m.val = k.val then (k.val : ℤ)
      else (m.val + 1 : ℤ) := by
  have h := entry_mul_sAdjD (1 : PermB n) hk m
  rw [one_mul, PermB.entry_one, PermB.entry_one, PermB.entry_one] at h
  rw [h]
  by_cases h1 : m.val = k.val - 1
  · simp [h1]
  · by_cases h2 : m.val = k.val
    · simp [h2]
      omega
    · simp [h1, h2]

public lemma inv_simpleD_mul (hn : 2 ≤ n) (k : Fin n) (w : PermD n) :
    (simpleD hn k * w).1⁻¹ = w.1⁻¹ * (simpleD hn k).1 := by
  calc (simpleD hn k * w).1⁻¹ = ((simpleD hn k * w)⁻¹).1 := rfl
    _ = (w⁻¹ * (simpleD hn k)⁻¹).1 := by rw [mul_inv_rev]
    _ = w.1⁻¹ * (simpleD hn k).1 := by rw [simpleD_inv]; rfl

/-- Left descent predicate in `W(D_n)`: `k ∈ D_L(w)`. -/
public def isLeftDescentD (hn : 2 ≤ n) (w : PermD n) (k : Fin n) : Prop :=
  if k.val = 0 then
    w.1⁻¹.entry ⟨0, by omega⟩ + w.1⁻¹.entry ⟨1, by omega⟩ < 0
  else
    w.1⁻¹.entry k < w.1⁻¹.entry ⟨k.val - 1, by omega⟩

public instance instDecidableIsLeftDescentD (hn : 2 ≤ n) (w : PermD n) (k : Fin n) :
    Decidable (isLeftDescentD hn w k) := by
  unfold isLeftDescentD
  infer_instance

/-- Right descent predicate in `W(D_n)`: `k ∈ D_R(w)`. -/
public def isRightDescentD (hn : 2 ≤ n) (w : PermD n) (k : Fin n) : Prop :=
  if k.val = 0 then
    w.1.entry ⟨0, by omega⟩ + w.1.entry ⟨1, by omega⟩ < 0
  else
    w.1.entry k < w.1.entry ⟨k.val - 1, by omega⟩

public instance instDecidableIsRightDescentD (hn : 2 ≤ n) (w : PermD n) (k : Fin n) :
    Decidable (isRightDescentD hn w k) := by
  unfold isRightDescentD
  infer_instance

/-- Left descent set `D_L(w) ⊆ Fin n`. -/
public def leftDescentsD (hn : 2 ≤ n) (w : PermD n) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ isLeftDescentD hn w k

/-- Right descent set `D_R(w) ⊆ Fin n`. -/
public def rightDescentsD (hn : 2 ≤ n) (w : PermD n) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ isRightDescentD hn w k

@[simp] public lemma mem_leftDescentsD {hn : 2 ≤ n} {w : PermD n} {k : Fin n} :
    k ∈ leftDescentsD hn w ↔ isLeftDescentD hn w k := by
  simp [leftDescentsD]

@[simp] public lemma mem_rightDescentsD {hn : 2 ≤ n} {w : PermD n} {k : Fin n} :
    k ∈ rightDescentsD hn w ↔ isRightDescentD hn w k := by
  simp [rightDescentsD]

public lemma isLeftDescentD_inv_iff (hn : 2 ≤ n) (w : PermD n) (k : Fin n) :
    isLeftDescentD hn w⁻¹ k ↔ isRightDescentD hn w k := by
  unfold isLeftDescentD isRightDescentD
  have hinv : (w⁻¹).1⁻¹ = w.1 := inv_inv w.1
  rw [hinv]

public lemma leftDescentsD_inv_eq_rightDescentsD (hn : 2 ≤ n) (w : PermD n) :
    leftDescentsD hn w⁻¹ = rightDescentsD hn w := by
  ext k
  simp [isLeftDescentD_inv_iff]

/-- Root-inversion erasure bijection for `s₀ * w`. -/
private lemma card_erase_rootInvSetD_s0D (hn : 2 ≤ n) (w : PermD n) :
    ((rootInvSetD (s0D hn * w)).erase (true, ⟨0, by omega⟩, ⟨1, by omega⟩)).card =
      ((rootInvSetD w).erase (true, ⟨0, by omega⟩, ⟨1, by omega⟩)).card := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let α : Bool × Fin n × Fin n := (true, z0, z1)
  have hinv : (s0D hn * w).1⁻¹ = w.1⁻¹ * (s0D hn).1 := by
    have h := inv_simpleD_mul hn z0 w
    have hz : simpleD hn z0 = s0D hn := simpleD_zero hn
    rwa [hz] at h
  let f : Bool × Fin n × Fin n → Bool × Fin n × Fin n := fun x ↦
    if x.2.1.val = 0 ∧ 2 ≤ x.2.2.val then (!x.1, z1, x.2.2)
    else if x.2.1.val = 1 ∧ 2 ≤ x.2.2.val then (!x.1, z0, x.2.2)
    else x
  have hf_inv : ∀ x, f (f x) = x := by
    rintro ⟨b, i, j⟩
    dsimp only [f]
    by_cases h02 : i.val = 0 ∧ 2 ≤ j.val
    · rw [ite_eq_left h02]
      have h1 : ¬ (z1.val = 0 ∧ 2 ≤ j.val) := by dsimp only [z1]; omega
      have h2 : z1.val = 1 ∧ 2 ≤ j.val := ⟨rfl, h02.2⟩
      rw [ite_eq_right h1, ite_eq_left h2, Bool.not_not]
      exact Prod.ext rfl (Prod.ext (Fin.ext h02.1.symm) rfl)
    · by_cases h12 : i.val = 1 ∧ 2 ≤ j.val
      · rw [ite_eq_right h02, ite_eq_left h12]
        have h1 : z0.val = 0 ∧ 2 ≤ j.val := ⟨rfl, h12.2⟩
        rw [ite_eq_left h1, Bool.not_not]
        exact Prod.ext rfl (Prod.ext (Fin.ext h12.1.symm) rfl)
      · rw [ite_eq_right h02, ite_eq_right h12, ite_eq_right h02, ite_eq_right h12]
  have hf_mem : ∀ {w₁ w₂ : PermD n}, w₂.1⁻¹ = w₁.1⁻¹ * (s0D hn).1 →
      ∀ x ∈ (rootInvSetD w₂).erase α, f x ∈ (rootInvSetD w₁).erase α := by
    intro w₁ w₂ hw x hx
    rcases x with ⟨b, i, j⟩
    rw [Finset.mem_erase, mem_rootInvSetD] at hx
    rcases hx with ⟨hne, hlt, hcond⟩
    have hltv : i.val < j.val := hlt
    rw [hw] at hcond
    by_cases h02 : i.val = 0 ∧ 2 ≤ j.val
    · have hj0 : j.val ≠ 0 := by omega
      have hj1 : j.val ≠ 1 := by omega
      have hfx : f (b, i, j) = (!b, z1, j) := by dsimp only [f]; rw [ite_eq_left h02]
      rw [hfx, Finset.mem_erase, mem_rootInvSetD]
      refine ⟨?_, by rw [Fin.lt_def]; dsimp only [z1]; omega, ?_⟩
      · intro heq
        have h2 := congrArg (fun p : Bool × Fin n × Fin n ↦ p.2.1.val) heq
        dsimp only [α, z0, z1] at h2
        omega
      · rw [entry_mul_s0D hn w₁.1⁻¹ i, entry_mul_s0D hn w₁.1⁻¹ j,
          ite_eq_left h02.1, ite_eq_right hj0, ite_eq_right hj1] at hcond
        cases b
        · rw [ite_eq_right Bool.false_ne_true] at hcond
          rw [Bool.not_false, ite_eq_left rfl]
          dsimp only [z1]
          omega
        · rw [ite_eq_left rfl] at hcond
          rw [Bool.not_true, ite_eq_right Bool.false_ne_true]
          dsimp only [z1]
          omega
    · by_cases h12 : i.val = 1 ∧ 2 ≤ j.val
      · have hi0 : i.val ≠ 0 := by omega
        have hj0 : j.val ≠ 0 := by omega
        have hj1 : j.val ≠ 1 := by omega
        have hfx : f (b, i, j) = (!b, z0, j) := by
          dsimp only [f]; rw [ite_eq_right h02, ite_eq_left h12]
        rw [hfx, Finset.mem_erase, mem_rootInvSetD]
        refine ⟨?_, by rw [Fin.lt_def]; dsimp only [z0]; omega, ?_⟩
        · intro heq
          have h2 := congrArg (fun p : Bool × Fin n × Fin n ↦ p.2.2.val) heq
          dsimp only [α, z1] at h2
          omega
        · rw [entry_mul_s0D hn w₁.1⁻¹ i, entry_mul_s0D hn w₁.1⁻¹ j,
            ite_eq_right hi0, ite_eq_left h12.1, ite_eq_right hj0, ite_eq_right hj1] at hcond
          cases b
          · rw [ite_eq_right Bool.false_ne_true] at hcond
            rw [Bool.not_false, ite_eq_left rfl]
            dsimp only [z0]
            omega
          · rw [ite_eq_left rfl] at hcond
            rw [Bool.not_true, ite_eq_right Bool.false_ne_true]
            dsimp only [z0]
            omega
      · have hfx : f (b, i, j) = (b, i, j) := by
          dsimp only [f]; rw [ite_eq_right h02, ite_eq_right h12]
        rw [hfx, Finset.mem_erase, mem_rootInvSetD]
        refine ⟨hne, hlt, ?_⟩
        by_cases hi2 : 2 ≤ i.val
        · have hi0 : i.val ≠ 0 := by omega
          have hi1 : i.val ≠ 1 := by omega
          have hj0 : j.val ≠ 0 := by omega
          have hj1 : j.val ≠ 1 := by omega
          rw [entry_mul_s0D hn w₁.1⁻¹ i, entry_mul_s0D hn w₁.1⁻¹ j,
            ite_eq_right hi0, ite_eq_right hi1, ite_eq_right hj0, ite_eq_right hj1] at hcond
          exact hcond
        · have hi0 : i.val = 0 := by omega
          have hj1 : j.val = 1 := by omega
          have hib : b = false := by
            cases b
            · rfl
            · exfalso
              exact hne (Prod.ext rfl (Prod.ext (Fin.ext hi0) (Fin.ext hj1)))
          subst hib
          have hj0 : j.val ≠ 0 := by omega
          rw [entry_mul_s0D hn w₁.1⁻¹ i, entry_mul_s0D hn w₁.1⁻¹ j,
            ite_eq_left hi0, ite_eq_right hj0, ite_eq_left hj1,
            ite_eq_right Bool.false_ne_true] at hcond
          rw [ite_eq_right Bool.false_ne_true]
          have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hieq, hjeq]
          omega
  have hinv2 : w.1⁻¹ = (s0D hn * w).1⁻¹ * (s0D hn).1 := by
    rw [hinv, mul_assoc]
    have hs : (s0D hn).1 * (s0D hn).1 = 1 :=
      congrArg Subtype.val (by simpa [simpleD_zero hn] using simpleD_mul_self hn z0)
    rw [hs, mul_one]
  refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
  · intro x hx; exact hf_mem hinv x hx
  · intro x₁ _ x₂ _ h
    have := congrArg f h
    rwa [hf_inv, hf_inv] at this
  · intro y hy
    exact ⟨f y, hf_mem hinv2 y hy, hf_inv y⟩

/-- Root-inversion erasure bijection for `s_k * w` (`k ≥ 1`). -/
private lemma card_erase_rootInvSetD_sAdjD (w : PermD n) {k : Fin n} (hk : k.val ≠ 0) :
    ((rootInvSetD (sAdjD k hk * w)).erase (false, ⟨k.val - 1, by omega⟩, k)).card =
      ((rootInvSetD w).erase (false, ⟨k.val - 1, by omega⟩, k)).card := by
  let km : Fin n := ⟨k.val - 1, by omega⟩
  let α : Bool × Fin n × Fin n := (false, km, k)
  have hmul : sAdjD k hk * sAdjD k hk = 1 := by
    apply Subtype.ext
    change PermB.ofPerm (Equiv.swap km k) * PermB.ofPerm (Equiv.swap km k) = 1
    rw [← PermB.ofPerm_mul, Equiv.swap_mul_self, PermB.ofPerm_one]
  have hinv : (sAdjD k hk * w).1⁻¹ = w.1⁻¹ * (sAdjD k hk).1 := by
    have hs : (sAdjD k hk)⁻¹ = sAdjD k hk := inv_eq_of_mul_eq_one_left hmul
    calc (sAdjD k hk * w).1⁻¹ = ((sAdjD k hk * w)⁻¹).1 := rfl
      _ = (w⁻¹ * (sAdjD k hk)⁻¹).1 := by rw [mul_inv_rev]
      _ = w.1⁻¹ * (sAdjD k hk).1 := by rw [hs]; rfl
  let sw : Perm (Fin n) := Equiv.swap km k
  let f : Bool × Fin n × Fin n → Bool × Fin n × Fin n := fun x ↦
    if x.2.1 = km ∧ x.2.2 = k then x else (x.1, sw x.2.1, sw x.2.2)
  have hsw_sq : ∀ a : Fin n, sw (sw a) = a := Equiv.swap_apply_self km k
  have hsw_lt : ∀ {i j : Fin n}, i < j → ¬ (i = km ∧ j = k) → sw i < sw j := by
    intro i j hij hnot
    have hijv : i.val < j.val := hij
    have hval : ∀ a : Fin n,
        (a = km ∧ (sw a).val = k.val) ∨
        (a = k ∧ (sw a).val = km.val) ∨
        (a ≠ km ∧ a ≠ k ∧ (sw a).val = a.val) := by
      intro a
      dsimp only [sw]
      by_cases ha1 : a = km
      · left; exact ⟨ha1, by rw [ha1, Equiv.swap_apply_left]⟩
      · by_cases ha2 : a = k
        · right; left; exact ⟨ha2, by rw [ha2, Equiv.swap_apply_right]⟩
        · right; right; exact ⟨ha1, ha2, by rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]⟩
    rw [Fin.lt_def]
    rcases hval i with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨hi1, _hi2, hi⟩ <;>
    rcases hval j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨_hj1, hj2, hj⟩
    · omega
    · exact absurd ⟨rfl, rfl⟩ hnot
    · have : j.val ≠ k.val := fun h ↦ hj2 (Fin.ext h)
      dsimp only [km] at hijv hi ⊢; omega
    · dsimp only [km] at hijv; omega
    · omega
    · dsimp only [km] at hijv hi ⊢; omega
    · dsimp only [km] at hijv hj ⊢; omega
    · have : i.val ≠ km.val := fun h ↦ hi1 (Fin.ext h)
      dsimp only [km] at this hijv hj ⊢; omega
    · omega
  have hf_inv_of_lt : ∀ x : Bool × Fin n × Fin n, x.2.1 < x.2.2 → f (f x) = x := by
    rintro ⟨b, i, j⟩ hij
    dsimp only [f]
    by_cases h : i = km ∧ j = k
    · rw [ite_eq_left h, ite_eq_left h]
    · have hnot' : ¬ (sw i = km ∧ sw j = k) := by
        rintro ⟨h1, h2⟩
        have hi_eq : i = k := by
          have := congrArg sw h1; rw [hsw_sq] at this; simpa [sw] using this
        have hj_eq : j = km := by
          have := congrArg sw h2; rw [hsw_sq] at this; simpa [sw] using this
        have hijv : i.val < j.val := hij
        rw [hi_eq, hj_eq] at hijv
        dsimp only [km] at hijv
        omega
      rw [ite_eq_right h, ite_eq_right hnot', hsw_sq, hsw_sq]
  have hentry : ∀ (u : PermB n) (m : Fin n), (u * (sAdjD k hk).1).entry m = u.entry (sw m) := by
    intro u m
    rw [entry_mul_sAdjD u hk m]
    dsimp only [sw]
    by_cases h1 : m.val = k.val - 1
    · have hm : m = km := Fin.ext h1
      rw [hm, ite_eq_left rfl, Equiv.swap_apply_left]
    · by_cases h2 : m.val = k.val
      · have hm : m = k := Fin.ext h2
        have hne : k.val ≠ k.val - 1 := by omega
        rw [hm, ite_eq_right hne, ite_eq_left rfl, Equiv.swap_apply_right]
      · have hm1 : m ≠ km := fun h ↦ h1 (congrArg Fin.val h)
        have hm2 : m ≠ k := fun h ↦ h2 (congrArg Fin.val h)
        rw [ite_eq_right h1, ite_eq_right h2, Equiv.swap_apply_of_ne_of_ne hm1 hm2]
  have hf_mem : ∀ {w₁ w₂ : PermD n}, w₂.1⁻¹ = w₁.1⁻¹ * (sAdjD k hk).1 →
      ∀ x ∈ (rootInvSetD w₂).erase α, f x ∈ (rootInvSetD w₁).erase α := by
    intro w₁ w₂ hw x hx
    rcases x with ⟨b, i, j⟩
    rw [Finset.mem_erase, mem_rootInvSetD] at hx
    rcases hx with ⟨hne, hlt, hcond⟩
    rw [hw, hentry, hentry] at hcond
    by_cases hpair : i = km ∧ j = k
    · rcases hpair with ⟨hi, hj⟩
      have hb : b = true := by
        cases b
        · exfalso
          exact hne (Prod.ext rfl (Prod.ext hi hj))
        · rfl
      subst hb
      have hfx : f (true, i, j) = (true, i, j) := by
        dsimp only [f]; rw [ite_eq_left ⟨hi, hj⟩]
      rw [hfx, Finset.mem_erase, mem_rootInvSetD]
      refine ⟨hne, hlt, ?_⟩
      rw [ite_eq_left rfl] at hcond ⊢
      rw [hi, hj] at hcond ⊢
      simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_right] at hcond
      omega
    · have hfx : f (b, i, j) = (b, sw i, sw j) := by dsimp only [f]; rw [ite_eq_right hpair]
      rw [hfx, Finset.mem_erase, mem_rootInvSetD]
      refine ⟨?_, hsw_lt hlt hpair, hcond⟩
      intro heq
      have h1 : sw i = km := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have h2 : sw j = k := (Prod.mk.inj (Prod.mk.inj heq).2).2
      have hi_eq : i = k := by
        have := congrArg sw h1; rw [hsw_sq] at this; simpa [sw] using this
      have hj_eq : j = km := by
        have := congrArg sw h2; rw [hsw_sq] at this; simpa [sw] using this
      have hltv : i.val < j.val := hlt
      rw [hi_eq, hj_eq] at hltv
      dsimp only [km] at hltv
      omega
  have hinv2 : w.1⁻¹ = (sAdjD k hk * w).1⁻¹ * (sAdjD k hk).1 := by
    rw [hinv, mul_assoc]
    have hs : (sAdjD k hk).1 * (sAdjD k hk).1 = 1 := congrArg Subtype.val hmul
    rw [hs, mul_one]
  refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
  · intro x hx; exact hf_mem hinv x hx
  · intro x₁ hx₁ x₂ hx₂ h
    have hlt1 : x₁.2.1 < x₁.2.2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx₁).2).2.1
    have hlt2 : x₂.2.1 < x₂.2.2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx₂).2).2.1
    have := congrArg f h
    rwa [hf_inv_of_lt x₁ hlt1, hf_inv_of_lt x₂ hlt2] at this
  · intro y hy
    have hlty : y.2.1 < y.2.2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2.1
    exact ⟨f y, hf_mem hinv2 y hy, hf_inv_of_lt y hlty⟩

/-- Exact left-step length change when multiplying by a simple reflection `simpleD hn k`. -/
public theorem lengthD_simpleD_mul_cases (hn : 2 ≤ n) (w : PermD n) (k : Fin n) :
    (isLeftDescentD hn w k → lengthD (simpleD hn k * w) + 1 = lengthD w) ∧
    (¬ isLeftDescentD hn w k → lengthD (simpleD hn k * w) = lengthD w + 1) := by
  by_cases hk : k.val = 0
  · have hkeq : k = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hk
    subst hkeq
    let z0 : Fin n := ⟨0, zero_lt_of_two_le hn⟩
    let z1 : Fin n := ⟨1, one_lt_of_two_le hn⟩
    let α : Bool × Fin n × Fin n := (true, z0, z1)
    have h01 : z0 < z1 := by rw [Fin.lt_def]; dsimp only [z0, z1]; omega
    have h01_ne : z0 ≠ z1 := ne_of_lt h01
    have herase : ((rootInvSetD (simpleD hn z0 * w)).erase α).card =
        ((rootInvSetD w).erase α).card := by
      simpa [simpleD_zero hn, α, z0, z1] using card_erase_rootInvSetD_s0D hn w
    have hmem_w : α ∈ rootInvSetD w ↔ isLeftDescentD hn w z0 := by
      dsimp only [α]
      rw [mem_rootInvSetD, ite_eq_left rfl]
      unfold isLeftDescentD
      rw [ite_eq_left rfl]
      exact and_iff_right h01
    have hmem_sw : α ∈ rootInvSetD (simpleD hn z0 * w) ↔ ¬ isLeftDescentD hn w z0 := by
      dsimp only [α]
      rw [mem_rootInvSetD, ite_eq_left rfl, inv_simpleD_mul, simpleD_zero hn,
        entry_mul_s0D hn w.1⁻¹ z0, entry_mul_s0D hn w.1⁻¹ z1]
      have hz0 : z0.val = 0 := rfl
      have hz10 : z1.val ≠ 0 := by dsimp only [z1]; omega
      have hz11 : z1.val = 1 := rfl
      rw [ite_eq_left hz0, ite_eq_right hz10, ite_eq_left hz11]
      unfold isLeftDescentD
      rw [ite_eq_left hz0]
      have hne0 := w.1⁻¹.entry_add_ne_zero h01_ne
      dsimp only [z0, z1] at hne0 ⊢
      constructor
      · rintro ⟨_, hlt⟩; omega
      · intro hnd; exact ⟨h01, by omega⟩
    have hc1 := card_rootInvSetD (simpleD hn z0 * w)
    have hc2 := card_rootInvSetD w
    constructor
    · intro hd
      have h1 : α ∈ rootInvSetD w := hmem_w.mpr hd
      have h2 : α ∉ rootInvSetD (simpleD hn z0 * w) := fun h ↦ hmem_sw.mp h hd
      rw [Finset.erase_eq_of_notMem h2, Finset.card_erase_of_mem h1, hc1, hc2] at herase
      have hpos : 0 < lengthD w := by rw [← hc2]; exact Finset.card_pos.mpr ⟨α, h1⟩
      dsimp only [z0] at herase
      omega
    · intro hnd
      have h1 : α ∉ rootInvSetD w := fun h ↦ hnd (hmem_w.mp h)
      have h2 : α ∈ rootInvSetD (simpleD hn z0 * w) := hmem_sw.mpr hnd
      rw [Finset.card_erase_of_mem h2, Finset.erase_eq_of_notMem h1, hc1, hc2] at herase
      have hpos : 0 < lengthD (simpleD hn z0 * w) := by
        rw [← hc1]; exact Finset.card_pos.mpr ⟨α, h2⟩
      dsimp only [z0] at herase hpos
      omega
  · let km : Fin n := ⟨k.val - 1, by omega⟩
    let α : Bool × Fin n × Fin n := (false, km, k)
    have hlt : km < k := by rw [Fin.lt_def]; dsimp only [km]; omega
    have hne : km ≠ k := ne_of_lt hlt
    have herase : ((rootInvSetD (simpleD hn k * w)).erase α).card =
        ((rootInvSetD w).erase α).card := by
      simpa [simpleD_of_ne_zero hn hk, α, km] using card_erase_rootInvSetD_sAdjD w hk
    have hmem_w : α ∈ rootInvSetD w ↔ isLeftDescentD hn w k := by
      dsimp only [α]
      rw [mem_rootInvSetD, ite_eq_right Bool.false_ne_true]
      unfold isLeftDescentD
      rw [ite_eq_right hk]
      exact and_iff_right hlt
    have hmem_sw : α ∈ rootInvSetD (simpleD hn k * w) ↔ ¬ isLeftDescentD hn w k := by
      dsimp only [α]
      rw [mem_rootInvSetD, ite_eq_right Bool.false_ne_true, inv_simpleD_mul,
        simpleD_of_ne_zero hn hk, entry_mul_sAdjD w.1⁻¹ hk km, entry_mul_sAdjD w.1⁻¹ hk k]
      have hkmv : km.val = k.val - 1 := rfl
      have hkv : k.val ≠ k.val - 1 := by omega
      rw [ite_eq_left hkmv, ite_eq_right hkv, ite_eq_left rfl]
      unfold isLeftDescentD
      rw [ite_eq_right hk]
      have hne_entry := w.1⁻¹.entry_ne hne
      dsimp only [km] at hne_entry ⊢
      constructor
      · rintro ⟨_, hlt'⟩; omega
      · intro hnd; exact ⟨hlt, by omega⟩
    have hc1 := card_rootInvSetD (simpleD hn k * w)
    have hc2 := card_rootInvSetD w
    constructor
    · intro hd
      have h1 : α ∈ rootInvSetD w := hmem_w.mpr hd
      have h2 : α ∉ rootInvSetD (simpleD hn k * w) := fun h ↦ hmem_sw.mp h hd
      rw [Finset.erase_eq_of_notMem h2, Finset.card_erase_of_mem h1, hc1, hc2] at herase
      have hpos : 0 < lengthD w := by rw [← hc2]; exact Finset.card_pos.mpr ⟨α, h1⟩
      omega
    · intro hnd
      have h1 : α ∉ rootInvSetD w := fun h ↦ hnd (hmem_w.mp h)
      have h2 : α ∈ rootInvSetD (simpleD hn k * w) := hmem_sw.mpr hnd
      rw [Finset.card_erase_of_mem h2, Finset.erase_eq_of_notMem h1, hc1, hc2] at herase
      have hpos : 0 < lengthD (simpleD hn k * w) := by
        rw [← hc1]; exact Finset.card_pos.mpr ⟨α, h2⟩
      omega

/-- Exact left-step length characterization in `W(D_n)`:
`ℓ_D(s_k * w) + 1 = ℓ_D(w) ↔ k ∈ D_L(w)`. -/
public theorem lengthD_simpleD_mul_add_one_iff (hn : 2 ≤ n) (w : PermD n) (k : Fin n) :
    lengthD (simpleD hn k * w) + 1 = lengthD w ↔ isLeftDescentD hn w k := by
  have h := lengthD_simpleD_mul_cases hn w k
  constructor
  · intro hlen
    by_contra hnd
    have h2 := h.2 hnd
    omega
  · exact h.1

/-- Exact right-step length characterization in `W(D_n)`:
`ℓ_D(w * s_k) + 1 = ℓ_D(w) ↔ k ∈ D_R(w)`. -/
public theorem lengthD_mul_simpleD_add_one_iff (hn : 2 ≤ n) (w : PermD n) (k : Fin n) :
    lengthD (w * simpleD hn k) + 1 = lengthD w ↔ isRightDescentD hn w k := by
  rw [← lengthD_inv (w * simpleD hn k), mul_inv_rev, simpleD_inv, ← lengthD_inv w,
    lengthD_simpleD_mul_add_one_iff, isLeftDescentD_inv_iff]

public lemma lengthD_simpleD_mul_le (hn : 2 ≤ n) (w : PermD n) (k : Fin n) :
    lengthD (simpleD hn k * w) ≤ lengthD w + 1 := by
  have h := lengthD_simpleD_mul_cases hn w k
  by_cases hd : isLeftDescentD hn w k
  · have := h.1 hd; omega
  · have := h.2 hd; omega

public lemma isLeftDescentD_one (hn : 2 ≤ n) (k : Fin n) : ¬ isLeftDescentD hn 1 k := by
  unfold isLeftDescentD
  change ¬ (if k.val = 0 then (1 : PermB n)⁻¹.entry ⟨0, by omega⟩ + (1 : PermB n)⁻¹.entry ⟨1, by omega⟩ < 0
    else (1 : PermB n)⁻¹.entry k < (1 : PermB n)⁻¹.entry ⟨k.val - 1, by omega⟩)
  rw [inv_one]
  split_ifs
  · rw [PermB.entry_one, PermB.entry_one]; dsimp only; omega
  · rw [PermB.entry_one, PermB.entry_one]; dsimp only; omega

public lemma lengthD_simpleD (hn : 2 ≤ n) (k : Fin n) : lengthD (simpleD hn k) = 1 := by
  have h := (lengthD_simpleD_mul_cases hn 1 k).2 (isLeftDescentD_one hn k)
  simpa using h

/-- Exact left descent of a simple reflection: `D_L(s_i) = {i}`. -/
public lemma isLeftDescentD_simpleD (hn : 2 ≤ n) (i k : Fin n) :
    isLeftDescentD hn (simpleD hn i) k ↔ k = i := by
  have hinv : (simpleD hn i).1⁻¹ = (simpleD hn i).1 :=
    congrArg Subtype.val (simpleD_inv hn i)
  unfold isLeftDescentD
  rw [hinv]
  by_cases hi : i.val = 0
  · have hieq : i = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hi
    subst hieq
    rw [simpleD_zero hn]
    by_cases hk : k.val = 0
    · rw [ite_eq_left hk, entry_s0D, entry_s0D]
      have h10 : (⟨1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
      rw [ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]
      exact ⟨fun _ ↦ Fin.ext hk, fun _ ↦ by omega⟩
    · rw [ite_eq_right hk, entry_s0D, entry_s0D]
      have hne : k ≠ ⟨0, by omega⟩ := fun h ↦ hk (congrArg Fin.val h)
      refine ⟨fun hlt ↦ False.elim ?_, fun h ↦ absurd h hne⟩
      dsimp only at hlt
      split_ifs at hlt <;> omega
  · rw [simpleD_of_ne_zero hn hi]
    by_cases hk : k.val = 0
    · rw [ite_eq_left hk]
      have hpos : ∀ m : Fin n, 0 < (sAdjD i hi).1.entry m := fun m ↦ by
        rw [entry_sAdjD]; split_ifs <;> omega
      have h0 := hpos ⟨0, by omega⟩
      have h1 := hpos ⟨1, by omega⟩
      have hne : k ≠ i := fun h ↦ hi (by rw [← h]; exact hk)
      exact ⟨fun hlt ↦ by omega, fun h ↦ absurd h hne⟩
    · rw [ite_eq_right hk, entry_sAdjD, entry_sAdjD]
      constructor
      · intro hlt
        dsimp only at hlt
        split_ifs at hlt
        all_goals exact Fin.ext (by omega)
      · rintro rfl
        have h1 : k.val ≠ k.val - 1 := by omega
        have h2 : (⟨k.val - 1, by omega⟩ : Fin n).val = k.val - 1 := rfl
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left h2]
        omega

public lemma simpleD_injective (hn : 2 ≤ n) : Function.Injective (simpleD hn) := by
  intro i j hij
  have h : isLeftDescentD hn (simpleD hn i) i := (isLeftDescentD_simpleD hn i i).mpr rfl
  rw [hij] at h
  exact (isLeftDescentD_simpleD hn j i).mp h

/-- Every non-identity element of `PermD n` (`n ≥ 2`) has at least one left descent. -/
public theorem exists_leftDescentD_of_ne_one (hn : 2 ≤ n) {w : PermD n} (hw : w ≠ 1) :
    ∃ k : Fin n, isLeftDescentD hn w k := by
  by_contra hnone
  push Not at hnone
  have hmono : ∀ a b : Fin n, a ≤ b → w.1⁻¹.entry a ≤ w.1⁻¹.entry b := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ x : Fin n, ∀ hx : x.val + d < n,
        w.1⁻¹.entry x ≤ w.1⁻¹.entry ⟨x.val + d, hx⟩ := by
      intro d
      induction d with
      | zero =>
        intro x hx
        have : (⟨x.val + 0, hx⟩ : Fin n) = x := Fin.ext (by simp)
        rw [this]
      | succ m ih =>
        intro x hx
        have hxm : x.val + m < n := by omega
        have h1 := ih x hxm
        let y : Fin n := ⟨x.val + m + 1, hx⟩
        have hy0 : y.val ≠ 0 := by dsimp only [y]; omega
        have hnd := hnone y
        unfold isLeftDescentD at hnd
        rw [ite_eq_right hy0, not_lt] at hnd
        have hym : (⟨y.val - 1, by omega⟩ : Fin n) = ⟨x.val + m, hxm⟩ :=
          Fin.ext (by dsimp only [y]; omega)
        rw [hym] at hnd
        exact le_trans h1 hnd
    have hle : a.val ≤ b.val := hab
    have hadd : a.val + (b.val - a.val) < n := by omega
    have hb : (⟨a.val + (b.val - a.val), hadd⟩ : Fin n) = b := Fin.ext (by dsimp only; omega)
    simpa [hb] using hstep (b.val - a.val) a hadd
  have hdiff0 : diffInvSetB w.1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨i, j⟩ hij
    rcases mem_diffInvSetB_mk.mp hij with ⟨hlt, hgt⟩
    have := hmono i j (le_of_lt hlt)
    omega
  have h01 : 0 ≤ w.1⁻¹.entry ⟨0, by omega⟩ + w.1⁻¹.entry ⟨1, by omega⟩ := by
    have hnd := hnone ⟨0, by omega⟩
    unfold isLeftDescentD at hnd
    rw [ite_eq_left rfl, not_lt] at hnd
    exact hnd
  have hsum0 : sumInvSetB w.1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨i, j⟩ hij
    rcases mem_sumInvSetB_mk.mp hij with ⟨hlt, hneg⟩
    have hltv : i.val < j.val := hlt
    have hi : (⟨0, by omega⟩ : Fin n) ≤ i := by rw [Fin.le_def]; dsimp only; omega
    have hj : (⟨1, by omega⟩ : Fin n) ≤ j := by rw [Fin.le_def]; dsimp only; omega
    have h1 := hmono _ _ hi
    have h2 := hmono _ _ hj
    omega
  have hlen0 : lengthD w = 0 := by simp [lengthD, hdiff0, hsum0]
  exact hw ((lengthD_eq_zero_iff w).mp hlen0)

/-- Triangle inequality for Type-`D_n` Coxeter length. -/
public theorem lengthD_mul_le (hn : 2 ≤ n) (u v : PermD n) :
    lengthD (u * v) ≤ lengthD u + lengthD v := by
  suffices h : ∀ m : ℕ, ∀ u : PermD n, lengthD u = m → lengthD (u * v) ≤ lengthD u + lengthD v from
    h (lengthD u) u rfl
  intro m
  induction m with
  | zero =>
    intro u hu
    have hu1 : u = 1 := (lengthD_eq_zero_iff u).mp hu
    subst hu1
    simp
  | succ m ih =>
    intro u hu
    have hune : u ≠ 1 := fun h ↦ by rw [h, lengthD_one] at hu; omega
    obtain ⟨k, hk⟩ := exists_leftDescentD_of_ne_one hn hune
    have hstep : lengthD (simpleD hn k * u) + 1 = lengthD u :=
      (lengthD_simpleD_mul_add_one_iff hn u k).mpr hk
    have hrec := ih (simpleD hn k * u) (by omega)
    have hmul : u * v = simpleD hn k * ((simpleD hn k * u) * v) := by
      rw [← mul_assoc, ← mul_assoc, simpleD_mul_self hn k, one_mul]
    rw [hmul]
    have hle := lengthD_simpleD_mul_le hn ((simpleD hn k * u) * v) k
    omega

/-! ## Section 3: Right weak Bruhat order `weakLED`, rank slices, and `IsRankSymmetricD` -/

/-- Right weak Bruhat order in `W(D_n)`: `u ≤_R w ↔ ℓ_D(u) + ℓ_D(u⁻¹ * w) = ℓ_D(w)`. -/
public def weakLED (u w : PermD n) : Prop :=
  lengthD u + lengthD (u⁻¹ * w) = lengthD w

public instance instDecidableWeakLED (u w : PermD n) : Decidable (weakLED u w) := by
  unfold weakLED
  infer_instance

/-- Rank-`r` slice of the right weak Bruhat lower interval `[1, w]_R` in `W(D_n)`. -/
public def intervalRankD (w : PermD n) (r : ℕ) : Finset (PermD n) :=
  Finset.univ.filter fun u ↦ weakLED u w ∧ lengthD u = r

@[simp] public lemma mem_intervalRankD {w u : PermD n} {r : ℕ} :
    u ∈ intervalRankD w r ↔ weakLED u w ∧ lengthD u = r := by
  simp [intervalRankD]

/-- Problem `26_D(a)`: the lower interval `[1, w]_R` in `W(D_n)` is rank-symmetric. -/
public def IsRankSymmetricD (w : PermD n) : Prop :=
  ∀ r ≤ lengthD w, (intervalRankD w r).card = (intervalRankD w (lengthD w - r)).card

/-- Canonical rank-reversing bijection `u ↦ w⁻¹ * u` from rank `ℓ_D(w) - r` of `[1, w]_R`
to rank `r` of `[1, w⁻¹]_R`. -/
public theorem card_intervalRankD_inv (w : PermD n) {r : ℕ} (hr : r ≤ lengthD w) :
    (intervalRankD w (lengthD w - r)).card = (intervalRankD w⁻¹ r).card := by
  refine Finset.card_bij (fun u _ ↦ w⁻¹ * u) ?_ ?_ ?_
  · intro u hu
    rw [mem_intervalRankD] at hu ⊢
    rcases hu with ⟨hle, hlen⟩
    have hv_len : lengthD (w⁻¹ * u) = r := by
      have h1 : lengthD (w⁻¹ * u) = lengthD (u⁻¹ * w) := by
        rw [← lengthD_inv (w⁻¹ * u), mul_inv_rev, inv_inv]
      unfold weakLED at hle
      omega
    refine ⟨?_, hv_len⟩
    unfold weakLED
    have hprod : (w⁻¹ * u)⁻¹ * w⁻¹ = u⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    rw [hprod, lengthD_inv, lengthD_inv, hv_len, hlen]
    omega
  · intro u₁ _ u₂ _ h
    exact mul_left_cancel h
  · intro v hv
    rw [mem_intervalRankD] at hv
    rcases hv with ⟨hle, hlen⟩
    refine ⟨w * v, ?_, by simp⟩
    rw [mem_intervalRankD]
    unfold weakLED at hle ⊢
    have h1 : (w * v)⁻¹ * w = v⁻¹ := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have h2 : v⁻¹ * w⁻¹ = (w * v)⁻¹ := (mul_inv_rev w v).symm
    rw [h2, lengthD_inv, lengthD_inv, hlen] at hle
    rw [h1, lengthD_inv, hlen]
    exact ⟨by omega, by omega⟩

/-- Rank symmetry of `[1, w]_R` implies equality of all rank-slice cardinalities between `w`
and `w⁻¹`. -/
public theorem card_intervalRankD_eq_inv_of_isRankSymmetricD {w : PermD n}
    (hsym : IsRankSymmetricD w) (r : ℕ) :
    (intervalRankD w r).card = (intervalRankD w⁻¹ r).card := by
  by_cases hr : r ≤ lengthD w
  · rw [hsym r hr, card_intervalRankD_inv w hr]
  · have he1 : intervalRankD w r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rcases mem_intervalRankD.mp hu with ⟨hle, hlen⟩
      unfold weakLED at hle
      omega
    have he2 : intervalRankD w⁻¹ r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rcases mem_intervalRankD.mp hu with ⟨hle, hlen⟩
      unfold weakLED at hle
      rw [lengthD_inv] at hle
      omega
    rw [he1, he2]

/-! ## Section 4: Rank-1 characterization -/

public theorem lengthD_eq_one_iff (hn : 2 ≤ n) (x : PermD n) :
    lengthD x = 1 ↔ ∃ i : Fin n, x = simpleD hn i := by
  constructor
  · intro hx
    have hne : x ≠ 1 := fun h ↦ by rw [h, lengthD_one] at hx; omega
    obtain ⟨i, hi⟩ := exists_leftDescentD_of_ne_one hn hne
    have hstep : lengthD (simpleD hn i * x) + 1 = lengthD x :=
      (lengthD_simpleD_mul_add_one_iff hn x i).mpr hi
    have h0 : simpleD hn i * x = 1 := (lengthD_eq_zero_iff _).mp (by omega)
    refine ⟨i, ?_⟩
    calc x = (simpleD hn i * simpleD hn i) * x := by rw [simpleD_mul_self hn i, one_mul]
      _ = simpleD hn i * (simpleD hn i * x) := by rw [mul_assoc]
      _ = simpleD hn i := by rw [h0, mul_one]
  · rintro ⟨i, rfl⟩
    exact lengthD_simpleD hn i

public theorem weakLED_simpleD_iff (hn : 2 ≤ n) (i : Fin n) (w : PermD n) :
    weakLED (simpleD hn i) w ↔ isLeftDescentD hn w i := by
  unfold weakLED
  rw [lengthD_simpleD hn i, simpleD_inv hn i, add_comm]
  exact lengthD_simpleD_mul_add_one_iff hn w i

/-- Exact rank-1 slice formula in `W(D_n)`: `|intervalRankD w 1| = |D_L(w)|`. -/
public theorem card_intervalRankD_one (hn : 2 ≤ n) (w : PermD n) :
    (intervalRankD w 1).card = (leftDescentsD hn w).card := by
  have himg : intervalRankD w 1 = (leftDescentsD hn w).image (simpleD hn) := by
    ext x
    simp only [mem_intervalRankD, Finset.mem_image, mem_leftDescentsD]
    constructor
    · rintro ⟨hle, hlen⟩
      obtain ⟨i, rfl⟩ := (lengthD_eq_one_iff hn x).mp hlen
      exact ⟨i, (weakLED_simpleD_iff hn i w).mp hle, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(weakLED_simpleD_iff hn i w).mpr hi, lengthD_simpleD hn i⟩
  rw [himg, Finset.card_image_of_injective _ (simpleD_injective hn)]

public theorem card_intervalRankD_inv_one (hn : 2 ≤ n) (w : PermD n) :
    (intervalRankD w⁻¹ 1).card = (rightDescentsD hn w).card := by
  rw [card_intervalRankD_one hn w⁻¹, leftDescentsD_inv_eq_rightDescentsD]

/-! ## Section 5: Coxeter graph `adjD`, length-2 elements, and descent signatures -/

/-- Coxeter graph adjacency `Γ_{D_n}` on `Fin n`: fork edges `0 ~ 2`, `1 ~ 2`, and chain edges
`k ~ k + 1` for `k ≥ 1`. -/
public def adjD (i j : Fin n) : Prop :=
  (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
  (1 ≤ i.val ∧ j.val = i.val + 1) ∨ (1 ≤ j.val ∧ i.val = j.val + 1)

public instance instDecidableAdjD (i j : Fin n) : Decidable (adjD i j) := by
  unfold adjD
  infer_instance

public lemma adjD_symm {i j : Fin n} (h : adjD i j) : adjD j i := by
  unfold adjD at h ⊢
  omega

public lemma adjD_irrefl (i : Fin n) : ¬ adjD i i := by
  unfold adjD
  omega

public lemma ne_of_adjD {i j : Fin n} (h : adjD i j) : i ≠ j := by
  rintro rfl
  exact adjD_irrefl i h

public theorem lengthD_simpleD_mul_simpleD (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    lengthD (simpleD hn i * simpleD hn j) = 2 := by
  have hnd : ¬ isLeftDescentD hn (simpleD hn j) i := by
    rw [isLeftDescentD_simpleD]
    exact hij
  have h := (lengthD_simpleD_mul_cases hn (simpleD hn j) i).2 hnd
  rw [lengthD_simpleD hn j] at h
  exact h

public theorem lengthD_eq_two_iff (hn : 2 ≤ n) (x : PermD n) :
    lengthD x = 2 ↔ ∃ i j : Fin n, i ≠ j ∧ x = simpleD hn i * simpleD hn j := by
  constructor
  · intro hx
    have hne : x ≠ 1 := fun h ↦ by rw [h, lengthD_one] at hx; omega
    obtain ⟨i, hi⟩ := exists_leftDescentD_of_ne_one hn hne
    have hstep : lengthD (simpleD hn i * x) + 1 = lengthD x :=
      (lengthD_simpleD_mul_add_one_iff hn x i).mpr hi
    obtain ⟨j, hj⟩ := (lengthD_eq_one_iff hn (simpleD hn i * x)).mp (by omega)
    have hxeq : x = simpleD hn i * simpleD hn j := by
      calc x = (simpleD hn i * simpleD hn i) * x := by rw [simpleD_mul_self hn i, one_mul]
        _ = simpleD hn i * (simpleD hn i * x) := by rw [mul_assoc]
        _ = simpleD hn i * simpleD hn j := by rw [hj]
    have hij : i ≠ j := by
      rintro rfl
      rw [hxeq, simpleD_mul_self hn i, lengthD_one] at hx
      omega
    exact ⟨i, j, hij, hxeq⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact lengthD_simpleD_mul_simpleD hn hij

public theorem weakLED_simpleD_mul_simpleD_iff (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (w : PermD n) :
    weakLED (simpleD hn i * simpleD hn j) w ↔
      isLeftDescentD hn w i ∧ isLeftDescentD hn (simpleD hn i * w) j := by
  unfold weakLED
  rw [lengthD_simpleD_mul_simpleD hn hij, mul_inv_rev, simpleD_inv, simpleD_inv, mul_assoc]
  have h1 := lengthD_simpleD_mul_cases hn w i
  have h2 := lengthD_simpleD_mul_cases hn (simpleD hn i * w) j
  by_cases hi : isLeftDescentD hn w i <;>
  by_cases hj : isLeftDescentD hn (simpleD hn i * w) j
  · have := h1.1 hi; have := h2.1 hj; exact ⟨fun _ ↦ ⟨hi, hj⟩, fun _ ↦ by omega⟩
  · have := h1.1 hi; have := h2.2 hj; exact ⟨fun h ↦ by omega, fun ⟨_, h⟩ ↦ absurd h hj⟩
  · have := h1.2 hi; have := h2.1 hj; exact ⟨fun h ↦ by omega, fun ⟨h, _⟩ ↦ absurd h hi⟩
  · have := h1.2 hi; have := h2.2 hj; exact ⟨fun h ↦ by omega, fun ⟨h, _⟩ ↦ absurd h hi⟩

/-! ### Explicit entry evaluations for products of two simple reflections -/

private lemma entry_sAdjD_mul_s0D_one (hn : 2 ≤ n) {j : Fin n} (hj : j.val ≠ 0) (hj1 : j.val = 1)
    (m : Fin n) :
    ((sAdjD j hj).1 * (s0D hn).1).entry m =
      if m.val = 0 then -1
      else if m.val = 1 then -2
      else (m.val + 1 : ℤ) := by
  rw [entry_mul_s0D]
  by_cases h0 : m.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0, entry_sAdjD]
    have c1 : (⟨1, by omega⟩ : Fin n).val ≠ j.val - 1 := by dsimp only; omega
    have c2 : (⟨1, by omega⟩ : Fin n).val = j.val := by dsimp only; omega
    rw [ite_eq_right c1, ite_eq_left c2]; omega
  · by_cases h1 : m.val = 1
    · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1, entry_sAdjD]
      have c1 : (⟨0, by omega⟩ : Fin n).val = j.val - 1 := by dsimp only; omega
      rw [ite_eq_left c1]; omega
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1, entry_sAdjD]
      have c1 : m.val ≠ j.val - 1 := by omega
      have c2 : m.val ≠ j.val := by omega
      rw [ite_eq_right c1, ite_eq_right c2]

private lemma entry_sAdjD_mul_s0D_two (hn : 2 ≤ n) {j : Fin n} (hj : j.val ≠ 0) (hj2 : j.val = 2)
    (m : Fin n) :
    ((sAdjD j hj).1 * (s0D hn).1).entry m =
      if m.val = 0 then -3
      else if m.val = 1 then -1
      else if m.val = 2 then 2
      else (m.val + 1 : ℤ) := by
  rw [entry_mul_s0D]
  by_cases h0 : m.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0, entry_sAdjD]
    have c1 : (⟨1, by omega⟩ : Fin n).val = j.val - 1 := by dsimp only; omega
    rw [ite_eq_left c1]; omega
  · by_cases h1 : m.val = 1
    · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1, entry_sAdjD]
      have c1 : (⟨0, by omega⟩ : Fin n).val ≠ j.val - 1 := by dsimp only; omega
      have c2 : (⟨0, by omega⟩ : Fin n).val ≠ j.val := by dsimp only; omega
      rw [ite_eq_right c1, ite_eq_right c2]; dsimp only; omega
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1, entry_sAdjD]
      have c1 : m.val ≠ j.val - 1 := by omega
      rw [ite_eq_right c1]
      by_cases h2 : m.val = 2
      · have c2 : m.val = j.val := by omega
        rw [ite_eq_left c2, ite_eq_left h2]; omega
      · have c2 : m.val ≠ j.val := by omega
        rw [ite_eq_right c2, ite_eq_right h2]

private lemma entry_sAdjD_mul_s0D_ge_three (hn : 2 ≤ n) {j : Fin n} (hj : j.val ≠ 0)
    (hj3 : 3 ≤ j.val) (m : Fin n) :
    ((sAdjD j hj).1 * (s0D hn).1).entry m =
      if m.val = 0 then -2
      else if m.val = 1 then -1
      else if m.val = j.val - 1 then (j.val + 1 : ℤ)
      else if m.val = j.val then (j.val : ℤ)
      else (m.val + 1 : ℤ) := by
  rw [entry_mul_s0D]
  by_cases h0 : m.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0, entry_sAdjD]
    have c1 : (⟨1, by omega⟩ : Fin n).val ≠ j.val - 1 := by dsimp only; omega
    have c2 : (⟨1, by omega⟩ : Fin n).val ≠ j.val := by dsimp only; omega
    rw [ite_eq_right c1, ite_eq_right c2]; dsimp only; omega
  · by_cases h1 : m.val = 1
    · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1, entry_sAdjD]
      have c1 : (⟨0, by omega⟩ : Fin n).val ≠ j.val - 1 := by dsimp only; omega
      have c2 : (⟨0, by omega⟩ : Fin n).val ≠ j.val := by dsimp only; omega
      rw [ite_eq_right c1, ite_eq_right c2]; dsimp only; omega
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1, entry_sAdjD]

private lemma entry_s0D_mul_sAdjD_one (hn : 2 ≤ n) {i : Fin n} (hi : i.val ≠ 0) (hi1 : i.val = 1)
    (m : Fin n) :
    ((s0D hn).1 * (sAdjD i hi).1).entry m =
      if m.val = 0 then -1
      else if m.val = 1 then -2
      else (m.val + 1 : ℤ) := by
  rw [entry_mul_sAdjD]
  by_cases h0 : m.val = 0
  · have c1 : m.val = i.val - 1 := by omega
    rw [ite_eq_left c1, ite_eq_left h0, entry_s0D]
    have d1 : i.val ≠ 0 := hi
    rw [ite_eq_right d1, ite_eq_left hi1]
  · by_cases h1 : m.val = 1
    · have c1 : m.val ≠ i.val - 1 := by omega
      have c2 : m.val = i.val := by omega
      rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right h0, ite_eq_left h1, entry_s0D]
      have d1 : (⟨i.val - 1, by omega⟩ : Fin n).val = 0 := by dsimp only; omega
      rw [ite_eq_left d1]
    · have c1 : m.val ≠ i.val - 1 := by omega
      have c2 : m.val ≠ i.val := by omega
      rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right h0, ite_eq_right h1, entry_s0D,
        ite_eq_right h0, ite_eq_right h1]

private lemma entry_s0D_mul_sAdjD_two (hn : 2 ≤ n) {i : Fin n} (hi : i.val ≠ 0) (hi2 : i.val = 2)
    (m : Fin n) :
    ((s0D hn).1 * (sAdjD i hi).1).entry m =
      if m.val = 0 then -2
      else if m.val = 1 then 3
      else if m.val = 2 then -1
      else (m.val + 1 : ℤ) := by
  rw [entry_mul_sAdjD]
  by_cases h0 : m.val = 0
  · have c1 : m.val ≠ i.val - 1 := by omega
    have c2 : m.val ≠ i.val := by omega
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left h0, entry_s0D, ite_eq_left h0]
  · by_cases h1 : m.val = 1
    · have c1 : m.val = i.val - 1 := by omega
      rw [ite_eq_left c1, ite_eq_right h0, ite_eq_left h1, entry_s0D]
      have d1 : i.val ≠ 0 := hi
      have d2 : i.val ≠ 1 := by omega
      rw [ite_eq_right d1, ite_eq_right d2]; omega
    · by_cases h2 : m.val = 2
      · have c1 : m.val ≠ i.val - 1 := by omega
        have c2 : m.val = i.val := by omega
        rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2,
          entry_s0D]
        have d1 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
        have d2 : (⟨i.val - 1, by omega⟩ : Fin n).val = 1 := by dsimp only; omega
        rw [ite_eq_right d1, ite_eq_left d2]
      · have c1 : m.val ≠ i.val - 1 := by omega
        have c2 : m.val ≠ i.val := by omega
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
          entry_s0D, ite_eq_right h0, ite_eq_right h1]

private lemma entry_s0D_mul_sAdjD_ge_three (hn : 2 ≤ n) {i : Fin n} (hi : i.val ≠ 0)
    (hi3 : 3 ≤ i.val) (m : Fin n) :
    ((s0D hn).1 * (sAdjD i hi).1).entry m =
      if m.val = 0 then -2
      else if m.val = 1 then -1
      else if m.val = i.val - 1 then (i.val + 1 : ℤ)
      else if m.val = i.val then (i.val : ℤ)
      else (m.val + 1 : ℤ) := by
  rw [entry_mul_sAdjD]
  by_cases h0 : m.val = 0
  · have c1 : m.val ≠ i.val - 1 := by omega
    have c2 : m.val ≠ i.val := by omega
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left h0, entry_s0D, ite_eq_left h0]
  · by_cases h1 : m.val = 1
    · have c1 : m.val ≠ i.val - 1 := by omega
      have c2 : m.val ≠ i.val := by omega
      rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right h0, ite_eq_left h1, entry_s0D,
        ite_eq_right h0, ite_eq_left h1]
    · rw [ite_eq_right h0, ite_eq_right h1]
      by_cases h2 : m.val = i.val - 1
      · rw [ite_eq_left h2, ite_eq_left h2, entry_s0D]
        have d1 : i.val ≠ 0 := hi
        have d2 : i.val ≠ 1 := by omega
        rw [ite_eq_right d1, ite_eq_right d2]
      · by_cases h3 : m.val = i.val
        · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_right h2, ite_eq_left h3, entry_s0D]
          have d1 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
          have d2 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ 1 := by dsimp only; omega
          rw [ite_eq_right d1, ite_eq_right d2]; dsimp only; omega
        · rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h2, ite_eq_right h3, entry_s0D,
            ite_eq_right h0, ite_eq_right h1]

private lemma entry_sAdjD_mul_sAdjD_succ {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    (hji : j.val = i.val + 1) (m : Fin n) :
    ((sAdjD j hj).1 * (sAdjD i hi).1).entry m =
      if m.val = i.val - 1 then (i.val + 2 : ℤ)
      else if m.val = i.val then (i.val : ℤ)
      else if m.val = i.val + 1 then (i.val + 1 : ℤ)
      else (m.val + 1 : ℤ) := by
  rw [entry_mul_sAdjD]
  by_cases h1 : m.val = i.val - 1
  · rw [ite_eq_left h1, ite_eq_left h1, entry_sAdjD]
    have c1 : i.val = j.val - 1 := by omega
    rw [ite_eq_left c1]; omega
  · by_cases h2 : m.val = i.val
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, entry_sAdjD]
      have c1 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ j.val - 1 := by dsimp only; omega
      have c2 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ j.val := by dsimp only; omega
      rw [ite_eq_right c1, ite_eq_right c2]; dsimp only; omega
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, entry_sAdjD]
      have c1 : m.val ≠ j.val - 1 := by omega
      rw [ite_eq_right c1]
      by_cases h3 : m.val = i.val + 1
      · have c2 : m.val = j.val := by omega
        rw [ite_eq_left c2, ite_eq_left h3]; omega
      · have c2 : m.val ≠ j.val := by omega
        rw [ite_eq_right c2, ite_eq_right h3]

private lemma entry_sAdjD_mul_sAdjD_pred {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    (hij : i.val = j.val + 1) (m : Fin n) :
    ((sAdjD j hj).1 * (sAdjD i hi).1).entry m =
      if m.val = j.val - 1 then (j.val + 1 : ℤ)
      else if m.val = j.val then (j.val + 2 : ℤ)
      else if m.val = j.val + 1 then (j.val : ℤ)
      else (m.val + 1 : ℤ) := by
  rw [entry_mul_sAdjD]
  by_cases h1 : m.val = j.val - 1
  · have c1 : m.val ≠ i.val - 1 := by omega
    have c2 : m.val ≠ i.val := by omega
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left h1, entry_sAdjD, ite_eq_left h1]
  · by_cases h2 : m.val = j.val
    · have c1 : m.val = i.val - 1 := by omega
      rw [ite_eq_left c1, ite_eq_right h1, ite_eq_left h2, entry_sAdjD]
      have d1 : i.val ≠ j.val - 1 := by omega
      have d2 : i.val ≠ j.val := by omega
      rw [ite_eq_right d1, ite_eq_right d2]; omega
    · by_cases h3 : m.val = j.val + 1
      · have c1 : m.val ≠ i.val - 1 := by omega
        have c2 : m.val = i.val := by omega
        rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
          entry_sAdjD]
        have d1 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ j.val - 1 := by dsimp only; omega
        have d2 : (⟨i.val - 1, by omega⟩ : Fin n).val = j.val := by dsimp only; omega
        rw [ite_eq_right d1, ite_eq_left d2]
      · have c1 : m.val ≠ i.val - 1 := by omega
        have c2 : m.val ≠ i.val := by omega
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
          entry_sAdjD, ite_eq_right h1, ite_eq_right h2]

private lemma entry_sAdjD_mul_sAdjD_disjoint {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    (hne : i.val ≠ j.val) (h1 : j.val ≠ i.val + 1) (h2 : i.val ≠ j.val + 1) (m : Fin n) :
    ((sAdjD j hj).1 * (sAdjD i hi).1).entry m =
      if m.val = i.val - 1 then (i.val + 1 : ℤ)
      else if m.val = i.val then (i.val : ℤ)
      else if m.val = j.val - 1 then (j.val + 1 : ℤ)
      else if m.val = j.val then (j.val : ℤ)
      else (m.val + 1 : ℤ) := by
  rw [entry_mul_sAdjD]
  by_cases hm1 : m.val = i.val - 1
  · rw [ite_eq_left hm1, ite_eq_left hm1, entry_sAdjD]
    have c1 : i.val ≠ j.val - 1 := by omega
    rw [ite_eq_right c1, ite_eq_right hne]
  · by_cases hm2 : m.val = i.val
    · rw [ite_eq_right hm1, ite_eq_left hm2, ite_eq_right hm1, ite_eq_left hm2, entry_sAdjD]
      have c1 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ j.val - 1 := by dsimp only; omega
      have c2 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ j.val := by dsimp only; omega
      rw [ite_eq_right c1, ite_eq_right c2]; dsimp only; omega
    · rw [ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm1, ite_eq_right hm2, entry_sAdjD]

/-- Non-adjacent distinct simple reflections commute in `W(D_n)`. -/
public theorem simpleD_mul_comm_of_not_adjD (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (hnot : ¬ adjD i j) :
    simpleD hn i * simpleD hn j = simpleD hn j * simpleD hn i := by
  have hijv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  unfold adjD at hnot
  apply Subtype.ext
  apply PermB.ext_of_entry
  intro m
  change ((simpleD hn i).1 * (simpleD hn j).1).entry m =
    ((simpleD hn j).1 * (simpleD hn i).1).entry m
  by_cases hi : i.val = 0
  · have hieq : i = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hi
    subst hieq
    dsimp only at hnot
    have hj : j.val ≠ 0 := fun h ↦ hijv h.symm
    rw [simpleD_zero hn, simpleD_of_ne_zero hn hj]
    by_cases hj1 : j.val = 1
    · rw [entry_s0D_mul_sAdjD_one hn hj hj1 m, entry_sAdjD_mul_s0D_one hn hj hj1 m]
    · have hj3 : 3 ≤ j.val := by omega
      rw [entry_s0D_mul_sAdjD_ge_three hn hj hj3 m, entry_sAdjD_mul_s0D_ge_three hn hj hj3 m]
  · by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hj
      subst hjeq
      dsimp only at hnot
      rw [simpleD_zero hn, simpleD_of_ne_zero hn hi]
      by_cases hi1 : i.val = 1
      · rw [entry_sAdjD_mul_s0D_one hn hi hi1 m, entry_s0D_mul_sAdjD_one hn hi hi1 m]
      · have hi3 : 3 ≤ i.val := by omega
        rw [entry_sAdjD_mul_s0D_ge_three hn hi hi3 m, entry_s0D_mul_sAdjD_ge_three hn hi hi3 m]
    · rw [simpleD_of_ne_zero hn hi, simpleD_of_ne_zero hn hj]
      have h1 : j.val ≠ i.val + 1 := by omega
      have h2 : i.val ≠ j.val + 1 := by omega
      rw [entry_sAdjD_mul_sAdjD_disjoint hj hi hijv.symm h2 h1 m,
        entry_sAdjD_mul_sAdjD_disjoint hi hj hijv h1 h2 m]
      by_cases hm1 : m.val = i.val - 1
      · have c1 : m.val ≠ j.val - 1 := by omega
        have c2 : m.val ≠ j.val := by omega
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left hm1, ite_eq_left hm1]
      · by_cases hm2 : m.val = i.val
        · have c1 : m.val ≠ j.val - 1 := by omega
          have c2 : m.val ≠ j.val := by omega
          rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right hm1, ite_eq_left hm2,
            ite_eq_right hm1, ite_eq_left hm2]
        · by_cases hm3 : m.val = j.val - 1
          · rw [ite_eq_left hm3, ite_eq_right hm1, ite_eq_right hm2, ite_eq_left hm3]
          · by_cases hm4 : m.val = j.val
            · rw [ite_eq_right hm3, ite_eq_left hm4, ite_eq_right hm1, ite_eq_right hm2,
                ite_eq_right hm3, ite_eq_left hm4]
            · rw [ite_eq_right hm3, ite_eq_right hm4, ite_eq_right hm1, ite_eq_right hm2,
                ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3, ite_eq_right hm4]

/-- Exact left-descent signature of every length-2 element `s_i * s_j` (`i ≠ j`):
`D_L(s_i * s_j) = {i}` if `adjD i j`, and `{i, j}` otherwise. -/
public theorem leftDescentsD_simpleD_mul_simpleD (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    leftDescentsD hn (simpleD hn i * simpleD hn j) =
      if adjD i j then {i} else {i, j} := by
  have hijv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  have hinv : (simpleD hn i * simpleD hn j).1⁻¹ = (simpleD hn j).1 * (simpleD hn i).1 := by
    calc (simpleD hn i * simpleD hn j).1⁻¹ = ((simpleD hn i * simpleD hn j)⁻¹).1 := rfl
      _ = ((simpleD hn j)⁻¹ * (simpleD hn i)⁻¹).1 := by rw [mul_inv_rev]
      _ = (simpleD hn j).1 * (simpleD hn i).1 := by rw [simpleD_inv, simpleD_inv]; rfl
  ext k
  rw [mem_leftDescentsD]
  have hgoal_rhs : (k ∈ if adjD i j then ({i} : Finset (Fin n)) else {i, j}) ↔
      if adjD i j then k = i else (k = i ∨ k = j) := by
    split_ifs <;> simp
  rw [hgoal_rhs]
  unfold isLeftDescentD
  rw [hinv]
  by_cases hi : i.val = 0
  · have hieq : i = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hi
    subst hieq
    have hj : j.val ≠ 0 := fun h ↦ hijv h.symm
    rw [simpleD_zero hn, simpleD_of_ne_zero hn hj]
    by_cases hj1 : j.val = 1
    · have hnot : ¬ adjD (⟨0, zero_lt_of_two_le hn⟩ : Fin n) j := by unfold adjD; dsimp only; omega
      rw [ite_eq_right hnot]
      by_cases hk : k.val = 0
      · rw [ite_eq_left hk, entry_sAdjD_mul_s0D_one hn hj hj1, entry_sAdjD_mul_s0D_one hn hj hj1]
        have h10 : (⟨1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
        rw [ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]
        exact ⟨fun _ ↦ Or.inl (Fin.ext hk), fun _ ↦ by omega⟩
      · rw [ite_eq_right hk, entry_sAdjD_mul_s0D_one hn hj hj1, entry_sAdjD_mul_s0D_one hn hj hj1]
        have hne0 : k ≠ ⟨0, by omega⟩ := fun h ↦ hk (congrArg Fin.val h)
        simp only [hne0, false_or]
        constructor
        · intro hlt
          split_ifs at hlt
          all_goals exact Fin.ext (by omega)
        · intro hkj
          rw [hkj]
          have h10 : j.val - 1 = 0 := by omega
          rw [ite_eq_right hj, ite_eq_left hj1, ite_eq_left h10]
          omega
    · by_cases hj2 : j.val = 2
      · have had : adjD (⟨0, by omega⟩ : Fin n) j := Or.inl ⟨rfl, hj2⟩
        rw [ite_eq_left had]
        by_cases hk : k.val = 0
        · rw [ite_eq_left hk, entry_sAdjD_mul_s0D_two hn hj hj2,
            entry_sAdjD_mul_s0D_two hn hj hj2]
          have h10 : (⟨1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
          rw [ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]
          exact ⟨fun _ ↦ Fin.ext hk, fun _ ↦ by omega⟩
        · rw [ite_eq_right hk, entry_sAdjD_mul_s0D_two hn hj hj2,
            entry_sAdjD_mul_s0D_two hn hj hj2]
          have hne0 : k ≠ ⟨0, by omega⟩ := fun h ↦ hk (congrArg Fin.val h)
          refine ⟨fun hlt ↦ False.elim ?_, fun h ↦ absurd h hne0⟩
          dsimp only at hlt
          split_ifs at hlt <;> omega
      · have hj3 : 3 ≤ j.val := by omega
        have hnot : ¬ adjD (⟨0, zero_lt_of_two_le hn⟩ : Fin n) j := by unfold adjD; dsimp only; omega
        rw [ite_eq_right hnot]
        by_cases hk : k.val = 0
        · rw [ite_eq_left hk, entry_sAdjD_mul_s0D_ge_three hn hj hj3,
            entry_sAdjD_mul_s0D_ge_three hn hj hj3]
          have h10 : (⟨1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
          rw [ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]
          exact ⟨fun _ ↦ Or.inl (Fin.ext hk), fun _ ↦ by omega⟩
        · rw [ite_eq_right hk]
          have hne0 : k ≠ ⟨0, by omega⟩ := fun h ↦ hk (congrArg Fin.val h)
          simp only [hne0, false_or]
          have hlo : ∀ m : Fin n, 2 ≤ m.val → m.val ≠ j.val →
              (m.val + 1 : ℤ) ≤ ((sAdjD j hj).1 * (s0D hn).1).entry m := fun m hm2 hmj ↦ by
            rw [entry_sAdjD_mul_s0D_ge_three hn hj hj3 m]
            have c0 : m.val ≠ 0 := by omega
            have c1 : m.val ≠ 1 := by omega
            rw [ite_eq_right c0, ite_eq_right c1]
            split_ifs <;> omega
          have hhi : ∀ m : Fin n, ((sAdjD j hj).1 * (s0D hn).1).entry m ≤ (m.val + 2 : ℤ) :=
            fun m ↦ by
              rw [entry_sAdjD_mul_s0D_ge_three hn hj hj3 m]
              split_ifs <;> omega
          constructor
          · intro hlt
            by_contra hkj
            have hkjv : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
            by_cases hk1 : k.val = 1
            · rw [entry_sAdjD_mul_s0D_ge_three hn hj hj3 k,
                entry_sAdjD_mul_s0D_ge_three hn hj hj3 ⟨k.val - 1, by omega⟩] at hlt
              have c0 : (⟨k.val - 1, by omega⟩ : Fin n).val = 0 := by dsimp only; omega
              rw [ite_eq_right hk, ite_eq_left hk1, ite_eq_left c0] at hlt
              omega
            · have hk2 : 2 ≤ k.val := by omega
              have h1 := hlo k hk2 hkjv
              by_cases hk2eq : k.val = 2
              · rw [entry_sAdjD_mul_s0D_ge_three hn hj hj3 ⟨k.val - 1, by omega⟩] at hlt
                have c0 : (⟨k.val - 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
                have c1 : (⟨k.val - 1, by omega⟩ : Fin n).val = 1 := by dsimp only; omega
                rw [ite_eq_right c0, ite_eq_left c1] at hlt
                omega
              · have h2 := hhi ⟨k.val - 1, by omega⟩
                dsimp only at h2
                omega
          · intro hkj
            rw [hkj]
            rw [entry_sAdjD_mul_s0D_ge_three hn hj hj3 j,
              entry_sAdjD_mul_s0D_ge_three hn hj hj3 ⟨j.val - 1, by omega⟩]
            have c1 : j.val ≠ 1 := by omega
            have c2 : j.val ≠ j.val - 1 := by omega
            have d0 : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
            have d1 : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ 1 := by dsimp only; omega
            have d2 : (⟨j.val - 1, by omega⟩ : Fin n).val = j.val - 1 := rfl
            rw [ite_eq_right hj, ite_eq_right c1, ite_eq_right c2, ite_eq_left rfl,
              ite_eq_right d0, ite_eq_right d1, ite_eq_left d2]
            omega
  · by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hj
      subst hjeq
      rw [simpleD_zero hn, simpleD_of_ne_zero hn hi]
      by_cases hi1 : i.val = 1
      · have hnot : ¬ adjD i (⟨0, zero_lt_of_two_le hn⟩ : Fin n) := by unfold adjD; dsimp only; omega
        rw [ite_eq_right hnot]
        by_cases hk : k.val = 0
        · rw [ite_eq_left hk, entry_s0D_mul_sAdjD_one hn hi hi1,
            entry_s0D_mul_sAdjD_one hn hi hi1]
          have h10 : (⟨1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
          rw [ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]
          exact ⟨fun _ ↦ Or.inr (Fin.ext hk), fun _ ↦ by omega⟩
        · rw [ite_eq_right hk, entry_s0D_mul_sAdjD_one hn hi hi1,
            entry_s0D_mul_sAdjD_one hn hi hi1]
          have hne0 : k ≠ ⟨0, by omega⟩ := fun h ↦ hk (congrArg Fin.val h)
          simp only [hne0, or_false]
          constructor
          · intro hlt
            split_ifs at hlt
            all_goals exact Fin.ext (by omega)
          · intro hki
            rw [hki]
            have h10 : i.val - 1 = 0 := by omega
            rw [ite_eq_right hi, ite_eq_left hi1, ite_eq_left h10]
            omega
      · by_cases hi2 : i.val = 2
        · have had : adjD i (⟨0, by omega⟩ : Fin n) := Or.inr (Or.inl ⟨hi2, rfl⟩)
          rw [ite_eq_left had]
          by_cases hk : k.val = 0
          · rw [ite_eq_left hk, entry_s0D_mul_sAdjD_two hn hi hi2,
              entry_s0D_mul_sAdjD_two hn hi hi2]
            have h10 : (⟨1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
            rw [ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]
            have hne : k ≠ i := fun h ↦ hi (by rw [← h]; exact hk)
            exact ⟨fun hlt ↦ by omega, fun h ↦ absurd h hne⟩
          · rw [ite_eq_right hk, entry_s0D_mul_sAdjD_two hn hi hi2,
              entry_s0D_mul_sAdjD_two hn hi hi2]
            constructor
            · intro hlt
              dsimp only at hlt
              split_ifs at hlt
              all_goals exact Fin.ext (by omega)
            · intro hki
              rw [hki]
              have c1 : i.val ≠ 1 := by omega
              have d0 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
              have d1 : (⟨i.val - 1, by omega⟩ : Fin n).val = 1 := by dsimp only; omega
              rw [ite_eq_right hi, ite_eq_right c1, ite_eq_left hi2, ite_eq_right d0,
                ite_eq_left d1]
              omega
        · have hi3 : 3 ≤ i.val := by omega
          have hnot : ¬ adjD i (⟨0, zero_lt_of_two_le hn⟩ : Fin n) := by unfold adjD; dsimp only; omega
          rw [ite_eq_right hnot]
          by_cases hk : k.val = 0
          · rw [ite_eq_left hk, entry_s0D_mul_sAdjD_ge_three hn hi hi3,
              entry_s0D_mul_sAdjD_ge_three hn hi hi3]
            have h10 : (⟨1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
            rw [ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]
            exact ⟨fun _ ↦ Or.inr (Fin.ext hk), fun _ ↦ by omega⟩
          · rw [ite_eq_right hk]
            have hne0 : k ≠ ⟨0, by omega⟩ := fun h ↦ hk (congrArg Fin.val h)
            simp only [hne0, or_false]
            have hlo : ∀ m : Fin n, 2 ≤ m.val → m.val ≠ i.val →
                (m.val + 1 : ℤ) ≤ ((s0D hn).1 * (sAdjD i hi).1).entry m := fun m hm2 hmi ↦ by
              rw [entry_s0D_mul_sAdjD_ge_three hn hi hi3 m]
              have c0 : m.val ≠ 0 := by omega
              have c1 : m.val ≠ 1 := by omega
              rw [ite_eq_right c0, ite_eq_right c1]
              split_ifs <;> omega
            have hhi : ∀ m : Fin n, ((s0D hn).1 * (sAdjD i hi).1).entry m ≤ (m.val + 2 : ℤ) :=
              fun m ↦ by
                rw [entry_s0D_mul_sAdjD_ge_three hn hi hi3 m]
                split_ifs <;> omega
            constructor
            · intro hlt
              by_contra hki
              have hkiv : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
              by_cases hk1 : k.val = 1
              · rw [entry_s0D_mul_sAdjD_ge_three hn hi hi3 k,
                  entry_s0D_mul_sAdjD_ge_three hn hi hi3 ⟨k.val - 1, by omega⟩] at hlt
                have c0 : (⟨k.val - 1, by omega⟩ : Fin n).val = 0 := by dsimp only; omega
                rw [ite_eq_right hk, ite_eq_left hk1, ite_eq_left c0] at hlt
                omega
              · have hk2 : 2 ≤ k.val := by omega
                have h1 := hlo k hk2 hkiv
                by_cases hk2eq : k.val = 2
                · rw [entry_s0D_mul_sAdjD_ge_three hn hi hi3 ⟨k.val - 1, by omega⟩] at hlt
                  have c0 : (⟨k.val - 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
                  have c1 : (⟨k.val - 1, by omega⟩ : Fin n).val = 1 := by dsimp only; omega
                  rw [ite_eq_right c0, ite_eq_left c1] at hlt
                  omega
                · have h2 := hhi ⟨k.val - 1, by omega⟩
                  dsimp only at h2
                  omega
            · intro hki
              rw [hki]
              rw [entry_s0D_mul_sAdjD_ge_three hn hi hi3 i,
                entry_s0D_mul_sAdjD_ge_three hn hi hi3 ⟨i.val - 1, by omega⟩]
              have c1 : i.val ≠ 1 := by omega
              have c2 : i.val ≠ i.val - 1 := by omega
              have d0 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
              have d1 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ 1 := by dsimp only; omega
              have d2 : (⟨i.val - 1, by omega⟩ : Fin n).val = i.val - 1 := rfl
              rw [ite_eq_right hi, ite_eq_right c1, ite_eq_right c2, ite_eq_left rfl,
                ite_eq_right d0, ite_eq_right d1, ite_eq_left d2]
              omega
    · rw [simpleD_of_ne_zero hn hi, simpleD_of_ne_zero hn hj]
      by_cases hji : j.val = i.val + 1
      · have had : adjD i j := Or.inr (Or.inr (Or.inl ⟨by omega, hji⟩))
        rw [ite_eq_left had]
        by_cases hk : k.val = 0
        · rw [ite_eq_left hk]
          have hpos : ∀ m : Fin n, 0 < ((sAdjD j hj).1 * (sAdjD i hi).1).entry m := fun m ↦ by
            rw [entry_sAdjD_mul_sAdjD_succ hi hj hji m]; split_ifs <;> omega
          have h0 := hpos ⟨0, by omega⟩
          have h1 := hpos ⟨1, by omega⟩
          have hne : k ≠ i := fun h ↦ hi (by rw [← h]; exact hk)
          exact ⟨fun hlt ↦ by omega, fun h ↦ absurd h hne⟩
        · rw [ite_eq_right hk]
          constructor
          · intro hlt
            by_contra hki
            have hkiv : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
            by_cases hksucc : k.val = i.val + 1
            · rw [entry_sAdjD_mul_sAdjD_succ hi hj hji k,
                entry_sAdjD_mul_sAdjD_succ hi hj hji ⟨k.val - 1, by omega⟩] at hlt
              have c1 : k.val ≠ i.val - 1 := by omega
              have d1 : (⟨k.val - 1, by omega⟩ : Fin n).val ≠ i.val - 1 := by dsimp only; omega
              have d2 : (⟨k.val - 1, by omega⟩ : Fin n).val = i.val := by dsimp only; omega
              rw [ite_eq_right c1, ite_eq_right hkiv, ite_eq_left hksucc,
                ite_eq_right d1, ite_eq_left d2] at hlt
              omega
            · have h1 : (k.val + 1 : ℤ) ≤ ((sAdjD j hj).1 * (sAdjD i hi).1).entry k := by
                rw [entry_sAdjD_mul_sAdjD_succ hi hj hji k]
                split_ifs <;> omega
              have h2 : ((sAdjD j hj).1 * (sAdjD i hi).1).entry ⟨k.val - 1, by omega⟩ ≤
                  (k.val : ℤ) := by
                rw [entry_sAdjD_mul_sAdjD_succ hi hj hji ⟨k.val - 1, by omega⟩]
                have d1 : (⟨k.val - 1, by omega⟩ : Fin n).val ≠ i.val - 1 := by dsimp only; omega
                rw [ite_eq_right d1]
                dsimp only
                split_ifs <;> omega
              omega
          · intro hki
            rw [hki]
            rw [entry_sAdjD_mul_sAdjD_succ hi hj hji i,
              entry_sAdjD_mul_sAdjD_succ hi hj hji ⟨i.val - 1, by omega⟩]
            have c1 : i.val ≠ i.val - 1 := by omega
            have d1 : (⟨i.val - 1, by omega⟩ : Fin n).val = i.val - 1 := rfl
            rw [ite_eq_right c1, ite_eq_left rfl, ite_eq_left d1]
            omega
      · by_cases hij_pred : i.val = j.val + 1
        · have had : adjD i j := Or.inr (Or.inr (Or.inr ⟨by omega, hij_pred⟩))
          rw [ite_eq_left had]
          by_cases hk : k.val = 0
          · rw [ite_eq_left hk]
            have hpos : ∀ m : Fin n, 0 < ((sAdjD j hj).1 * (sAdjD i hi).1).entry m := fun m ↦ by
              rw [entry_sAdjD_mul_sAdjD_pred hi hj hij_pred m]; split_ifs <;> omega
            have h0 := hpos ⟨0, by omega⟩
            have h1 := hpos ⟨1, by omega⟩
            have hne : k ≠ i := fun h ↦ hi (by rw [← h]; exact hk)
            exact ⟨fun hlt ↦ by omega, fun h ↦ absurd h hne⟩
          · rw [ite_eq_right hk]
            constructor
            · intro hlt
              by_contra hki
              have hkiv : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
              by_cases hkj : k.val = j.val
              · rw [entry_sAdjD_mul_sAdjD_pred hi hj hij_pred k,
                  entry_sAdjD_mul_sAdjD_pred hi hj hij_pred ⟨k.val - 1, by omega⟩] at hlt
                have c1 : k.val ≠ j.val - 1 := by omega
                have d1 : (⟨k.val - 1, by omega⟩ : Fin n).val = j.val - 1 := by dsimp only; omega
                rw [ite_eq_right c1, ite_eq_left hkj, ite_eq_left d1] at hlt
                omega
              · have h1 : (k.val + 1 : ℤ) ≤ ((sAdjD j hj).1 * (sAdjD i hi).1).entry k := by
                  rw [entry_sAdjD_mul_sAdjD_pred hi hj hij_pred k]
                  split_ifs <;> omega
                have h2 : ((sAdjD j hj).1 * (sAdjD i hi).1).entry ⟨k.val - 1, by omega⟩ ≤
                    (k.val : ℤ) := by
                  rw [entry_sAdjD_mul_sAdjD_pred hi hj hij_pred ⟨k.val - 1, by omega⟩]
                  have d1 : (⟨k.val - 1, by omega⟩ : Fin n).val ≠ j.val - 1 := by dsimp only; omega
                  have d2 : (⟨k.val - 1, by omega⟩ : Fin n).val ≠ j.val := by dsimp only; omega
                  rw [ite_eq_right d1, ite_eq_right d2]
                  dsimp only
                  split_ifs <;> omega
                omega
            · intro hki
              rw [hki]
              rw [entry_sAdjD_mul_sAdjD_pred hi hj hij_pred i,
                entry_sAdjD_mul_sAdjD_pred hi hj hij_pred ⟨i.val - 1, by omega⟩]
              have c1 : i.val ≠ j.val - 1 := by omega
              have c2 : i.val ≠ j.val := by omega
              have d1 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ j.val - 1 := by dsimp only; omega
              have d2 : (⟨i.val - 1, by omega⟩ : Fin n).val = j.val := by dsimp only; omega
              rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left hij_pred,
                ite_eq_right d1, ite_eq_left d2]
              omega
        · have hnot : ¬ adjD i j := by unfold adjD; omega
          rw [ite_eq_right hnot]
          by_cases hk : k.val = 0
          · rw [ite_eq_left hk]
            have hpos : ∀ m : Fin n, 0 < ((sAdjD j hj).1 * (sAdjD i hi).1).entry m := fun m ↦ by
              rw [entry_sAdjD_mul_sAdjD_disjoint hi hj hijv hji hij_pred m]; split_ifs <;> omega
            have h0 := hpos ⟨0, by omega⟩
            have h1 := hpos ⟨1, by omega⟩
            have hne1 : k ≠ i := fun h ↦ hi (by rw [← h]; exact hk)
            have hne2 : k ≠ j := fun h ↦ hj (by rw [← h]; exact hk)
            exact ⟨fun hlt ↦ by omega, fun h ↦ by rcases h with h | h <;> contradiction⟩
          · rw [ite_eq_right hk]
            constructor
            · intro hlt
              by_contra hnotmem
              have hki : k.val ≠ i.val := fun h ↦ hnotmem (Or.inl (Fin.ext h))
              have hkj : k.val ≠ j.val := fun h ↦ hnotmem (Or.inr (Fin.ext h))
              have h1 : (k.val + 1 : ℤ) ≤ ((sAdjD j hj).1 * (sAdjD i hi).1).entry k := by
                rw [entry_sAdjD_mul_sAdjD_disjoint hi hj hijv hji hij_pred k]
                split_ifs <;> omega
              have h2 : ((sAdjD j hj).1 * (sAdjD i hi).1).entry ⟨k.val - 1, by omega⟩ ≤
                  (k.val + 1 : ℤ) := by
                rw [entry_sAdjD_mul_sAdjD_disjoint hi hj hijv hji hij_pred ⟨k.val - 1, by omega⟩]
                dsimp only
                split_ifs <;> omega
              omega
            · rintro (hki | hkj)
              · rw [hki]
                rw [entry_sAdjD_mul_sAdjD_disjoint hi hj hijv hji hij_pred i,
                  entry_sAdjD_mul_sAdjD_disjoint hi hj hijv hji hij_pred ⟨i.val - 1, by omega⟩]
                have c1 : i.val ≠ i.val - 1 := by omega
                have d1 : (⟨i.val - 1, by omega⟩ : Fin n).val = i.val - 1 := rfl
                rw [ite_eq_right c1, ite_eq_left rfl, ite_eq_left d1]
                omega
              · rw [hkj]
                rw [entry_sAdjD_mul_sAdjD_disjoint hi hj hijv hji hij_pred j,
                  entry_sAdjD_mul_sAdjD_disjoint hi hj hijv hji hij_pred ⟨j.val - 1, by omega⟩]
                have c1 : j.val ≠ i.val - 1 := by omega
                have c2 : j.val ≠ i.val := hijv.symm
                have c3 : j.val ≠ j.val - 1 := by omega
                have d1 : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ i.val - 1 := by dsimp only; omega
                have d2 : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ i.val := by dsimp only; omega
                have d3 : (⟨j.val - 1, by omega⟩ : Fin n).val = j.val - 1 := rfl
                rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left rfl,
                  ite_eq_right d1, ite_eq_right d2, ite_eq_left d3]
                omega

public lemma simpleD_mul_inj_of_not_adjD (hn : 2 ≤ n) {i j i' j' : Fin n}
    (hij : i < j) (hnot : ¬ adjD i j) (hij' : i' < j') (hnot' : ¬ adjD i' j')
    (heq : simpleD hn i * simpleD hn j = simpleD hn i' * simpleD hn j') :
    i = i' ∧ j = j' := by
  have h1 := leftDescentsD_simpleD_mul_simpleD hn (ne_of_lt hij)
  have h2 := leftDescentsD_simpleD_mul_simpleD hn (ne_of_lt hij')
  rw [ite_eq_right hnot] at h1
  rw [ite_eq_right hnot'] at h2
  have hset : ({i, j} : Finset (Fin n)) = {i', j'} := by rw [← h1, ← h2, heq]
  have hi_mem : i ∈ ({i', j'} : Finset (Fin n)) := by rw [← hset]; simp
  have hj_mem : j ∈ ({i', j'} : Finset (Fin n)) := by rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
  rcases hi_mem with rfl | rfl <;> rcases hj_mem with h1' | h2'
  · exact absurd h1' (ne_of_gt hij)
  · exact ⟨rfl, h2'⟩
  · subst h1'; exact absurd hij (lt_asymm hij')
  · exact absurd h2' (ne_of_gt hij)

public lemma simpleD_mul_inj_of_adjD (hn : 2 ≤ n) {i j i' j' : Fin n}
    (had : adjD i j) (had' : adjD i' j')
    (heq : simpleD hn i * simpleD hn j = simpleD hn i' * simpleD hn j') :
    i = i' ∧ j = j' := by
  have h1 := leftDescentsD_simpleD_mul_simpleD hn (ne_of_adjD had)
  have h2 := leftDescentsD_simpleD_mul_simpleD hn (ne_of_adjD had')
  rw [ite_eq_left had] at h1
  rw [ite_eq_left had'] at h2
  have hset : ({i} : Finset (Fin n)) = {i'} := by rw [← h1, ← h2, heq]
  have hi : i = i' := Finset.singleton_injective hset
  subst hi
  have hj : simpleD hn j = simpleD hn j' := mul_left_cancel heq
  exact ⟨rfl, simpleD_injective hn hj⟩

public lemma simpleD_mul_ne_of_not_adjD_adjD (hn : 2 ≤ n) {i j i' j' : Fin n}
    (hij : i ≠ j) (hnot : ¬ adjD i j) (had' : adjD i' j') :
    simpleD hn i * simpleD hn j ≠ simpleD hn i' * simpleD hn j' := by
  intro heq
  have h1 := leftDescentsD_simpleD_mul_simpleD hn hij
  have h2 := leftDescentsD_simpleD_mul_simpleD hn (ne_of_adjD had')
  rw [ite_eq_right hnot] at h1
  rw [ite_eq_left had'] at h2
  have hcard : ({i, j} : Finset (Fin n)).card = ({i'} : Finset (Fin n)).card := by
    rw [← h1, ← h2, heq]
  rw [Finset.card_pair hij, Finset.card_singleton] at hcard
  omega

/-! ## Section 6: Descent propagation for commuting and adjacent pairs -/

/-- Commuting descent invariance: if `i ≠ j` and `¬ adjD i j`, then
`j ∈ D_L(s_i * w) ↔ j ∈ D_L(w)`. -/
public theorem mem_leftDescentsD_simpleD_mul_iff_of_not_adjD (hn : 2 ≤ n) (w : PermD n)
    {i j : Fin n} (hij : i ≠ j) (hnot : ¬ adjD i j) :
    j ∈ leftDescentsD hn (simpleD hn i * w) ↔ j ∈ leftDescentsD hn w := by
  simp only [mem_leftDescentsD]
  have hijv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  unfold adjD at hnot
  unfold isLeftDescentD
  rw [inv_simpleD_mul]
  by_cases hi : i.val = 0
  · have hieq : i = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hi
    subst hieq
    have hj : j.val ≠ 0 := fun h ↦ hijv h.symm
    rw [simpleD_zero hn, ite_eq_right hj, ite_eq_right hj, entry_mul_s0D, entry_mul_s0D]
    by_cases hj1 : j.val = 1
    · have hjeq : j = ⟨1, one_lt_of_two_le hn⟩ := Fin.ext hj1
      subst hjeq
      have hjm : (⟨(⟨1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext rfl
      rw [hjm]
      have h10 : (⟨1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
      rw [ite_eq_right h10, ite_eq_left rfl, ite_eq_left rfl]
      constructor <;> intro h <;> omega
    · have hne2 : j.val ≠ 2 := fun h ↦ hnot (Or.inl ⟨rfl, h⟩)
      have h1 : j.val ≠ 0 := hj
      have h2 : j.val ≠ 1 := hj1
      have h3 : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
      have h4 : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ 1 := by dsimp only; omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  · rw [simpleD_of_ne_zero hn hi]
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hj
      subst hjeq
      rw [ite_eq_left rfl, ite_eq_left rfl, entry_mul_sAdjD, entry_mul_sAdjD]
      by_cases hi1 : i.val = 1
      · have hieq : i = ⟨1, one_lt_of_two_le hn⟩ := Fin.ext hi1
        subst hieq
        have c1 : (⟨0, by omega⟩ : Fin n).val = (⟨1, by omega⟩ : Fin n).val - 1 := rfl
        have c2 : (⟨1, by omega⟩ : Fin n).val ≠ (⟨1, by omega⟩ : Fin n).val - 1 := by
          dsimp only; omega
        have c3 : (⟨(⟨1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext rfl
        rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left rfl, c3]
        constructor <;> intro h <;> omega
      · have hi2 : i.val ≠ 2 := fun h ↦ hnot (Or.inr (Or.inl ⟨h, rfl⟩))
        have h1 : (⟨0, by omega⟩ : Fin n).val ≠ i.val - 1 := by dsimp only; omega
        have h2 : (⟨0, by omega⟩ : Fin n).val ≠ i.val := by dsimp only; omega
        have h3 : (⟨1, by omega⟩ : Fin n).val ≠ i.val - 1 := by dsimp only; omega
        have h4 : (⟨1, by omega⟩ : Fin n).val ≠ i.val := by dsimp only; omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    · rw [ite_eq_right hj, ite_eq_right hj, entry_mul_sAdjD, entry_mul_sAdjD]
      have h1 : j.val ≠ i.val - 1 := by omega
      have h2 : j.val ≠ i.val := hijv.symm
      have h3 : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ i.val - 1 := by dsimp only; omega
      have h4 : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ i.val := by dsimp only; omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- Adjacent descent propagation: if `adjD i j` and `i, j ∈ D_L(w)`, then `j ∈ D_L(s_i * w)`. -/
public theorem mem_leftDescentsD_simpleD_mul_of_adjD (hn : 2 ≤ n) (w : PermD n)
    {i j : Fin n} (had : adjD i j)
    (hi : i ∈ leftDescentsD hn w) (hj : j ∈ leftDescentsD hn w) :
    j ∈ leftDescentsD hn (simpleD hn i * w) := by
  simp only [mem_leftDescentsD] at hi hj ⊢
  unfold isLeftDescentD at hi hj ⊢
  rw [inv_simpleD_mul]
  rcases had with ⟨hi0, hj2⟩ | ⟨hi2, hj0⟩ | ⟨hi1, hji⟩ | ⟨hj1, hij⟩
  · have h2lt : 2 < n := by have := j.isLt; omega
    have hieq : i = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hi0
    have hjeq : j = ⟨2, h2lt⟩ := Fin.ext hj2
    subst hieq; subst hjeq
    rw [simpleD_zero hn]
    have h20 : (⟨2, h2lt⟩ : Fin n).val ≠ 0 := by dsimp only; omega
    have h21 : (⟨2, h2lt⟩ : Fin n).val ≠ 1 := by dsimp only; omega
    have h10 : (⟨1, by omega⟩ : Fin n).val ≠ 0 := by dsimp only; omega
    have hsub : (⟨(⟨2, h2lt⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
      Fin.ext rfl
    rw [ite_eq_left rfl] at hi
    rw [ite_eq_right h20, hsub] at hj ⊢
    rw [entry_mul_s0D, entry_mul_s0D, ite_eq_right h20, ite_eq_right h21,
      ite_eq_right h10, ite_eq_left rfl]
    omega
  · have h2lt : 2 < n := by have := i.isLt; omega
    have hieq : i = ⟨2, h2lt⟩ := Fin.ext hi2
    have hjeq : j = ⟨0, zero_lt_of_two_le hn⟩ := Fin.ext hj0
    subst hieq; subst hjeq
    have hi_ne : (⟨2, h2lt⟩ : Fin n).val ≠ 0 := by dsimp only; omega
    rw [simpleD_of_ne_zero hn hi_ne]
    have hsub : (⟨(⟨2, h2lt⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
      Fin.ext rfl
    rw [ite_eq_right hi_ne, hsub] at hi
    rw [ite_eq_left rfl] at hj ⊢
    have h01 : (⟨0, by omega⟩ : Fin n).val ≠ (⟨2, h2lt⟩ : Fin n).val - 1 := by
      dsimp only; omega
    have h02 : (⟨0, by omega⟩ : Fin n).val ≠ (⟨2, h2lt⟩ : Fin n).val := by
      dsimp only; omega
    have h11 : (⟨1, by omega⟩ : Fin n).val = (⟨2, h2lt⟩ : Fin n).val - 1 := rfl
    rw [entry_mul_sAdjD, entry_mul_sAdjD, ite_eq_right h01, ite_eq_right h02, ite_eq_left h11]
    omega
  · have hi_ne : i.val ≠ 0 := by omega
    have hj_ne : j.val ≠ 0 := by omega
    rw [simpleD_of_ne_zero hn hi_ne]
    rw [ite_eq_right hi_ne] at hi
    rw [ite_eq_right hj_ne] at hj ⊢
    have hjm : (⟨j.val - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
    rw [hjm] at hj ⊢
    have h1 : j.val ≠ i.val - 1 := by omega
    have h2 : j.val ≠ i.val := by omega
    have h3 : i.val ≠ i.val - 1 := by omega
    rw [entry_mul_sAdjD, entry_mul_sAdjD, ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h3, ite_eq_left rfl]
    omega
  · have hi_ne : i.val ≠ 0 := by omega
    have hj_ne : j.val ≠ 0 := by omega
    rw [simpleD_of_ne_zero hn hi_ne]
    rw [ite_eq_right hi_ne] at hi
    rw [ite_eq_right hj_ne] at hj ⊢
    have him : (⟨i.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
    rw [him] at hi
    have h1 : j.val = i.val - 1 := by omega
    have h2 : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ i.val - 1 := by dsimp only; omega
    have h3 : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ i.val := by dsimp only; omega
    rw [entry_mul_sAdjD, entry_mul_sAdjD, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
    omega

/-! ## Section 7: Rank-2 descent-graph decomposition and main theorem -/

/-- Undirected Coxeter-graph edges inside the left descent set `D_L(w)`, canonically oriented
by `p.1 < p.2`. -/
public def descentEdgesD (hn : 2 ≤ n) (w : PermD n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦
    p.1 ∈ leftDescentsD hn w ∧ p.2 ∈ leftDescentsD hn w ∧ p.1 < p.2 ∧ adjD p.1 p.2

/-- Two-step adjacent descents: ordered pairs `(s, t)` with `s ∈ D_L(w)`, `t ∉ D_L(w)`,
`s ~ t` in `Γ_{D_n}`, and `t ∈ D_L(s w)`. -/
public def twoStepAdjDescentsD (hn : 2 ≤ n) (w : PermD n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦
    p.1 ∈ leftDescentsD hn w ∧ p.2 ∉ leftDescentsD hn w ∧ adjD p.1 p.2 ∧
      p.2 ∈ leftDescentsD hn (simpleD hn p.1 * w)

@[simp] public lemma mem_descentEdgesD {hn : 2 ≤ n} {w : PermD n} {p : Fin n × Fin n} :
    p ∈ descentEdgesD hn w ↔
      p.1 ∈ leftDescentsD hn w ∧ p.2 ∈ leftDescentsD hn w ∧ p.1 < p.2 ∧ adjD p.1 p.2 := by
  simp [descentEdgesD]

@[simp] public lemma mem_twoStepAdjDescentsD {hn : 2 ≤ n} {w : PermD n} {p : Fin n × Fin n} :
    p ∈ twoStepAdjDescentsD hn w ↔
      p.1 ∈ leftDescentsD hn w ∧ p.2 ∉ leftDescentsD hn w ∧ adjD p.1 p.2 ∧
        p.2 ∈ leftDescentsD hn (simpleD hn p.1 * w) := by
  simp [twoStepAdjDescentsD]

/-- Exact number of strictly ordered pairs `(i, j)` in a finset `D ⊆ Fin n` equals `|D|.choose 2`. -/
private lemma card_orderedPairs_eq_choose_two (D : Finset (Fin n)) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 < p.2).card =
      D.card.choose 2 := by
  have heq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 < p.2) =
      (D ×ˢ D).filter fun p ↦ p.1 < p.2 := by
    ext ⟨i, j⟩
    simp [and_assoc]
  rw [heq]
  exact Finset.card_product_filter_lt (s := D)

/-- **Exact rank-2 slice formula in `W(D_n)`**:
`|intervalRankD w 2| = C(|D_L(w)|, 2) + |E_{Γ_{D_n}}(D_L(w))| + |twoStepAdjDescentsD w|`. -/
public theorem card_intervalRankD_two (hn : 2 ≤ n) (w : PermD n) :
    (intervalRankD w 2).card =
      (leftDescentsD hn w).card.choose 2 +
      (descentEdgesD hn w).card +
      (twoStepAdjDescentsD hn w).card := by
  let D := leftDescentsD hn w
  let φ : Fin n × Fin n → PermD n := fun p ↦ simpleD hn p.1 * simpleD hn p.2
  let C1 : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 < p.2 ∧ ¬ adjD p.1 p.2
  let C2 : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 ∈ D ∧ p.2 ∈ D ∧ adjD p.1 p.2
  let C3 : Finset (Fin n × Fin n) := twoStepAdjDescentsD hn w
  let S1 := C1.image φ
  let S2 := C2.image φ
  let S3 := C3.image φ
  have hS1_card : S1.card = C1.card := by
    refine Finset.card_image_of_injOn fun p hp q hq heq ↦ ?_
    rw [Finset.mem_coe] at hp hq
    rcases (Finset.mem_filter.mp hp).2 with ⟨_, _, hplt, hpnot⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨_, _, hqlt, hqnot⟩
    rcases simpleD_mul_inj_of_not_adjD hn hplt hpnot hqlt hqnot heq with ⟨h1, h2⟩
    exact Prod.ext h1 h2
  have hS2_card : S2.card = C2.card := by
    refine Finset.card_image_of_injOn fun p hp q hq heq ↦ ?_
    rw [Finset.mem_coe] at hp hq
    have hpad := (Finset.mem_filter.mp hp).2.2.2
    have hqad := (Finset.mem_filter.mp hq).2.2.2
    rcases simpleD_mul_inj_of_adjD hn hpad hqad heq with ⟨h1, h2⟩
    exact Prod.ext h1 h2
  have hS3_card : S3.card = C3.card := by
    refine Finset.card_image_of_injOn fun p hp q hq heq ↦ ?_
    rw [Finset.mem_coe] at hp hq
    have hpad := (mem_twoStepAdjDescentsD.mp hp).2.2.1
    have hqad := (mem_twoStepAdjDescentsD.mp hq).2.2.1
    rcases simpleD_mul_inj_of_adjD hn hpad hqad heq with ⟨h1, h2⟩
    exact Prod.ext h1 h2
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨q, hq, heq⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨_, _, hplt, hpnot⟩
    have hqad := (Finset.mem_filter.mp hq).2.2.2
    exact simpleD_mul_ne_of_not_adjD_adjD hn (ne_of_lt hplt) hpnot hqad heq.symm
  have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun x h1 h3 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp h3 with ⟨q, hq, heq⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨_, _, hplt, hpnot⟩
    have hqad := (mem_twoStepAdjDescentsD.mp hq).2.2.1
    exact simpleD_mul_ne_of_not_adjD_adjD hn (ne_of_lt hplt) hpnot hqad heq.symm
  have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun x h2 h3 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp h3 with ⟨q, hq, heq⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨_, hp2, hpad⟩
    rcases mem_twoStepAdjDescentsD.mp hq with ⟨_, hq2, hqad, _⟩
    rcases simpleD_mul_inj_of_adjD hn hpad hqad heq.symm with ⟨_, h2eq⟩
    rw [h2eq] at hp2
    exact hq2 hp2
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hpart : intervalRankD w 2 = S1 ∪ S2 ∪ S3 := by
    ext x
    simp only [mem_intervalRankD, Finset.mem_union, Finset.mem_image, S1, S2, S3]
    constructor
    · rintro ⟨hle, hlen⟩
      obtain ⟨i, j, hij, rfl⟩ := (lengthD_eq_two_iff hn x).mp hlen
      rcases (weakLED_simpleD_mul_simpleD_iff hn hij w).mp hle with ⟨hi, hj_sw⟩
      have hiD : i ∈ D := mem_leftDescentsD.mpr hi
      have hj_swD : j ∈ leftDescentsD hn (simpleD hn i * w) := mem_leftDescentsD.mpr hj_sw
      by_cases had : adjD i j
      · by_cases hjD : j ∈ D
        · left; right
          exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiD, hjD, had⟩, rfl⟩
        · right
          exact ⟨(i, j), mem_twoStepAdjDescentsD.mpr ⟨hiD, hjD, had, hj_swD⟩, rfl⟩
      · have hjD : j ∈ D :=
          (mem_leftDescentsD_simpleD_mul_iff_of_not_adjD hn w hij had).mp hj_swD
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · left; left
          exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiD, hjD, hlt, had⟩, rfl⟩
        · left; left
          have hnot_ji : ¬ adjD j i := fun h ↦ had (adjD_symm h)
          refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD, hiD, hgt, hnot_ji⟩, ?_⟩
          exact (simpleD_mul_comm_of_not_adjD hn hij had).symm
    · rintro ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2, hplt, hpnot⟩
        have hne := ne_of_lt hplt
        have hstep : p.2 ∈ leftDescentsD hn (simpleD hn p.1 * w) :=
          (mem_leftDescentsD_simpleD_mul_iff_of_not_adjD hn w hne hpnot).mpr hp2
        exact ⟨(weakLED_simpleD_mul_simpleD_iff hn hne w).mpr
          ⟨mem_leftDescentsD.mp hp1, mem_leftDescentsD.mp hstep⟩,
          lengthD_simpleD_mul_simpleD hn hne⟩
      · rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2, hpad⟩
        have hne := ne_of_adjD hpad
        have hstep : p.2 ∈ leftDescentsD hn (simpleD hn p.1 * w) :=
          mem_leftDescentsD_simpleD_mul_of_adjD hn w hpad hp1 hp2
        exact ⟨(weakLED_simpleD_mul_simpleD_iff hn hne w).mpr
          ⟨mem_leftDescentsD.mp hp1, mem_leftDescentsD.mp hstep⟩,
          lengthD_simpleD_mul_simpleD hn hne⟩
      · rcases mem_twoStepAdjDescentsD.mp hp with ⟨hp1, _, hpad, hp2sw⟩
        have hne := ne_of_adjD hpad
        exact ⟨(weakLED_simpleD_mul_simpleD_iff hn hne w).mpr
          ⟨mem_leftDescentsD.mp hp1, mem_leftDescentsD.mp hp2sw⟩,
          lengthD_simpleD_mul_simpleD hn hne⟩
  have hC2_card : C2.card = 2 * (descentEdgesD hn w).card := by
    let E := descentEdgesD hn w
    let E' := Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 ∈ D ∧ p.2 ∈ D ∧ p.2 < p.1 ∧ adjD p.1 p.2
    have hC2U : C2 = E ∪ E' := by
      ext ⟨i, j⟩
      simp only [C2, E, E', descentEdgesD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, D]
      constructor
      · rintro ⟨hi, hj, had⟩
        rcases lt_or_gt_of_ne (ne_of_adjD had) with hlt | hgt
        · exact Or.inl ⟨hi, hj, hlt, had⟩
        · exact Or.inr ⟨hi, hj, hgt, had⟩
      · rintro (⟨hi, hj, _, had⟩ | ⟨hi, hj, _, had⟩) <;> exact ⟨hi, hj, had⟩
    have hEdisj : Disjoint E E' := Finset.disjoint_left.mpr fun p h1 h2 ↦
      lt_asymm (mem_descentEdgesD.mp h1).2.2.1 (Finset.mem_filter.mp h2).2.2.2.1
    have hE'card : E'.card = E.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, h3, h4⟩
        exact mem_descentEdgesD.mpr ⟨h2, h1, h3, adjD_symm h4⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq
        rcases mem_descentEdgesD.mp hq with ⟨h1, h2, h3, h4⟩
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, h3, adjD_symm h4⟩,
          rfl⟩
    rw [hC2U, Finset.card_union_of_disjoint hEdisj, hE'card]
    dsimp only [E]
    omega
  let U := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 < p.2
  have hU_split : (descentEdgesD hn w).card + C1.card = U.card := by
    have h1 : descentEdgesD hn w = U.filter fun p ↦ adjD p.1 p.2 := by
      ext p; simp [descentEdgesD, U, D, and_assoc]
    have h2 : C1 = U.filter fun p ↦ ¬ adjD p.1 p.2 := by
      ext p; simp [C1, U, and_assoc]
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not (s := U) (fun p ↦ adjD p.1 p.2)
  have hU_card : U.card = D.card.choose 2 := card_orderedPairs_eq_choose_two D
  rw [hpart, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
    hS1_card, hS2_card, hS3_card, hC2_card]
  dsimp only [D, C3] at hU_card ⊢
  omega

/-- **Exact Rank-1 and Rank-2 Descent-Graph Symmetry for Type `D_n` (CONJ-0003)**:
If the right weak Bruhat lower interval `[1, w]_R` in `W(D_n)` (`n ≥ 2`) is rank-symmetric,
then `|D_L(w)| = |D_R(w)|` and `c_2(w) = c_2(w⁻¹)`, where
`c_2(w) = C(|D_L(w)|, 2) + |E_{Γ_{D_n}}(D_L(w))| + |twoStepAdjDescentsD w|`. -/
public theorem descentGraph_rankOne_rankTwo_symmetry_of_isRankSymmetricD
    {n : ℕ} (hn : 2 ≤ n) {w : PermD n} (hsym : IsRankSymmetricD w) :
    (leftDescentsD hn w).card = (rightDescentsD hn w).card ∧
    ((leftDescentsD hn w).card.choose 2 +
       (descentEdgesD hn w).card +
       (twoStepAdjDescentsD hn w).card) =
    ((leftDescentsD hn w⁻¹).card.choose 2 +
       (descentEdgesD hn w⁻¹).card +
       (twoStepAdjDescentsD hn w⁻¹).card) := by
  constructor
  · rw [← card_intervalRankD_one hn w, ← card_intervalRankD_inv_one hn w]
    exact card_intervalRankD_eq_inv_of_isRankSymmetricD hsym 1
  · rw [← card_intervalRankD_two hn w, ← card_intervalRankD_two hn w⁻¹]
    exact card_intervalRankD_eq_inv_of_isRankSymmetricD hsym 2

end WeakBruhat
