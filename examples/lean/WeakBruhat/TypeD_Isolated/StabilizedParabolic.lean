module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto

/-!
# Stabilized Parabolic Factorization and Rank Symmetry in Type `D_n`

This module provides a self-contained formalization of the Type-`D_n` Coxeter group `W(D_n)`
as even-negative signed permutations, its positive root system and root-inversion cocycle,
parabolic subgroup decompositions `W(D_n) = W_J · ^J W`, Matsumoto's theorem, extensions of
induced Dynkin-subgraph automorphisms, and the recursive stabilized parabolic factorization
characterization (CONJ-0001) of rank-symmetric right weak Bruhat lower intervals `[1, w]_R`.

## Main theorem

* `WeakBruhat.isRankSymmetricD_of_inStabilizedParabolicFamilyD`:
  For all `n ≥ 2` and every `w : PermD n` in `InStabilizedParabolicFamilyD hn`,
  the right weak Bruhat lower interval `[1, w]_R` is rank-symmetric (`IsRankSymmetricD w`).
-/

@[expose] public section

namespace WeakBruhat

/-! ### Section 1: Boolean sign helpers and Type-`D_n` signed permutations -/

/-- Map a Boolean sign to `ZMod 2`: `false ↦ 0`, `true ↦ 1`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] lemma boolToZMod2_false : boolToZMod2 false = 0 := rfl
@[simp] lemma boolToZMod2_true : boolToZMod2 true = 1 := rfl

lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- Integer sign: `false ↦ 1`, `true ↦ -1`. -/
def sgnInt (b : Bool) : ℤ := if b then -1 else 1

@[simp] lemma sgnInt_false : sgnInt false = 1 := rfl
@[simp] lemma sgnInt_true : sgnInt true = -1 := rfl

lemma sgnInt_xor (a b : Bool) : sgnInt (xor a b) = sgnInt a * sgnInt b := by
  cases a <;> cases b <;> decide

lemma sgnInt_not (a : Bool) : sgnInt (!a) = -sgnInt a := by
  cases a <;> decide

lemma sgnInt_mul_self (a : Bool) : sgnInt a * sgnInt a = 1 := by
  cases a <;> decide

lemma sgnInt_ne_zero (a : Bool) : sgnInt a ≠ 0 := by
  cases a <;> decide

lemma sgnInt_injective : Function.Injective sgnInt := by
  intro a b h
  cases a <;> cases b <;> simp_all [sgnInt]

lemma xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma xor_comm' (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

lemma xor_self' (a : Bool) : xor a a = false := by
  cases a <;> rfl

lemma xor_false' (a : Bool) : xor a false = a := by
  cases a <;> rfl

lemma false_xor' (a : Bool) : xor false a = a := by
  cases a <;> rfl

lemma xor_cancel_left' (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

lemma not_xor_left' (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

/-- Elements of the Type-`D_n` Coxeter group `W(D_n)`: signed permutations of `Fin n`
with an even number of negative signs, acting on standard basis vectors by
`w(e_i) = sgnInt (w.neg i) • e_{w.perm i}`. -/
@[ext]
structure PermD (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  neg : Fin n → Bool
  even_neg : ∑ i : Fin n, boolToZMod2 (neg i) = 0

/-- Equivalence between `PermD n` and the corresponding subtype of pairs. -/
def permDEquivSubtype (n : ℕ) :
    PermD n ≃ { p : Equiv.Perm (Fin n) × (Fin n → Bool) //
      ∑ i : Fin n, boolToZMod2 (p.2 i) = 0 } where
  toFun w := ⟨(w.perm, w.neg), w.even_neg⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv w := by cases w; rfl
  right_inv p := by cases p; rfl

instance (n : ℕ) : DecidableEq (PermD n) :=
  (permDEquivSubtype n).decidableEq

instance (n : ℕ) : Fintype (PermD n) :=
  Fintype.ofEquiv _ (permDEquivSubtype n).symm

instance (n : ℕ) : One (PermD n) where
  one := ⟨1, fun _ ↦ false, by simp [boolToZMod2]⟩

instance (n : ℕ) : Mul (PermD n) where
  mul u v :=
    ⟨u.perm * v.perm,
     fun i ↦ xor (v.neg i) (u.neg (v.perm i)),
     by
       simp only [boolToZMod2_xor, Finset.sum_add_distrib, v.even_neg, zero_add]
       rw [Equiv.sum_comp v.perm (fun j ↦ boolToZMod2 (u.neg j))]
       exact u.even_neg⟩

instance (n : ℕ) : Inv (PermD n) where
  inv u :=
    ⟨u.perm⁻¹,
     fun i ↦ u.neg (u.perm⁻¹ i),
     by
       rw [Equiv.sum_comp u.perm⁻¹ (fun j ↦ boolToZMod2 (u.neg j))]
       exact u.even_neg⟩

@[simp] lemma one_perm (n : ℕ) : (1 : PermD n).perm = 1 := rfl
@[simp] lemma one_neg (n : ℕ) (i : Fin n) : (1 : PermD n).neg i = false := rfl
@[simp] lemma mul_perm {n : ℕ} (u v : PermD n) : (u * v).perm = u.perm * v.perm := rfl
@[simp] lemma mul_neg {n : ℕ} (u v : PermD n) (i : Fin n) :
    (u * v).neg i = xor (v.neg i) (u.neg (v.perm i)) := rfl
@[simp] lemma inv_perm {n : ℕ} (u : PermD n) : u⁻¹.perm = u.perm⁻¹ := rfl
@[simp] lemma inv_neg {n : ℕ} (u : PermD n) (i : Fin n) : u⁻¹.neg i = u.neg (u.perm⁻¹ i) := rfl

lemma perm_inv_apply_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : σ⁻¹ (σ i) = i := by
  rw [Equiv.Perm.inv_def]
  exact σ.symm_apply_apply i

lemma perm_apply_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : σ (σ⁻¹ i) = i := by
  rw [Equiv.Perm.inv_def]
  exact σ.apply_symm_apply i

instance (n : ℕ) : Group (PermD n) where
  mul_assoc a b c := by
    apply PermD.ext
    · exact mul_assoc a.perm b.perm c.perm
    · funext i
      simp only [mul_neg, mul_perm, Equiv.Perm.mul_apply, xor_assoc']
  one_mul a := by
    apply PermD.ext
    · exact one_mul a.perm
    · funext i
      simp only [mul_neg, one_neg, xor_false']
  mul_one a := by
    apply PermD.ext
    · exact mul_one a.perm
    · funext i
      simp only [mul_neg, one_neg, one_perm, Equiv.Perm.one_apply, false_xor']
  inv_mul_cancel a := by
    apply PermD.ext
    · exact inv_mul_cancel a.perm
    · funext i
      simp only [mul_neg, inv_neg, one_neg, perm_inv_apply_self, xor_self']

/-! ### Section 2: Positive roots, signed roots, linear action, and root action -/

/-- Positive roots of Type `D_n`: `e_hi - e_lo` (`minus = true`) and `e_hi + e_lo`
(`minus = false`) for `0 ≤ lo < hi < n`. -/
@[ext]
structure PosRootD (n : ℕ) where
  lo : Fin n
  hi : Fin n
  lt : lo < hi
  minus : Bool

/-- Equivalence between `PosRootD n` and its underlying subtype. -/
def posRootDEquivSubtype (n : ℕ) :
    PosRootD n ≃ { p : (Fin n × Fin n) × Bool // p.1.1 < p.1.2 } where
  toFun r := ⟨((r.lo, r.hi), r.minus), r.lt⟩
  invFun p := ⟨p.1.1.1, p.1.1.2, p.2, p.1.2⟩
  left_inv r := by cases r; rfl
  right_inv p := by cases p; rfl

instance (n : ℕ) : DecidableEq (PosRootD n) :=
  (posRootDEquivSubtype n).decidableEq

instance (n : ℕ) : Fintype (PosRootD n) :=
  Fintype.ofEquiv _ (posRootDEquivSubtype n).symm

/-- Signed roots of Type `D_n`: `(false, r)` is `+r` and `(true, r)` is `-r`. -/
abbrev SignedRootD (n : ℕ) := Bool × PosRootD n

/-- Coordinate vector in `ℤ^n` of a signed Type-`D_n` root. -/
def toVec {n : ℕ} (sr : SignedRootD n) (k : Fin n) : ℤ :=
  (if k = sr.2.hi then sgnInt sr.1 else 0) +
  (if k = sr.2.lo then sgnInt (xor sr.1 sr.2.minus) else 0)

/-- Signed-permutation linear action of `PermD n` on `Fin n → ℤ`. -/
def actVec {n : ℕ} (w : PermD n) (v : Fin n → ℤ) (k : Fin n) : ℤ :=
  sgnInt (w.neg (w.perm⁻¹ k)) * v (w.perm⁻¹ k)

/-- Standard Euclidean inner product on `Fin n → ℤ`. -/
def dotVec {n : ℕ} (x y : Fin n → ℤ) : ℤ :=
  ∑ k : Fin n, x k * y k

lemma actVec_one {n : ℕ} (v : Fin n → ℤ) : actVec (1 : PermD n) v = v := by
  funext k
  simp [actVec, sgnInt]

lemma actVec_mul {n : ℕ} (u v : PermD n) (x : Fin n → ℤ) :
    actVec (u * v) x = actVec u (actVec v x) := by
  funext k
  simp only [actVec, mul_perm, mul_inv_rev, Equiv.Perm.mul_apply, mul_neg,
    perm_apply_inv_self, sgnInt_xor]
  ring

lemma actVec_add {n : ℕ} (w : PermD n) (x y : Fin n → ℤ) (k : Fin n) :
    actVec w (fun i ↦ x i + y i) k = actVec w x k + actVec w y k := by
  simp only [actVec]
  ring

lemma actVec_sub {n : ℕ} (w : PermD n) (x y : Fin n → ℤ) (k : Fin n) :
    actVec w (fun i ↦ x i - y i) k = actVec w x k - actVec w y k := by
  simp only [actVec]
  ring

lemma actVec_neg {n : ℕ} (w : PermD n) (x : Fin n → ℤ) (k : Fin n) :
    actVec w (fun i ↦ -x i) k = -actVec w x k := by
  simp only [actVec]
  ring

lemma actVec_const_mul {n : ℕ} (w : PermD n) (c : ℤ) (x : Fin n → ℤ) (k : Fin n) :
    actVec w (fun i ↦ c * x i) k = c * actVec w x k := by
  simp only [actVec]
  ring

lemma actVec_sum {n : ℕ} {ι : Type*} (w : PermD n) (s : Finset ι)
    (f : ι → Fin n → ℤ) (k : Fin n) :
    actVec w (fun i ↦ ∑ a ∈ s, f a i) k = ∑ a ∈ s, actVec w (f a) k := by
  simp only [actVec, Finset.mul_sum]

lemma dotVec_comm {n : ℕ} (x y : Fin n → ℤ) : dotVec x y = dotVec y x := by
  simp only [dotVec, mul_comm]

lemma dotVec_add_left {n : ℕ} (x y z : Fin n → ℤ) :
    dotVec (fun i ↦ x i + y i) z = dotVec x z + dotVec y z := by
  simp only [dotVec, add_mul, Finset.sum_add_distrib]

lemma dotVec_sub_left {n : ℕ} (x y z : Fin n → ℤ) :
    dotVec (fun i ↦ x i - y i) z = dotVec x z - dotVec y z := by
  simp only [dotVec, sub_mul, Finset.sum_sub_distrib]

lemma dotVec_const_mul_left {n : ℕ} (c : ℤ) (x y : Fin n → ℤ) :
    dotVec (fun i ↦ c * x i) y = c * dotVec x y := by
  simp only [dotVec, mul_assoc, Finset.mul_sum]

lemma dotVec_const_mul_right {n : ℕ} (c : ℤ) (x y : Fin n → ℤ) :
    dotVec x (fun i ↦ c * y i) = c * dotVec x y := by
  rw [dotVec_comm, dotVec_const_mul_left, dotVec_comm]

lemma dotVec_actVec {n : ℕ} (w : PermD n) (x y : Fin n → ℤ) :
    dotVec (actVec w x) (actVec w y) = dotVec x y := by
  unfold dotVec actVec
  have hterm : ∀ k : Fin n,
      (sgnInt (w.neg (w.perm⁻¹ k)) * x (w.perm⁻¹ k)) *
      (sgnInt (w.neg (w.perm⁻¹ k)) * y (w.perm⁻¹ k)) =
      x (w.perm⁻¹ k) * y (w.perm⁻¹ k) := by
    intro k
    calc
      (sgnInt (w.neg (w.perm⁻¹ k)) * x (w.perm⁻¹ k)) *
          (sgnInt (w.neg (w.perm⁻¹ k)) * y (w.perm⁻¹ k))
        = (sgnInt (w.neg (w.perm⁻¹ k)) * sgnInt (w.neg (w.perm⁻¹ k))) *
            (x (w.perm⁻¹ k) * y (w.perm⁻¹ k)) := by ring
      _ = 1 * (x (w.perm⁻¹ k) * y (w.perm⁻¹ k)) := by rw [sgnInt_mul_self]
      _ = x (w.perm⁻¹ k) * y (w.perm⁻¹ k) := one_mul _
  simp_rw [hterm]
  exact Equiv.sum_comp w.perm⁻¹ (fun j ↦ x j * y j)

lemma actVec_injective {n : ℕ} {u v : PermD n}
    (h : ∀ x : Fin n → ℤ, actVec u x = actVec v x) : u = v := by
  have hperm : ∀ i : Fin n, u.perm i = v.perm i := by
    intro i
    let e : Fin n → ℤ := fun k ↦ if k = i then 1 else 0
    have hi := congr_fun (h e) (u.perm i)
    simp only [actVec, e, perm_inv_apply_self, ite_true, mul_one] at hi
    by_cases hvi : v.perm⁻¹ (u.perm i) = i
    · have := congr_arg v.perm hvi
      simpa [perm_apply_inv_self] using this
    · rw [ite_eq_right hvi, mul_zero] at hi
      exact False.elim (sgnInt_ne_zero (u.neg i) hi)
  have hperm_eq : u.perm = v.perm := Equiv.ext hperm
  apply PermD.ext hperm_eq
  funext i
  let e : Fin n → ℤ := fun k ↦ if k = i then 1 else 0
  have hi := congr_fun (h e) (u.perm i)
  simp only [actVec, e, hperm_eq, perm_inv_apply_self, ite_true, mul_one] at hi
  exact sgnInt_injective hi

lemma toVec_pos_hi {n : ℕ} (r : PosRootD n) : toVec (false, r) r.hi = 1 := by
  unfold toVec
  rw [ite_eq_left rfl, ite_eq_right r.lt.ne', sgnInt_false, add_zero]

lemma toVec_pos_lo {n : ℕ} (r : PosRootD n) : toVec (false, r) r.lo = sgnInt r.minus := by
  unfold toVec
  rw [ite_eq_right r.lt.ne, ite_eq_left rfl, false_xor', zero_add]

lemma toVec_pos_of_ne {n : ℕ} (r : PosRootD n) {k : Fin n} (h1 : k ≠ r.hi) (h2 : k ≠ r.lo) :
    toVec (false, r) k = 0 := by
  unfold toVec
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]

lemma toVec_neg {n : ℕ} (s : Bool) (r : PosRootD n) (k : Fin n) :
    toVec (!s, r) k = -toVec (s, r) k := by
  simp only [toVec, sgnInt_not, not_xor_left']
  split_ifs <;> ring

lemma toVec_ne_zero_iff {n : ℕ} (sr : SignedRootD n) (k : Fin n) :
    toVec sr k ≠ 0 ↔ k = sr.2.hi ∨ k = sr.2.lo := by
  have hne : sr.2.hi ≠ sr.2.lo := sr.2.lt.ne'
  by_cases h1 : k = sr.2.hi
  · subst h1
    simp [toVec, hne, sgnInt_ne_zero]
  · by_cases h2 : k = sr.2.lo
    · subst h2
      simp [toVec, h1, sgnInt_ne_zero]
    · simp [toVec, h1, h2]

lemma toVec_injective {n : ℕ} : Function.Injective (@toVec n) := by
  rintro ⟨sa, ra⟩ ⟨sb, rb⟩ h
  have hsupp : ∀ k : Fin n, (k = ra.hi ∨ k = ra.lo) ↔ (k = rb.hi ∨ k = rb.lo) := by
    intro k
    rw [← toVec_ne_zero_iff (sa, ra) k, ← toVec_ne_zero_iff (sb, rb) k, h]
  have hhi : ra.hi = rb.hi := by
    rcases (hsupp ra.hi).mp (Or.inl rfl) with h1 | h1
    · exact h1
    · exfalso
      rcases (hsupp rb.hi).mpr (Or.inl rfl) with h2 | h2
      · exact (lt_of_eq_of_lt h1 rb.lt).ne' h2
      · exact (lt_trans ra.lt (lt_of_eq_of_lt h1 rb.lt)).ne' h2
  have hlo : ra.lo = rb.lo := by
    rcases (hsupp ra.lo).mp (Or.inr rfl) with h1 | h1
    · exact False.elim ((lt_of_lt_of_eq ra.lt hhi).ne h1)
    · exact h1
  have hsa : sa = sb := by
    have hv := congr_fun h rb.hi
    simp only [toVec, hhi, hlo, ite_true, ite_eq_right rb.lt.ne', add_zero] at hv
    exact sgnInt_injective hv
  have hmin : ra.minus = rb.minus := by
    have hv := congr_fun h rb.lo
    simp only [toVec, hhi, hlo, hsa, ite_true, ite_eq_right rb.lt.ne, zero_add] at hv
    have hx := sgnInt_injective hv
    have := congr_arg (xor sb) hx
    simpa [xor_cancel_left'] using this
  exact Prod.ext hsa (PosRootD.ext hlo hhi hmin)

/-- Concrete action of `PermD n` on signed Type-`D_n` roots. -/
def actRootD {n : ℕ} (w : PermD n) (sr : SignedRootD n) : SignedRootD n :=
  let sh := xor sr.1 (w.neg sr.2.hi)
  let ph := w.perm sr.2.hi
  let sl := xor (xor sr.1 sr.2.minus) (w.neg sr.2.lo)
  let pl := w.perm sr.2.lo
  if h : pl < ph then
    (sh, ⟨pl, ph, h, xor sh sl⟩)
  else
    have h' : ph < pl := lt_of_le_of_ne (not_lt.mp h) (w.perm.injective.ne sr.2.lt.ne')
    (sl, ⟨ph, pl, h', xor sl sh⟩)

/-- Induced action of `PermD n` on positive Type-`D_n` roots (ignoring root sign). -/
def actPosRootD {n : ℕ} (w : PermD n) (r : PosRootD n) : PosRootD n :=
  (actRootD w (false, r)).2

lemma toVec_actRootD {n : ℕ} (w : PermD n) (sr : SignedRootD n) :
    toVec (actRootD w sr) = actVec w (toVec sr) := by
  funext k
  have hne_orig : sr.2.lo ≠ sr.2.hi := sr.2.lt.ne
  have hne_img : w.perm sr.2.lo ≠ w.perm sr.2.hi := w.perm.injective.ne hne_orig
  have hk_hi : w.perm⁻¹ k = sr.2.hi ↔ k = w.perm sr.2.hi := by
    constructor
    · intro h; rw [← h, perm_apply_inv_self]
    · intro h; rw [h, perm_inv_apply_self]
  have hk_lo : w.perm⁻¹ k = sr.2.lo ↔ k = w.perm sr.2.lo := by
    constructor
    · intro h; rw [← h, perm_apply_inv_self]
    · intro h; rw [h, perm_inv_apply_self]
  unfold actRootD
  dsimp only
  split_ifs with hlt
  · by_cases h1 : k = w.perm sr.2.hi
    · have h2 : k ≠ w.perm sr.2.lo := by rw [h1]; exact hne_img.symm
      have hj1 : w.perm⁻¹ k = sr.2.hi := hk_hi.mpr h1
      have hj2 : w.perm⁻¹ k ≠ sr.2.lo := mt hk_lo.mp h2
      simp only [toVec, actVec, ite_eq_left h1, ite_eq_right h2, ite_eq_left hj1,
        ite_eq_right hj2, add_zero, sgnInt_xor]
      rw [hj1]
      ring
    · by_cases h2 : k = w.perm sr.2.lo
      · have hj1 : w.perm⁻¹ k ≠ sr.2.hi := mt hk_hi.mp h1
        have hj2 : w.perm⁻¹ k = sr.2.lo := hk_lo.mpr h2
        simp only [toVec, actVec, ite_eq_right h1, ite_eq_left h2, ite_eq_right hj1,
          ite_eq_left hj2, zero_add, xor_cancel_left', sgnInt_xor]
        rw [hj2]
        ring
      · have hj1 : w.perm⁻¹ k ≠ sr.2.hi := mt hk_hi.mp h1
        have hj2 : w.perm⁻¹ k ≠ sr.2.lo := mt hk_lo.mp h2
        simp only [toVec, actVec, ite_eq_right h1, ite_eq_right h2, ite_eq_right hj1,
          ite_eq_right hj2, add_zero, mul_zero]
  · by_cases h2 : k = w.perm sr.2.lo
    · have h1 : k ≠ w.perm sr.2.hi := by rw [h2]; exact hne_img
      have hj1 : w.perm⁻¹ k ≠ sr.2.hi := mt hk_hi.mp h1
      have hj2 : w.perm⁻¹ k = sr.2.lo := hk_lo.mpr h2
      simp only [toVec, actVec, ite_eq_left h2, ite_eq_right h1, ite_eq_right hj1,
        ite_eq_left hj2, add_zero, zero_add, sgnInt_xor]
      rw [hj2]
      ring
    · by_cases h1 : k = w.perm sr.2.hi
      · have hj1 : w.perm⁻¹ k = sr.2.hi := hk_hi.mpr h1
        have hj2 : w.perm⁻¹ k ≠ sr.2.lo := mt hk_lo.mp h2
        simp only [toVec, actVec, ite_eq_right h2, ite_eq_left h1, ite_eq_left hj1,
          ite_eq_right hj2, zero_add, add_zero, xor_cancel_left', sgnInt_xor]
        rw [hj1]
        ring
      · have hj1 : w.perm⁻¹ k ≠ sr.2.hi := mt hk_hi.mp h1
        have hj2 : w.perm⁻¹ k ≠ sr.2.lo := mt hk_lo.mp h2
        simp only [toVec, actVec, ite_eq_right h2, ite_eq_right h1, ite_eq_right hj1,
          ite_eq_right hj2, add_zero, mul_zero]

lemma actRootD_one {n : ℕ} (sr : SignedRootD n) : actRootD (1 : PermD n) sr = sr :=
  toVec_injective (by rw [toVec_actRootD, actVec_one])

lemma actRootD_mul {n : ℕ} (u v : PermD n) (sr : SignedRootD n) :
    actRootD (u * v) sr = actRootD u (actRootD v sr) :=
  toVec_injective (by rw [toVec_actRootD, actVec_mul, ← toVec_actRootD, ← toVec_actRootD])

lemma actRootD_neg {n : ℕ} (w : PermD n) (s : Bool) (r : PosRootD n) :
    actRootD w (!s, r) = (!(actRootD w (s, r)).1, (actRootD w (s, r)).2) := by
  apply toVec_injective
  funext k
  rw [toVec_actRootD]
  have h1 : toVec (!s, r) = fun i ↦ -toVec (s, r) i := funext (toVec_neg s r)
  rw [h1, actVec_neg, ← toVec_actRootD]
  exact (toVec_neg (actRootD w (s, r)).1 (actRootD w (s, r)).2 k).symm

lemma actRootD_snd {n : ℕ} (w : PermD n) (b : Bool) (r : PosRootD n) :
    (actRootD w (b, r)).2 = actPosRootD w r := by
  cases b
  · rfl
  · change (actRootD w (!false, r)).2 = (actRootD w (false, r)).2
    rw [actRootD_neg]

lemma actRootD_true_fst {n : ℕ} (w : PermD n) (r : PosRootD n) :
    (actRootD w (true, r)).1 = !(actRootD w (false, r)).1 := by
  change (actRootD w (!false, r)).1 = !(actRootD w (false, r)).1
  rw [actRootD_neg]

lemma actPosRootD_one {n : ℕ} (r : PosRootD n) : actPosRootD (1 : PermD n) r = r := by
  simp [actPosRootD, actRootD_one]

lemma actPosRootD_mul {n : ℕ} (u v : PermD n) (r : PosRootD n) :
    actPosRootD (u * v) r = actPosRootD u (actPosRootD v r) := by
  unfold actPosRootD
  rw [actRootD_mul]
  exact actRootD_snd u (actRootD v (false, r)).1 (actRootD v (false, r)).2

lemma actPosRootD_inv_self {n : ℕ} (w : PermD n) (r : PosRootD n) :
    actPosRootD w⁻¹ (actPosRootD w r) = r := by
  rw [← actPosRootD_mul, inv_mul_cancel, actPosRootD_one]

lemma actPosRootD_self_inv {n : ℕ} (w : PermD n) (r : PosRootD n) :
    actPosRootD w (actPosRootD w⁻¹ r) = r := by
  rw [← actPosRootD_mul, mul_inv_cancel, actPosRootD_one]

lemma actPosRootD_injective {n : ℕ} (w : PermD n) : Function.Injective (actPosRootD w) := by
  intro r₁ r₂ h
  have := congr_arg (actPosRootD w⁻¹) h
  simpa [actPosRootD_inv_self] using this

/-! ### Section 3: Root-inversion cocycle, length, weak order, and rank symmetry -/

/-- Left root-inversion set `Inv_L(w) = {r ∈ Φ⁺ | w⁻¹(r) ∈ Φ⁻}`. -/
def rootInvSetD {n : ℕ} (w : PermD n) : Finset (PosRootD n) :=
  Finset.univ.filter fun r ↦ (actRootD w⁻¹ (false, r)).1 = true

/-- Coxeter length in `W(D_n)`: cardinality of the left root-inversion set. -/
def lengthD {n : ℕ} (w : PermD n) : ℕ :=
  (rootInvSetD w).card

/-- Right weak Bruhat order `u ≤_R w`: `ℓ_D(u) + ℓ_D(u⁻¹ * w) = ℓ_D(w)`. -/
def weakLED {n : ℕ} (u w : PermD n) : Prop :=
  lengthD u + lengthD (u⁻¹ * w) = lengthD w

instance {n : ℕ} (u w : PermD n) : Decidable (weakLED u w) :=
  inferInstanceAs (Decidable (lengthD u + lengthD (u⁻¹ * w) = lengthD w))

/-- Rank-`k` slice of the right weak Bruhat lower interval `[1, w]_R`. -/
def intervalRankD {n : ℕ} (w : PermD n) (k : ℕ) : Finset (PermD n) :=
  Finset.univ.filter fun x ↦ weakLED x w ∧ lengthD x = k

/-- Rank symmetry (Problem `26_D(a)`) of `[1, w]_R`. -/
def IsRankSymmetricD {n : ℕ} (w : PermD n) : Prop :=
  ∀ k ≤ lengthD w, (intervalRankD w k).card = (intervalRankD w (lengthD w - k)).card

lemma mem_rootInvSetD {n : ℕ} {w : PermD n} {r : PosRootD n} :
    r ∈ rootInvSetD w ↔ (actRootD w⁻¹ (false, r)).1 = true := by
  simp [rootInvSetD]

lemma rootInvSetD_one {n : ℕ} : rootInvSetD (1 : PermD n) = ∅ := by
  ext r
  simp [mem_rootInvSetD, actRootD_one]

lemma lengthD_one {n : ℕ} : lengthD (1 : PermD n) = 0 := by
  simp [lengthD, rootInvSetD_one]

lemma mem_image_actPosRootD_iff {n : ℕ} {u : PermD n} {s : Finset (PosRootD n)} {r : PosRootD n} :
    r ∈ s.image (actPosRootD u) ↔ actPosRootD u⁻¹ r ∈ s := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨q, hq, rfl⟩
    simpa [actPosRootD_inv_self] using hq
  · intro h
    exact Finset.mem_image.mpr ⟨actPosRootD u⁻¹ r, h, actPosRootD_self_inv u r⟩

/-- Root-inversion symmetric-difference cocycle:
`Inv_L(u * v) = Inv_L(u) ∆ u(Inv_L(v))`. -/
theorem rootInvSetD_mul {n : ℕ} (u v : PermD n) :
    rootInvSetD (u * v) = symmDiff (rootInvSetD u) ((rootInvSetD v).image (actPosRootD u)) := by
  ext r
  rw [Finset.mem_symmDiff, mem_image_actPosRootD_iff, mem_rootInvSetD, mem_rootInvSetD,
    mem_rootInvSetD, mul_inv_rev, actRootD_mul]
  cases hb : (actRootD u⁻¹ (false, r)).1
  · have hpair : actRootD u⁻¹ (false, r) = (false, actPosRootD u⁻¹ r) := Prod.ext hb rfl
    rw [hpair]
    simp
  · have hpair : actRootD u⁻¹ (false, r) = (true, actPosRootD u⁻¹ r) := Prod.ext hb rfl
    rw [hpair, actRootD_true_fst]
    cases (actRootD v⁻¹ (false, actPosRootD u⁻¹ r)).1 <;> simp

lemma card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α] (s t : Finset α) :
    (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have hdisj : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hsd : (symmDiff s t).card = (s \ t).card + (t \ s).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  have h1 : (s \ t).card = s.card - (s ∩ t).card := by
    rw [Finset.card_sdiff, Finset.inter_comm]
  have h2 : (t \ s).card = t.card - (s ∩ t).card := by
    rw [Finset.card_sdiff]
  have hle1 : (s ∩ t).card ≤ s.card := Finset.card_le_card Finset.inter_subset_left
  have hle2 : (s ∩ t).card ≤ t.card := Finset.card_le_card Finset.inter_subset_right
  omega

lemma lengthD_mul_le {n : ℕ} (u v : PermD n) :
    lengthD (u * v) ≤ lengthD u + lengthD v := by
  unfold lengthD
  rw [rootInvSetD_mul]
  have h := card_symmDiff_add_two_mul_inter (rootInvSetD u) ((rootInvSetD v).image (actPosRootD u))
  rw [Finset.card_image_of_injective _ (actPosRootD_injective u)] at h
  omega

lemma lengthD_mul_eq_add_iff {n : ℕ} (u v : PermD n) :
    lengthD (u * v) = lengthD u + lengthD v ↔
      Disjoint (rootInvSetD u) ((rootInvSetD v).image (actPosRootD u)) := by
  unfold lengthD
  rw [rootInvSetD_mul]
  have h := card_symmDiff_add_two_mul_inter (rootInvSetD u) ((rootInvSetD v).image (actPosRootD u))
  rw [Finset.card_image_of_injective _ (actPosRootD_injective u)] at h
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  omega

/-- Right weak Bruhat order equals inclusion of left root-inversion sets. -/
theorem weakLED_iff_subset {n : ℕ} {u w : PermD n} :
    weakLED u w ↔ rootInvSetD u ⊆ rootInvSetD w := by
  unfold weakLED
  have hw : u * (u⁻¹ * w) = w := mul_inv_cancel_left u w
  constructor
  · intro h
    have hdisj : Disjoint (rootInvSetD u) ((rootInvSetD (u⁻¹ * w)).image (actPosRootD u)) :=
      (lengthD_mul_eq_add_iff u (u⁻¹ * w)).mp (by rw [hw, h])
    rw [← hw, rootInvSetD_mul, Finset.symmDiff_eq_union hdisj]
    exact Finset.subset_union_left
  · intro hsub
    have hdisj : Disjoint (rootInvSetD u) ((rootInvSetD (u⁻¹ * w)).image (actPosRootD u)) := by
      rw [Finset.disjoint_left]
      intro r hru hrv
      have hrw := hsub hru
      rw [← hw, rootInvSetD_mul, Finset.mem_symmDiff] at hrw
      rcases hrw with ⟨_, hn⟩ | ⟨_, hn⟩
      · exact hn hrv
      · exact hn hru
    have hmul := (lengthD_mul_eq_add_iff u (u⁻¹ * w)).mpr hdisj
    rw [hw] at hmul
    exact hmul.symm

lemma mem_rootInvSetD_inv_iff {n : ℕ} {w : PermD n} {r : PosRootD n} :
    r ∈ rootInvSetD w⁻¹ ↔ actPosRootD w r ∈ rootInvSetD w := by
  rw [mem_rootInvSetD, mem_rootInvSetD, inv_inv]
  cases hb : (actRootD w (false, r)).1
  · have hpair : actRootD w (false, r) = (false, actPosRootD w r) := Prod.ext hb rfl
    have hback : actRootD w⁻¹ (false, actPosRootD w r) = (false, r) := by
      rw [← hpair, ← actRootD_mul, inv_mul_cancel, actRootD_one]
    have hfst : (actRootD w⁻¹ (false, actPosRootD w r)).1 = false := congr_arg Prod.fst hback
    rw [hfst]
  · have hpair : actRootD w (false, r) = (true, actPosRootD w r) := Prod.ext hb rfl
    have hback : actRootD w⁻¹ (true, actPosRootD w r) = (false, r) := by
      rw [← hpair, ← actRootD_mul, inv_mul_cancel, actRootD_one]
    have hfst : (!(actRootD w⁻¹ (false, actPosRootD w r)).1) = false := by
      rw [← actRootD_true_fst]
      exact congr_arg Prod.fst hback
    cases h : (actRootD w⁻¹ (false, actPosRootD w r)).1
    · rw [h] at hfst
      cases hfst
    · rfl

lemma lengthD_inv {n : ℕ} (w : PermD n) : lengthD w⁻¹ = lengthD w := by
  unfold lengthD
  refine Finset.card_bij (fun r _ ↦ actPosRootD w r) ?_ ?_ ?_
  · intro r hr
    exact mem_rootInvSetD_inv_iff.mp hr
  · intro r₁ _ r₂ _ h
    exact actPosRootD_injective w h
  · intro q hq
    refine ⟨actPosRootD w⁻¹ q, ?_, actPosRootD_self_inv w q⟩
    rw [mem_rootInvSetD_inv_iff, actPosRootD_self_inv]
    exact hq

lemma lengthD_eq_zero_iff {n : ℕ} (w : PermD n) : lengthD w = 0 ↔ w = 1 := by
  constructor
  · intro h
    have hempty : rootInvSetD w = ∅ := Finset.card_eq_zero.mp h
    let u : PermD n := w⁻¹
    suffices hu : u = 1 by
      have := congr_arg Inv.inv hu
      simpa [u] using this
    let val : Fin n → ℤ := fun i ↦ sgnInt (u.neg i) * ((u.perm i).1 + 1 : ℤ)
    have hlt_val : ∀ i j : Fin n, i < j → val i < val j := by
      intro i j hij
      let r : PosRootD n := ⟨i, j, hij, true⟩
      have hnot : r ∉ rootInvSetD w := by rw [hempty]; exact Finset.notMem_empty r
      rw [mem_rootInvSetD] at hnot
      change ¬ (actRootD u (false, r)).1 = true at hnot
      have hpos : (actRootD u (false, r)).1 = false := by
        cases hb : (actRootD u (false, r)).1
        · rfl
        · exact False.elim (hnot hb)
      unfold actRootD at hpos
      dsimp only [r] at hpos
      split_ifs at hpos with hp
      · have hjneg : u.neg j = false := by
          simpa only [false_xor'] using hpos
        have hlt_nat : (u.perm i).1 < (u.perm j).1 := hp
        simp only [val, hjneg, sgnInt_false, one_mul]
        cases u.neg i <;> simp only [sgnInt_false, sgnInt_true] <;> omega
      · have hineg : u.neg i = true := by
          have hxor : xor true (u.neg i) = false := by simpa only [false_xor'] using hpos
          cases hni : u.neg i
          · rw [hni] at hxor
            cases hxor
          · rfl
        have hlt_nat : (u.perm j).1 < (u.perm i).1 :=
          (lt_of_le_of_ne (not_lt.mp hp) (u.perm.injective.ne hij.ne') : u.perm j < u.perm i)
        simp only [val, hineg, sgnInt_true, neg_mul, one_mul]
        cases u.neg j <;> simp only [sgnInt_false, sgnInt_true] <;> omega
    have hsum_val : ∀ i j : Fin n, i < j → 0 < val i + val j := by
      intro i j hij
      let r : PosRootD n := ⟨i, j, hij, false⟩
      have hnot : r ∉ rootInvSetD w := by rw [hempty]; exact Finset.notMem_empty r
      rw [mem_rootInvSetD] at hnot
      change ¬ (actRootD u (false, r)).1 = true at hnot
      have hpos : (actRootD u (false, r)).1 = false := by
        cases hb : (actRootD u (false, r)).1
        · rfl
        · exact False.elim (hnot hb)
      unfold actRootD at hpos
      dsimp only [r] at hpos
      split_ifs at hpos with hp
      · have hjneg : u.neg j = false := by simpa only [false_xor'] using hpos
        have hlt_nat : (u.perm i).1 < (u.perm j).1 := hp
        simp only [val, hjneg, sgnInt_false, one_mul]
        cases u.neg i <;> simp only [sgnInt_false, sgnInt_true] <;> omega
      · have hineg : u.neg i = false := by simpa only [false_xor'] using hpos
        have hlt_nat : (u.perm j).1 < (u.perm i).1 :=
          (lt_of_le_of_ne (not_lt.mp hp) (u.perm.injective.ne hij.ne') : u.perm j < u.perm i)
        simp only [val, hineg, sgnInt_false, one_mul]
        cases u.neg j <;> simp only [sgnInt_false, sgnInt_true] <;> omega
    have hneg_pos : ∀ j : Fin n, 0 < j.1 → u.neg j = false := by
      intro j hj
      let z : Fin n := ⟨0, lt_trans hj j.2⟩
      have hzj : z < j := hj
      have h1 := hlt_val z j hzj
      have h2 := hsum_val z j hzj
      have hvalj : 0 < val j := by omega
      cases hnj : u.neg j
      · rfl
      · simp only [val, hnj, sgnInt_true, neg_mul, one_mul] at hvalj
        omega
    have hneg_all : ∀ k : Fin n, u.neg k = false := by
      intro k
      by_cases hk : 0 < k.1
      · exact hneg_pos k hk
      · have hk0 : k.1 = 0 := by omega
        have hev := u.even_neg
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hev
        have hrest : ∑ x ∈ Finset.univ.erase k, boolToZMod2 (u.neg x) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
          have hxpos : 0 < x.1 := by
            by_contra hle
            have hx0 : x.1 = 0 := by omega
            exact hxk (Fin.ext (hx0.trans hk0.symm))
          simp [hneg_pos x hxpos]
        rw [hrest, add_zero] at hev
        cases hnk : u.neg k
        · rfl
        · simp [hnk] at hev
    have hmono : ∀ i j : Fin n, i < j → u.perm i < u.perm j := by
      intro i j hij
      have h1 := hlt_val i j hij
      simp only [val, hneg_all, sgnInt_false, one_mul] at h1
      change (u.perm i).1 < (u.perm j).1
      omega
    have hmono_inv : ∀ i j : Fin n, i < j → u.perm⁻¹ i < u.perm⁻¹ j := by
      intro i j hij
      by_contra hle
      have hge : u.perm⁻¹ j ≤ u.perm⁻¹ i := not_lt.mp hle
      rcases eq_or_lt_of_le hge with heq | hlt
      · have := congr_arg u.perm heq
        simp only [perm_apply_inv_self] at this
        exact hij.ne' this
      · have := hmono (u.perm⁻¹ j) (u.perm⁻¹ i) hlt
        simp only [perm_apply_inv_self] at this
        exact lt_asymm hij this
    have hle_perm : ∀ k : Fin n, k.1 ≤ (u.perm k).1 := by
      intro ⟨k, hk⟩
      induction k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hm : m < n := Nat.lt_of_succ_lt hk
        have h1 : m ≤ (u.perm ⟨m, hm⟩).1 := ih hm
        have h2 : (u.perm ⟨m, hm⟩).1 < (u.perm ⟨m + 1, hk⟩).1 :=
          hmono ⟨m, hm⟩ ⟨m + 1, hk⟩ (Nat.lt_succ_self m)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
    have hle_inv : ∀ k : Fin n, k.1 ≤ (u.perm⁻¹ k).1 := by
      intro ⟨k, hk⟩
      induction k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hm : m < n := Nat.lt_of_succ_lt hk
        have h1 : m ≤ (u.perm⁻¹ ⟨m, hm⟩).1 := ih hm
        have h2 : (u.perm⁻¹ ⟨m, hm⟩).1 < (u.perm⁻¹ ⟨m + 1, hk⟩).1 :=
          hmono_inv ⟨m, hm⟩ ⟨m + 1, hk⟩ (Nat.lt_succ_self m)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
    apply PermD.ext
    · exact Equiv.ext fun k ↦ Fin.ext (by
        simp only [one_perm, Equiv.Perm.one_apply]
        have h1 := hle_perm k
        have h2 := hle_inv (u.perm k)
        rw [perm_inv_apply_self] at h2
        omega)
    · funext k
      exact hneg_all k
  · rintro rfl
    exact lengthD_one

/-- Universal order-reversing bijection `x ↦ w⁻¹ * x : [1, w]_R → [1, w⁻¹]_R` on rank slices. -/
theorem card_intervalRankD_inv {n : ℕ} (w : PermD n) (k : ℕ) (hk : k ≤ lengthD w) :
    (intervalRankD w k).card = (intervalRankD w⁻¹ (lengthD w - k)).card := by
  refine Finset.card_bij' (fun x _ ↦ w⁻¹ * x) (fun y _ ↦ w * y) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [intervalRankD, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨hle, hlen⟩
    have h1 : lengthD (w⁻¹ * x) = lengthD w - k := by
      have hinv : (w⁻¹ * x)⁻¹ = x⁻¹ * w := by group
      rw [← lengthD_inv, hinv]
      unfold weakLED at hle
      omega
    have h2 : (w⁻¹ * x)⁻¹ * w⁻¹ = x⁻¹ := by group
    refine ⟨?_, h1⟩
    unfold weakLED
    rw [h1, h2, lengthD_inv, lengthD_inv, hlen]
    omega
  · intro y hy
    simp only [intervalRankD, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases hy with ⟨hle, hlen⟩
    have h1 : lengthD (w * y) = k := by
      have hinv : (w * y)⁻¹ = y⁻¹ * w⁻¹ := by group
      rw [← lengthD_inv, hinv]
      unfold weakLED at hle
      rw [lengthD_inv] at hle
      omega
    have h2 : (w * y)⁻¹ * w = y⁻¹ := by group
    refine ⟨?_, h1⟩
    unfold weakLED
    rw [h1, h2, lengthD_inv, hlen]
    omega
  · intro x _
    group
  · intro y _
    group

theorem isRankSymmetricD_inv_iff {n : ℕ} (w : PermD n) :
    IsRankSymmetricD w⁻¹ ↔ IsRankSymmetricD w := by
  constructor
  · intro h k hk
    have h1 := card_intervalRankD_inv w k hk
    have hsub : lengthD w - (lengthD w - k) = k := by omega
    have h2 := h (lengthD w - k) (by rw [lengthD_inv]; omega)
    rw [lengthD_inv, hsub] at h2
    have h3 := card_intervalRankD_inv w (lengthD w - k) (Nat.sub_le _ _)
    rw [hsub] at h3
    rw [h1, h2, ← h3]
  · intro h k hk
    rw [lengthD_inv] at hk ⊢
    have hsub : lengthD w - (lengthD w - k) = k := by omega
    have h1 := card_intervalRankD_inv w (lengthD w - k) (Nat.sub_le _ _)
    rw [hsub] at h1
    have h2 := card_intervalRankD_inv w k hk
    rw [← h1, ← h2]
    exact (h k hk).symm

/-! ### Section 4: Reflections, simple generators, Dynkin adjacency, and braid relations -/

/-- Reflection in `W(D_n)` across a positive root `r`. -/
def reflD {n : ℕ} (r : PosRootD n) : PermD n where
  perm := Equiv.swap r.lo r.hi
  neg := fun k ↦ if r.minus then false else decide (k = r.lo ∨ k = r.hi)
  even_neg := by
    cases r.minus
    · simp only [Bool.false_eq_true, ite_false]
      have hne : r.lo ≠ r.hi := r.lt.ne
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r.lo)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r.hi⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase r.lo).erase r.hi,
          boolToZMod2 (decide (x = r.lo ∨ x = r.hi)) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hx1 : x ≠ r.hi := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ r.lo := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hx1, hx2]
      rw [hrest, add_zero]
      have h1 : boolToZMod2 (decide (r.lo = r.lo ∨ r.lo = r.hi)) = 1 := by simp
      have h2 : boolToZMod2 (decide (r.hi = r.lo ∨ r.hi = r.hi)) = 1 := by simp
      rw [h1, h2]
      decide
    · simp

lemma dotVec_toVec_pos {n : ℕ} (x : Fin n → ℤ) (r : PosRootD n) :
    dotVec x (toVec (false, r)) = x r.hi + sgnInt r.minus * x r.lo := by
  unfold dotVec
  have hne : r.hi ≠ r.lo := r.lt.ne'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r.hi)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r.lo⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase r.hi).erase r.lo, x k * toVec (false, r) k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk1 : k ≠ r.lo := (Finset.mem_erase.mp hk).1
    have hk2 : k ≠ r.hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [toVec_pos_of_ne r hk2 hk1, mul_zero]
  rw [hrest, add_zero, toVec_pos_hi, toVec_pos_lo]
  ring

lemma dotVec_toVec_self {n : ℕ} (r : PosRootD n) :
    dotVec (toVec (false, r)) (toVec (false, r)) = 2 := by
  rw [dotVec_toVec_pos, toVec_pos_hi, toVec_pos_lo, sgnInt_mul_self]
  decide

lemma actVec_reflD {n : ℕ} (r : PosRootD n) (x : Fin n → ℤ) (k : Fin n) :
    actVec (reflD r) x k = x k - dotVec x (toVec (false, r)) * toVec (false, r) k := by
  have hinv : (reflD r).perm⁻¹ = Equiv.swap r.lo r.hi := Equiv.swap_inv r.lo r.hi
  rw [dotVec_toVec_pos]
  by_cases h1 : k = r.hi
  · subst h1
    rw [toVec_pos_hi]
    simp only [actVec, hinv, Equiv.swap_apply_right]
    dsimp only [reflD]
    cases r.minus
    · rw [ite_eq_right Bool.false_ne_true, sgnInt_false]
      have hd : decide (r.lo = r.lo ∨ r.lo = r.hi) = true := by simp
      rw [hd, sgnInt_true]
      ring
    · simp only [ite_true, sgnInt_false, sgnInt_true]
      ring
  · by_cases h2 : k = r.lo
    · subst h2
      rw [toVec_pos_lo]
      simp only [actVec, hinv, Equiv.swap_apply_left]
      dsimp only [reflD]
      cases r.minus
      · rw [ite_eq_right Bool.false_ne_true, sgnInt_false]
        have hd : decide (r.hi = r.lo ∨ r.hi = r.hi) = true := by simp
        rw [hd, sgnInt_true]
        ring
      · simp only [ite_true, sgnInt_false, sgnInt_true]
        ring
    · rw [toVec_pos_of_ne r h1 h2]
      simp only [actVec, hinv, Equiv.swap_apply_of_ne_of_ne h2 h1, mul_zero, sub_zero]
      dsimp only [reflD]
      cases r.minus
      · simp only [Bool.false_eq_true, ite_false]
        have hd : decide (k = r.lo ∨ k = r.hi) = false := by simp [h1, h2]
        rw [hd, sgnInt_false, one_mul]
      · simp only [ite_true, sgnInt_false, one_mul]

lemma reflD_mul_self {n : ℕ} (r : PosRootD n) : reflD r * reflD r = 1 := by
  apply actVec_injective
  intro x
  funext k
  rw [actVec_mul, actVec_one, actVec_reflD]
  have hdot : dotVec (actVec (reflD r) x) (toVec (false, r)) =
      -dotVec x (toVec (false, r)) := by
    have hfun : actVec (reflD r) x =
        fun i ↦ x i - dotVec x (toVec (false, r)) * toVec (false, r) i :=
      funext (actVec_reflD r x)
    rw [hfun, dotVec_sub_left, dotVec_const_mul_left, dotVec_toVec_self]
    ring
  rw [hdot, actVec_reflD]
  ring

lemma reflD_inv {n : ℕ} (r : PosRootD n) : (reflD r)⁻¹ = reflD r :=
  inv_eq_of_mul_eq_one_right (reflD_mul_self r)

/-- Reflection conjugation: `w * t_r * w⁻¹ = t_{|w(r)|}`. -/
lemma conj_reflD {n : ℕ} (w : PermD n) (r : PosRootD n) :
    w * reflD r * w⁻¹ = reflD (actPosRootD w r) := by
  apply actVec_injective
  intro x
  funext k
  rw [actVec_mul, actVec_mul, actVec_reflD]
  have hstep : actVec (reflD r) (actVec w⁻¹ x) =
      fun i ↦ actVec w⁻¹ x i - dotVec (actVec w⁻¹ x) (toVec (false, r)) * toVec (false, r) i :=
    funext (actVec_reflD r (actVec w⁻¹ x))
  rw [hstep, actVec_sub, actVec_const_mul, ← actVec_mul, mul_inv_cancel, actVec_one]
  have hdot : dotVec (actVec w⁻¹ x) (toVec (false, r)) =
      dotVec x (actVec w (toVec (false, r))) := by
    rw [← dotVec_actVec w (actVec w⁻¹ x) (toVec (false, r)), ← actVec_mul,
      mul_inv_cancel, actVec_one]
  rw [hdot, ← toVec_actRootD]
  cases hb : (actRootD w (false, r)).1
  · have hpair : actRootD w (false, r) = (false, actPosRootD w r) := Prod.ext hb rfl
    rw [hpair]
  · have hpair : actRootD w (false, r) = (true, actPosRootD w r) := Prod.ext hb rfl
    rw [hpair]
    have hneg : toVec (true, actPosRootD w r) = fun i ↦ (-1 : ℤ) * toVec (false, actPosRootD w r) i := by
      funext i
      have := toVec_neg false (actPosRootD w r) i
      simpa using this
    rw [hneg, dotVec_const_mul_right]
    dsimp only
    ring

/-- The `k`-th simple root of Type `D_n` (`n ≥ 2`):
`α_0 = e_1 + e_0`, and `α_k = e_k - e_{k-1}` for `1 ≤ k < n`. -/
def simpleRootD {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : PosRootD n :=
  if hk : k.1 = 0 then
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, false⟩
  else
    ⟨⟨k.1 - 1, by omega⟩, k, by change k.1 - 1 < k.1; omega, true⟩

/-- The `k`-th simple reflection `s_k ∈ W(D_n)`. -/
def simpleD {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : PermD n :=
  reflD (simpleRootD hn k)

/-- Left descent predicate: `k ∈ D_L(w)` iff `α_k ∈ Inv_L(w)`. -/
def isLeftDescentD {n : ℕ} (hn : 2 ≤ n) (w : PermD n) (k : Fin n) : Prop :=
  simpleRootD hn k ∈ rootInvSetD w

instance {n : ℕ} (hn : 2 ≤ n) (w : PermD n) (k : Fin n) :
    Decidable (isLeftDescentD hn w k) :=
  inferInstanceAs (Decidable (simpleRootD hn k ∈ rootInvSetD w))

/-- Adjacency in the Type-`D_n` Dynkin diagram:
`0` is adjacent to `2`, and `k` is adjacent to `k + 1` for `k ≥ 1`. -/
def adjD {n : ℕ} (i j : Fin n) : Prop :=
  (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) ∨
  (1 ≤ i.1 ∧ i.1 + 1 = j.1) ∨ (1 ≤ j.1 ∧ j.1 + 1 = i.1)

instance {n : ℕ} (i j : Fin n) : Decidable (adjD i j) := by
  unfold adjD
  infer_instance

lemma adjD_symm {n : ℕ} {i j : Fin n} (h : adjD i j) : adjD j i := by
  unfold adjD at h ⊢
  tauto

lemma adjD_ne {n : ℕ} {i j : Fin n} (h : adjD i j) : i ≠ j := by
  intro heq
  subst heq
  unfold adjD at h
  omega

lemma simpleD_mul_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    simpleD hn k * simpleD hn k = 1 :=
  reflD_mul_self (simpleRootD hn k)

lemma simpleD_inv {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (simpleD hn k)⁻¹ = simpleD hn k :=
  reflD_inv (simpleRootD hn k)

lemma actRootD_simpleD_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    actRootD (simpleD hn k) (false, simpleRootD hn k) = (true, simpleRootD hn k) := by
  apply toVec_injective
  funext i
  rw [toVec_actRootD, simpleD, actVec_reflD, dotVec_toVec_self]
  have hneg := toVec_neg false (simpleRootD hn k) i
  simp only [Bool.not_false] at hneg
  rw [hneg]
  ring

lemma actPosRootD_simpleD_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    actPosRootD (simpleD hn k) (simpleRootD hn k) = simpleRootD hn k := by
  unfold actPosRootD
  rw [actRootD_simpleD_self]

/-- Each simple reflection `s_k` has left root-inversion set `{α_k}`. -/
lemma rootInvSetD_simpleD {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    rootInvSetD (simpleD hn k) = {simpleRootD hn k} := by
  ext r
  rw [mem_rootInvSetD, Finset.mem_singleton, simpleD_inv]
  constructor
  · intro htrue
    by_contra hne
    have hfalse : (actRootD (simpleD hn k) (false, r)).1 = false := by
      have hrlt : r.lo.1 < r.hi.1 := r.lt
      by_cases hk0 : k.1 = 0
      · have hsr : simpleRootD hn k = ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, false⟩ := by
          unfold simpleRootD
          exact dite_eq_left hk0
        rw [simpleD, hsr]
        unfold actRootD reflD
        dsimp only
        by_cases hhi2 : 2 ≤ r.hi.1
        · have hph : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ r.hi = r.hi := by
            apply Equiv.swap_apply_of_ne_of_ne <;> intro heq <;>
              have := congr_arg Fin.val heq <;> simp at this <;> omega
          have hpl_lt : (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ r.lo).1 < r.hi.1 := by
            by_cases hlo0 : r.lo = ⟨0, by omega⟩
            · rw [hlo0, Equiv.swap_apply_left]; dsimp; omega
            · by_cases hlo1 : r.lo = ⟨1, by omega⟩
              · rw [hlo1, Equiv.swap_apply_right]; dsimp; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hlo0 hlo1]; exact hrlt
          have hlt' : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ r.lo <
              Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ r.hi := by
            rw [hph]; exact hpl_lt
          rw [dite_eq_left hlt']
          have hnhi : ¬ (r.hi = ⟨0, by omega⟩ ∨ r.hi = ⟨1, by omega⟩) := by
            rintro (h | h) <;> have := congr_arg Fin.val h <;> simp at this <;> omega
          simp [hnhi]
        · have hlo0 : r.lo = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          have hhi1 : r.hi = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hmin : r.minus = true := by
            cases hm : r.minus
            · exfalso
              apply hne
              rw [hsr]
              exact PosRootD.ext hlo0 hhi1 hm
            · rfl
          have hnotlt : ¬ (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ r.lo <
              Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ r.hi) := by
            rw [hlo0, hhi1, Equiv.swap_apply_left, Equiv.swap_apply_right]
            change ¬ ((1 : ℕ) < 0)
            omega
          rw [dite_eq_right hnotlt]
          simp [hlo0, hmin]
      · have hsr : simpleRootD hn k =
            ⟨⟨k.1 - 1, by omega⟩, k, by change k.1 - 1 < k.1; omega, true⟩ := by
          unfold simpleRootD
          exact dite_eq_right hk0
        rw [simpleD, hsr]
        unfold actRootD reflD
        dsimp only
        by_cases hlt : Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin n) k r.lo <
            Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin n) k r.hi
        · rw [dite_eq_left hlt]
          rfl
        · rw [dite_eq_right hlt]
          have hge : (Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin n) k r.hi).1 ≤
              (Equiv.swap (⟨k.1 - 1, by omega⟩ : Fin n) k r.lo).1 := not_lt.mp hlt
          have hlo_eq : r.lo = ⟨k.1 - 1, by omega⟩ := by
            by_contra h1
            by_cases hlo_k : r.lo = k
            · have hhi_gt : k.1 < r.hi.1 := by
                have := congr_arg Fin.val hlo_k
                omega
              have hhi_ne1 : r.hi ≠ ⟨k.1 - 1, by omega⟩ := by
                intro heq; have := congr_arg Fin.val heq; simp at this; omega
              have hhi_ne2 : r.hi ≠ k := by
                intro heq; have := congr_arg Fin.val heq; omega
              rw [hlo_k, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hhi_ne1 hhi_ne2] at hge
              simp at hge
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 hlo_k] at hge
              by_cases hhi_k1 : r.hi = ⟨k.1 - 1, by omega⟩
              · rw [hhi_k1, Equiv.swap_apply_left] at hge
                have := congr_arg Fin.val hhi_k1; simp at this; omega
              · by_cases hhi_k : r.hi = k
                · rw [hhi_k, Equiv.swap_apply_right] at hge
                  have := congr_arg Fin.val hhi_k
                  simp at hge
                  have hlo_lt_k1 : r.lo.1 < k.1 - 1 := by
                    have hne' : r.lo.1 ≠ k.1 - 1 := fun eq ↦ h1 (Fin.ext eq)
                    omega
                  omega
                · rw [Equiv.swap_apply_of_ne_of_ne hhi_k1 hhi_k] at hge
                  omega
          have hhi_eq : r.hi = k := by
            by_contra h2
            have hhi_ne1 : r.hi ≠ ⟨k.1 - 1, by omega⟩ := by
              intro heq
              have hlo_v := congr_arg Fin.val hlo_eq
              have hhi_v := congr_arg Fin.val heq
              simp at hlo_v hhi_v
              omega
            rw [hlo_eq, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hhi_ne1 h2] at hge
            have hlo_v := congr_arg Fin.val hlo_eq
            simp at hlo_v
            have hhi_ne_k : r.hi.1 ≠ k.1 := fun eq ↦ h2 (Fin.ext eq)
            omega
          have hmin : r.minus = false := by
            cases hm : r.minus
            · rfl
            · exfalso
              apply hne
              rw [hsr]
              exact PosRootD.ext hlo_eq hhi_eq hm
          simp [hmin]
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  · rintro rfl
    rw [actRootD_simpleD_self]

lemma lengthD_simpleD {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : lengthD (simpleD hn k) = 1 := by
  simp [lengthD, rootInvSetD_simpleD]

lemma actRootD_simpleD_of_ne {n : ℕ} (hn : 2 ≤ n) (k : Fin n) {r : PosRootD n}
    (hne : r ≠ simpleRootD hn k) :
    actRootD (simpleD hn k) (false, r) = (false, actPosRootD (simpleD hn k) r) := by
  have hnot : r ∉ rootInvSetD (simpleD hn k) := by
    rw [rootInvSetD_simpleD, Finset.mem_singleton]
    exact hne
  rw [mem_rootInvSetD, simpleD_inv] at hnot
  have hfst : (actRootD (simpleD hn k) (false, r)).1 = false := by
    cases hb : (actRootD (simpleD hn k) (false, r)).1
    · rfl
    · exact False.elim (hnot hb)
  exact Prod.ext hfst rfl

lemma rootInvSetD_simpleD_mul {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (w : PermD n) :
    rootInvSetD (simpleD hn k * w) =
      symmDiff {simpleRootD hn k} ((rootInvSetD w).image (actPosRootD (simpleD hn k))) := by
  rw [rootInvSetD_mul, rootInvSetD_simpleD]

lemma lengthD_simpleD_mul_of_isLeftDescentD {n : ℕ} (hn : 2 ≤ n) {w : PermD n} {k : Fin n}
    (h : isLeftDescentD hn w k) : lengthD (simpleD hn k * w) + 1 = lengthD w := by
  unfold lengthD
  rw [rootInvSetD_simpleD_mul]
  have hmem : simpleRootD hn k ∈ (rootInvSetD w).image (actPosRootD (simpleD hn k)) := by
    rw [Finset.mem_image]
    exact ⟨simpleRootD hn k, h, actPosRootD_simpleD_self hn k⟩
  have hinter : ({simpleRootD hn k} ∩ (rootInvSetD w).image (actPosRootD (simpleD hn k))) =
      {simpleRootD hn k} := by
    ext r
    simp only [Finset.mem_inter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact hmem
  have hcard := card_symmDiff_add_two_mul_inter {simpleRootD hn k}
    ((rootInvSetD w).image (actPosRootD (simpleD hn k)))
  rw [hinter, Finset.card_singleton, Finset.card_image_of_injective _ (actPosRootD_injective _)] at hcard
  omega

lemma lengthD_simpleD_mul_of_not_isLeftDescentD {n : ℕ} (hn : 2 ≤ n) {w : PermD n} {k : Fin n}
    (h : ¬ isLeftDescentD hn w k) : lengthD (simpleD hn k * w) = lengthD w + 1 := by
  have hnot : simpleRootD hn k ∉ (rootInvSetD w).image (actPosRootD (simpleD hn k)) := by
    rw [mem_image_actPosRootD_iff, simpleD_inv, actPosRootD_simpleD_self]
    exact h
  have hdisj : Disjoint (rootInvSetD (simpleD hn k))
      ((rootInvSetD w).image (actPosRootD (simpleD hn k))) := by
    rw [rootInvSetD_simpleD, Finset.disjoint_singleton_left]
    exact hnot
  have hmul := (lengthD_mul_eq_add_iff (simpleD hn k) w).mpr hdisj
  rw [lengthD_simpleD] at hmul
  omega

lemma isLeftDescentD_iff_length_lt {n : ℕ} (hn : 2 ≤ n) {w : PermD n} {k : Fin n} :
    isLeftDescentD hn w k ↔ lengthD (simpleD hn k * w) < lengthD w := by
  constructor
  · intro h
    have := lengthD_simpleD_mul_of_isLeftDescentD hn h
    omega
  · intro hlt
    by_contra hnot
    have := lengthD_simpleD_mul_of_not_isLeftDescentD hn hnot
    omega

lemma isLeftDescentD_simpleD_mul_self {n : ℕ} (hn : 2 ≤ n) (w : PermD n) (k : Fin n) :
    isLeftDescentD hn (simpleD hn k * w) k ↔ ¬ isLeftDescentD hn w k := by
  rw [isLeftDescentD_iff_length_lt, ← mul_assoc, simpleD_mul_self, one_mul]
  by_cases h : isLeftDescentD hn w k
  · have := lengthD_simpleD_mul_of_isLeftDescentD hn h
    simp only [h, not_true_eq_false, iff_false, not_lt]
    omega
  · have := lengthD_simpleD_mul_of_not_isLeftDescentD hn h
    simp only [h, not_false_eq_true, iff_true]
    omega

lemma dotVec_simpleRootD_of_adjD {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (h : adjD i j) :
    dotVec (toVec (false, simpleRootD hn i)) (toVec (false, simpleRootD hn j)) = -1 := by
  have haux : ∀ a b : Fin n, (a.1 = 0 ∧ b.1 = 2) ∨ (1 ≤ a.1 ∧ a.1 + 1 = b.1) →
      dotVec (toVec (false, simpleRootD hn a)) (toVec (false, simpleRootD hn b)) = -1 := by
    intro a b hab
    rw [dotVec_toVec_pos]
    rcases hab with ⟨ha0, hb2⟩ | ⟨ha1, hab⟩
    · have hsa : simpleRootD hn a = ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, false⟩ := by
        unfold simpleRootD; exact dite_eq_left ha0
      have hb0 : b.1 ≠ 0 := by omega
      have hsb : simpleRootD hn b =
          ⟨⟨b.1 - 1, by omega⟩, b, by change b.1 - 1 < b.1; omega, true⟩ := by
        unfold simpleRootD; exact dite_eq_right hb0
      rw [hsa, hsb]
      simp only [toVec, sgnInt_false, sgnInt_true, false_xor', Fin.ext_iff]
      have hne1 : b.1 ≠ 1 := by omega
      have hne0 : b.1 ≠ 0 := by omega
      have heq1 : b.1 - 1 = 1 := by omega
      have hne0' : b.1 - 1 ≠ 0 := by omega
      rw [ite_eq_right hne1, ite_eq_right hne0, ite_eq_left heq1, ite_eq_right hne0']
      ring
    · have ha0 : a.1 ≠ 0 := by omega
      have hb0 : b.1 ≠ 0 := by omega
      have hsa : simpleRootD hn a =
          ⟨⟨a.1 - 1, by omega⟩, a, by change a.1 - 1 < a.1; omega, true⟩ := by
        unfold simpleRootD; exact dite_eq_right ha0
      have hsb : simpleRootD hn b =
          ⟨⟨b.1 - 1, by omega⟩, b, by change b.1 - 1 < b.1; omega, true⟩ := by
        unfold simpleRootD; exact dite_eq_right hb0
      rw [hsa, hsb]
      simp only [toVec, sgnInt_false, sgnInt_true, false_xor', Fin.ext_iff]
      have h1 : b.1 ≠ a.1 := by omega
      have h2 : b.1 ≠ a.1 - 1 := by omega
      have h3 : b.1 - 1 = a.1 := by omega
      have h4 : b.1 - 1 ≠ a.1 - 1 := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4]
      ring
  unfold adjD at h
  rcases h with h1 | h2 | h3 | h4
  · exact haux i j (Or.inl h1)
  · rw [dotVec_comm]; exact haux j i (Or.inl ⟨h2.2, h2.1⟩)
  · exact haux i j (Or.inr h3)
  · rw [dotVec_comm]; exact haux j i (Or.inr h4)

lemma dotVec_simpleRootD_of_ne_not_adjD {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (hne : i ≠ j) (hnadj : ¬ adjD i j) :
    dotVec (toVec (false, simpleRootD hn i)) (toVec (false, simpleRootD hn j)) = 0 := by
  have hval : i.1 ≠ j.1 := fun eq ↦ hne (Fin.ext eq)
  have haux : ∀ a b : Fin n, a.1 < b.1 → ¬ adjD a b →
      dotVec (toVec (false, simpleRootD hn a)) (toVec (false, simpleRootD hn b)) = 0 := by
    intro a b hlt hna
    rw [dotVec_toVec_pos]
    unfold adjD at hna
    by_cases ha0 : a.1 = 0
    · have hsa : simpleRootD hn a = ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, false⟩ := by
        unfold simpleRootD; exact dite_eq_left ha0
      have hb0 : b.1 ≠ 0 := by omega
      have hsb : simpleRootD hn b =
          ⟨⟨b.1 - 1, by omega⟩, b, by change b.1 - 1 < b.1; omega, true⟩ := by
        unfold simpleRootD; exact dite_eq_right hb0
      rw [hsa, hsb]
      simp only [toVec, sgnInt_false, sgnInt_true, false_xor', Fin.ext_iff]
      by_cases hb1 : b.1 = 1
      · simp [hb1]
      · have h1 : b.1 ≠ 1 := by omega
        have h2 : b.1 ≠ 0 := by omega
        have h3 : b.1 - 1 ≠ 1 := by omega
        have h4 : b.1 - 1 ≠ 0 := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
        ring
    · have hb0 : b.1 ≠ 0 := by omega
      have hsa : simpleRootD hn a =
          ⟨⟨a.1 - 1, by omega⟩, a, by change a.1 - 1 < a.1; omega, true⟩ := by
        unfold simpleRootD; exact dite_eq_right ha0
      have hsb : simpleRootD hn b =
          ⟨⟨b.1 - 1, by omega⟩, b, by change b.1 - 1 < b.1; omega, true⟩ := by
        unfold simpleRootD; exact dite_eq_right hb0
      rw [hsa, hsb]
      simp only [toVec, sgnInt_false, sgnInt_true, false_xor', Fin.ext_iff]
      have h1 : b.1 ≠ a.1 := by omega
      have h2 : b.1 ≠ a.1 - 1 := by omega
      have h3 : b.1 - 1 ≠ a.1 := by omega
      have h4 : b.1 - 1 ≠ a.1 - 1 := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
      ring
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact haux i j hlt hnadj
  · rw [dotVec_comm]
    exact haux j i hgt (fun h ↦ hnadj (adjD_symm h))

/-- Commutation relation for non-adjacent simple reflections in `W(D_n)`. -/
lemma simpleD_mul_comm_of_not_adjD {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (hne : i ≠ j) (hnadj : ¬ adjD i j) :
    simpleD hn i * simpleD hn j = simpleD hn j * simpleD hn i := by
  have h0 := dotVec_simpleRootD_of_ne_not_adjD hn hne hnadj
  have h0' : dotVec (toVec (false, simpleRootD hn j)) (toVec (false, simpleRootD hn i)) = 0 := by
    rw [dotVec_comm]; exact h0
  apply actVec_injective
  intro x
  funext k
  have step : ∀ a b : Fin n,
      dotVec (toVec (false, simpleRootD hn b)) (toVec (false, simpleRootD hn a)) = 0 →
      actVec (simpleD hn a * simpleD hn b) x k =
        x k - dotVec x (toVec (false, simpleRootD hn b)) * toVec (false, simpleRootD hn b) k
            - dotVec x (toVec (false, simpleRootD hn a)) * toVec (false, simpleRootD hn a) k := by
    intro a b hab
    rw [actVec_mul, simpleD, actVec_reflD]
    have hb : actVec (simpleD hn b) x =
        fun m ↦ x m - dotVec x (toVec (false, simpleRootD hn b)) *
          toVec (false, simpleRootD hn b) m := funext (actVec_reflD (simpleRootD hn b) x)
    rw [hb, dotVec_sub_left, dotVec_const_mul_left, hab]
    ring
  rw [step i j h0', step j i h0]
  ring

/-- Braid relation for adjacent simple reflections in `W(D_n)`: `s_i s_j s_i = s_j s_i s_j`. -/
lemma simpleD_braid_of_adjD {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hadj : adjD i j) :
    simpleD hn i * simpleD hn j * simpleD hn i = simpleD hn j * simpleD hn i * simpleD hn j := by
  have h1 := dotVec_simpleRootD_of_adjD hn hadj
  have h1' : dotVec (toVec (false, simpleRootD hn j)) (toVec (false, simpleRootD hn i)) = -1 := by
    rw [dotVec_comm]; exact h1
  apply actVec_injective
  intro x
  funext k
  have step : ∀ a b : Fin n,
      dotVec (toVec (false, simpleRootD hn a)) (toVec (false, simpleRootD hn b)) = -1 →
      actVec (simpleD hn a * simpleD hn b * simpleD hn a) x k =
        x k - (dotVec x (toVec (false, simpleRootD hn a)) +
               dotVec x (toVec (false, simpleRootD hn b))) * toVec (false, simpleRootD hn a) k
            - (dotVec x (toVec (false, simpleRootD hn a)) +
               dotVec x (toVec (false, simpleRootD hn b))) * toVec (false, simpleRootD hn b) k := by
    intro a b hab
    have hba : dotVec (toVec (false, simpleRootD hn b)) (toVec (false, simpleRootD hn a)) = -1 := by
      rw [dotVec_comm]; exact hab
    let α := toVec (false, simpleRootD hn a)
    let β := toVec (false, simpleRootD hn b)
    have hαα : dotVec α α = 2 := dotVec_toVec_self (simpleRootD hn a)
    have h1x : actVec (simpleD hn a) x = fun m ↦ x m - dotVec x α * α m :=
      funext (actVec_reflD (simpleRootD hn a) x)
    have h2x : actVec (simpleD hn b) (actVec (simpleD hn a) x) =
        fun m ↦ x m - dotVec x α * α m - (dotVec x β + dotVec x α) * β m := by
      funext m
      rw [simpleD, actVec_reflD, h1x, dotVec_sub_left, dotVec_const_mul_left]
      change x m - dotVec x α * α m - (dotVec x β - dotVec x α * dotVec α β) * β m = _
      rw [hab]
      ring
    rw [actVec_mul, actVec_mul, h2x, simpleD, actVec_reflD, dotVec_sub_left, dotVec_sub_left,
      dotVec_const_mul_left, dotVec_const_mul_left]
    change x k - dotVec x α * α k - (dotVec x β + dotVec x α) * β k -
      (dotVec x α - dotVec x α * dotVec α α - (dotVec x β + dotVec x α) * dotVec β α) * α k = _
    rw [hαα, hba]
    ring
  rw [step i j h1, step j i h1']
  ring

/-! ### Section 5: Simple-root expansion, height functional, support, and parabolic decomposition -/

/-- Explicit simple-root expansion coefficients `rootCoeffD r k ∈ {0, 1, 2}` for `r ∈ Φ⁺(D_n)`. -/
def rootCoeffD {n : ℕ} (r : PosRootD n) (k : Fin n) : ℕ :=
  if r.minus then
    if r.lo.1 < k.1 ∧ k.1 ≤ r.hi.1 then 1 else 0
  else if r.lo.1 = 0 then
    if k.1 = 0 ∨ (2 ≤ k.1 ∧ k.1 ≤ r.hi.1) then 1 else 0
  else
    if k.1 = 0 ∨ k.1 = 1 then 1
    else if 2 ≤ k.1 ∧ k.1 ≤ r.lo.1 then 2
    else if r.lo.1 < k.1 ∧ k.1 ≤ r.hi.1 then 1
    else 0

lemma sum_mul_simpleRootD_toVec {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℤ) (m : Fin n) :
    ∑ k : Fin n, c k * toVec (false, simpleRootD hn k) m =
      if m.1 = 0 then c ⟨0, by omega⟩ - c ⟨1, by omega⟩
      else if m.1 = 1 then
        c ⟨0, by omega⟩ + c ⟨1, by omega⟩ - if h2 : 2 < n then c ⟨2, h2⟩ else 0
      else
        c m - if hm : m.1 + 1 < n then c ⟨m.1 + 1, hm⟩ else 0 := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := by intro h; have := congr_arg Fin.val h; simp [f0, f1] at this
  have hsr0 : simpleRootD hn f0 = ⟨f0, f1, by simp [f0, f1], false⟩ := by
    unfold simpleRootD; exact dite_eq_left rfl
  have hsr1 : simpleRootD hn f1 = ⟨f0, f1, by simp [f0, f1], true⟩ := by
    unfold simpleRootD
    have h10 : f1.1 ≠ 0 := by simp [f1]
    exact dite_eq_right h10
  by_cases hm0 : m.1 = 0
  · rw [ite_eq_left hm0]
    have hmeq : m = f0 := Fin.ext hm0
    subst hmeq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ f1⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase f0).erase f1,
        c k * toVec (false, simpleRootD hn k) f0 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk1 : k ≠ f1 := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ f0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkv0 : k.1 ≠ 0 := fun eq ↦ hk0 (Fin.ext eq)
      have hkv1 : k.1 ≠ 1 := fun eq ↦ hk1 (Fin.ext eq)
      have hsrk : simpleRootD hn k =
          ⟨⟨k.1 - 1, by omega⟩, k, by change k.1 - 1 < k.1; omega, true⟩ := by
        unfold simpleRootD; exact dite_eq_right hkv0
      rw [hsrk]
      have hne_a : f0 ≠ k := hk0.symm
      have hne_b : f0 ≠ ⟨k.1 - 1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; simp [f0] at this; omega
      simp [toVec, hne_a, hne_b]
    rw [hrest, add_zero, hsr0, hsr1]
    simp only [toVec, sgnInt_false, sgnInt_true, false_xor', ite_true,
      ite_eq_right h01, zero_add]
    show _ = c f0 - c f1
    ring
  · rw [ite_eq_right hm0]
    by_cases hm1 : m.1 = 1
    · rw [ite_eq_left hm1]
      have hmeq : m = f1 := Fin.ext hm1
      subst hmeq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ f1⟩)]
      by_cases h2 : 2 < n
      · rw [dite_eq_left h2]
        let f2 : Fin n := ⟨2, h2⟩
        have h20 : f2 ≠ f0 := by intro h; have := congr_arg Fin.val h; simp [f2, f0] at this
        have h21 : f2 ≠ f1 := by intro h; have := congr_arg Fin.val h; simp [f2, f1] at this
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ f2⟩⟩)]
        have hrest : ∑ k ∈ ((Finset.univ.erase f0).erase f1).erase f2,
            c k * toVec (false, simpleRootD hn k) f1 = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk2 : k ≠ f2 := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ f1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hk0 : k ≠ f0 :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
          have hkv0 : k.1 ≠ 0 := fun eq ↦ hk0 (Fin.ext eq)
          have hkv2 : k.1 ≠ 2 := fun eq ↦ hk2 (Fin.ext eq)
          have hsrk : simpleRootD hn k =
              ⟨⟨k.1 - 1, by omega⟩, k, by change k.1 - 1 < k.1; omega, true⟩ := by
            unfold simpleRootD; exact dite_eq_right hkv0
          rw [hsrk]
          have hne_a : f1 ≠ k := hk1.symm
          have hne_b : f1 ≠ ⟨k.1 - 1, by omega⟩ := by
            intro h; have := congr_arg Fin.val h; simp [f1] at this; omega
          simp [toVec, hne_a, hne_b]
        have hsr2 : simpleRootD hn f2 = ⟨f1, f2, by simp [f1, f2], true⟩ := by
          unfold simpleRootD
          have h20' : f2.1 ≠ 0 := by simp [f2]
          rw [dite_eq_right h20']
          exact PosRootD.ext (Fin.ext (by simp [f1, f2])) rfl rfl
        rw [hrest, add_zero, hsr0, hsr1, hsr2]
        simp only [toVec, sgnInt_false, sgnInt_true, false_xor', ite_true,
          ite_eq_right h01.symm, ite_eq_right h21.symm, add_zero, zero_add]
        show _ = c f0 + c f1 - c f2
        ring
      · rw [dite_eq_right h2]
        have hrest : ∑ k ∈ (Finset.univ.erase f0).erase f1,
            c k * toVec (false, simpleRootD hn k) f1 = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk1 : k ≠ f1 := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ f0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hkv0 : k.1 ≠ 0 := fun eq ↦ hk0 (Fin.ext eq)
          have hkv1 : k.1 ≠ 1 := fun eq ↦ hk1 (Fin.ext eq)
          have := k.2
          omega
        rw [hrest, add_zero, hsr0, hsr1]
        simp only [toVec, sgnInt_false, ite_true, ite_eq_right h01.symm, add_zero]
        show _ = c f0 + c f1 - 0
        ring
    · rw [ite_eq_right hm1]
      have hsrm : simpleRootD hn m =
          ⟨⟨m.1 - 1, by omega⟩, m, by change m.1 - 1 < m.1; omega, true⟩ := by
        unfold simpleRootD; exact dite_eq_right hm0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      by_cases hm_next : m.1 + 1 < n
      · rw [dite_eq_left hm_next]
        let fm : Fin n := ⟨m.1 + 1, hm_next⟩
        have hfm_ne : fm ≠ m := by intro h; have := congr_arg Fin.val h; simp [fm] at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hfm_ne, Finset.mem_univ fm⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase m).erase fm,
            c k * toVec (false, simpleRootD hn k) m = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk1 : k ≠ fm := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          by_cases hk0 : k.1 = 0
          · have hsrk : simpleRootD hn k = ⟨f0, f1, by simp [f0, f1], false⟩ := by
              unfold simpleRootD; exact dite_eq_left hk0
            rw [hsrk]
            have hne1 : m ≠ f1 := by intro h; have := congr_arg Fin.val h; simp [f1] at this; omega
            have hne0 : m ≠ f0 := by intro h; have := congr_arg Fin.val h; simp [f0] at this; omega
            simp [toVec, hne1, hne0]
          · have hsrk : simpleRootD hn k =
                ⟨⟨k.1 - 1, by omega⟩, k, by change k.1 - 1 < k.1; omega, true⟩ := by
              unfold simpleRootD; exact dite_eq_right hk0
            rw [hsrk]
            have hkv1 : k.1 ≠ m.1 + 1 := fun eq ↦ hk1 (Fin.ext eq)
            have hne_a : m ≠ k := hk2.symm
            have hne_b : m ≠ ⟨k.1 - 1, by omega⟩ := by
              intro h; have := congr_arg Fin.val h; simp at this; omega
            simp [toVec, hne_a, hne_b]
        have hsrfm : simpleRootD hn fm = ⟨m, fm, by change m.1 < m.1 + 1; omega, true⟩ := by
          unfold simpleRootD
          have hfm0 : fm.1 ≠ 0 := by simp [fm]
          rw [dite_eq_right hfm0]
          exact PosRootD.ext (Fin.ext (by simp [fm])) rfl rfl
        have hm_ne_prev : m ≠ ⟨m.1 - 1, by omega⟩ := by
          intro h; have := congr_arg Fin.val h; simp at this; omega
        rw [hrest, add_zero, hsrm, hsrfm]
        simp only [toVec, sgnInt_false, sgnInt_true, false_xor', ite_true,
          ite_eq_right hm_ne_prev, ite_eq_right hfm_ne.symm, add_zero, zero_add]
        show _ = c m - c fm
        ring
      · rw [dite_eq_right hm_next]
        have hrest : ∑ k ∈ Finset.univ.erase m,
            c k * toVec (false, simpleRootD hn k) m = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk2 : k ≠ m := (Finset.mem_erase.mp hk).1
          by_cases hk0 : k.1 = 0
          · have hsrk : simpleRootD hn k = ⟨f0, f1, by simp [f0, f1], false⟩ := by
              unfold simpleRootD; exact dite_eq_left hk0
            rw [hsrk]
            have hne1 : m ≠ f1 := by intro h; have := congr_arg Fin.val h; simp [f1] at this; omega
            have hne0 : m ≠ f0 := by intro h; have := congr_arg Fin.val h; simp [f0] at this; omega
            simp [toVec, hne1, hne0]
          · have hsrk : simpleRootD hn k =
                ⟨⟨k.1 - 1, by omega⟩, k, by change k.1 - 1 < k.1; omega, true⟩ := by
              unfold simpleRootD; exact dite_eq_right hk0
            rw [hsrk]
            have hne_a : m ≠ k := hk2.symm
            have hne_b : m ≠ ⟨k.1 - 1, by omega⟩ := by
              intro h; have := congr_arg Fin.val h; simp at this; omega
            simp [toVec, hne_a, hne_b]
        have hm_ne_prev : m ≠ ⟨m.1 - 1, by omega⟩ := by
          intro h; have := congr_arg Fin.val h; simp at this; omega
        rw [hrest, add_zero, hsrm]
        simp only [toVec, sgnInt_false, ite_true, ite_eq_right hm_ne_prev, add_zero]
        ring

/-- Linear independence of the Type-`D_n` simple roots over `ℤ`. -/
lemma simpleRootD_linear_independent {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℤ)
    (hc : ∀ m : Fin n, ∑ k : Fin n, c k * toVec (false, simpleRootD hn k) m = 0) :
    ∀ k : Fin n, c k = 0 := by
  have hge2 : ∀ d : ℕ, ∀ m : Fin n, 2 ≤ m.1 → n - m.1 ≤ d → c m = 0 := by
    intro d
    induction d with
    | zero =>
      intro m _ hle
      have := m.2
      omega
    | succ d ih =>
      intro m hm2 hle
      have hcm := hc m
      rw [sum_mul_simpleRootD_toVec] at hcm
      have hm0 : m.1 ≠ 0 := by omega
      have hm1 : m.1 ≠ 1 := by omega
      rw [ite_eq_right hm0, ite_eq_right hm1] at hcm
      by_cases hnext : m.1 + 1 < n
      · rw [dite_eq_left hnext] at hcm
        have hnext0 : c ⟨m.1 + 1, hnext⟩ = 0 :=
          ih ⟨m.1 + 1, hnext⟩ (by dsimp; omega) (by dsimp; omega)
        omega
      · rw [dite_eq_right hnext] at hcm
        omega
  have hc_ge2 : ∀ m : Fin n, 2 ≤ m.1 → c m = 0 := fun m hm ↦ hge2 (n - m.1) m hm le_rfl
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have h0 := hc f0
  rw [sum_mul_simpleRootD_toVec] at h0
  have hf0_eq : f0.1 = 0 := rfl
  rw [ite_eq_left hf0_eq] at h0
  change c f0 - c f1 = 0 at h0
  have h1 := hc f1
  rw [sum_mul_simpleRootD_toVec] at h1
  have hf1_ne0 : f1.1 ≠ 0 := Nat.one_ne_zero
  have hf1_eq1 : f1.1 = 1 := rfl
  rw [ite_eq_right hf1_ne0, ite_eq_left hf1_eq1] at h1
  have hc2 : (if h2 : 2 < n then c ⟨2, h2⟩ else 0) = 0 := by
    split_ifs with h2
    · exact hc_ge2 ⟨2, h2⟩ le_rfl
    · rfl
  rw [hc2, sub_zero] at h1
  change c f0 + c f1 = 0 at h1
  intro k
  by_cases hk0 : k.1 = 0
  · have : k = f0 := Fin.ext hk0
    rw [this]; omega
  · by_cases hk1 : k.1 = 1
    · have : k = f1 := Fin.ext hk1
      rw [this]; omega
    · exact hc_ge2 k (by omega)

lemma rootCoeffD_at_zero {n : ℕ} (hn : 2 ≤ n) (r : PosRootD n) :
    rootCoeffD r ⟨0, by omega⟩ = if r.minus then 0 else 1 := by
  unfold rootCoeffD
  cases r.minus
  · by_cases hlo : r.lo.1 = 0 <;> simp [hlo]
  · simp

lemma rootCoeffD_at_one {n : ℕ} (hn : 2 ≤ n) (r : PosRootD n) :
    rootCoeffD r ⟨1, by omega⟩ =
      if r.minus then (if r.lo.1 = 0 then 1 else 0)
      else (if r.lo.1 = 0 then 0 else 1) := by
  have hlt : r.lo.1 < r.hi.1 := r.lt
  unfold rootCoeffD
  cases r.minus
  · by_cases hlo : r.lo.1 = 0 <;> simp [hlo]
  · by_cases hlo : r.lo.1 = 0
    · simp only [ite_true, ite_eq_left hlo]
      exact ite_eq_left (by omega)
    · simp only [ite_true, ite_eq_right hlo]
      exact ite_eq_right (by omega)

lemma rootCoeffD_of_two_le {n : ℕ} (r : PosRootD n) {k : Fin n} (hk : 2 ≤ k.1) :
    rootCoeffD r k =
      if r.minus then (if r.lo.1 < k.1 ∧ k.1 ≤ r.hi.1 then 1 else 0)
      else if r.lo.1 = 0 then (if k.1 ≤ r.hi.1 then 1 else 0)
      else if k.1 ≤ r.lo.1 then 2 else if k.1 ≤ r.hi.1 then 1 else 0 := by
  have hk0 : k.1 ≠ 0 := by omega
  have hk1 : k.1 ≠ 1 := by omega
  unfold rootCoeffD
  cases r.minus
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hlo : r.lo.1 = 0
    · simp only [ite_eq_left hlo, hk0, false_or, hk, true_and]
    · simp only [ite_eq_right hlo, hk0, hk1, or_self, ite_false, hk, true_and]
      by_cases hle : k.1 ≤ r.lo.1
      · rw [ite_eq_left hle, ite_eq_left hle]
      · rw [ite_eq_right hle, ite_eq_right hle]
        have hgt : r.lo.1 < k.1 := by omega
        simp only [hgt, true_and]
  · simp only [ite_true]

/-- Exact simple-root expansion `r = ∑ k, rootCoeffD r k • α_k` in `ℤ^n`. -/
lemma toVec_eq_sum_rootCoeffD {n : ℕ} (hn : 2 ≤ n) (r : PosRootD n) (m : Fin n) :
    toVec (false, r) m =
      ∑ k : Fin n, (rootCoeffD r k : ℤ) * toVec (false, simpleRootD hn k) m := by
  rw [sum_mul_simpleRootD_toVec]
  have hlt : r.lo.1 < r.hi.1 := r.lt
  have hhi_lt : r.hi.1 < n := r.hi.2
  by_cases hm0 : m.1 = 0
  · rw [ite_eq_left hm0, rootCoeffD_at_zero hn r, rootCoeffD_at_one hn r]
    have hm_ne_hi : m ≠ r.hi := by
      intro h; have := congr_arg Fin.val h; omega
    unfold toVec
    rw [ite_eq_right hm_ne_hi, zero_add, false_xor']
    have hmlo : m = r.lo ↔ r.lo.1 = 0 := by
      constructor
      · intro h; have := congr_arg Fin.val h; omega
      · intro h; exact Fin.ext (by omega)
    by_cases hlo : r.lo.1 = 0
    · rw [ite_eq_left (hmlo.mpr hlo), ite_eq_left hlo, ite_eq_left hlo]
      cases r.minus <;> simp
    · rw [ite_eq_right (mt hmlo.mp hlo), ite_eq_right hlo, ite_eq_right hlo]
      cases r.minus <;> simp
  · rw [ite_eq_right hm0]
    by_cases hm1 : m.1 = 1
    · rw [ite_eq_left hm1, rootCoeffD_at_zero hn r, rootCoeffD_at_one hn r]
      unfold toVec
      rw [sgnInt_false, false_xor']
      by_cases h2 : 2 < n
      · rw [dite_eq_left h2, rootCoeffD_of_two_le r (k := ⟨2, h2⟩) le_rfl]
        cases r.minus
        · simp only [sgnInt_false, Bool.false_eq_true, ite_false, Nat.cast_ite, Nat.cast_zero,
            Nat.cast_one, Nat.cast_ofNat, Fin.ext_iff]
          split_ifs <;> omega
        · simp only [sgnInt_true, ite_true, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Fin.ext_iff]
          split_ifs <;> omega
      · rw [dite_eq_right h2]
        cases r.minus
        · simp only [sgnInt_false, Bool.false_eq_true, ite_false, Nat.cast_ite, Nat.cast_zero,
            Nat.cast_one, Fin.ext_iff]
          split_ifs <;> omega
        · simp only [sgnInt_true, ite_true, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Fin.ext_iff]
          split_ifs <;> omega
    · rw [ite_eq_right hm1]
      have hm2 : 2 ≤ m.1 := by omega
      rw [rootCoeffD_of_two_le r hm2]
      unfold toVec
      rw [sgnInt_false, false_xor']
      by_cases hm_next : m.1 + 1 < n
      · rw [dite_eq_left hm_next,
          rootCoeffD_of_two_le r (k := ⟨m.1 + 1, hm_next⟩) (by change 2 ≤ m.1 + 1; omega)]
        cases r.minus
        · simp only [sgnInt_false, Bool.false_eq_true, ite_false, Nat.cast_ite, Nat.cast_zero,
            Nat.cast_one, Nat.cast_ofNat, Fin.ext_iff]
          split_ifs <;> omega
        · simp only [sgnInt_true, ite_true, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Fin.ext_iff]
          split_ifs <;> omega
      · rw [dite_eq_right hm_next]
        cases r.minus
        · simp only [sgnInt_false, Bool.false_eq_true, ite_false, Nat.cast_ite, Nat.cast_zero,
            Nat.cast_one, Nat.cast_ofNat, Fin.ext_iff]
          split_ifs <;> omega
        · simp only [sgnInt_true, ite_true, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Fin.ext_iff]
          split_ifs <;> omega

lemma rootCoeffD_simpleRootD {n : ℕ} (hn : 2 ≤ n) (i k : Fin n) :
    rootCoeffD (simpleRootD hn i) k = if k = i then 1 else 0 := by
  let c : Fin n → ℤ := fun j ↦ (rootCoeffD (simpleRootD hn i) j : ℤ) - if j = i then 1 else 0
  have hc : ∀ m : Fin n, ∑ j : Fin n, c j * toVec (false, simpleRootD hn j) m = 0 := by
    intro m
    simp only [c, sub_mul, Finset.sum_sub_distrib, ← toVec_eq_sum_rootCoeffD]
    have hsingle : ∑ j : Fin n, (if j = i then (1 : ℤ) else 0) *
        toVec (false, simpleRootD hn j) m = toVec (false, simpleRootD hn i) m := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsingle, sub_self]
  have hck := simpleRootD_linear_independent hn c hc k
  simp only [c] at hck
  split_ifs at hck ⊢ <;> omega

/-- Off-`k` invariance of simple-root expansion coefficients under `s_k`. -/
lemma rootCoeffD_actPosRootD_simpleD_of_ne {n : ℕ} (hn : 2 ≤ n) (k m : Fin n)
    (hmk : m ≠ k) (r : PosRootD n) :
    rootCoeffD (actPosRootD (simpleD hn k) r) m = rootCoeffD r m := by
  by_cases hr : r = simpleRootD hn k
  · subst hr
    rw [actPosRootD_simpleD_self]
  · let r' := actPosRootD (simpleD hn k) r
    have hact : toVec (false, r') = actVec (simpleD hn k) (toVec (false, r)) := by
      rw [← toVec_actRootD, actRootD_simpleD_of_ne hn k hr]
    let d : ℤ := dotVec (toVec (false, r)) (toVec (false, simpleRootD hn k))
    let c : Fin n → ℤ := fun j ↦
      (rootCoeffD r' j : ℤ) - (rootCoeffD r j : ℤ) + if j = k then d else 0
    have hc : ∀ i : Fin n, ∑ j : Fin n, c j * toVec (false, simpleRootD hn j) i = 0 := by
      intro i
      simp only [c, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← toVec_eq_sum_rootCoeffD]
      have hsingle : ∑ j : Fin n, (if j = k then d else 0) *
          toVec (false, simpleRootD hn j) i = d * toVec (false, simpleRootD hn k) i := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [hbk]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      rw [hsingle, hact, simpleD, actVec_reflD]
      simp only [d]
      ring
    have hcm := simpleRootD_linear_independent hn c hc m
    simp only [c, r', ite_eq_right hmk, add_zero] at hcm
    omega

/-- Height linear functional `λ(v) = ∑ i, i * v_i`, equal to `1` on every simple root `α_k`
and strictly positive on every positive root of Type `D_n`. -/
def heightVec {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, (i.1 : ℤ) * v i

lemma heightVec_add {n : ℕ} (x y : Fin n → ℤ) :
    heightVec (fun i ↦ x i + y i) = heightVec x + heightVec y := by
  simp only [heightVec, mul_add, Finset.sum_add_distrib]

lemma heightVec_const_mul {n : ℕ} (c : ℤ) (x : Fin n → ℤ) :
    heightVec (fun i ↦ c * x i) = c * heightVec x := by
  simp only [heightVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma heightVec_neg {n : ℕ} (x : Fin n → ℤ) :
    heightVec (fun i ↦ -x i) = -heightVec x := by
  have h : (fun i ↦ -x i) = (fun i ↦ (-1 : ℤ) * x i) := by funext i; ring
  rw [h, heightVec_const_mul]
  ring

lemma heightVec_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℤ) :
    heightVec (fun i ↦ ∑ a ∈ s, f a i) = ∑ a ∈ s, heightVec (f a) := by
  simp only [heightVec, Finset.mul_sum]
  exact Finset.sum_comm

lemma heightVec_toVec_pos {n : ℕ} (r : PosRootD n) :
    0 < heightVec (toVec (false, r)) := by
  have hne : r.hi ≠ r.lo := r.lt.ne'
  have hlt : r.lo.1 < r.hi.1 := r.lt
  unfold heightVec
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r.hi)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r.lo⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase r.hi).erase r.lo, (i.1 : ℤ) * toVec (false, r) i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h1 : i ≠ r.lo := (Finset.mem_erase.mp hi).1
    have h2 : i ≠ r.hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [toVec_pos_of_ne r h2 h1, mul_zero]
  rw [hrest, add_zero, toVec_pos_hi, toVec_pos_lo]
  cases r.minus <;> simp only [sgnInt_false, sgnInt_true, mul_one] <;> omega

lemma heightVec_toVec_neg {n : ℕ} (r : PosRootD n) :
    heightVec (toVec (true, r)) < 0 := by
  have h : toVec (true, r) = fun i ↦ -toVec (false, r) i := by
    funext i
    have := toVec_neg false r i
    simpa using this
  rw [h, heightVec_neg]
  have := heightVec_toVec_pos r
  omega

lemma heightVec_toVec_lt_zero_iff {n : ℕ} (sr : SignedRootD n) :
    heightVec (toVec sr) < 0 ↔ sr.1 = true := by
  rcases sr with ⟨b, r⟩
  cases b
  · have := heightVec_toVec_pos r
    simp only [Bool.false_eq_true, iff_false, not_lt]
    omega
  · simp [heightVec_toVec_neg r]

lemma heightVec_actVec_inv_eq_sum {n : ℕ} (hn : 2 ≤ n) (w : PermD n) (r : PosRootD n) :
    heightVec (actVec w⁻¹ (toVec (false, r))) =
      ∑ k : Fin n, (rootCoeffD r k : ℤ) * heightVec (actVec w⁻¹ (toVec (false, simpleRootD hn k))) := by
  have h1 : toVec (false, r) =
      fun m ↦ ∑ k : Fin n, (rootCoeffD r k : ℤ) * toVec (false, simpleRootD hn k) m :=
    funext (toVec_eq_sum_rootCoeffD hn r)
  have h2 : actVec w⁻¹ (toVec (false, r)) =
      fun m ↦ ∑ k : Fin n, (rootCoeffD r k : ℤ) * actVec w⁻¹ (toVec (false, simpleRootD hn k)) m := by
    funext m
    rw [h1, actVec_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact actVec_const_mul w⁻¹ _ _ m
  rw [h2, heightVec_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact heightVec_const_mul _ _

/-- Every root inversion `r ∈ Inv_L(w)` contains a left descent of `w` in its simple-root support. -/
lemma exists_leftDescent_of_mem_rootInvSetD {n : ℕ} (hn : 2 ≤ n) {w : PermD n} {r : PosRootD n}
    (hr : r ∈ rootInvSetD w) :
    ∃ k : Fin n, rootCoeffD r k ≠ 0 ∧ isLeftDescentD hn w k := by
  by_contra hnone
  have hlt : heightVec (actVec w⁻¹ (toVec (false, r))) < 0 := by
    rw [← toVec_actRootD, heightVec_toVec_lt_zero_iff]
    exact mem_rootInvSetD.mp hr
  have hnonneg : 0 ≤ heightVec (actVec w⁻¹ (toVec (false, r))) := by
    rw [heightVec_actVec_inv_eq_sum hn w r]
    apply Finset.sum_nonneg
    intro k _
    by_cases hc : rootCoeffD r k = 0
    · simp [hc]
    · have hnd : ¬ isLeftDescentD hn w k := fun hd ↦ hnone ⟨k, hc, hd⟩
      have hpos : 0 ≤ heightVec (actVec w⁻¹ (toVec (false, simpleRootD hn k))) := by
        rw [← toVec_actRootD]
        have hnot : (actRootD w⁻¹ (false, simpleRootD hn k)).1 ≠ true := by
          intro ht
          exact hnd (mem_rootInvSetD.mpr ht)
        have hge : ¬ heightVec (toVec (actRootD w⁻¹ (false, simpleRootD hn k))) < 0 := by
          rw [heightVec_toVec_lt_zero_iff]
          exact hnot
        omega
      exact mul_nonneg (Nat.cast_nonneg _) hpos
  omega

/-- Computable Type-`D_n` support: simple indices `k` occurring with nonzero coefficient in
the simple-root expansion of some inversion root of `w`. -/
def suppD {n : ℕ} (_hn : 2 ≤ n) (w : PermD n) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ ∃ r ∈ rootInvSetD w, rootCoeffD r k ≠ 0

/-- Standard parabolic subgroup `W_J ≤ PermD n` generated by `{simpleD hn j | j ∈ J}`. -/
def parabolicSubgroupD {n : ℕ} (hn : 2 ≤ n) (J : Finset (Fin n)) : Subgroup (PermD n) :=
  Subgroup.closure (simpleD hn '' (J : Set (Fin n)))

/-- Minimal left-coset representative predicate `v ∈ ^J W`: no left descent in `J`. -/
def IsMinCosetRepD {n : ℕ} (hn : 2 ≤ n) (J : Finset (Fin n)) (v : PermD n) : Prop :=
  ∀ j ∈ J, ¬ isLeftDescentD hn v j

/-- A positive root `r` is supported in `J` iff all simple-root coefficients outside `J` vanish. -/
def IsRootSupportedIn {n : ℕ} (J : Finset (Fin n)) (r : PosRootD n) : Prop :=
  ∀ m : Fin n, m ∉ J → rootCoeffD r m = 0

lemma isRootSupportedIn_simpleRootD {n : ℕ} (hn : 2 ≤ n) {J : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ J) : IsRootSupportedIn J (simpleRootD hn j) := by
  intro m hm
  rw [rootCoeffD_simpleRootD]
  have hmj : m ≠ j := fun eq ↦ hm (eq ▸ hj)
  exact ite_eq_right hmj

lemma isRootSupportedIn_actPosRootD_simpleD {n : ℕ} (hn : 2 ≤ n) {J : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ J) {r : PosRootD n} (hr : IsRootSupportedIn J r) :
    IsRootSupportedIn J (actPosRootD (simpleD hn j) r) := by
  intro m hm
  have hmj : m ≠ j := fun eq ↦ hm (eq ▸ hj)
  rw [rootCoeffD_actPosRootD_simpleD_of_ne hn j m hmj r]
  exact hr m hm

lemma isRootSupportedIn_actPosRootD_of_mem_parabolic {n : ℕ} (hn : 2 ≤ n) {J : Finset (Fin n)}
    {u : PermD n} (hu : u ∈ parabolicSubgroupD hn J) (r : PosRootD n) :
    IsRootSupportedIn J (actPosRootD u r) ↔ IsRootSupportedIn J r := by
  have hboth : ∀ a : PermD n, a ∈ parabolicSubgroupD hn J →
      ∀ q : PosRootD n, IsRootSupportedIn J (actPosRootD a q) ↔ IsRootSupportedIn J q := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨j, hj, rfl⟩
      intro q
      constructor
      · intro h
        have h' := isRootSupportedIn_actPosRootD_simpleD hn hj h
        rwa [← actPosRootD_mul, simpleD_mul_self, actPosRootD_one] at h'
      · exact isRootSupportedIn_actPosRootD_simpleD hn hj
    | one =>
      intro q
      simp [actPosRootD_one]
    | mul x y _ _ ihx ihy =>
      intro q
      rw [actPosRootD_mul, ihx, ihy]
    | inv x _ ihx =>
      intro q
      rw [← ihx (actPosRootD x⁻¹ q), actPosRootD_self_inv]
  exact hboth u hu r

lemma isRootSupportedIn_of_mem_rootInvSetD_parabolic {n : ℕ} (hn : 2 ≤ n) {J : Finset (Fin n)}
    {u : PermD n} (hu : u ∈ parabolicSubgroupD hn J) :
    ∀ r ∈ rootInvSetD u, IsRootSupportedIn J r := by
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    intro r hr
    rw [rootInvSetD_simpleD, Finset.mem_singleton] at hr
    subst hr
    exact isRootSupportedIn_simpleRootD hn hj
  | one =>
    intro r hr
    rw [rootInvSetD_one] at hr
    exact False.elim (Finset.notMem_empty r hr)
  | mul x y hx _ ihx ihy =>
    intro r hr
    rw [rootInvSetD_mul] at hr
    have hr' := Finset.symmDiff_subset_union hr
    rcases Finset.mem_union.mp hr' with h1 | h2
    · exact ihx r h1
    · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
      exact (isRootSupportedIn_actPosRootD_of_mem_parabolic hn hx q).mpr (ihy q hq)
  | inv x hx ihx =>
    intro r hr
    have hq : actPosRootD x r ∈ rootInvSetD x := mem_rootInvSetD_inv_iff.mp hr
    exact (isRootSupportedIn_actPosRootD_of_mem_parabolic hn hx r).mp (ihx _ hq)

/-- Exact characterization of standard parabolic subgroups by `suppD`:
`u ∈ W_J ↔ suppD hn u ⊆ J`. -/
theorem mem_parabolicSubgroupD_iff_suppD_subset {n : ℕ} (hn : 2 ≤ n) (J : Finset (Fin n))
    (u : PermD n) : u ∈ parabolicSubgroupD hn J ↔ suppD hn u ⊆ J := by
  constructor
  · intro hu k hk
    simp only [suppD, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨r, hr, hcoeff⟩
    by_contra hkJ
    exact hcoeff (isRootSupportedIn_of_mem_rootInvSetD_parabolic hn hu r hr k hkJ)
  · intro hsub
    suffices ∀ m : ℕ, ∀ x : PermD n, lengthD x = m → suppD hn x ⊆ J →
        x ∈ parabolicSubgroupD hn J by
      exact this (lengthD u) u rfl hsub
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro x hlen hxsub
      by_cases hm : m = 0
      · have hx1 : x = 1 := (lengthD_eq_zero_iff x).mp (hlen.trans hm)
        subst hx1
        exact Subgroup.one_mem _
      · have hpos : 0 < (rootInvSetD x).card := by
          change 0 < lengthD x
          omega
        rcases Finset.card_pos.mp hpos with ⟨r, hr⟩
        rcases exists_leftDescent_of_mem_rootInvSetD hn hr with ⟨k, hcoeff, hdesc⟩
        have hk_supp : k ∈ suppD hn x := by
          simp only [suppD, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨r, hr, hcoeff⟩
        have hkJ : k ∈ J := hxsub hk_supp
        have hsk_mem : simpleD hn k ∈ parabolicSubgroupD hn J :=
          Subgroup.subset_closure ⟨k, hkJ, rfl⟩
        have hlen' : lengthD (simpleD hn k * x) < m := by
          have := lengthD_simpleD_mul_of_isLeftDescentD hn hdesc
          omega
        have hsub' : suppD hn (simpleD hn k * x) ⊆ J := by
          intro j hj
          simp only [suppD, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rcases hj with ⟨q, hq, hqcoeff⟩
          rw [rootInvSetD_simpleD_mul] at hq
          have hq' := Finset.symmDiff_subset_union hq
          rcases Finset.mem_union.mp hq' with hq1 | hq2
          · rw [Finset.mem_singleton] at hq1
            subst hq1
            by_contra hjJ
            exact hqcoeff (isRootSupportedIn_simpleRootD hn hkJ j hjJ)
          · rcases Finset.mem_image.mp hq2 with ⟨p, hp, rfl⟩
            by_contra hjJ
            have hsupp_p : IsRootSupportedIn J p := by
              intro a ha
              by_contra hpa
              have ha_supp : a ∈ suppD hn x := by
                simp only [suppD, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨p, hp, hpa⟩
              exact ha (hxsub ha_supp)
            exact hqcoeff (isRootSupportedIn_actPosRootD_simpleD hn hkJ hsupp_p j hjJ)
        have hmem' : simpleD hn k * x ∈ parabolicSubgroupD hn J :=
          ih (lengthD (simpleD hn k * x)) hlen' (simpleD hn k * x) rfl hsub'
        have hx_eq : x = simpleD hn k * (simpleD hn k * x) := by
          rw [← mul_assoc, simpleD_mul_self, one_mul]
        rw [hx_eq]
        exact Subgroup.mul_mem _ hsk_mem hmem'

lemma mem_parabolicSubgroupD_suppD {n : ℕ} (hn : 2 ≤ n) (w : PermD n) :
    w ∈ parabolicSubgroupD hn (suppD hn w) :=
  (mem_parabolicSubgroupD_iff_suppD_subset hn (suppD hn w) w).mpr Finset.Subset.rfl

lemma inv_mem_parabolicSubgroupD_suppD {n : ℕ} (hn : 2 ≤ n) (w : PermD n) :
    w⁻¹ ∈ parabolicSubgroupD hn (suppD hn w) :=
  Subgroup.inv_mem _ (mem_parabolicSubgroupD_suppD hn w)

lemma suppD_inv {n : ℕ} (hn : 2 ≤ n) (w : PermD n) : suppD hn w⁻¹ = suppD hn w := by
  apply Finset.Subset.antisymm
  · exact (mem_parabolicSubgroupD_iff_suppD_subset hn (suppD hn w) w⁻¹).mp
      (inv_mem_parabolicSubgroupD_suppD hn w)
  · have := (mem_parabolicSubgroupD_iff_suppD_subset hn (suppD hn w⁻¹) (w⁻¹)⁻¹).mp
      (inv_mem_parabolicSubgroupD_suppD hn w⁻¹)
    simpa using this

lemma suppD_mono_of_weakLED {n : ℕ} (hn : 2 ≤ n) {u w : PermD n} (h : weakLED u w) :
    suppD hn u ⊆ suppD hn w := by
  have hsub := weakLED_iff_subset.mp h
  intro k hk
  simp only [suppD, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with ⟨r, hr, hc⟩
  exact ⟨r, hsub hr, hc⟩

lemma not_isRootSupportedIn_of_mem_rootInvSetD_minCosetRep {n : ℕ} (hn : 2 ≤ n)
    {J : Finset (Fin n)} {v : PermD n} (hv : IsMinCosetRepD hn J v)
    {r : PosRootD n} (hr : r ∈ rootInvSetD v) : ¬ IsRootSupportedIn J r := by
  rcases exists_leftDescent_of_mem_rootInvSetD hn hr with ⟨k, hc, hdesc⟩
  intro hsupp
  have hkJ : k ∉ J := fun hk ↦ hv k hk hdesc
  exact hc (hsupp k hkJ)

lemma disjoint_rootInvSetD_image_parabolic_minCosetRep {n : ℕ} (hn : 2 ≤ n)
    {J : Finset (Fin n)} {u v : PermD n}
    (hu : u ∈ parabolicSubgroupD hn J) (hv : IsMinCosetRepD hn J v) :
    Disjoint (rootInvSetD u) ((rootInvSetD v).image (actPosRootD u)) := by
  rw [Finset.disjoint_left]
  intro r hru hrv
  rcases Finset.mem_image.mp hrv with ⟨q, hqv, rfl⟩
  have hsupp_u : IsRootSupportedIn J (actPosRootD u q) :=
    isRootSupportedIn_of_mem_rootInvSetD_parabolic hn hu _ hru
  have hsupp_q : IsRootSupportedIn J q :=
    (isRootSupportedIn_actPosRootD_of_mem_parabolic hn hu q).mp hsupp_u
  exact not_isRootSupportedIn_of_mem_rootInvSetD_minCosetRep hn hv hqv hsupp_q

lemma disjoint_rootInvSetD_parabolic_minCosetRep {n : ℕ} (hn : 2 ≤ n)
    {J : Finset (Fin n)} {u v : PermD n}
    (hu : u ∈ parabolicSubgroupD hn J) (hv : IsMinCosetRepD hn J v) :
    Disjoint (rootInvSetD u) (rootInvSetD v) := by
  rw [Finset.disjoint_left]
  intro r hru hrv
  exact not_isRootSupportedIn_of_mem_rootInvSetD_minCosetRep hn hv hrv
    (isRootSupportedIn_of_mem_rootInvSetD_parabolic hn hu r hru)

lemma lengthD_mul_parabolic_minCosetRep {n : ℕ} (hn : 2 ≤ n)
    {J : Finset (Fin n)} {u v : PermD n}
    (hu : u ∈ parabolicSubgroupD hn J) (hv : IsMinCosetRepD hn J v) :
    lengthD (u * v) = lengthD u + lengthD v :=
  (lengthD_mul_eq_add_iff u v).mpr
    (disjoint_rootInvSetD_image_parabolic_minCosetRep hn hu hv)

lemma rootInvSetD_mul_parabolic_minCosetRep {n : ℕ} (hn : 2 ≤ n)
    {J : Finset (Fin n)} {u v : PermD n}
    (hu : u ∈ parabolicSubgroupD hn J) (hv : IsMinCosetRepD hn J v) :
    rootInvSetD (u * v) = rootInvSetD u ∪ (rootInvSetD v).image (actPosRootD u) := by
  rw [rootInvSetD_mul, Finset.symmDiff_eq_union
    (disjoint_rootInvSetD_image_parabolic_minCosetRep hn hu hv)]

/-- Existence of parabolic decomposition `x = u * v` with `u ∈ W_J` and `v ∈ ^J W`. -/
theorem exists_parabolic_decomp {n : ℕ} (hn : 2 ≤ n) (J : Finset (Fin n)) (x : PermD n) :
    ∃ u v : PermD n, x = u * v ∧ u ∈ parabolicSubgroupD hn J ∧ IsMinCosetRepD hn J v := by
  suffices ∀ m : ℕ, ∀ y : PermD n, lengthD y = m →
      ∃ u v : PermD n, y = u * v ∧ u ∈ parabolicSubgroupD hn J ∧ IsMinCosetRepD hn J v by
    exact this (lengthD x) x rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro y hlen
    by_cases hmin : IsMinCosetRepD hn J y
    · exact ⟨1, y, (one_mul y).symm, Subgroup.one_mem _, hmin⟩
    · have hex : ∃ j ∈ J, isLeftDescentD hn y j := by
        by_contra hno
        apply hmin
        intro j hj hdesc
        exact hno ⟨j, hj, hdesc⟩
      rcases hex with ⟨j, hjJ, hdesc⟩
      have hlen' : lengthD (simpleD hn j * y) < m := by
        have := lengthD_simpleD_mul_of_isLeftDescentD hn hdesc
        omega
      rcases ih (lengthD (simpleD hn j * y)) hlen' (simpleD hn j * y) rfl with
        ⟨u', v, heq, hu', hv⟩
      refine ⟨simpleD hn j * u', v, ?_,
        Subgroup.mul_mem _ (Subgroup.subset_closure ⟨j, hjJ, rfl⟩) hu', hv⟩
      calc
        y = simpleD hn j * (simpleD hn j * y) := by rw [← mul_assoc, simpleD_mul_self, one_mul]
        _ = simpleD hn j * (u' * v) := by rw [heq]
        _ = (simpleD hn j * u') * v := (mul_assoc _ _ _).symm

/-- Uniqueness of parabolic decomposition `W = W_J · ^J W`. -/
theorem parabolic_decomp_unique {n : ℕ} (hn : 2 ≤ n) {J : Finset (Fin n)}
    {u₁ v₁ u₂ v₂ : PermD n}
    (hu₁ : u₁ ∈ parabolicSubgroupD hn J) (hv₁ : IsMinCosetRepD hn J v₁)
    (hu₂ : u₂ ∈ parabolicSubgroupD hn J) (hv₂ : IsMinCosetRepD hn J v₂)
    (heq : u₁ * v₁ = u₂ * v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  let a : PermD n := u₂⁻¹ * u₁
  have ha : a ∈ parabolicSubgroupD hn J := Subgroup.mul_mem _ (Subgroup.inv_mem _ hu₂) hu₁
  have hv2_eq : v₂ = a * v₁ := by
    calc
      v₂ = u₂⁻¹ * (u₂ * v₂) := by group
      _ = u₂⁻¹ * (u₁ * v₁) := by rw [← heq]
      _ = a * v₁ := by simp [a, mul_assoc]
  have hv1_eq : v₁ = a⁻¹ * v₂ := by
    rw [hv2_eq]
    group
  have hl2 : lengthD v₂ = lengthD a + lengthD v₁ := by
    rw [hv2_eq]
    exact lengthD_mul_parabolic_minCosetRep hn ha hv₁
  have hl1 : lengthD v₁ = lengthD a⁻¹ + lengthD v₂ := by
    rw [hv1_eq]
    exact lengthD_mul_parabolic_minCosetRep hn (Subgroup.inv_mem _ ha) hv₂
  rw [lengthD_inv] at hl1
  have hla : lengthD a = 0 := by omega
  have ha1 : a = 1 := (lengthD_eq_zero_iff a).mp hla
  have hu : u₁ = u₂ := by
    have : u₂⁻¹ * u₁ = 1 := ha1
    calc
      u₁ = u₂ * (u₂⁻¹ * u₁) := by group
      _ = u₂ * 1 := by rw [this]
      _ = u₂ := mul_one u₂
  have hv : v₁ = v₂ := by
    rw [hv2_eq, ha1, one_mul]
  exact ⟨hu, hv⟩

lemma isMinCosetRepD_of_weakLED {n : ℕ} (hn : 2 ≤ n) {J : Finset (Fin n)}
    {z v : PermD n} (hzv : weakLED z v) (hv : IsMinCosetRepD hn J v) :
    IsMinCosetRepD hn J z := by
  have hsub := weakLED_iff_subset.mp hzv
  intro j hj hdesc
  exact hv j hj (hsub hdesc)

/-! ### Section 6: Reduced words, Matsumoto's theorem, and diagram automorphism extension -/

/-- Product of simple reflections along a word of simple indices in `Fin n`. -/
def wordProdD {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n)) : PermD n :=
  (ω.map (simpleD hn)).prod

/-- A word `ω` is reduced iff its length equals the Coxeter length of its product. -/
def IsReducedWordD {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n)) : Prop :=
  lengthD (wordProdD hn ω) = ω.length

@[simp] lemma wordProdD_nil {n : ℕ} (hn : 2 ≤ n) : wordProdD hn [] = 1 := by
  simp [wordProdD]

@[simp] lemma wordProdD_cons {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (ω : List (Fin n)) :
    wordProdD hn (k :: ω) = simpleD hn k * wordProdD hn ω := by
  simp [wordProdD]

lemma wordProdD_append {n : ℕ} (hn : 2 ≤ n) (ω₁ ω₂ : List (Fin n)) :
    wordProdD hn (ω₁ ++ ω₂) = wordProdD hn ω₁ * wordProdD hn ω₂ := by
  simp [wordProdD]

lemma lengthD_wordProdD_le {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n)) :
    lengthD (wordProdD hn ω) ≤ ω.length := by
  induction ω with
  | nil => simp [lengthD_one]
  | cons k ω ih =>
    rw [wordProdD_cons, List.length_cons]
    have h1 := lengthD_mul_le (simpleD hn k) (wordProdD hn ω)
    rw [lengthD_simpleD] at h1
    omega

lemma exists_isReducedWordD {n : ℕ} (hn : 2 ≤ n) (w : PermD n) :
    ∃ ω : List (Fin n), IsReducedWordD hn ω ∧ wordProdD hn ω = w := by
  suffices ∀ m : ℕ, ∀ x : PermD n, lengthD x = m →
      ∃ ω : List (Fin n), IsReducedWordD hn ω ∧ wordProdD hn ω = x by
    exact this (lengthD w) w rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x hlen
    by_cases hm : m = 0
    · have hx1 : x = 1 := (lengthD_eq_zero_iff x).mp (hlen.trans hm)
      subst hx1
      exact ⟨[], by simp [IsReducedWordD, lengthD_one], wordProdD_nil hn⟩
    · have hpos : 0 < (rootInvSetD x).card := by
        change 0 < lengthD x
        omega
      rcases Finset.card_pos.mp hpos with ⟨r, hr⟩
      rcases exists_leftDescent_of_mem_rootInvSetD hn hr with ⟨k, _, hdesc⟩
      have hlen' : lengthD (simpleD hn k * x) + 1 = m := by
        have := lengthD_simpleD_mul_of_isLeftDescentD hn hdesc
        omega
      rcases ih (lengthD (simpleD hn k * x)) (by omega) (simpleD hn k * x) rfl with
        ⟨ω', hred', hprod'⟩
      refine ⟨k :: ω', ?_, ?_⟩
      · unfold IsReducedWordD at hred' ⊢
        rw [hprod'] at hred'
        rw [wordProdD_cons, hprod', ← mul_assoc, simpleD_mul_self, one_mul, List.length_cons]
        omega
      · rw [wordProdD_cons, hprod', ← mul_assoc, simpleD_mul_self, one_mul]

lemma isReducedWordD_tail {n : ℕ} (hn : 2 ≤ n) {k : Fin n} {ω : List (Fin n)}
    (h : IsReducedWordD hn (k :: ω)) :
    IsReducedWordD hn ω ∧ ¬ isLeftDescentD hn (wordProdD hn ω) k ∧
      isLeftDescentD hn (wordProdD hn (k :: ω)) k := by
  unfold IsReducedWordD at h ⊢
  rw [wordProdD_cons, List.length_cons] at h
  have hle : lengthD (wordProdD hn ω) ≤ ω.length := lengthD_wordProdD_le hn ω
  have hnd : ¬ isLeftDescentD hn (wordProdD hn ω) k := by
    intro hd
    have := lengthD_simpleD_mul_of_isLeftDescentD hn hd
    omega
  have hadd := lengthD_simpleD_mul_of_not_isLeftDescentD hn hnd
  have hred : lengthD (wordProdD hn ω) = ω.length := by omega
  have hdesc : isLeftDescentD hn (wordProdD hn (k :: ω)) k := by
    rw [wordProdD_cons, isLeftDescentD_simpleD_mul_self]
    exact hnd
  exact ⟨hred, hnd, hdesc⟩

lemma mem_suppD_of_mem_isReducedWordD {n : ℕ} (hn : 2 ≤ n) {ω : List (Fin n)}
    (hred : IsReducedWordD hn ω) : ∀ k ∈ ω, k ∈ suppD hn (wordProdD hn ω) := by
  induction ω with
  | nil =>
    intro _ hk
    simp at hk
  | cons i ω' ih =>
    rcases isReducedWordD_tail hn hred with ⟨hred', hnd', hdesc⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk'
    · simp only [suppD, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨simpleRootD hn k, hdesc, ?_⟩
      rw [rootCoeffD_simpleRootD]
      simp
    · by_cases hki : k = i
      · subst hki
        simp only [suppD, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨simpleRootD hn k, hdesc, ?_⟩
        rw [rootCoeffD_simpleRootD]
        simp
      · have hksupp' := ih hred' k hk'
        simp only [suppD, Finset.mem_filter, Finset.mem_univ, true_and] at hksupp' ⊢
        rcases hksupp' with ⟨r', hr', hc'⟩
        refine ⟨actPosRootD (simpleD hn i) r', ?_, ?_⟩
        · rw [wordProdD_cons, rootInvSetD_simpleD_mul, Finset.mem_symmDiff]
          right
          refine ⟨Finset.mem_image.mpr ⟨r', hr', rfl⟩, ?_⟩
          rw [Finset.mem_singleton]
          intro heq
          have hr'eq : r' = simpleRootD hn i := by
            have := congr_arg (actPosRootD (simpleD hn i)) heq
            rw [← actPosRootD_mul, simpleD_mul_self, actPosRootD_one,
              actPosRootD_simpleD_self] at this
            exact this
          rw [hr'eq] at hr'
          exact hnd' hr'
        · rw [rootCoeffD_actPosRootD_simpleD_of_ne hn i k hki r']
          exact hc'

lemma wordProdD_mem_parabolic {n : ℕ} (hn : 2 ≤ n) {K : Finset (Fin n)} {ω : List (Fin n)}
    (hω : ∀ k ∈ ω, k ∈ K) : wordProdD hn ω ∈ parabolicSubgroupD hn K := by
  induction ω with
  | nil =>
    rw [wordProdD_nil]
    exact Subgroup.one_mem _
  | cons k ω' ih =>
    rw [wordProdD_cons]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure ⟨k, hω k List.mem_cons_self, rfl⟩)
      (ih fun j hj ↦ hω j (List.mem_cons_of_mem k hj))

lemma two_descent_comm {n : ℕ} (hn : 2 ≤ n) {w : PermD n} {i j : Fin n}
    (hne : i ≠ j) (hnadj : ¬ adjD i j)
    (hi : isLeftDescentD hn w i) (hj : isLeftDescentD hn w j) :
    lengthD (simpleD hn j * simpleD hn i * w) + 2 = lengthD w := by
  have h1 := lengthD_simpleD_mul_of_isLeftDescentD hn hi
  have hj' : isLeftDescentD hn (simpleD hn i * w) j := by
    rw [isLeftDescentD, mem_rootInvSetD, ← heightVec_toVec_lt_zero_iff, toVec_actRootD,
      mul_inv_rev, simpleD_inv, actVec_mul]
    have hfix : actVec (simpleD hn i) (toVec (false, simpleRootD hn j)) =
        toVec (false, simpleRootD hn j) := by
      funext m
      rw [simpleD, actVec_reflD, dotVec_simpleRootD_of_ne_not_adjD hn hne.symm
        (fun h ↦ hnadj (adjD_symm h))]
      ring
    rw [hfix, ← toVec_actRootD, heightVec_toVec_lt_zero_iff]
    exact mem_rootInvSetD.mp hj
  have h2 := lengthD_simpleD_mul_of_isLeftDescentD hn hj'
  rw [← mul_assoc] at h2
  omega

lemma two_descent_braid {n : ℕ} (hn : 2 ≤ n) {w : PermD n} {i j : Fin n}
    (hadj : adjD i j)
    (hi : isLeftDescentD hn w i) (hj : isLeftDescentD hn w j) :
    lengthD (simpleD hn i * simpleD hn j * simpleD hn i * w) + 3 = lengthD w := by
  have h1 := lengthD_simpleD_mul_of_isLeftDescentD hn hi
  have hdot_ij : dotVec (toVec (false, simpleRootD hn i)) (toVec (false, simpleRootD hn j)) = -1 :=
    dotVec_simpleRootD_of_adjD hn hadj
  have hdot_ji : dotVec (toVec (false, simpleRootD hn j)) (toVec (false, simpleRootD hn i)) = -1 := by
    rw [dotVec_comm]; exact hdot_ij
  have hhi : heightVec (actVec w⁻¹ (toVec (false, simpleRootD hn i))) < 0 := by
    rw [← toVec_actRootD, heightVec_toVec_lt_zero_iff]
    exact mem_rootInvSetD.mp hi
  have hhj : heightVec (actVec w⁻¹ (toVec (false, simpleRootD hn j))) < 0 := by
    rw [← toVec_actRootD, heightVec_toVec_lt_zero_iff]
    exact mem_rootInvSetD.mp hj
  have hs_i_j : actVec (simpleD hn i) (toVec (false, simpleRootD hn j)) =
      fun m ↦ toVec (false, simpleRootD hn j) m + toVec (false, simpleRootD hn i) m := by
    funext m
    rw [simpleD, actVec_reflD, hdot_ji]
    ring
  have hs_j_i : actVec (simpleD hn j) (toVec (false, simpleRootD hn i)) =
      fun m ↦ toVec (false, simpleRootD hn i) m + toVec (false, simpleRootD hn j) m := by
    funext m
    rw [simpleD, actVec_reflD, hdot_ij]
    ring
  have hs_ij_i : actVec (simpleD hn i) (actVec (simpleD hn j) (toVec (false, simpleRootD hn i))) =
      toVec (false, simpleRootD hn j) := by
    funext m
    rw [hs_j_i, actVec_add, hs_i_j]
    have hself : actVec (simpleD hn i) (toVec (false, simpleRootD hn i)) m =
        -toVec (false, simpleRootD hn i) m := by
      rw [simpleD, actVec_reflD, dotVec_toVec_self]
      ring
    rw [hself]
    ring
  have hj' : isLeftDescentD hn (simpleD hn i * w) j := by
    rw [isLeftDescentD, mem_rootInvSetD, ← heightVec_toVec_lt_zero_iff, toVec_actRootD,
      mul_inv_rev, simpleD_inv, actVec_mul, hs_i_j]
    have hadd : actVec w⁻¹ (fun m ↦ toVec (false, simpleRootD hn j) m +
        toVec (false, simpleRootD hn i) m) =
        fun m ↦ actVec w⁻¹ (toVec (false, simpleRootD hn j)) m +
          actVec w⁻¹ (toVec (false, simpleRootD hn i)) m :=
      funext (actVec_add w⁻¹ _ _)
    rw [hadd, heightVec_add]
    omega
  have h2 := lengthD_simpleD_mul_of_isLeftDescentD hn hj'
  have hi' : isLeftDescentD hn (simpleD hn j * (simpleD hn i * w)) i := by
    rw [isLeftDescentD, mem_rootInvSetD, ← heightVec_toVec_lt_zero_iff, toVec_actRootD,
      mul_inv_rev, mul_inv_rev, simpleD_inv, simpleD_inv, actVec_mul, actVec_mul, hs_ij_i]
    exact hhj
  have h3 := lengthD_simpleD_mul_of_isLeftDescentD hn hi'
  simp only [mul_assoc]
  omega

/-- Elementary braid move on words in `Fin n`: swapping adjacent commuting generators
or applying a length-3 braid relation between adjacent vertices of `Γ(D_n)`. -/
inductive BraidStepD {n : ℕ} : List (Fin n) → List (Fin n) → Prop
  | comm (pre suf : List (Fin n)) (i j : Fin n) (hne : i ≠ j) (hnadj : ¬ adjD i j) :
      BraidStepD (pre ++ [i, j] ++ suf) (pre ++ [j, i] ++ suf)
  | braid (pre suf : List (Fin n)) (i j : Fin n) (hadj : adjD i j) :
      BraidStepD (pre ++ [i, j, i] ++ suf) (pre ++ [j, i, j] ++ suf)

lemma braidStepD_cons {n : ℕ} (a : Fin n) {ω₁ ω₂ : List (Fin n)}
    (h : BraidStepD ω₁ ω₂) : BraidStepD (a :: ω₁) (a :: ω₂) := by
  cases h with
  | comm pre suf i j hne hnadj =>
    simpa only [List.cons_append] using BraidStepD.comm (a :: pre) suf i j hne hnadj
  | braid pre suf i j hadj =>
    simpa only [List.cons_append] using BraidStepD.braid (a :: pre) suf i j hadj

lemma eqvGen_braidStepD_cons {n : ℕ} (a : Fin n) {ω₁ ω₂ : List (Fin n)}
    (h : Relation.EqvGen BraidStepD ω₁ ω₂) :
    Relation.EqvGen BraidStepD (a :: ω₁) (a :: ω₂) := by
  induction h with
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (braidStepD_cons a hr)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma braidStepD_mem_iff {n : ℕ} {ω₁ ω₂ : List (Fin n)}
    (h : BraidStepD ω₁ ω₂) (k : Fin n) : k ∈ ω₁ ↔ k ∈ ω₂ := by
  cases h with
  | comm pre suf i j _ _ =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  | braid pre suf i j _ =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto

lemma eqvGen_braidStepD_mem_iff {n : ℕ} {ω₁ ω₂ : List (Fin n)}
    (h : Relation.EqvGen BraidStepD ω₁ ω₂) (k : Fin n) : k ∈ ω₁ ↔ k ∈ ω₂ := by
  induction h with
  | rel _ _ hr => exact braidStepD_mem_iff hr k
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Matsumoto's Word Property for `W(D_n)`: any two reduced words with the same product
are connected by elementary commutation and braid moves. -/
theorem matsumotoD {n : ℕ} (hn : 2 ≤ n) {ω₁ ω₂ : List (Fin n)}
    (h₁ : IsReducedWordD hn ω₁) (h₂ : IsReducedWordD hn ω₂)
    (heq : wordProdD hn ω₁ = wordProdD hn ω₂) :
    Relation.EqvGen BraidStepD ω₁ ω₂ := by
  suffices ∀ m : ℕ, ∀ u v : List (Fin n),
      lengthD (wordProdD hn u) = m → IsReducedWordD hn u → IsReducedWordD hn v →
      wordProdD hn u = wordProdD hn v → Relation.EqvGen BraidStepD u v by
    exact this (lengthD (wordProdD hn ω₁)) ω₁ ω₂ rfl h₁ h₂ heq
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u v hlen hu hv huv
    cases u with
    | nil =>
      have hvlen : v.length = 0 := by
        unfold IsReducedWordD at hv
        rw [← huv, wordProdD_nil, lengthD_one] at hv
        exact hv.symm
      cases v with
      | nil => exact Relation.EqvGen.refl []
      | cons _ _ => simp at hvlen
    | cons i t₁ =>
      cases v with
      | nil =>
        have hulen : (i :: t₁).length = 0 := by
          unfold IsReducedWordD at hu
          rw [huv, wordProdD_nil, lengthD_one] at hu
          exact hu.symm
        simp at hulen
      | cons j t₂ =>
        set w := wordProdD hn (i :: t₁) with hw
        rcases isReducedWordD_tail hn hu with ⟨ht1_red, _, hi_desc⟩
        rcases isReducedWordD_tail hn hv with ⟨ht2_red, _, hj_desc⟩
        rw [← hw] at hi_desc
        rw [← huv] at hj_desc
        have ht1_prod : wordProdD hn t₁ = simpleD hn i * w := by
          rw [hw, wordProdD_cons, ← mul_assoc, simpleD_mul_self, one_mul]
        have ht2_prod : wordProdD hn t₂ = simpleD hn j * w := by
          rw [huv, wordProdD_cons, ← mul_assoc, simpleD_mul_self, one_mul]
        have hm1 : lengthD (wordProdD hn t₁) < m := by
          rw [ht1_prod]
          have := lengthD_simpleD_mul_of_isLeftDescentD hn hi_desc
          omega
        by_cases hij : i = j
        · subst hij
          have heq_t : wordProdD hn t₁ = wordProdD hn t₂ := ht1_prod.trans ht2_prod.symm
          exact eqvGen_braidStepD_cons i (ih _ hm1 t₁ t₂ rfl ht1_red ht2_red heq_t)
        · by_cases hadj : adjD i j
          · let w' := simpleD hn i * simpleD hn j * simpleD hn i * w
            have hw'_len : lengthD w' + 3 = m := by
              have := two_descent_braid hn hadj hi_desc hj_desc
              dsimp only [w']
              omega
            rcases exists_isReducedWordD hn w' with ⟨η, hη_red, hη_prod⟩
            have h1_prod : wordProdD hn (j :: i :: η) = wordProdD hn t₁ := by
              rw [wordProdD_cons, wordProdD_cons, hη_prod, ht1_prod]
              calc
                simpleD hn j * (simpleD hn i * (simpleD hn i * simpleD hn j * simpleD hn i * w))
                  = simpleD hn j * ((simpleD hn i * simpleD hn i) *
                      (simpleD hn j * (simpleD hn i * w))) := by simp only [mul_assoc]
                _ = (simpleD hn j * simpleD hn j) * (simpleD hn i * w) := by
                      rw [simpleD_mul_self, one_mul, ← mul_assoc]
                _ = simpleD hn i * w := by rw [simpleD_mul_self, one_mul]
            have h1_red : IsReducedWordD hn (j :: i :: η) := by
              unfold IsReducedWordD at hη_red ⊢
              rw [h1_prod, ht1_prod, List.length_cons, List.length_cons]
              have := lengthD_simpleD_mul_of_isLeftDescentD hn hi_desc
              rw [hη_prod] at hη_red
              omega
            have h2_prod : wordProdD hn (i :: j :: η) = wordProdD hn t₂ := by
              rw [wordProdD_cons, wordProdD_cons, hη_prod, ht2_prod]
              have hbr := simpleD_braid_of_adjD hn hadj
              calc
                simpleD hn i * (simpleD hn j * (simpleD hn i * simpleD hn j * simpleD hn i * w))
                  = (simpleD hn i * simpleD hn j * simpleD hn i) *
                      (simpleD hn j * simpleD hn i * w) := by simp only [mul_assoc]
                _ = (simpleD hn j * simpleD hn i * simpleD hn j) *
                      (simpleD hn j * simpleD hn i * w) := by rw [hbr]
                _ = simpleD hn j * (simpleD hn i * ((simpleD hn j * simpleD hn j) *
                      (simpleD hn i * w))) := by simp only [mul_assoc]
                _ = simpleD hn j * ((simpleD hn i * simpleD hn i) * w) := by
                      rw [simpleD_mul_self, one_mul]
                      simp only [mul_assoc]
                _ = simpleD hn j * w := by rw [simpleD_mul_self, one_mul]
            have h2_red : IsReducedWordD hn (i :: j :: η) := by
              unfold IsReducedWordD at hη_red ⊢
              rw [h2_prod, ht2_prod, List.length_cons, List.length_cons]
              have := lengthD_simpleD_mul_of_isLeftDescentD hn hj_desc
              rw [hη_prod] at hη_red
              omega
            have hstep1 : Relation.EqvGen BraidStepD (i :: t₁) (i :: j :: i :: η) :=
              eqvGen_braidStepD_cons i
                (ih _ hm1 t₁ (j :: i :: η) rfl ht1_red h1_red h1_prod.symm)
            have hstep2 : Relation.EqvGen BraidStepD (i :: j :: i :: η) (j :: i :: j :: η) :=
              Relation.EqvGen.rel _ _ (BraidStepD.braid [] η i j hadj)
            have hm2 : lengthD (wordProdD hn (i :: j :: η)) < m := by
              rw [h2_prod, ht2_prod]
              have := lengthD_simpleD_mul_of_isLeftDescentD hn hj_desc
              omega
            have hstep3 : Relation.EqvGen BraidStepD (j :: i :: j :: η) (j :: t₂) :=
              eqvGen_braidStepD_cons j
                (ih _ hm2 (i :: j :: η) t₂ rfl h2_red ht2_red h2_prod)
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hstep1 hstep2) hstep3
          · let w' := simpleD hn j * simpleD hn i * w
            have hw'_len : lengthD w' + 2 = m := by
              have := two_descent_comm hn hij hadj hi_desc hj_desc
              dsimp only [w']
              omega
            rcases exists_isReducedWordD hn w' with ⟨η, hη_red, hη_prod⟩
            have h1_prod : wordProdD hn (j :: η) = wordProdD hn t₁ := by
              rw [wordProdD_cons, hη_prod, ht1_prod]
              simp only [w', ← mul_assoc, simpleD_mul_self, one_mul]
            have h1_red : IsReducedWordD hn (j :: η) := by
              unfold IsReducedWordD at hη_red ⊢
              rw [h1_prod, ht1_prod, List.length_cons]
              have := lengthD_simpleD_mul_of_isLeftDescentD hn hi_desc
              rw [hη_prod] at hη_red
              omega
            have h2_prod : wordProdD hn (i :: η) = wordProdD hn t₂ := by
              rw [wordProdD_cons, hη_prod, ht2_prod]
              have hcomm := simpleD_mul_comm_of_not_adjD hn hij hadj
              calc
                simpleD hn i * (simpleD hn j * simpleD hn i * w)
                  = (simpleD hn i * simpleD hn j) * (simpleD hn i * w) := by simp [mul_assoc]
                _ = (simpleD hn j * simpleD hn i) * (simpleD hn i * w) := by rw [hcomm]
                _ = simpleD hn j * ((simpleD hn i * simpleD hn i) * w) := by simp [mul_assoc]
                _ = simpleD hn j * w := by rw [simpleD_mul_self, one_mul]
            have h2_red : IsReducedWordD hn (i :: η) := by
              unfold IsReducedWordD at hη_red ⊢
              rw [h2_prod, ht2_prod, List.length_cons]
              have := lengthD_simpleD_mul_of_isLeftDescentD hn hj_desc
              rw [hη_prod] at hη_red
              omega
            have hstep1 : Relation.EqvGen BraidStepD (i :: t₁) (i :: j :: η) :=
              eqvGen_braidStepD_cons i
                (ih _ hm1 t₁ (j :: η) rfl ht1_red h1_red h1_prod.symm)
            have hstep2 : Relation.EqvGen BraidStepD (i :: j :: η) (j :: i :: η) :=
              Relation.EqvGen.rel _ _ (BraidStepD.comm [] η i j hij hadj)
            have hm2 : lengthD (wordProdD hn (i :: η)) < m := by
              rw [h2_prod, ht2_prod]
              have := lengthD_simpleD_mul_of_isLeftDescentD hn hj_desc
              omega
            have hstep3 : Relation.EqvGen BraidStepD (j :: i :: η) (j :: t₂) :=
              eqvGen_braidStepD_cons j
                (ih _ hm2 (i :: η) t₂ rfl h2_red ht2_red h2_prod)
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hstep1 hstep2) hstep3

/-- Coxeter graph automorphism of the induced Dynkin subgraph `Γ_{D_n}[K]`. -/
def IsSupportDiagramAutD {n : ℕ} (K : Finset (Fin n)) (τ : K ≃ K) : Prop :=
  ∀ i j : K, adjD (τ i).1 (τ j).1 ↔ adjD i.1 j.1

lemma isSupportDiagramAutD_symm {n : ℕ} {K : Finset (Fin n)} {τ : K ≃ K}
    (hτ : IsSupportDiagramAutD K τ) : IsSupportDiagramAutD K τ.symm := by
  intro i j
  have h := hτ (τ.symm i) (τ.symm j)
  simpa using h.symm

/-- Extension of `τ : K ≃ K` to a total function `Fin n → Fin n` fixing indices outside `K`. -/
def extAutIdx {n : ℕ} (K : Finset (Fin n)) (τ : K ≃ K) (k : Fin n) : Fin n :=
  if hk : k ∈ K then (τ ⟨k, hk⟩).1 else k

lemma extAutIdx_mem {n : ℕ} {K : Finset (Fin n)} (τ : K ≃ K) {k : Fin n} (hk : k ∈ K) :
    extAutIdx K τ k ∈ K := by
  unfold extAutIdx
  rw [dite_eq_left hk]
  exact (τ ⟨k, hk⟩).2

lemma extAutIdx_symm_apply {n : ℕ} {K : Finset (Fin n)} (τ : K ≃ K) {k : Fin n} (hk : k ∈ K) :
    extAutIdx K τ.symm (extAutIdx K τ k) = k := by
  unfold extAutIdx
  rw [dite_eq_left hk]
  have hmem : (τ ⟨k, hk⟩).1 ∈ K := (τ ⟨k, hk⟩).2
  rw [dite_eq_left hmem]
  have : τ.symm ⟨(τ ⟨k, hk⟩).1, hmem⟩ = ⟨k, hk⟩ := τ.symm_apply_apply ⟨k, hk⟩
  exact congr_arg Subtype.val this

lemma extAutIdx_ne {n : ℕ} {K : Finset (Fin n)} (τ : K ≃ K) {i j : Fin n}
    (hi : i ∈ K) (hj : j ∈ K) (hne : i ≠ j) : extAutIdx K τ i ≠ extAutIdx K τ j := by
  intro heq
  unfold extAutIdx at heq
  rw [dite_eq_left hi, dite_eq_left hj] at heq
  have hsub : τ ⟨i, hi⟩ = τ ⟨j, hj⟩ := Subtype.ext heq
  have := τ.injective hsub
  exact hne (congr_arg Subtype.val this)

lemma extAutIdx_adjD {n : ℕ} {K : Finset (Fin n)} {τ : K ≃ K}
    (hτ : IsSupportDiagramAutD K τ) {i j : Fin n} (hi : i ∈ K) (hj : j ∈ K) :
    adjD (extAutIdx K τ i) (extAutIdx K τ j) ↔ adjD i j := by
  unfold extAutIdx
  rw [dite_eq_left hi, dite_eq_left hj]
  exact hτ ⟨i, hi⟩ ⟨j, hj⟩

lemma wordProdD_map_eq_of_braidStepD {n : ℕ} (hn : 2 ≤ n) {K : Finset (Fin n)}
    {τ : K ≃ K} (hτ : IsSupportDiagramAutD K τ) {ω₁ ω₂ : List (Fin n)}
    (hstep : BraidStepD ω₁ ω₂) (hmem : ∀ k ∈ ω₁, k ∈ K) :
    wordProdD hn (ω₁.map (extAutIdx K τ)) = wordProdD hn (ω₂.map (extAutIdx K τ)) := by
  cases hstep with
  | comm pre suf i j hne hnadj =>
    have hi : i ∈ K := hmem i (by simp)
    have hj : j ∈ K := hmem j (by simp)
    have hne' : extAutIdx K τ i ≠ extAutIdx K τ j := extAutIdx_ne τ hi hj hne
    have hnadj' : ¬ adjD (extAutIdx K τ i) (extAutIdx K τ j) := by
      rwa [extAutIdx_adjD hτ hi hj]
    simp only [List.map_append, List.map_cons, List.map_nil, wordProdD_append, wordProdD_cons,
      wordProdD_nil, mul_one]
    rw [simpleD_mul_comm_of_not_adjD hn hne' hnadj']
  | braid pre suf i j hadj =>
    have hi : i ∈ K := hmem i (by simp)
    have hj : j ∈ K := hmem j (by simp)
    have hadj' : adjD (extAutIdx K τ i) (extAutIdx K τ j) :=
      (extAutIdx_adjD hτ hi hj).mpr hadj
    simp only [List.map_append, List.map_cons, List.map_nil, wordProdD_append, wordProdD_cons,
      wordProdD_nil, mul_one]
    have hbr := simpleD_braid_of_adjD hn hadj'
    simp only [mul_assoc] at hbr
    rw [hbr]

lemma wordProdD_map_eq_of_eqvGen {n : ℕ} (hn : 2 ≤ n) {K : Finset (Fin n)}
    {τ : K ≃ K} (hτ : IsSupportDiagramAutD K τ) {ω₁ ω₂ : List (Fin n)}
    (heqv : Relation.EqvGen BraidStepD ω₁ ω₂) (hmem : ∀ k ∈ ω₁, k ∈ K) :
    wordProdD hn (ω₁.map (extAutIdx K τ)) = wordProdD hn (ω₂.map (extAutIdx K τ)) := by
  induction heqv with
  | rel _ _ hstep => exact wordProdD_map_eq_of_braidStepD hn hτ hstep hmem
  | refl _ => rfl
  | symm a _ heq ih =>
    have hmem2 : ∀ k ∈ a, k ∈ K := fun k hk ↦ hmem k ((eqvGen_braidStepD_mem_iff heq k).mp hk)
    exact (ih hmem2).symm
  | trans _ b _ h1 _ ih1 ih2 =>
    have hmem2 : ∀ k ∈ b, k ∈ K := fun k hk ↦ hmem k ((eqvGen_braidStepD_mem_iff h1 k).mpr hk)
    exact (ih1 hmem).trans (ih2 hmem2)

/-- Underlying action of a support-diagram automorphism `τ` on `PermD n` via reduced words. -/
noncomputable def mapParabolicFun {n : ℕ} (hn : 2 ≤ n) (K : Finset (Fin n)) (τ : K ≃ K)
    (w : PermD n) : PermD n :=
  wordProdD hn ((Classical.choose (exists_isReducedWordD hn w)).map (extAutIdx K τ))

lemma mapParabolicFun_eq_of_isReducedWordD {n : ℕ} (hn : 2 ≤ n) {K : Finset (Fin n)}
    {τ : K ≃ K} (hτ : IsSupportDiagramAutD K τ) {w : PermD n}
    (hw : w ∈ parabolicSubgroupD hn K) {ω : List (Fin n)}
    (hred : IsReducedWordD hn ω) (hprod : wordProdD hn ω = w) :
    mapParabolicFun hn K τ w = wordProdD hn (ω.map (extAutIdx K τ)) := by
  unfold mapParabolicFun
  set ω₀ := Classical.choose (exists_isReducedWordD hn w)
  have hspec := Classical.choose_spec (exists_isReducedWordD hn w)
  have heqv : Relation.EqvGen BraidStepD ω₀ ω :=
    matsumotoD hn hspec.1 hred (hspec.2.trans hprod.symm)
  have hmem : ∀ k ∈ ω₀, k ∈ K := by
    intro k hk
    have hsupp := mem_suppD_of_mem_isReducedWordD hn hspec.1 k hk
    rw [hspec.2] at hsupp
    exact (mem_parabolicSubgroupD_iff_suppD_subset hn K w).mp hw hsupp
  exact wordProdD_map_eq_of_eqvGen hn hτ heqv hmem

lemma mapParabolicFun_mem {n : ℕ} (hn : 2 ≤ n) (K : Finset (Fin n)) (τ : K ≃ K)
    (w : PermD n) (hw : w ∈ parabolicSubgroupD hn K) :
    mapParabolicFun hn K τ w ∈ parabolicSubgroupD hn K := by
  unfold mapParabolicFun
  set ω₀ := Classical.choose (exists_isReducedWordD hn w)
  have hspec := Classical.choose_spec (exists_isReducedWordD hn w)
  apply wordProdD_mem_parabolic hn
  intro k hk
  rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
  have hjK : j ∈ K := by
    have hsupp := mem_suppD_of_mem_isReducedWordD hn hspec.1 j hj
    rw [hspec.2] at hsupp
    exact (mem_parabolicSubgroupD_iff_suppD_subset hn K w).mp hw hsupp
  exact extAutIdx_mem τ hjK

lemma mapParabolicFun_one {n : ℕ} (hn : 2 ≤ n) (K : Finset (Fin n)) {τ : K ≃ K}
    (hτ : IsSupportDiagramAutD K τ) : mapParabolicFun hn K τ 1 = 1 := by
  have h := mapParabolicFun_eq_of_isReducedWordD hn hτ (Subgroup.one_mem _)
    (ω := []) (by simp [IsReducedWordD, lengthD_one]) (wordProdD_nil hn)
  simpa using h

lemma mapParabolicFun_simpleD_mul {n : ℕ} (hn : 2 ≤ n) {K : Finset (Fin n)}
    {τ : K ≃ K} (hτ : IsSupportDiagramAutD K τ) {k : Fin n} (hk : k ∈ K)
    {w : PermD n} (hw : w ∈ parabolicSubgroupD hn K) :
    mapParabolicFun hn K τ (simpleD hn k * w) =
      simpleD hn (extAutIdx K τ k) * mapParabolicFun hn K τ w := by
  have hstep_not_desc : ∀ x : PermD n, x ∈ parabolicSubgroupD hn K → ¬ isLeftDescentD hn x k →
      mapParabolicFun hn K τ (simpleD hn k * x) =
        simpleD hn (extAutIdx K τ k) * mapParabolicFun hn K τ x := by
    intro x hx hnd
    rcases exists_isReducedWordD hn x with ⟨ω, hred, hprod⟩
    have hkx_mem : simpleD hn k * x ∈ parabolicSubgroupD hn K :=
      Subgroup.mul_mem _ (Subgroup.subset_closure ⟨k, hk, rfl⟩) hx
    have hred_cons : IsReducedWordD hn (k :: ω) := by
      unfold IsReducedWordD at hred ⊢
      rw [wordProdD_cons, hprod, List.length_cons,
        lengthD_simpleD_mul_of_not_isLeftDescentD hn hnd, ← hprod, hred]
    have hprod_cons : wordProdD hn (k :: ω) = simpleD hn k * x := by
      rw [wordProdD_cons, hprod]
    rw [mapParabolicFun_eq_of_isReducedWordD hn hτ hkx_mem hred_cons hprod_cons,
      mapParabolicFun_eq_of_isReducedWordD hn hτ hx hred hprod, List.map_cons, wordProdD_cons]
  by_cases hdesc : isLeftDescentD hn w k
  · let w' := simpleD hn k * w
    have hw' : w' ∈ parabolicSubgroupD hn K :=
      Subgroup.mul_mem _ (Subgroup.subset_closure ⟨k, hk, rfl⟩) hw
    have hnd' : ¬ isLeftDescentD hn w' k := by
      rw [isLeftDescentD_simpleD_mul_self]
      exact not_not.mpr hdesc
    have heq := hstep_not_desc w' hw' hnd'
    have hmul : simpleD hn k * w' = w := by
      simp [w', ← mul_assoc, simpleD_mul_self]
    rw [hmul] at heq
    rw [heq, ← mul_assoc, simpleD_mul_self, one_mul]
  · exact hstep_not_desc w hw hdesc

lemma mapParabolicFun_wordProdD_mul {n : ℕ} (hn : 2 ≤ n) {K : Finset (Fin n)}
    {τ : K ≃ K} (hτ : IsSupportDiagramAutD K τ) {ω : List (Fin n)}
    (hω : ∀ k ∈ ω, k ∈ K) {w : PermD n} (hw : w ∈ parabolicSubgroupD hn K) :
    mapParabolicFun hn K τ (wordProdD hn ω * w) =
      wordProdD hn (ω.map (extAutIdx K τ)) * mapParabolicFun hn K τ w := by
  induction ω with
  | nil =>
    simp
  | cons k ω' ih =>
    have hk : k ∈ K := hω k List.mem_cons_self
    have hω' : ∀ j ∈ ω', j ∈ K := fun j hj ↦ hω j (List.mem_cons_of_mem k hj)
    have hmem' : wordProdD hn ω' * w ∈ parabolicSubgroupD hn K :=
      Subgroup.mul_mem _ (wordProdD_mem_parabolic hn hω') hw
    rw [wordProdD_cons, mul_assoc, mapParabolicFun_simpleD_mul hn hτ hk hmem',
      ih hω', List.map_cons, wordProdD_cons, mul_assoc]

lemma mapParabolicFun_mul {n : ℕ} (hn : 2 ≤ n) {K : Finset (Fin n)}
    {τ : K ≃ K} (hτ : IsSupportDiagramAutD K τ) {u v : PermD n}
    (hu : u ∈ parabolicSubgroupD hn K) (hv : v ∈ parabolicSubgroupD hn K) :
    mapParabolicFun hn K τ (u * v) = mapParabolicFun hn K τ u * mapParabolicFun hn K τ v := by
  rcases exists_isReducedWordD hn u with ⟨ω, hred, hprod⟩
  have hω : ∀ k ∈ ω, k ∈ K := by
    intro k hk
    have hsupp := mem_suppD_of_mem_isReducedWordD hn hred k hk
    rw [hprod] at hsupp
    exact (mem_parabolicSubgroupD_iff_suppD_subset hn K u).mp hu hsupp
  rw [mapParabolicFun_eq_of_isReducedWordD hn hτ hu hred hprod, ← hprod,
    mapParabolicFun_wordProdD_mul hn hτ hω hv]

lemma mapParabolicFun_symm_comp {n : ℕ} (hn : 2 ≤ n) (K : Finset (Fin n))
    (τ : K ≃ K) (hτ : IsSupportDiagramAutD K τ) (w : PermD n)
    (hw : w ∈ parabolicSubgroupD hn K) :
    mapParabolicFun hn K τ.symm (mapParabolicFun hn K τ w) = w := by
  rcases exists_isReducedWordD hn w with ⟨ω, hred, hprod⟩
  have hω : ∀ k ∈ ω, k ∈ K := by
    intro k hk
    have hsupp := mem_suppD_of_mem_isReducedWordD hn hred k hk
    rw [hprod] at hsupp
    exact (mem_parabolicSubgroupD_iff_suppD_subset hn K w).mp hw hsupp
  rw [mapParabolicFun_eq_of_isReducedWordD hn hτ hw hred hprod]
  have hω_img : ∀ k ∈ ω.map (extAutIdx K τ), k ∈ K := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
    exact extAutIdx_mem τ (hω j hj)
  have h := mapParabolicFun_wordProdD_mul hn (isSupportDiagramAutD_symm hτ) hω_img
    (Subgroup.one_mem _)
  rw [mul_one, mapParabolicFun_one hn K (isSupportDiagramAutD_symm hτ), mul_one] at h
  rw [h, List.map_map]
  have hmap_id : ω.map (extAutIdx K τ.symm ∘ extAutIdx K τ) = ω := by
    calc
      ω.map (extAutIdx K τ.symm ∘ extAutIdx K τ) = ω.map id :=
        List.map_congr_left fun k hk ↦ extAutIdx_symm_apply τ (hω k hk)
      _ = ω := List.map_id ω
  rw [hmap_id, hprod]

/-- Extension of an induced Dynkin-subgraph automorphism `τ : K ≃ K` to a length-preserving
group automorphism of the standard parabolic subgroup `W_K`. -/
noncomputable def extendDiagramAutD {n : ℕ} (hn : 2 ≤ n) (K : Finset (Fin n))
    (τ : K ≃ K) (hτ : IsSupportDiagramAutD K τ) :
    parabolicSubgroupD hn K ≃* parabolicSubgroupD hn K where
  toFun x := ⟨mapParabolicFun hn K τ x.1, mapParabolicFun_mem hn K τ x.1 x.2⟩
  invFun x := ⟨mapParabolicFun hn K τ.symm x.1, mapParabolicFun_mem hn K τ.symm x.1 x.2⟩
  left_inv x := Subtype.ext (mapParabolicFun_symm_comp hn K τ hτ x.1 x.2)
  right_inv x := Subtype.ext (by
    have h := mapParabolicFun_symm_comp hn K τ.symm (isSupportDiagramAutD_symm hτ) x.1 x.2
    simpa using h)
  map_mul' x y := Subtype.ext (mapParabolicFun_mul hn hτ x.2 y.2)

lemma lengthD_mapParabolicFun_le {n : ℕ} (hn : 2 ≤ n) (K : Finset (Fin n)) (τ : K ≃ K)
    (w : PermD n) : lengthD (mapParabolicFun hn K τ w) ≤ lengthD w := by
  unfold mapParabolicFun
  set ω₀ := Classical.choose (exists_isReducedWordD hn w)
  have hspec := Classical.choose_spec (exists_isReducedWordD hn w)
  calc
    lengthD (wordProdD hn (ω₀.map (extAutIdx K τ)))
      ≤ (ω₀.map (extAutIdx K τ)).length := lengthD_wordProdD_le hn _
    _ = ω₀.length := List.length_map _
    _ = lengthD (wordProdD hn ω₀) := hspec.1.symm
    _ = lengthD w := by rw [hspec.2]

lemma lengthD_extendDiagramAutD {n : ℕ} (hn : 2 ≤ n) (K : Finset (Fin n))
    (τ : K ≃ K) (hτ : IsSupportDiagramAutD K τ) (x : parabolicSubgroupD hn K) :
    lengthD (extendDiagramAutD hn K τ hτ x).1 = lengthD x.1 := by
  apply le_antisymm
  · exact lengthD_mapParabolicFun_le hn K τ x.1
  · have h1 := lengthD_mapParabolicFun_le hn K τ.symm (extendDiagramAutD hn K τ hτ x).1
    have hback : mapParabolicFun hn K τ.symm (extendDiagramAutD hn K τ hτ x).1 = x.1 :=
      mapParabolicFun_symm_comp hn K τ hτ x.1 x.2
    rwa [hback] at h1

lemma weakLED_extendDiagramAutD_iff {n : ℕ} (hn : 2 ≤ n) (K : Finset (Fin n))
    (τ : K ≃ K) (hτ : IsSupportDiagramAutD K τ) (x y : parabolicSubgroupD hn K) :
    weakLED (extendDiagramAutD hn K τ hτ x).1 (extendDiagramAutD hn K τ hτ y).1 ↔
      weakLED x.1 y.1 := by
  let Φ := extendDiagramAutD hn K τ hτ
  have hmul : (Φ x).1⁻¹ * (Φ y).1 = (Φ (x⁻¹ * y)).1 := by
    have h1 : Φ (x⁻¹ * y) = (Φ x)⁻¹ * Φ y := by rw [map_mul, map_inv]
    exact (congr_arg Subtype.val h1).symm
  unfold weakLED
  change lengthD (Φ x).1 + lengthD ((Φ x).1⁻¹ * (Φ y).1) = lengthD (Φ y).1 ↔ _
  rw [hmul, lengthD_extendDiagramAutD, lengthD_extendDiagramAutD, lengthD_extendDiagramAutD]
  rfl

/-! ### Section 7: Base case, stabilization lemma, product bijection, and main theorem -/

/-- Base case: `w` is a support-diagram-twisted involution, i.e., some `τ ∈ Aut(Γ(supp(w)))`
extends via `extendDiagramAutD` to a length-preserving automorphism of `W_{supp(w)}`
mapping `w⁻¹` to `w`. -/
def IsDiagramTwistedInvolutionD {n : ℕ} (hn : 2 ≤ n) (w : PermD n) : Prop :=
  ∃ (τ : suppD hn w ≃ suppD hn w) (hτ : IsSupportDiagramAutD (suppD hn w) τ),
    (extendDiagramAutD hn (suppD hn w) τ hτ
      ⟨w⁻¹, inv_mem_parabolicSubgroupD_suppD hn w⟩).1 = w

/-- Support-diagram-twisted involutions have self-dual, hence rank-symmetric, lower intervals. -/
theorem isRankSymmetricD_of_isDiagramTwistedInvolutionD {n : ℕ} (hn : 2 ≤ n) {w : PermD n}
    (htw : IsDiagramTwistedInvolutionD hn w) : IsRankSymmetricD w := by
  rcases htw with ⟨τ, hτ, hfix⟩
  let K := suppD hn w
  let Φ := extendDiagramAutD hn K τ hτ
  have hw_mem : w ∈ parabolicSubgroupD hn K := mem_parabolicSubgroupD_suppD hn w
  have hwinv_mem : w⁻¹ ∈ parabolicSubgroupD hn K := inv_mem_parabolicSubgroupD_suppD hn w
  have hΦ_winv : Φ ⟨w⁻¹, hwinv_mem⟩ = ⟨w, hw_mem⟩ := Subtype.ext hfix
  intro k hk
  have hinv_card : (intervalRankD w (lengthD w - k)).card = (intervalRankD w⁻¹ k).card := by
    have h1 := card_intervalRankD_inv w (lengthD w - k) (Nat.sub_le _ _)
    have hsub : lengthD w - (lengthD w - k) = k := by omega
    rwa [hsub] at h1
  rw [hinv_card]
  have hmem_of_le_w : ∀ x : PermD n, weakLED x w → x ∈ parabolicSubgroupD hn K := fun x hx ↦
    (mem_parabolicSubgroupD_iff_suppD_subset hn K x).mpr (suppD_mono_of_weakLED hn hx)
  have hmem_of_le_winv : ∀ x : PermD n, weakLED x w⁻¹ → x ∈ parabolicSubgroupD hn K := by
    intro x hx
    have hsub : suppD hn x ⊆ suppD hn w⁻¹ := suppD_mono_of_weakLED hn hx
    rw [suppD_inv hn w] at hsub
    exact (mem_parabolicSubgroupD_iff_suppD_subset hn K x).mpr hsub
  refine Finset.card_bij'
    (fun x hx ↦ (Φ.symm ⟨x, hmem_of_le_w x (Finset.mem_filter.mp hx).2.1⟩).1)
    (fun y hy ↦ (Φ ⟨y, hmem_of_le_winv y (Finset.mem_filter.mp hy).2.1⟩).1)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [intervalRankD, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    let x' : parabolicSubgroupD hn K := ⟨x, hmem_of_le_w x hx.1⟩
    have hle : weakLED (Φ.symm x').1 w⁻¹ := by
      have h1 := (weakLED_extendDiagramAutD_iff hn K τ hτ (Φ.symm x') ⟨w⁻¹, hwinv_mem⟩).mp
      rw [MulEquiv.apply_symm_apply, hΦ_winv] at h1
      exact h1 hx.1
    have hlen : lengthD (Φ.symm x').1 = k := by
      have h1 := lengthD_extendDiagramAutD hn K τ hτ (Φ.symm x')
      rw [MulEquiv.apply_symm_apply] at h1
      rw [← h1, hx.2]
    exact ⟨hle, hlen⟩
  · intro y hy
    simp only [intervalRankD, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    let y' : parabolicSubgroupD hn K := ⟨y, hmem_of_le_winv y hy.1⟩
    have hle : weakLED (Φ y').1 w := by
      have h1 := (weakLED_extendDiagramAutD_iff hn K τ hτ y' ⟨w⁻¹, hwinv_mem⟩).mpr hy.1
      rwa [hΦ_winv] at h1
    have hlen : lengthD (Φ y').1 = k := by
      rw [lengthD_extendDiagramAutD, hy.2]
    exact ⟨hle, hlen⟩
  · intro x hx
    exact congr_arg Subtype.val
      (MulEquiv.apply_symm_apply Φ ⟨x, hmem_of_le_w x (Finset.mem_filter.mp hx).2.1⟩)
  · intro y hy
    exact congr_arg Subtype.val
      (MulEquiv.symm_apply_apply Φ ⟨y, hmem_of_le_winv y (Finset.mem_filter.mp hy).2.1⟩)

/-- Stabilization Lemma: if `k ∉ D_L(v)` and `v⁻¹ * s_k * v = s_t`, then `s_k` stabilizes `Inv_L(v)`. -/
lemma image_actPosRootD_rootInvSetD_eq_of_conj_simple {n : ℕ} (hn : 2 ≤ n)
    {v : PermD n} {k t : Fin n}
    (hnd : ¬ isLeftDescentD hn v k)
    (hconj : v⁻¹ * simpleD hn k * v = simpleD hn t) :
    (rootInvSetD v).image (actPosRootD (simpleD hn k)) = rootInvSetD v := by
  have hle : weakLED v (simpleD hn k * v) := by
    unfold weakLED
    have hinv : v⁻¹ * (simpleD hn k * v) = simpleD hn t := by
      simpa [mul_assoc] using hconj
    rw [hinv, lengthD_simpleD, lengthD_simpleD_mul_of_not_isLeftDescentD hn hnd]
  have hsub : rootInvSetD v ⊆ rootInvSetD (simpleD hn k * v) :=
    weakLED_iff_subset.mp hle
  have hsub' : rootInvSetD v ⊆ (rootInvSetD v).image (actPosRootD (simpleD hn k)) := by
    intro r hr
    have hr' := hsub hr
    rw [rootInvSetD_simpleD_mul, Finset.mem_symmDiff, Finset.mem_singleton] at hr'
    rcases hr' with ⟨rfl, _⟩ | ⟨hmem, _⟩
    · exact False.elim (hnd hr)
    · exact hmem
  have hcard : ((rootInvSetD v).image (actPosRootD (simpleD hn k))).card ≤ (rootInvSetD v).card := by
    rw [Finset.card_image_of_injective _ (actPosRootD_injective _)]
  exact (Finset.eq_of_subset_of_card_le hsub' hcard).symm

/-- Every element `a ∈ W_{supp(u)}` stabilizes `Inv_L(v)` when each simple reflection in `supp(u)`
is conjugated into `S` by `v` and is not a left descent of `v`. -/
lemma stabilizes_rootInvSetD_of_mem_parabolic {n : ℕ} (hn : 2 ≤ n)
    {u v : PermD n}
    (hnd : ∀ k ∈ suppD hn u, ¬ isLeftDescentD hn v k)
    (hconj : ∀ k ∈ suppD hn u, ∃ t : Fin n, v⁻¹ * simpleD hn k * v = simpleD hn t)
    {a : PermD n} (ha : a ∈ parabolicSubgroupD hn (suppD hn u)) :
    (rootInvSetD v).image (actPosRootD a) = rootInvSetD v := by
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, rfl⟩
    rcases hconj k hk with ⟨t, ht⟩
    exact image_actPosRootD_rootInvSetD_eq_of_conj_simple hn (hnd k hk) ht
  | one =>
    ext r
    simp [actPosRootD_one]
  | mul x y _ _ ihx ihy =>
    have hcomp : (rootInvSetD v).image (actPosRootD (x * y)) =
        ((rootInvSetD v).image (actPosRootD y)).image (actPosRootD x) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro r _
      exact actPosRootD_mul x y r
    rw [hcomp, ihy, ihx]
  | inv x _ ihx =>
    have hcomp : ((rootInvSetD v).image (actPosRootD x)).image (actPosRootD x⁻¹) =
        rootInvSetD v := by
      rw [Finset.image_image]
      have hid : actPosRootD x⁻¹ ∘ actPosRootD x = id := by
        funext r
        exact actPosRootD_inv_self x r
      rw [hid, Finset.image_id]
    rw [ihx] at hcomp
    exact hcomp

/-- Inductive step data: nontrivial stabilized parabolic decomposition `y = u * v` with
`J ⊂ supp(y)`, `u ∈ W_J`, `v ∈ ^J W`, `ℓ_D(u), ℓ_D(v) > 0`, and `v⁻¹ s_k v ∈ S` for all
`k ∈ supp(u)`. -/
def IsStabilizedParabolicSplitD {n : ℕ} (hn : 2 ≤ n) (y u v : PermD n) : Prop :=
  ∃ J : Finset (Fin n), J ⊂ suppD hn y ∧ y = u * v ∧
    u ∈ parabolicSubgroupD hn J ∧ IsMinCosetRepD hn J v ∧
    0 < lengthD u ∧ 0 < lengthD v ∧
    ∀ k ∈ suppD hn u, ∃ t : Fin n, v⁻¹ * simpleD hn k * v = simpleD hn t

/-- Rank-slice convolution formula for a stabilized parabolic split `y = u * v`. -/
theorem card_intervalRankD_of_isStabilizedParabolicSplitD {n : ℕ} (hn : 2 ≤ n)
    {y u v : PermD n} (hsplit : IsStabilizedParabolicSplitD hn y u v) (k : ℕ) :
    (intervalRankD y k).card =
      ∑ i ∈ Finset.range (lengthD u + 1),
        ∑ j ∈ Finset.range (lengthD v + 1),
          if i + j = k then (intervalRankD u i).card * (intervalRankD v j).card else 0 := by
  rcases hsplit with ⟨J, _, rfl, huJ, hvJ, _, _, hconj⟩
  have hsupp_u_J : suppD hn u ⊆ J :=
    (mem_parabolicSubgroupD_iff_suppD_subset hn J u).mp huJ
  have hnd_u : ∀ m ∈ suppD hn u, ¬ isLeftDescentD hn v m := fun m hm ↦ hvJ m (hsupp_u_J hm)
  have hstab : ∀ a : PermD n, weakLED a u →
      (rootInvSetD v).image (actPosRootD a) = rootInvSetD v := by
    intro a hau
    have ha_mem : a ∈ parabolicSubgroupD hn (suppD hn u) :=
      (mem_parabolicSubgroupD_iff_suppD_subset hn (suppD hn u) a).mpr
        (suppD_mono_of_weakLED hn hau)
    exact stabilizes_rootInvSetD_of_mem_parabolic hn hnd_u hconj ha_mem
  have hstab_u : (rootInvSetD v).image (actPosRootD u) = rootInvSetD v :=
    hstab u (by unfold weakLED; simp [lengthD_one])
  have hinv_uv : rootInvSetD (u * v) = rootInvSetD u ∪ rootInvSetD v := by
    rw [rootInvSetD_mul_parabolic_minCosetRep hn huJ hvJ, hstab_u]
  let S : Finset (PermD n × PermD n) :=
    Finset.univ.filter fun p ↦ weakLED p.1 u ∧ weakLED p.2 v ∧ lengthD p.1 + lengthD p.2 = k
  have hbij : (intervalRankD (u * v) k).card = S.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨ha_le, hb_le, hlen_sum⟩
      have haJ : p.1 ∈ parabolicSubgroupD hn J :=
        (mem_parabolicSubgroupD_iff_suppD_subset hn J p.1).mpr
          (Finset.Subset.trans (suppD_mono_of_weakLED hn ha_le) hsupp_u_J)
      have hbJ : IsMinCosetRepD hn J p.2 := isMinCosetRepD_of_weakLED hn hb_le hvJ
      simp only [intervalRankD, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [weakLED_iff_subset, rootInvSetD_mul_parabolic_minCosetRep hn haJ hbJ, hinv_uv]
        apply Finset.union_subset
        · exact Finset.Subset.trans (weakLED_iff_subset.mp ha_le) Finset.subset_union_left
        · have himg : (rootInvSetD p.2).image (actPosRootD p.1) ⊆
              (rootInvSetD v).image (actPosRootD p.1) :=
            Finset.image_subset_image (weakLED_iff_subset.mp hb_le)
          rw [hstab p.1 ha_le] at himg
          exact Finset.Subset.trans himg Finset.subset_union_right
      · rw [lengthD_mul_parabolic_minCosetRep hn haJ hbJ, hlen_sum]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have ha₁ : p₁.1 ∈ parabolicSubgroupD hn J :=
        (mem_parabolicSubgroupD_iff_suppD_subset hn J p₁.1).mpr
          (Finset.Subset.trans (suppD_mono_of_weakLED hn hp₁.1) hsupp_u_J)
      have hb₁ : IsMinCosetRepD hn J p₁.2 := isMinCosetRepD_of_weakLED hn hp₁.2.1 hvJ
      have ha₂ : p₂.1 ∈ parabolicSubgroupD hn J :=
        (mem_parabolicSubgroupD_iff_suppD_subset hn J p₂.1).mpr
          (Finset.Subset.trans (suppD_mono_of_weakLED hn hp₂.1) hsupp_u_J)
      have hb₂ : IsMinCosetRepD hn J p₂.2 := isMinCosetRepD_of_weakLED hn hp₂.2.1 hvJ
      rcases parabolic_decomp_unique hn ha₁ hb₁ ha₂ hb₂ heq with ⟨h1, h2⟩
      exact Prod.ext h1 h2
    · intro x hx
      simp only [intervalRankD, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨hx_le, hx_len⟩
      rcases exists_parabolic_decomp hn J x with ⟨a, b, rfl, haJ, hbJ⟩
      have hx_sub : rootInvSetD a ∪ (rootInvSetD b).image (actPosRootD a) ⊆
          rootInvSetD u ∪ rootInvSetD v := by
        rw [← rootInvSetD_mul_parabolic_minCosetRep hn haJ hbJ, ← hinv_uv]
        exact weakLED_iff_subset.mp hx_le
      have ha_le : weakLED a u := by
        rw [weakLED_iff_subset]
        intro r hra
        have hr_uv := hx_sub (Finset.mem_union_left _ hra)
        rcases Finset.mem_union.mp hr_uv with hru | hrv
        · exact hru
        · exact False.elim (not_isRootSupportedIn_of_mem_rootInvSetD_minCosetRep hn hvJ hrv
            (isRootSupportedIn_of_mem_rootInvSetD_parabolic hn haJ r hra))
      have hb_le : weakLED b v := by
        rw [weakLED_iff_subset]
        intro r hrb
        have har_uv := hx_sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hrb))
        rcases Finset.mem_union.mp har_uv with haru | harv
        · have hsupp_ar : IsRootSupportedIn J (actPosRootD a r) :=
            isRootSupportedIn_of_mem_rootInvSetD_parabolic hn huJ _ haru
          have hsupp_r : IsRootSupportedIn J r :=
            (isRootSupportedIn_actPosRootD_of_mem_parabolic hn haJ r).mp hsupp_ar
          exact False.elim (not_isRootSupportedIn_of_mem_rootInvSetD_minCosetRep hn hbJ hrb hsupp_r)
        · rw [← hstab a ha_le] at harv
          rcases Finset.mem_image.mp harv with ⟨r', hr'v, heq⟩
          have : r' = r := actPosRootD_injective a heq
          exact this ▸ hr'v
      refine ⟨(a, b), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ha_le, hb_le, ?_⟩
      rw [← lengthD_mul_parabolic_minCosetRep hn haJ hbJ, hx_len]
  rw [hbij]
  have hmaps : (S : Set (PermD n × PermD n)).MapsTo (fun p ↦ (lengthD p.1, lengthD p.2))
      ((Finset.range (lengthD u + 1) ×ˢ Finset.range (lengthD v + 1) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) := by
    intro p hp
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    unfold weakLED at hp
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i + j = k
  · rw [ite_eq_left hij]
    have hfib : S.filter (fun p ↦ (lengthD p.1, lengthD p.2) = (i, j)) =
        intervalRankD u i ×ˢ intervalRankD v j := by
      ext ⟨a, b⟩
      simp only [S, intervalRankD, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, _⟩, rfl, rfl⟩
        exact ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩
      · rintro ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩
        exact ⟨⟨ha, hb, hij⟩, rfl, rfl⟩
    rw [hfib, Finset.card_product]
  · rw [ite_eq_right hij]
    have hfib : S.filter (fun p ↦ (lengthD p.1, lengthD p.2) = (i, j)) = ∅ := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, _, hsum⟩, hi, hj⟩
      rw [hi, hj] at hsum
      exact hij hsum
    rw [hfib, Finset.card_empty]

/-- Stabilized parabolic factorization preserves rank symmetry. -/
theorem isRankSymmetricD_of_isStabilizedParabolicSplitD {n : ℕ} (hn : 2 ≤ n)
    {y u v : PermD n} (hsplit : IsStabilizedParabolicSplitD hn y u v)
    (hu : IsRankSymmetricD u) (hv : IsRankSymmetricD v) : IsRankSymmetricD y := by
  have hlen_y : lengthD y = lengthD u + lengthD v := by
    rcases hsplit with ⟨J, _, rfl, huJ, hvJ, _, _, _⟩
    exact lengthD_mul_parabolic_minCosetRep hn huJ hvJ
  intro k hk
  rw [card_intervalRankD_of_isStabilizedParabolicSplitD hn hsplit k,
    card_intervalRankD_of_isStabilizedParabolicSplitD hn hsplit (lengthD y - k)]
  refine Finset.sum_bij (fun i _ ↦ lengthD u - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_range] at hi₁ hi₂
    omega
  · intro i' hi'
    simp only [Finset.mem_range] at hi'
    refine ⟨lengthD u - i', Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    simp only [Finset.mem_range] at hi
    refine Finset.sum_bij (fun j _ ↦ lengthD v - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_range] at hj₁ hj₂
      omega
    · intro j' hj'
      simp only [Finset.mem_range] at hj'
      refine ⟨lengthD v - j', Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      simp only [Finset.mem_range] at hj
      have hcond : i + j = k ↔ (lengthD u - i) + (lengthD v - j) = lengthD y - k := by
        omega
      by_cases h : i + j = k
      · rw [ite_eq_left h, ite_eq_left (hcond.mp h), hu i (by omega), hv j (by omega)]
      · rw [ite_eq_right h, ite_eq_right (mt hcond.mpr h)]

/-- Recursive stabilized parabolic closure `S_n ⊆ W(D_n)` generated from support-diagram-twisted
involutions by stabilized parabolic factorizations on `w` or `w⁻¹`. -/
inductive InStabilizedParabolicFamilyD {n : ℕ} (hn : 2 ≤ n) : PermD n → Prop
  | twisted {w : PermD n} :
      IsDiagramTwistedInvolutionD hn w → InStabilizedParabolicFamilyD hn w
  | split_self {w u v : PermD n} :
      IsStabilizedParabolicSplitD hn w u v →
      InStabilizedParabolicFamilyD hn u →
      InStabilizedParabolicFamilyD hn v →
      InStabilizedParabolicFamilyD hn w
  | split_inv {w u v : PermD n} :
      IsStabilizedParabolicSplitD hn w⁻¹ u v →
      InStabilizedParabolicFamilyD hn u →
      InStabilizedParabolicFamilyD hn v →
      InStabilizedParabolicFamilyD hn w

/-- Main theorem (CONJ-0001, sufficient characterization for Problem `26_D(a)`):
for all `n ≥ 2` (in particular all `n ≥ 3`) and every `w ∈ S_n`, the right weak Bruhat lower
interval `[1, w]_R` in `W(D_n)` is rank-symmetric. -/
theorem isRankSymmetricD_of_inStabilizedParabolicFamilyD {n : ℕ} (hn : 2 ≤ n) {w : PermD n}
    (hw : InStabilizedParabolicFamilyD hn w) : IsRankSymmetricD w := by
  induction hw with
  | twisted h =>
    exact isRankSymmetricD_of_isDiagramTwistedInvolutionD hn h
  | split_self hsplit _ _ ihu ihv =>
    exact isRankSymmetricD_of_isStabilizedParabolicSplitD hn hsplit ihu ihv
  | split_inv hsplit _ _ ihu ihv =>
    exact (isRankSymmetricD_inv_iff _).mp
      (isRankSymmetricD_of_isStabilizedParabolicSplitD hn hsplit ihu ihv)

end WeakBruhat
end
