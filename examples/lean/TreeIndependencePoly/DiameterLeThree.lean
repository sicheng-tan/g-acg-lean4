module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Log-concavity of Independence Polynomials of Trees with Diameter at most 3

This file builds two reusable engines and proves that every finite tree `G` with
`G.diam ≤ 3` (i.e., `K_1`, `P_2`, stars `K_{1,m}`, and double stars `S(a, b)`) has a
log-concave independence polynomial:

1. **SimpleGraph Independence Polynomial Engine** (`SimpleGraph.indepPoly`):
   - `SimpleGraph.coeff_indepPoly`
   - `SimpleGraph.indepPoly_coeff_zero`
   - `SimpleGraph.indepPoly_congr`
   - `SimpleGraph.indepPoly_bot`
   - `SimpleGraph.indepPoly_sum`
   - `SimpleGraph.indepPoly_eq_delete_add_X_mul_delete_closedNhd`

2. **`ℕ[X]` Log-Concavity & No-Internal-Zeros Engine**:
   - `Polynomial.IsLogConcave`, `Polynomial.NoInternalZeros`
   - `Polynomial.isLogConcave_mul_one_add_C_mul_X`,
     `Polynomial.noInternalZeros_mul_one_add_C_mul_X`
   - `Polynomial.isLogConcave_mul_one_add_X_pow`,
     `Polynomial.noInternalZeros_mul_one_add_X_pow`
   - `Polynomial.isLogConcave_add_C_mul_X_iff`,
     `Polynomial.noInternalZeros_add_C_mul_X`

3. **Diameter `≤ 3` Tree Decomposition & Main Theorem**:
   - `SimpleGraph.exists_dominating_edge_of_isTree_diam_le_three`
   - `SimpleGraph.indepPoly_of_isTree_dominating_edge`
   - `isLogConcave_doubleStarPoly`
   - `isLogConcave_indepPoly_of_isTree_diam_le_three`
-/

@[expose] public section

open scoped Polynomial

/-! ### Part 1: SimpleGraph Independence Polynomial Engine -/

namespace SimpleGraph

/-- The independence polynomial `I(G; X) = ∑_S X^|S|` summed over all independent sets `S`
of a finite simple graph `G`. -/
noncomputable def indepPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ[X] :=
  letI := Classical.decEq V
  letI := Classical.decRel G.Adj
  ∑ s ∈ Finset.univ.filter (fun s : Finset V => G.IsIndepSet (s : Set V)),
    (Polynomial.X : ℕ[X]) ^ s.card

lemma indepPoly_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.indepPoly =
      ∑ s ∈ Finset.univ.filter (fun s : Finset V => G.IsIndepSet (s : Set V)),
        (Polynomial.X : ℕ[X]) ^ s.card := by
  unfold indepPoly
  congr 1
  ext s
  simp

lemma coeff_indepPoly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.indepPoly.coeff k = (G.indepSetFinset k).card := by
  rw [indepPoly_eq_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_indepSetFinset_iff,
    isNIndepSet_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩

lemma indepPoly_coeff_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepPoly.coeff 0 = 1 := by
  classical
  rw [coeff_indepPoly]
  have h : G.indepSetFinset 0 = {∅} := by
    ext s
    simp only [mem_indepSetFinset_iff, isNIndepSet_iff, Finset.card_eq_zero,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, h0⟩ => h0, fun h0 => ⟨by simp [h0, IsIndepSet], h0⟩⟩
  rw [h, Finset.card_singleton]

lemma indepPoly_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepPoly = H.indepPoly := by
  classical
  rw [indepPoly_eq_sum, indepPoly_eq_sum]
  refine Finset.sum_bij (fun s _ => s.map ⟨e, e.injective⟩) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg e h)
    rw [e.map_rel_iff]
    exact hs ha hb hab
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective ⟨e, e.injective⟩ h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨t.map ⟨e.symm, e.symm.injective⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coeFn_mk] at ha hb
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h => hab (congrArg e.symm h)
      rw [e.symm.map_rel_iff]
      exact ht hx hy hxy
    · ext w
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
        rw [e.apply_symm_apply] at h
        exact h ▸ hy
      · intro hw
        exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
  · intro s _
    simp

lemma indepPoly_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).indepPoly = (1 + Polynomial.X) ^ Fintype.card V := by
  classical
  rw [indepPoly_eq_sum]
  have hfilt :
      Finset.univ.filter (fun s : Finset V => (⊥ : SimpleGraph V).IsIndepSet (s : Set V)) =
        (Finset.univ : Finset V).powerset := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_univ, iff_true]
    intro _ _ _ _
    simp
  rw [hfilt]
  have hpow :
      (∑ s ∈ (Finset.univ : Finset V).powerset, (Polynomial.X : ℕ[X]) ^ s.card) =
        ∑ k ∈ Finset.range (Fintype.card V + 1),
          ((Finset.univ : Finset V).powersetCard k).card * (Polynomial.X : ℕ[X]) ^ k := by
    have hbij :
        (Finset.univ : Finset V).powerset =
          (Finset.range (Fintype.card V + 1)).biUnion
            (fun k => (Finset.univ : Finset V).powersetCard k) := by
      ext s
      simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard, true_and, true_iff]
      exact ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_univ s), rfl⟩
    rw [hbij, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2],
        Finset.sum_const, nsmul_eq_mul]
    · intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro s hsi hsj
      exact hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)
  rw [hpow, add_comm (1 : ℕ[X]) Polynomial.X, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_powersetCard, Finset.card_univ, one_pow, mul_one, mul_comm]

lemma indepPoly_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).indepPoly = G.indepPoly * H.indepPoly := by
  classical
  rw [indepPoly_eq_sum, indepPoly_eq_sum, indepPoly_eq_sum, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine Finset.sum_bij'
    (fun s _ =>
      (s.preimage Sum.inl Sum.inl_injective.injOn, s.preimage Sum.inr Sum.inr_injective.injOn))
    (fun p _ => p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.2.map ⟨Sum.inr, Sum.inr_injective⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro a ha b hb hab
      simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at ha hb
      have h := hs ha hb (by simpa using hab)
      simpa using h
    · intro a ha b hb hab
      simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at ha hb
      have h := hs ha hb (by simpa using hab)
      simpa using h
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (a | a) ha (b | b) hb hab
    · simp only [Finset.coe_union, Set.mem_union, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coeFn_mk] at ha hb
      have ha' : a ∈ p.1 := by
        rcases ha with ⟨_, hx, hxa⟩ | ⟨_, _, hxa⟩
        · exact Sum.inl.inj hxa ▸ hx
        · exact (Sum.inr_ne_inl hxa).elim
      have hb' : b ∈ p.1 := by
        rcases hb with ⟨_, hx, hxb⟩ | ⟨_, _, hxb⟩
        · exact Sum.inl.inj hxb ▸ hx
        · exact (Sum.inr_ne_inl hxb).elim
      have hab' : a ≠ b := fun h => hab (congrArg Sum.inl h)
      simpa using hp.1 ha' hb' hab'
    · simp
    · simp
    · simp only [Finset.coe_union, Set.mem_union, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coeFn_mk] at ha hb
      have ha' : a ∈ p.2 := by
        rcases ha with ⟨_, _, hxa⟩ | ⟨_, hx, hxa⟩
        · exact (Sum.inl_ne_inr hxa).elim
        · exact Sum.inr.inj hxa ▸ hx
      have hb' : b ∈ p.2 := by
        rcases hb with ⟨_, _, hxb⟩ | ⟨_, hx, hxb⟩
        · exact (Sum.inl_ne_inr hxb).elim
        · exact Sum.inr.inj hxb ▸ hx
      have hab' : a ≠ b := fun h => hab (congrArg Sum.inr h)
      simpa using hp.2 ha' hb' hab'
  · intro s _
    ext x
    cases x <;> simp
  · intro p _
    apply Prod.ext
    · ext a
      simp
    · ext b
      simp
  · intro s _
    have hdisj :
        Disjoint
          ((s.preimage Sum.inl Sum.inl_injective.injOn).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((s.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      exact Sum.inr_ne_inl h
    have hunion :
        s = (s.preimage Sum.inl Sum.inl_injective.injOn).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (s.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      cases x <;> simp
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, pow_add]

lemma indepPoly_eq_delete_add_X_mul_delete_closedNhd {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V)
    [Fintype ({v}ᶜ : Set V)] [Fintype ((insert v (G.neighborSet v))ᶜ : Set V)] :
    G.indepPoly =
      (G.induce ({v}ᶜ : Set V)).indepPoly +
        Polynomial.X * (G.induce ((insert v (G.neighborSet v))ᶜ : Set V)).indepPoly := by
  classical
  rw [indepPoly_eq_sum, indepPoly_eq_sum, indepPoly_eq_sum]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun s : Finset V => G.IsIndepSet (s : Set V))) (fun s : Finset V => v ∉ s)]
  congr 1
  · refine Finset.sum_bij'
      (fun s _ => s.subtype (· ∈ ({v}ᶜ : Set V)))
      (fun t _ => t.map ⟨Subtype.val, Subtype.val_injective⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_subtype] at ha hb
      exact hs.1 ha hb (Subtype.coe_ne_coe.mpr hab)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe,
          Function.Embedding.coeFn_mk] at hx hy
        rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        exact ht ha hb (fun h => hxy (congrArg Subtype.val h))
      · intro hv
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hv
        rcases hv with ⟨a, _, ha⟩
        exact a.2 (by simpa using ha)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      ext x
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ha, rfl⟩
        exact ha
      · intro hx
        exact ⟨⟨x, fun hxv => hs.2 (hxv ▸ hx)⟩, hx, rfl⟩
    · intro t _
      ext ⟨x, hx⟩
      simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨_, _⟩, hyt, rfl⟩
        exact hyt
      · intro hxt
        exact ⟨⟨x, hx⟩, hxt, rfl⟩
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hcard : (s.subtype (· ∈ ({v}ᶜ : Set V))).card = s.card := by
        rw [Finset.card_subtype]
        congr 1
        ext x
        simp only [Finset.mem_filter, Set.mem_compl_iff, Set.mem_singleton_iff,
          and_iff_left_iff_imp]
        intro hx hxv
        exact hs.2 (hxv ▸ hx)
      rw [hcard]
  · rw [Finset.mul_sum]
    refine Finset.sum_bij'
      (fun s _ => (s.erase v).subtype (· ∈ ((insert v (G.neighborSet v))ᶜ : Set V)))
      (fun t _ => insert v (t.map ⟨Subtype.val, Subtype.val_injective⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs ⊢
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at ha hb
      exact hs.1 ha.2 hb.2 (Subtype.coe_ne_coe.mpr hab)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ht ⊢
      refine ⟨?_, Finset.mem_insert_self v _⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_map, Set.mem_image,
        Finset.mem_coe, Function.Embedding.coeFn_mk] at hx hy
      rcases hx with rfl | ⟨a, ha, rfl⟩
      · rcases hy with rfl | ⟨b, _, rfl⟩
        · exact (hxy rfl).elim
        · intro hadj
          exact b.2 (Or.inr hadj)
      · rcases hy with rfl | ⟨b, hb, rfl⟩
        · intro hadj
          exact a.2 (Or.inr hadj.symm)
        · exact ht ha hb (fun h => hxy (congrArg Subtype.val h))
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨_, ⟨_, ha⟩, rfl⟩)
        · exact hs.2
        · exact ha
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          have hnadj : ¬ G.Adj v x := hs.1 hs.2 hx (Ne.symm hxv)
          exact ⟨⟨x, fun h => h.elim hxv hnadj⟩, ⟨hxv, hx⟩, rfl⟩
    · intro t _
      ext ⟨x, hx⟩
      have hxv : x ≠ v := fun h => hx (Or.inl h)
      simp only [Finset.mem_subtype, Finset.mem_erase, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, rfl | ⟨⟨_, _⟩, hyt, rfl⟩⟩
        · exact (hxv rfl).elim
        · exact hyt
      · intro hxt
        exact ⟨hxv, Or.inr ⟨⟨x, hx⟩, hxt, rfl⟩⟩
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
      have hcard :
          ((s.erase v).subtype (· ∈ ((insert v (G.neighborSet v))ᶜ : Set V))).card =
            (s.erase v).card := by
        rw [Finset.card_subtype]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Set.mem_compl_iff, Set.mem_insert_iff,
          mem_neighborSet, and_iff_left_iff_imp]
        rintro ⟨hxv, hx⟩ (rfl | hadj)
        · exact hxv rfl
        · exact hs.1 hs.2 hx (Ne.symm hxv) hadj
      rw [hcard, Finset.card_erase_of_mem hs.2, ← pow_succ',
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hs.2⟩)]

end SimpleGraph

/-! ### Part 2: `ℕ[X]` Log-Concavity & No-Internal-Zeros Engine -/

namespace Polynomial

/-- A polynomial `P ∈ ℕ[X]` is log-concave if `c_k * c_{k+2} ≤ c_{k+1}^2` for all `k : ℕ`. -/
def IsLogConcave (P : ℕ[X]) : Prop :=
  ∀ k : ℕ, P.coeff k * P.coeff (k + 2) ≤ P.coeff (k + 1) ^ 2

/-- A polynomial `P ∈ ℕ[X]` has no internal zeros if nonzero coefficients form an interval. -/
def NoInternalZeros (P : ℕ[X]) : Prop :=
  ∀ i j k : ℕ, i ≤ j → j ≤ k → P.coeff i ≠ 0 → P.coeff k ≠ 0 → P.coeff j ≠ 0

lemma isLogConcave_one : (1 : ℕ[X]).IsLogConcave := by
  intro k
  simp [coeff_one]

lemma noInternalZeros_one : (1 : ℕ[X]).NoInternalZeros := by
  intro i j k hij hjk hi hk
  rw [coeff_one] at hi hk ⊢
  have hi0 : i = 0 := by
    by_contra h
    simp [h] at hi
  have hk0 : k = 0 := by
    by_contra h
    simp [h] at hk
  have hj0 : j = 0 := by omega
  simp [hj0]

lemma coeff_mul_le_of_isLogConcave_noInternalZeros {F : ℕ[X]}
    (hLC : F.IsLogConcave) (hNZ : F.NoInternalZeros) (k : ℕ) :
    F.coeff k * F.coeff (k + 3) ≤ F.coeff (k + 1) * F.coeff (k + 2) := by
  by_cases hb : F.coeff (k + 1) = 0
  · by_cases ha : F.coeff k = 0
    · simp [ha]
    · by_cases he : F.coeff (k + 3) = 0
      · simp [he]
      · exact (hNZ k (k + 1) (k + 3) (by omega) (by omega) ha he hb).elim
  · by_cases hd : F.coeff (k + 2) = 0
    · by_cases ha : F.coeff k = 0
      · simp [ha]
      · by_cases he : F.coeff (k + 3) = 0
        · simp [he]
        · exact (hNZ k (k + 2) (k + 3) (by omega) (by omega) ha he hd).elim
    · have hbd : 0 < F.coeff (k + 1) * F.coeff (k + 2) :=
        Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hd)
      have h1 : F.coeff k * F.coeff (k + 2) ≤ F.coeff (k + 1) ^ 2 := hLC k
      have h2 : F.coeff (k + 1) * F.coeff (k + 3) ≤ F.coeff (k + 2) ^ 2 := hLC (k + 1)
      have hmul :
          (F.coeff k * F.coeff (k + 3)) * (F.coeff (k + 1) * F.coeff (k + 2)) ≤
            (F.coeff (k + 1) * F.coeff (k + 2)) * (F.coeff (k + 1) * F.coeff (k + 2)) := by
        calc
          (F.coeff k * F.coeff (k + 3)) * (F.coeff (k + 1) * F.coeff (k + 2))
              = (F.coeff k * F.coeff (k + 2)) * (F.coeff (k + 1) * F.coeff (k + 3)) := by ring
          _ ≤ F.coeff (k + 1) ^ 2 * F.coeff (k + 2) ^ 2 := Nat.mul_le_mul h1 h2
          _ = (F.coeff (k + 1) * F.coeff (k + 2)) * (F.coeff (k + 1) * F.coeff (k + 2)) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hbd

lemma coeff_one_add_C_mul_X_mul_zero (F : ℕ[X]) (c : ℕ) :
    ((1 + C c * X) * F).coeff 0 = F.coeff 0 := by
  rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]

lemma coeff_one_add_C_mul_X_mul_succ (F : ℕ[X]) (c n : ℕ) :
    ((1 + C c * X) * F).coeff (n + 1) = F.coeff (n + 1) + c * F.coeff n := by
  rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]

/-- Primitive (L1): Multiplication by `1 + c * X` preserves log-concavity when `F` has no
internal zeros. -/
theorem isLogConcave_mul_one_add_C_mul_X {F : ℕ[X]}
    (hLC : F.IsLogConcave) (hNZ : F.NoInternalZeros) (c : ℕ) :
    ((1 + C c * X) * F).IsLogConcave := by
  intro k
  cases k with
  | zero =>
    have hc0 : ((1 + C c * X) * F).coeff 0 = F.coeff 0 :=
      coeff_one_add_C_mul_X_mul_zero F c
    have hc1 : ((1 + C c * X) * F).coeff 1 = F.coeff 1 + c * F.coeff 0 :=
      coeff_one_add_C_mul_X_mul_succ F c 0
    have hc2 : ((1 + C c * X) * F).coeff 2 = F.coeff 2 + c * F.coeff 1 :=
      coeff_one_add_C_mul_X_mul_succ F c 1
    have h0 : F.coeff 0 * F.coeff 2 ≤ F.coeff 1 ^ 2 := hLC 0
    simp only [zero_add, hc0, hc1, hc2]
    calc
      F.coeff 0 * (F.coeff 2 + c * F.coeff 1)
          = F.coeff 0 * F.coeff 2 + c * F.coeff 0 * F.coeff 1 := by ring
      _ ≤ F.coeff 1 ^ 2 + c * F.coeff 0 * F.coeff 1 := Nat.add_le_add_right h0 _
      _ ≤ F.coeff 1 ^ 2 + c * F.coeff 0 * F.coeff 1 +
            (c * F.coeff 0 * F.coeff 1 + c ^ 2 * F.coeff 0 ^ 2) := Nat.le_add_right _ _
      _ = (F.coeff 1 + c * F.coeff 0) ^ 2 := by ring
  | succ m =>
    have hc1 : ((1 + C c * X) * F).coeff (m + 1) = F.coeff (m + 1) + c * F.coeff m :=
      coeff_one_add_C_mul_X_mul_succ F c m
    have hc2 : ((1 + C c * X) * F).coeff (m + 2) = F.coeff (m + 2) + c * F.coeff (m + 1) :=
      coeff_one_add_C_mul_X_mul_succ F c (m + 1)
    have hc3 : ((1 + C c * X) * F).coeff (m + 3) = F.coeff (m + 3) + c * F.coeff (m + 2) :=
      coeff_one_add_C_mul_X_mul_succ F c (m + 2)
    have h1 : F.coeff m * F.coeff (m + 2) ≤ F.coeff (m + 1) ^ 2 := hLC m
    have h2 : F.coeff (m + 1) * F.coeff (m + 3) ≤ F.coeff (m + 2) ^ 2 := hLC (m + 1)
    have h3 : F.coeff m * F.coeff (m + 3) ≤ F.coeff (m + 1) * F.coeff (m + 2) :=
      coeff_mul_le_of_isLogConcave_noInternalZeros hLC hNZ m
    have h1' : c ^ 2 * (F.coeff m * F.coeff (m + 2)) ≤ c ^ 2 * F.coeff (m + 1) ^ 2 :=
      Nat.mul_le_mul_left (c ^ 2) h1
    have h3' : c * (F.coeff m * F.coeff (m + 3)) ≤ c * (F.coeff (m + 1) * F.coeff (m + 2)) :=
      Nat.mul_le_mul_left c h3
    rw [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl, hc1, hc2, hc3]
    calc
      (F.coeff (m + 1) + c * F.coeff m) * (F.coeff (m + 3) + c * F.coeff (m + 2))
          = F.coeff (m + 1) * F.coeff (m + 3) +
              c * (F.coeff m * F.coeff (m + 3)) +
              c * (F.coeff (m + 1) * F.coeff (m + 2)) +
              c ^ 2 * (F.coeff m * F.coeff (m + 2)) := by ring
      _ ≤ F.coeff (m + 2) ^ 2 +
            c * (F.coeff (m + 1) * F.coeff (m + 2)) +
            c * (F.coeff (m + 1) * F.coeff (m + 2)) +
            c ^ 2 * F.coeff (m + 1) ^ 2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 h3') le_rfl) h1'
      _ = (F.coeff (m + 2) + c * F.coeff (m + 1)) ^ 2 := by ring

/-- Primitive (L1'): Multiplication by `1 + c * X` preserves no internal zeros. -/
theorem noInternalZeros_mul_one_add_C_mul_X {F : ℕ[X]}
    (hNZ : F.NoInternalZeros) (c : ℕ) :
    ((1 + C c * X) * F).NoInternalZeros := by
  intro i j k hij hjk hi hk
  by_cases hji : j = i
  · rwa [hji]
  by_cases hjk' : j = k
  · rwa [hjk']
  have hi' : ∃ i', i' ≤ i ∧ F.coeff i' ≠ 0 := by
    cases i with
    | zero =>
      rw [coeff_one_add_C_mul_X_mul_zero] at hi
      exact ⟨0, le_rfl, hi⟩
    | succ i₀ =>
      rw [coeff_one_add_C_mul_X_mul_succ] at hi
      by_cases h1 : F.coeff (i₀ + 1) = 0
      · rw [h1, zero_add] at hi
        exact ⟨i₀, Nat.le_succ i₀, right_ne_zero_of_mul hi⟩
      · exact ⟨i₀ + 1, le_rfl, h1⟩
  have hk' : ∃ k', k - 1 ≤ k' ∧ F.coeff k' ≠ 0 := by
    cases k with
    | zero => omega
    | succ k₀ =>
      rw [coeff_one_add_C_mul_X_mul_succ] at hk
      by_cases h1 : F.coeff (k₀ + 1) = 0
      · rw [h1, zero_add] at hk
        exact ⟨k₀, le_rfl, right_ne_zero_of_mul hk⟩
      · exact ⟨k₀ + 1, Nat.le_succ k₀, h1⟩
  rcases hi' with ⟨i', hi'le, hi'nz⟩
  rcases hk' with ⟨k', hk'ge, hk'nz⟩
  have hFj : F.coeff j ≠ 0 := hNZ i' j k' (by omega) (by omega) hi'nz hk'nz
  cases j with
  | zero => omega
  | succ j₀ =>
    rw [coeff_one_add_C_mul_X_mul_succ]
    omega

lemma isLogConcave_mul_one_add_X_pow {F : ℕ[X]}
    (hLC : F.IsLogConcave) (hNZ : F.NoInternalZeros) (n : ℕ) :
    ((1 + X) ^ n * F).IsLogConcave ∧ ((1 + X) ^ n * F).NoInternalZeros := by
  induction n with
  | zero =>
    simpa using ⟨hLC, hNZ⟩
  | succ n ih =>
    have hrew : (1 + X) ^ (n + 1) * F = (1 + C 1 * X) * ((1 + X) ^ n * F) := by
      rw [pow_succ', mul_assoc, map_one, one_mul]
    rw [hrew]
    exact ⟨isLogConcave_mul_one_add_C_mul_X ih.1 ih.2 1,
      noInternalZeros_mul_one_add_C_mul_X ih.2 1⟩

lemma isLogConcave_one_add_X_pow (n : ℕ) :
    ((1 + X : ℕ[X]) ^ n).IsLogConcave ∧ ((1 + X : ℕ[X]) ^ n).NoInternalZeros := by
  simpa using isLogConcave_mul_one_add_X_pow isLogConcave_one noInternalZeros_one n

/-- Primitive (L2): Adding `c * X` to a log-concave polynomial preserves log-concavity iff the
inequality at `k = 1` holds. -/
theorem isLogConcave_add_C_mul_X_iff {P : ℕ[X]} (hLC : P.IsLogConcave) (c : ℕ) :
    (P + C c * X).IsLogConcave ↔ (P.coeff 1 + c) * P.coeff 3 ≤ P.coeff 2 ^ 2 := by
  constructor
  · intro h
    have h1 := h 1
    simpa [coeff_add, coeff_C_mul_X] using h1
  · intro h1 k
    cases k with
    | zero =>
      simp [coeff_add]
      calc
        P.coeff 0 * P.coeff 2 ≤ P.coeff 1 ^ 2 := hLC 0
        _ ≤ (P.coeff 1 + c) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
    | succ k' =>
      cases k' with
      | zero =>
        simpa [coeff_add, coeff_C_mul_X] using h1
      | succ m =>
        have hm := hLC (m + 2)
        have hne1 : m + 2 ≠ 1 := by omega
        have hne2 : m + 2 + 1 ≠ 1 := by omega
        have hne3 : m + 2 + 2 ≠ 1 := by omega
        simpa [coeff_add, coeff_C_mul_X, hne1, hne2, hne3] using hm

/-- Primitive (L2'): Adding `c * X` preserves no internal zeros when the constant term is
nonzero. -/
theorem noInternalZeros_add_C_mul_X {P : ℕ[X]}
    (hNZ : P.NoInternalZeros) (h0 : P.coeff 0 ≠ 0) (c : ℕ) :
    (P + C c * X).NoInternalZeros := by
  intro i j k hij hjk hi hk
  by_cases hji : j = i
  · rwa [hji]
  by_cases hjk' : j = k
  · rwa [hjk']
  have hk2 : k ≠ 1 := by omega
  have hPk : P.coeff k ≠ 0 := by
    rw [coeff_add, coeff_C_mul, coeff_X_of_ne_one hk2, mul_zero, add_zero] at hk
    exact hk
  have hPj : P.coeff j ≠ 0 := hNZ 0 j k (Nat.zero_le j) hjk h0 hPk
  rw [coeff_add]
  omega

end Polynomial

/-! ### Part 3: Tree-Distance & Diameter `≤ 3` Structural Decomposition -/

namespace SimpleGraph

lemma IsTree.dist_eq_length_of_isPath {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    G.dist x y = p.length := by
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist x y
  have heq : (⟨p, hp⟩ : G.Path x y) = ⟨q, hq⟩ := (hT.isAcyclic.subsingleton_path x y).elim _ _
  have hpq : p = q := congrArg Subtype.val heq
  rw [hpq, hqlen]

private lemma eq_or_adj_of_walk_length_le_one {V : Type*} {G : SimpleGraph V}
    {u w : V} (q : G.Walk u w) (hq : q.length ≤ 1) : w = u ∨ G.Adj u w := by
  cases q with
  | nil => exact Or.inl rfl
  | @cons _ z _ huz q' =>
    cases q' with
    | nil => exact Or.inr huz
    | cons _ _ => simp at hq

/-- Every finite nontrivial tree of diameter at most `3` has a dominating edge. -/
theorem exists_dominating_edge_of_isTree_diam_le_three
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hT : G.IsTree) (hd : G.diam ≤ 3) :
    ∃ u v : V, G.Adj u v ∧ ∀ w : V, w = u ∨ w = v ∨ G.Adj u w ∨ G.Adj v w := by
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hT.connected
  have hdiam_ne : G.diam ≠ 0 := G.connected_iff_diam_ne_zero.mp hT.connected
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist x y
  have hdiam_cases : G.diam = 1 ∨ G.diam = 2 ∨ G.diam = 3 := by omega
  rcases hdiam_cases with hd1 | hd2 | hd3
  · -- Case diam = 1
    have hadj : G.Adj x y := dist_eq_one_iff_adj.mp (hxy.trans hd1)
    refine ⟨x, y, hadj, fun w => ?_⟩
    obtain ⟨q, _, hqlen⟩ := hT.connected.exists_path_of_dist x w
    have hle : q.length ≤ 1 := by
      rw [hqlen, ← hd1]
      exact G.dist_le_diam hediam
    rcases eq_or_adj_of_walk_length_le_one q hle with rfl | hxw
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl hxw))
  · -- Case diam = 2
    have hplen2 : p.length = 2 := hplen.trans (hxy.trans hd2)
    cases p with
    | nil => simp at hplen2
    | @cons _ m _ hxm p1 =>
      cases p1 with
      | nil => simp at hplen2
      | @cons _ y' _ hmy p2 =>
        cases p2 with
        | nil =>
          have hnodup := hp.support_nodup
          have hxy_ne : x ≠ y := by
            rintro rfl
            simp at hnodup
          refine ⟨m, x, hxm.symm, fun w => ?_⟩
          obtain ⟨q, hq, _⟩ := hT.connected.exists_path_of_dist m w
          by_cases hle : q.length ≤ 1
          · rcases eq_or_adj_of_walk_length_le_one q hle with rfl | hmw
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl hmw))
          · exfalso
            by_cases hx : x ∈ q.support
            · have hxsnd : x = q.snd := hT.isAcyclic.eq_snd_of_adj_start hq hxm.symm hx
              have hy_not : y ∉ q.support := by
                intro hy
                have hysnd : y = q.snd := hT.isAcyclic.eq_snd_of_adj_start hq hmy hy
                exact hxy_ne (hxsnd.trans hysnd.symm)
              have hqy : (Walk.cons hmy.symm q).IsPath := hq.cons hy_not
              have hdist : G.dist y w = q.length + 1 := by
                simpa using hT.dist_eq_length_of_isPath hqy
              have hle2 : G.dist y w ≤ 2 := hd2 ▸ G.dist_le_diam hediam
              omega
            · have hqx : (Walk.cons hxm q).IsPath := hq.cons hx
              have hdist : G.dist x w = q.length + 1 := by
                simpa using hT.dist_eq_length_of_isPath hqx
              have hle2 : G.dist x w ≤ 2 := hd2 ▸ G.dist_le_diam hediam
              omega
        | cons _ _ => simp at hplen2
  · -- Case diam = 3
    have hplen3 : p.length = 3 := hplen.trans (hxy.trans hd3)
    cases p with
    | nil => simp at hplen3
    | @cons _ u _ hxu p1 =>
      cases p1 with
      | nil => simp at hplen3
      | @cons _ v _ huv p2 =>
        cases p2 with
        | nil => simp at hplen3
        | @cons _ y' _ hvy p3 =>
          cases p3 with
          | nil =>
            have hnodup := hp.support_nodup
            have hxv_ne : x ≠ v := by
              rintro rfl
              simp at hnodup
            have huy_ne : u ≠ y := by
              rintro rfl
              simp at hnodup
            refine ⟨u, v, huv, fun w => ?_⟩
            obtain ⟨q, hq, _⟩ := hT.connected.exists_path_of_dist u w
            by_cases hle : q.length ≤ 1
            · rcases eq_or_adj_of_walk_length_le_one q hle with rfl | huw
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl huw))
            · by_cases hv : v ∈ q.support
              · cases q with
                | nil => simp at hle
                | @cons _ z _ huz q' =>
                  have hvz : v = z := by
                    simpa using hT.isAcyclic.eq_snd_of_adj_start hq huv hv
                  subst z
                  by_cases hle' : q'.length ≤ 1
                  · rcases eq_or_adj_of_walk_length_le_one q' hle' with rfl | hvw
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inr hvw))
                  · exfalso
                    have hx_not : x ∉ (Walk.cons huz q').support := by
                      intro hx
                      have hxsnd : x = v := by
                        simpa using hT.isAcyclic.eq_snd_of_adj_start hq hxu.symm hx
                      exact hxv_ne hxsnd
                    have hqx : (Walk.cons hxu (Walk.cons huz q')).IsPath := hq.cons hx_not
                    have hdist : G.dist x w = q'.length + 2 := by
                      simpa using hT.dist_eq_length_of_isPath hqx
                    have hle3 : G.dist x w ≤ 3 := hd3 ▸ G.dist_le_diam hediam
                    omega
              · exfalso
                let q1 : G.Walk v w := Walk.cons huv.symm q
                have hq1 : q1.IsPath := hq.cons hv
                have hy_not : y ∉ q1.support := by
                  intro hy
                  have hysnd : y = u := by
                    simpa [q1] using hT.isAcyclic.eq_snd_of_adj_start hq1 hvy hy
                  exact huy_ne hysnd.symm
                have hqy : (Walk.cons hvy.symm q1).IsPath := hq1.cons hy_not
                have hdist : G.dist y w = q.length + 2 := by
                  simpa [q1] using hT.dist_eq_length_of_isPath hqy
                have hle3 : G.dist y w ≤ 3 := hd3 ▸ G.dist_le_diam hediam
                omega
          | cons _ _ => simp at hplen3

/-! ### Part 4: Double-Star Independence Polynomial Formula -/

private lemma IsAcyclic.not_adj_of_adj_adj {V : Type*} {G : SimpleGraph V}
    (hA : G.IsAcyclic) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) :
    ¬ G.Adj b c := by
  intro hbc
  have hp1 : (Walk.cons hbc Walk.nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hbc.ne])
  have hp2 : (Walk.cons hab.symm (Walk.cons hac Walk.nil)).IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hac.ne])) ?_
    simp [hab.ne', hbc.ne]
  have heq : (⟨Walk.cons hbc Walk.nil, hp1⟩ : G.Path b c) =
      ⟨Walk.cons hab.symm (Walk.cons hac Walk.nil), hp2⟩ :=
    (hA.subsingleton_path b c).elim _ _
  have hlen := congrArg (fun p : G.Path b c => p.1.length) heq
  simp at hlen

private lemma IsAcyclic.not_adj_of_adj_adj_adj {V : Type*} {G : SimpleGraph V}
    (hA : G.IsAcyclic) {u v w₁ w₂ : V}
    (huv : G.Adj u v) (huw₁ : G.Adj u w₁) (hvw₂ : G.Adj v w₂)
    (hw₁v : w₁ ≠ v) (hw₂u : w₂ ≠ u) :
    ¬ G.Adj w₁ w₂ := by
  intro hw₁₂
  have hp1 : (Walk.cons hw₁₂ Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hw₁₂.ne])
  have hp2 : (Walk.cons huw₁.symm (Walk.cons huv (Walk.cons hvw₂ Walk.nil))).IsPath := by
    refine Walk.IsPath.cons
      (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hvw₂.ne]))
        (by simp [huv.ne, hw₂u.symm]))
      (by simp [huw₁.ne', hw₁v, hw₁₂.ne])
  have heq : (⟨Walk.cons hw₁₂ Walk.nil, hp1⟩ : G.Path w₁ w₂) =
      ⟨Walk.cons huw₁.symm (Walk.cons huv (Walk.cons hvw₂ Walk.nil)), hp2⟩ :=
    (hA.subsingleton_path w₁ w₂).elim _ _
  have hlen := congrArg (fun p : G.Path w₁ w₂ => p.1.length) heq
  simp at hlen

/-- If a tree `G` has a dominating edge `u — v`, its independence polynomial equals
`(1 + X)^(a + b) + X * (1 + X)^a + X * (1 + X)^b`, where `a` and `b` are the numbers of
pendant neighbors of `u` and `v` respectively. -/
theorem indepPoly_of_isTree_dominating_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {u v : V} (huv : G.Adj u v)
    (hdom : ∀ w : V, w = u ∨ w = v ∨ G.Adj u w ∨ G.Adj v w) :
    G.indepPoly =
      (1 + Polynomial.X) ^ (((G.neighborFinset u).erase v).card +
          ((G.neighborFinset v).erase u).card) +
        Polynomial.X * (1 + Polynomial.X) ^ ((G.neighborFinset u).erase v).card +
        Polynomial.X * (1 + Polynomial.X) ^ ((G.neighborFinset v).erase u).card := by
  classical
  set A : Finset V := (G.neighborFinset u).erase v
  set B : Finset V := (G.neighborFinset v).erase u
  have hA_mem : ∀ w, w ∈ A ↔ G.Adj u w ∧ w ≠ v := fun w => by
    simp only [A, Finset.mem_erase, mem_neighborFinset]
    exact and_comm
  have hB_mem : ∀ w, w ∈ B ↔ G.Adj v w ∧ w ≠ u := fun w => by
    simp only [B, Finset.mem_erase, mem_neighborFinset]
    exact and_comm
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact hT.isAcyclic.not_adj_of_adj_adj huv (hA_mem w |>.mp hwA).1 (hB_mem w |>.mp hwB).1
  have hno_edge_AB : ∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v → ¬ G.Adj x y := by
    intro x y hxu hxv hyu hyv
    have hx : G.Adj u x ∨ G.Adj v x := by
      rcases hdom x with rfl | rfl | h | h
      · exact (hxu rfl).elim
      · exact (hxv rfl).elim
      · exact Or.inl h
      · exact Or.inr h
    have hy : G.Adj u y ∨ G.Adj v y := by
      rcases hdom y with rfl | rfl | h | h
      · exact (hyu rfl).elim
      · exact (hyv rfl).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases hx with hux | hvx <;> rcases hy with huy | hvy
    · exact hT.isAcyclic.not_adj_of_adj_adj hux huy
    · exact hT.isAcyclic.not_adj_of_adj_adj_adj huv hux hvy hxv hyu
    · intro hxy
      exact hT.isAcyclic.not_adj_of_adj_adj_adj huv huy hvx hyv hxu hxy.symm
    · exact hT.isAcyclic.not_adj_of_adj_adj hvx hvy
  -- First deletion at u
  rw [G.indepPoly_eq_delete_add_X_mul_delete_closedNhd u]
  -- Closed neighborhood complement of u is B, and is edgeless
  have hclosed_u_bot : G.induce ((insert u (G.neighborSet u))ᶜ : Set V) = ⊥ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [induce_adj, bot_adj, iff_false]
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, mem_neighborSet, not_or] at hx hy
    have hxv : x ≠ v := fun h => hx.2 (h ▸ huv)
    have hyv : y ≠ v := fun h => hy.2 (h ▸ huv)
    exact hno_edge_AB x y hx.1 hxv hy.1 hyv
  have hclosed_u_card :
      Fintype.card ((insert u (G.neighborSet u))ᶜ : Set V) = B.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff, Set.mem_insert_iff,
      mem_neighborSet, not_or, hB_mem]
    constructor
    · rintro ⟨hwu, hnadj⟩
      rcases hdom w with rfl | rfl | huw | hvw
      · exact (hwu rfl).elim
      · exact (hnadj huv).elim
      · exact (hnadj huw).elim
      · exact ⟨hvw, hwu⟩
    · rintro ⟨hvw, hwu⟩
      refine ⟨hwu, fun huw => hT.isAcyclic.not_adj_of_adj_adj huv huw hvw⟩
  rw [hclosed_u_bot, indepPoly_bot, hclosed_u_card]
  -- Second deletion at v inside G' = G.induce {u}ᶜ
  set G' : SimpleGraph ({u}ᶜ : Set V) := G.induce ({u}ᶜ : Set V)
  let v' : ({u}ᶜ : Set V) := ⟨v, huv.ne.symm⟩
  rw [G'.indepPoly_eq_delete_add_X_mul_delete_closedNhd v']
  -- G' - v' is edgeless on A ∪ B
  have hdel_uv_bot : G'.induce ({v'}ᶜ : Set ({u}ᶜ : Set V)) = ⊥ := by
    ext ⟨⟨x, hxu⟩, hxv'⟩ ⟨⟨y, hyu⟩, hyv'⟩
    simp only [G', induce_adj, bot_adj, iff_false]
    have hxv : x ≠ v := fun h => hxv' (Subtype.ext h)
    have hyv : y ≠ v := fun h => hyv' (Subtype.ext h)
    exact hno_edge_AB x y hxu hxv hyu hyv
  have hdel_uv_card :
      Fintype.card ({v'}ᶜ : Set ({u}ᶜ : Set V)) = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x =>
          ⟨x.1.1, by
            have hxu : x.1.1 ≠ u := x.1.2
            have hxv : x.1.1 ≠ v := fun h => x.2 (Subtype.ext h)
            rcases hdom x.1.1 with h | h | h | h
            · exact (hxu h).elim
            · exact (hxv h).elim
            · exact Finset.mem_union_left B ((hA_mem _).mpr ⟨h, hxv⟩)
            · exact Finset.mem_union_right A ((hB_mem _).mpr ⟨h, hxu⟩)⟩
        invFun := fun x =>
          have hx : x.1 ≠ u ∧ x.1 ≠ v := by
            rcases Finset.mem_union.mp x.2 with hA | hB
            · have h := (hA_mem x.1).mp hA
              exact ⟨h.1.ne', h.2⟩
            · have h := (hB_mem x.1).mp hB
              exact ⟨h.2, h.1.ne'⟩
          ⟨⟨x.1, hx.1⟩, fun h => hx.2 (congrArg Subtype.val h)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  -- G' - N[v'] is edgeless on A
  have hclosed_v_bot : G'.induce ((insert v' (G'.neighborSet v'))ᶜ : Set ({u}ᶜ : Set V)) = ⊥ := by
    ext ⟨⟨x, hxu⟩, hx⟩ ⟨⟨y, hyu⟩, hy⟩
    simp only [G', induce_adj, bot_adj, iff_false]
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, mem_neighborSet, not_or] at hx hy
    have hxv : x ≠ v := fun h => hx.1 (Subtype.ext h)
    have hyv : y ≠ v := fun h => hy.1 (Subtype.ext h)
    exact hno_edge_AB x y hxu hxv hyu hyv
  have hclosed_v_card :
      Fintype.card ((insert v' (G'.neighborSet v'))ᶜ : Set ({u}ᶜ : Set V)) = A.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x =>
          ⟨x.1.1, by
            have hxu : x.1.1 ≠ u := x.1.2
            have hx := x.2
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, mem_neighborSet, not_or] at hx
            have hxv : x.1.1 ≠ v := fun h => hx.1 (Subtype.ext h)
            have hnadj : ¬ G.Adj v x.1.1 := hx.2
            rcases hdom x.1.1 with h | h | h | h
            · exact (hxu h).elim
            · exact (hxv h).elim
            · exact (hA_mem _).mpr ⟨h, hxv⟩
            · exact (hnadj h).elim⟩
        invFun := fun x =>
          have hx := (hA_mem x.1).mp x.2
          ⟨⟨x.1, hx.1.ne'⟩, by
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, mem_neighborSet, not_or]
            refine ⟨fun h => hx.2 (congrArg Subtype.val h), ?_⟩
            intro hvw
            exact hT.isAcyclic.not_adj_of_adj_adj huv hx.1 hvw⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hdel_uv_bot, indepPoly_bot, hdel_uv_card, hclosed_v_bot, indepPoly_bot, hclosed_v_card]

end SimpleGraph

/-! ### Part 5: Elementary Factorization & Exact `ℤ`-Cast Binomial Closure -/

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * (Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      2 * (Nat.choose (k + 1) 2 : ℤ)
          = 2 * (k : ℤ) + 2 * (Nat.choose k 2 : ℤ) := by
            rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
            push_cast
            ring
      _ = 2 * (k : ℤ) + (k : ℤ) * ((k : ℤ) - 1) := by rw [ih]
      _ = ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) := by
            push_cast
            ring

private lemma six_mul_choose_three_int (n : ℕ) :
    6 * (Nat.choose n 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      6 * (Nat.choose (k + 1) 3 : ℤ)
          = 3 * (2 * (Nat.choose k 2 : ℤ)) + 6 * (Nat.choose k 3 : ℤ) := by
            rw [Nat.choose_succ_succ k 2]
            push_cast
            ring
      _ = 3 * ((k : ℤ) * ((k : ℤ) - 1)) + (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
            rw [two_mul_choose_two_int k, ih]
      _ = ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) * (((k + 1 : ℕ) : ℤ) - 2) := by
            push_cast
            ring

private lemma choose_two_sq_ge_add_one_mul_choose_three (a : ℕ) :
    (a + 1) * Nat.choose a 3 ≤ Nat.choose a 2 ^ 2 := by
  rw [← Nat.cast_le (α := ℤ)]
  push_cast
  have h2 := two_mul_choose_two_int a
  have h3 := six_mul_choose_three_int a
  have h2_nonneg : (0 : ℤ) ≤ (a : ℤ) * ((a : ℤ) - 1) := by
    rw [← h2]
    exact mul_nonneg (by decide) (Nat.cast_nonneg _)
  have hquad : (0 : ℤ) ≤ (a : ℤ) ^ 2 - (a : ℤ) + 4 := by
    have h4 : 4 * ((a : ℤ) ^ 2 - (a : ℤ) + 4) = (2 * (a : ℤ) - 1) ^ 2 + 15 := by ring
    have hsq : 0 ≤ (2 * (a : ℤ) - 1) ^ 2 := sq_nonneg _
    linarith
  have hid :
      12 * ((Nat.choose a 2 : ℤ) ^ 2 - ((a : ℤ) + 1) * (Nat.choose a 3 : ℤ)) =
        (a : ℤ) * ((a : ℤ) - 1) * ((a : ℤ) ^ 2 - (a : ℤ) + 4) := by
    calc
      12 * ((Nat.choose a 2 : ℤ) ^ 2 - ((a : ℤ) + 1) * (Nat.choose a 3 : ℤ))
          = 3 * (2 * (Nat.choose a 2 : ℤ)) ^ 2 -
              2 * ((a : ℤ) + 1) * (6 * (Nat.choose a 3 : ℤ)) := by ring
      _ = 3 * ((a : ℤ) * ((a : ℤ) - 1)) ^ 2 -
              2 * ((a : ℤ) + 1) * ((a : ℤ) * ((a : ℤ) - 1) * ((a : ℤ) - 2)) := by rw [h2, h3]
      _ = (a : ℤ) * ((a : ℤ) - 1) * ((a : ℤ) ^ 2 - (a : ℤ) + 4) := by ring
  have hnonneg : 0 ≤ 12 * ((Nat.choose a 2 : ℤ) ^ 2 - ((a : ℤ) + 1) * (Nat.choose a 3 : ℤ)) := by
    rw [hid]
    exact mul_nonneg h2_nonneg hquad
  linarith

private lemma shifted_binomial_ineq {b d : ℕ} (hdb : d ≤ b) :
    (b + 2) * (Nat.choose b 3 + Nat.choose d 2) ≤ (Nat.choose b 2 + d) ^ 2 := by
  rw [← Nat.cast_le (α := ℤ)]
  push_cast
  have hdbZ : (d : ℤ) ≤ (b : ℤ) := Nat.cast_le.mpr hdb
  have hb2 := two_mul_choose_two_int b
  have hb3 := six_mul_choose_three_int b
  have hd2 := two_mul_choose_two_int d
  have hb_prod : (0 : ℤ) ≤ (b : ℤ) * ((b : ℤ) - 1) := by
    rw [← hb2]
    exact mul_nonneg (by decide) (Nat.cast_nonneg _)
  have hquad : (0 : ℤ) ≤ (b : ℤ) ^ 2 - 3 * (b : ℤ) + 8 := by
    have h4 : 4 * ((b : ℤ) ^ 2 - 3 * (b : ℤ) + 8) = (2 * (b : ℤ) - 3) ^ 2 + 23 := by ring
    have hsq : 0 ≤ (2 * (b : ℤ) - 3) ^ 2 := sq_nonneg _
    linarith
  have hbd : (0 : ℤ) ≤ (b : ℤ) * ((b : ℤ) - (d : ℤ)) :=
    mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr hdbZ)
  have hd_nonneg : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
  have hid :
      12 * (((Nat.choose b 2 : ℤ) + (d : ℤ)) ^ 2 -
          ((b : ℤ) + 2) * ((Nat.choose b 3 : ℤ) + (Nat.choose d 2 : ℤ))) =
        (b : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ 2 - 3 * (b : ℤ) + 8) +
          6 * (d : ℤ) * ((b : ℤ) * ((b : ℤ) - (d : ℤ)) + (b : ℤ) * ((b : ℤ) - 1) + 2) := by
    calc
      12 * (((Nat.choose b 2 : ℤ) + (d : ℤ)) ^ 2 -
          ((b : ℤ) + 2) * ((Nat.choose b 3 : ℤ) + (Nat.choose d 2 : ℤ)))
          = 3 * (2 * (Nat.choose b 2 : ℤ) + 2 * (d : ℤ)) ^ 2 -
              2 * ((b : ℤ) + 2) * (6 * (Nat.choose b 3 : ℤ)) -
              6 * ((b : ℤ) + 2) * (2 * (Nat.choose d 2 : ℤ)) := by ring
      _ = 3 * ((b : ℤ) * ((b : ℤ) - 1) + 2 * (d : ℤ)) ^ 2 -
              2 * ((b : ℤ) + 2) * ((b : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) - 2)) -
              6 * ((b : ℤ) + 2) * ((d : ℤ) * ((d : ℤ) - 1)) := by rw [hb2, hb3, hd2]
      _ = (b : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ 2 - 3 * (b : ℤ) + 8) +
            6 * (d : ℤ) * ((b : ℤ) * ((b : ℤ) - (d : ℤ)) + (b : ℤ) * ((b : ℤ) - 1) + 2) := by
        ring
  have hnonneg :
      0 ≤ 12 * (((Nat.choose b 2 : ℤ) + (d : ℤ)) ^ 2 -
          ((b : ℤ) + 2) * ((Nat.choose b 3 : ℤ) + (Nat.choose d 2 : ℤ))) := by
    rw [hid]
    have hterm1 : 0 ≤ (b : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ 2 - 3 * (b : ℤ) + 8) :=
      mul_nonneg hb_prod hquad
    have hterm2 : 0 ≤ 6 * (d : ℤ) * ((b : ℤ) * ((b : ℤ) - (d : ℤ)) +
        (b : ℤ) * ((b : ℤ) - 1) + 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-- The double-star independence polynomial `(1 + X)^(a + b) + X * (1 + X)^a + X * (1 + X)^b`
is log-concave for all `a, b : ℕ`. -/
theorem isLogConcave_doubleStarPoly (a b : ℕ) :
    (((1 + Polynomial.X : ℕ[X]) ^ (a + b) +
      Polynomial.X * (1 + Polynomial.X) ^ a +
      Polynomial.X * (1 + Polynomial.X) ^ b)).IsLogConcave := by
  suffices h : ∀ a b : ℕ, a ≤ b →
      (((1 + Polynomial.X : ℕ[X]) ^ (a + b) +
        Polynomial.X * (1 + Polynomial.X) ^ a +
        Polynomial.X * (1 + Polynomial.X) ^ b)).IsLogConcave by
    rcases le_total a b with hab | hba
    · exact h a b hab
    · have hcomm :
          ((1 + Polynomial.X : ℕ[X]) ^ (a + b) +
            Polynomial.X * (1 + Polynomial.X) ^ a +
            Polynomial.X * (1 + Polynomial.X) ^ b) =
          ((1 + Polynomial.X : ℕ[X]) ^ (b + a) +
            Polynomial.X * (1 + Polynomial.X) ^ b +
            Polynomial.X * (1 + Polynomial.X) ^ a) := by
        rw [add_comm a b]
        ring
      rw [hcomm]
      exact h b a hba
  intro a b hab
  set d := b - a
  have hbd : b = a + d := (Nat.add_sub_of_le hab).symm
  have hdb : d ≤ b := Nat.sub_le b a
  -- Step A: F0 = (1 + X)^a + X is LC and has no internal zeros
  have hbase := Polynomial.isLogConcave_one_add_X_pow a
  have hF0_lc : (((1 + Polynomial.X : ℕ[X]) ^ a) + Polynomial.C 1 * Polynomial.X).IsLogConcave := by
    rw [Polynomial.isLogConcave_add_C_mul_X_iff hbase.1 1]
    simp only [Polynomial.coeff_one_add_X_pow, Nat.cast_id, Nat.choose_one_right]
    exact choose_two_sq_ge_add_one_mul_choose_three a
  have hF0_nz :
      (((1 + Polynomial.X : ℕ[X]) ^ a) + Polynomial.C 1 * Polynomial.X).NoInternalZeros := by
    apply Polynomial.noInternalZeros_add_C_mul_X hbase.2
    simp [Polynomial.coeff_one_add_X_pow]
  -- Step B: P = (1 + X)^d * ((1 + X)^a + X) = (1 + X)^b + X * (1 + X)^d
  set P : ℕ[X] := (1 + Polynomial.X) ^ d * ((1 + Polynomial.X) ^ a + Polynomial.C 1 * Polynomial.X)
  have hP_both : P.IsLogConcave ∧ P.NoInternalZeros :=
    Polynomial.isLogConcave_mul_one_add_X_pow hF0_lc hF0_nz d
  have hP_eq : P = (1 + Polynomial.X) ^ b + Polynomial.X * (1 + Polynomial.X) ^ d := by
    dsimp only [P]
    rw [map_one, one_mul, mul_add, ← pow_add, add_comm d a, ← hbd, mul_comm ((1 + Polynomial.X) ^ d)]
  have hP_c0 : P.coeff 0 ≠ 0 := by
    rw [hP_eq, Polynomial.coeff_add, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_X_mul_zero]
    simp
  have hP_c1 : P.coeff 1 = b + 1 := by
    rw [hP_eq, Polynomial.coeff_add, Polynomial.coeff_one_add_X_pow]
    have hx : (Polynomial.X * (1 + Polynomial.X : ℕ[X]) ^ d).coeff 1 =
        ((1 + Polynomial.X : ℕ[X]) ^ d).coeff 0 :=
      Polynomial.coeff_X_mul _ 0
    rw [hx, Polynomial.coeff_one_add_X_pow]
    simp
  have hP_c2 : P.coeff 2 = Nat.choose b 2 + d := by
    rw [hP_eq, Polynomial.coeff_add, Polynomial.coeff_one_add_X_pow]
    have hx : (Polynomial.X * (1 + Polynomial.X : ℕ[X]) ^ d).coeff 2 =
        ((1 + Polynomial.X : ℕ[X]) ^ d).coeff 1 :=
      Polynomial.coeff_X_mul _ 1
    rw [hx, Polynomial.coeff_one_add_X_pow]
    simp
  have hP_c3 : P.coeff 3 = Nat.choose b 3 + Nat.choose d 2 := by
    rw [hP_eq, Polynomial.coeff_add, Polynomial.coeff_one_add_X_pow]
    have hx : (Polynomial.X * (1 + Polynomial.X : ℕ[X]) ^ d).coeff 3 =
        ((1 + Polynomial.X : ℕ[X]) ^ d).coeff 2 :=
      Polynomial.coeff_X_mul _ 2
    rw [hx, Polynomial.coeff_one_add_X_pow]
    simp only [Nat.cast_id]
  -- Step C: Q = P + X is LC and has no internal zeros
  have hQ_lc : (P + Polynomial.C 1 * Polynomial.X).IsLogConcave := by
    rw [Polynomial.isLogConcave_add_C_mul_X_iff hP_both.1 1, hP_c1, hP_c2, hP_c3]
    exact shifted_binomial_ineq hdb
  have hQ_nz : (P + Polynomial.C 1 * Polynomial.X).NoInternalZeros :=
    Polynomial.noInternalZeros_add_C_mul_X hP_both.2 hP_c0 1
  -- Step D: Multiply by (1 + X)^a
  have hfinal := (Polynomial.isLogConcave_mul_one_add_X_pow hQ_lc hQ_nz a).1
  have hfactor :
      (1 + Polynomial.X : ℕ[X]) ^ a * (P + Polynomial.C 1 * Polynomial.X) =
        (1 + Polynomial.X) ^ (a + b) +
          Polynomial.X * (1 + Polynomial.X) ^ a +
          Polynomial.X * (1 + Polynomial.X) ^ b := by
    rw [hP_eq, map_one, one_mul]
    have hpow1 : (1 + Polynomial.X : ℕ[X]) ^ a * (1 + Polynomial.X) ^ b =
        (1 + Polynomial.X) ^ (a + b) := (pow_add _ a b).symm
    have hpow2 : (1 + Polynomial.X : ℕ[X]) ^ a * (1 + Polynomial.X) ^ d =
        (1 + Polynomial.X) ^ b := by
      rw [← pow_add, ← hbd]
    calc
      (1 + Polynomial.X : ℕ[X]) ^ a *
          ((1 + Polynomial.X) ^ b + Polynomial.X * (1 + Polynomial.X) ^ d + Polynomial.X)
          = (1 + Polynomial.X) ^ a * (1 + Polynomial.X) ^ b +
              Polynomial.X * ((1 + Polynomial.X) ^ a * (1 + Polynomial.X) ^ d) +
              Polynomial.X * (1 + Polynomial.X) ^ a := by ring
      _ = (1 + Polynomial.X) ^ (a + b) +
            Polynomial.X * (1 + Polynomial.X) ^ b +
            Polynomial.X * (1 + Polynomial.X) ^ a := by rw [hpow1, hpow2]
      _ = (1 + Polynomial.X) ^ (a + b) +
            Polynomial.X * (1 + Polynomial.X) ^ a +
            Polynomial.X * (1 + Polynomial.X) ^ b := by ring
  rwa [hfactor] at hfinal

/-- Every finite tree `G` with diameter at most `3` (`K_1`, `P_2`, stars `K_{1,m}`, and
double stars `S(a, b)`) has a log-concave independence polynomial. -/
theorem isLogConcave_indepPoly_of_isTree_diam_le_three
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hT : G.IsTree) (hd : G.diam ≤ 3) :
    G.indepPoly.IsLogConcave := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hbot : G = ⊥ := by
      ext u v
      simp [hsub.elim u v]
    rw [hbot, SimpleGraph.indepPoly_bot]
    exact (Polynomial.isLogConcave_one_add_X_pow (Fintype.card V)).1
  · have : Nontrivial V := hnt
    obtain ⟨u, v, huv, hdom⟩ :=
      SimpleGraph.exists_dominating_edge_of_isTree_diam_le_three hT hd
    rw [SimpleGraph.indepPoly_of_isTree_dominating_edge hT huv hdom]
    exact isLogConcave_doubleStarPoly _ _

end
