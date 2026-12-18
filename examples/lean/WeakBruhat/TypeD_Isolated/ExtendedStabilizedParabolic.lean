module

public import Frontier.Runs.Run_phase1_b1_type_d_2r_iso.StabilizedParabolic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup

/-!
# Extended Stabilized Parabolic Family and Anti-Palindromic Fork-Split Coxeter Elements in Type `D_n`

This module extends `InStabilizedParabolicFamilyD` (CONJ-0001) with an infinite all-odd-rank
non-self-dual family of rank-symmetric right weak Bruhat intervals `[1, w]_R` in `W(D_n)`
(CONJ-0003): boolean Coxeter elements `w` of connected odd-rank standard parabolic subgroups
`W_{K_m}` (`K_m = {0, 1, ..., 2m}`, `m ≥ 2`, `ℓ_D(w) = 2m + 1`) whose heap poset `H_w` places
the fork leaves `0` and `1` on opposite sides of the branch vertex `2` and has an anti-palindromic
orientation along the tail `2 - 3 - ... - 2m`.

## Architecture

1. **Boolean Coxeter / Heap-Ideal Bijection Engine**:
   Every `Nodup` word `ω : List (Fin n)` is reduced with `suppD hn (wordProdD hn ω) = ω.toFinset`.
   Matsumoto braid steps preserve `Nodup` and `adjD`-adjacent pair sublists `[a, b] <+ ω`,
   yielding a rank-preserving bijection between `[1, w]_R` and the order ideals `IsHeapIdeal ω`.
2. **Fork-Split Tail Transfer-Matrix Engine**:
   Under `IsAntiPalForkCoxeterD hn w`, prefix DP over `{0, ..., t + 2}` factors out `(1 + X)` at
   the fork `{0, 1, 2}` and propagates by 2×2 transfer matrices `M0 = [[1, 0], [1, X]]` and
   `M1 = [[1, X], [0, X]]` over `ℤ[X]`, giving
   `∑ x ∈ [1, w]_R, X ^ lengthD x = (1 + X) * quadForm initRow (prodM ds) ones`.
3. **Pure-`ℤ[X]` Palindromicity Engine**:
   Using `D = [[1, 0], [0, X]]`, `J = [[0, 1], [1, 0]]`, and
   `G = [[1 - X, X], [X, X^2 - X]]` via `Polynomial.reflect` (with no Laurent polynomials or
   matrix inverses), anti-palindromicity `ds.reverse = ds.map Bool.not` yields
   `f.reflect (ds.length + 2) = f`, hence rank symmetry of `[1, w]_R`.

## Main theorems

* `WeakBruhat.isRankSymmetricD_of_isAntiPalForkCoxeterD`
* `WeakBruhat.isRankSymmetricD_of_extendedStabilizedParabolicFamilyD`
* `WeakBruhat.inStabilizedParabolicFamilyD_to_extended`
-/

@[expose] public section

open scoped Polynomial

local infixl:50 " <+ " => List.Sublist

namespace WeakBruhat

/-! ### Section 1: Pair-sublist, `Nodup`, `occursBefore`, and `mapRange` helpers -/

lemma pair_sublist_nil {α : Type*} (a b : α) : ¬ ([a, b] <+ ([] : List α)) := by
  intro h
  cases h

lemma pair_sublist_cons {α : Type*} (a b x : α) (l : List α) :
    [a, b] <+ x :: l ↔ [a, b] <+ l ∨ (a = x ∧ b ∈ l) := by
  rw [List.cons_sublist_cons', List.singleton_sublist]

lemma pair_sublist_append {α : Type*} (a b : α) (l₁ l₂ : List α) :
    [a, b] <+ l₁ ++ l₂ ↔ [a, b] <+ l₁ ∨ [a, b] <+ l₂ ∨ (a ∈ l₁ ∧ b ∈ l₂) := by
  induction l₁ with
  | nil =>
    simp
  | cons x tl ih =>
    rw [List.cons_append, pair_sublist_cons, pair_sublist_cons, ih, List.mem_append,
      List.mem_cons]
    tauto

lemma pair_sublist_mem_left {α : Type*} {a b : α} {l : List α} (h : [a, b] <+ l) : a ∈ l := by
  induction l with
  | nil => exact absurd h (pair_sublist_nil a b)
  | cons x tl ih =>
    rw [pair_sublist_cons] at h
    rcases h with h' | ⟨rfl, _⟩
    · exact List.mem_cons_of_mem x (ih h')
    · exact List.mem_cons_self

lemma pair_sublist_mem_right {α : Type*} {a b : α} {l : List α} (h : [a, b] <+ l) : b ∈ l := by
  induction l with
  | nil => exact absurd h (pair_sublist_nil a b)
  | cons x tl ih =>
    rw [pair_sublist_cons] at h
    rcases h with h' | ⟨_, hb⟩
    · exact List.mem_cons_of_mem x (ih h')
    · exact List.mem_cons_of_mem x hb

lemma pair_sublist_pair_iff {α : Type*} (a b i j : α) :
    [a, b] <+ [i, j] ↔ a = i ∧ b = j := by
  rw [pair_sublist_cons, pair_sublist_cons, List.mem_singleton]
  constructor
  · rintro ((h | ⟨_, h⟩) | ⟨rfl, rfl⟩)
    · exact absurd h (pair_sublist_nil a b)
    · exact absurd h List.not_mem_nil
    · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    right
    exact ⟨rfl, rfl⟩

lemma pair_sublist_asymm_of_nodup {α : Type*} {a b : α} {l : List α}
    (hnd : l.Nodup) (hab : [a, b] <+ l) : ¬ ([b, a] <+ l) := by
  induction l with
  | nil => exact absurd hab (pair_sublist_nil a b)
  | cons x tl ih =>
    rw [List.nodup_cons] at hnd
    rw [pair_sublist_cons] at hab ⊢
    rintro (hba | ⟨rfl, ha⟩)
    · rcases hab with hab' | ⟨rfl, _⟩
      · exact ih hnd.2 hab' hba
      · exact hnd.1 (pair_sublist_mem_right hba)
    · rcases hab with hab' | ⟨heq, _⟩
      · exact hnd.1 (pair_sublist_mem_right hab')
      · subst heq
        exact hnd.1 ha

lemma pair_sublist_or_of_mem_of_ne {α : Type*} {a b : α} {l : List α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : [a, b] <+ l ∨ [b, a] <+ l := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x tl ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact absurd rfl hne
    · left
      rw [pair_sublist_cons]
      right
      exact ⟨rfl, hb'⟩
    · right
      rw [pair_sublist_cons]
      right
      exact ⟨rfl, ha'⟩
    · rcases ih ha' hb' with h | h
      · left
        rw [pair_sublist_cons]
        left
        exact h
      · right
        rw [pair_sublist_cons]
        left
        exact h

/-- Computable decision procedure for `[a, b] <+ l`. -/
def occursBefore {α : Type*} [DecidableEq α] (a b : α) : List α → Bool
  | [] => false
  | x :: l => if x = a then decide (b ∈ l) else occursBefore a b l

lemma occursBefore_eq_true_iff {α : Type*} [DecidableEq α] (a b : α) (l : List α) :
    occursBefore a b l = true ↔ [a, b] <+ l := by
  induction l with
  | nil =>
    constructor
    · intro h
      simp [occursBefore] at h
    · intro h
      exact absurd h (pair_sublist_nil a b)
  | cons x tl ih =>
    rw [occursBefore, pair_sublist_cons]
    by_cases hxa : x = a
    · rw [ite_eq_left hxa, decide_eq_true_iff]
      subst hxa
      constructor
      · intro hb
        right
        exact ⟨rfl, hb⟩
      · rintro (h | ⟨_, hb⟩)
        · exact pair_sublist_mem_right h
        · exact hb
    · rw [ite_eq_right hxa, ih]
      constructor
      · intro h
        left
        exact h
      · rintro (h | ⟨heq, _⟩)
        · exact h
        · exact absurd heq.symm hxa

lemma pair_sublist_filter {α : Type*} (p : α → Bool) {a b : α} {l : List α}
    (ha : p a = true) (hb : p b = true) :
    [a, b] <+ l.filter p ↔ [a, b] <+ l := by
  induction l with
  | nil =>
    simp
  | cons x tl ih =>
    cases hpx : p x with
    | false =>
      have hax : a ≠ x := by
        intro heq
        subst heq
        rw [ha] at hpx
        cases hpx
      have hfilt : (x :: tl).filter p = tl.filter p := by simp [hpx]
      rw [hfilt, ih, pair_sublist_cons]
      constructor
      · intro h
        left
        exact h
      · rintro (h | ⟨heq, _⟩)
        · exact h
        · exact absurd heq hax
    | true =>
      have hfilt : (x :: tl).filter p = x :: tl.filter p := by simp [hpx]
      rw [hfilt, pair_sublist_cons, pair_sublist_cons, ih, List.mem_filter]
      constructor
      · rintro (h | ⟨rfl, hbm, _⟩)
        · left
          exact h
        · right
          exact ⟨rfl, hbm⟩
      · rintro (h | ⟨rfl, hbm⟩)
        · left
          exact h
        · right
          exact ⟨rfl, hbm, hb⟩

lemma nodup_append_iff {α : Type*} {l₁ l₂ : List α} :
    (l₁ ++ l₂).Nodup ↔ l₁.Nodup ∧ l₂.Nodup ∧ ∀ a ∈ l₁, a ∉ l₂ := by
  induction l₁ with
  | nil => simp
  | cons x tl ih =>
    rw [List.cons_append, List.nodup_cons, List.nodup_cons, ih, List.mem_append]
    constructor
    · rintro ⟨hx, htl, hl2, hdisj⟩
      refine ⟨⟨fun h ↦ hx (Or.inl h), htl⟩, hl2, fun a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with rfl | hatl
      · exact fun h2 ↦ hx (Or.inr h2)
      · exact hdisj a hatl
    · rintro ⟨⟨hxtl, htl⟩, hl2, hdisj⟩
      refine ⟨fun h ↦ h.elim hxtl (hdisj x List.mem_cons_self), htl, hl2,
        fun a ha ↦ hdisj a (List.mem_cons_of_mem x ha)⟩

lemma exists_split_of_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ pre suf : List α, l = pre ++ a :: suf := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons x tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact ⟨[], tl, rfl⟩
    · rcases ih htl with ⟨pre, suf, rfl⟩
      exact ⟨x :: pre, suf, rfl⟩

lemma nodup_of_toFinset_card_eq_length {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ tl
    · have ha' : a ∈ tl.toFinset := List.mem_toFinset.mpr ha
      rw [Finset.insert_eq_of_mem ha'] at h
      have hle := List.toFinset_card_le tl
      omega
    · have ha' : a ∉ tl.toFinset := fun hm ↦ ha (List.mem_toFinset.mp hm)
      rw [Finset.card_insert_of_notMem ha'] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

/-- Prefix-indexed list `[f 0, f 1, ..., f (k - 1)]`, built by appending on the right. -/
def mapRange {α : Type*} (f : ℕ → α) : ℕ → List α
  | 0 => []
  | k + 1 => mapRange f k ++ [f k]

lemma length_mapRange {α : Type*} (f : ℕ → α) (k : ℕ) : (mapRange f k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mapRange, List.length_append, ih, List.length_singleton]

lemma mapRange_succ_left {α : Type*} (f : ℕ → α) (k : ℕ) :
    mapRange f (k + 1) = f 0 :: mapRange (fun i ↦ f (i + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mapRange, ih, List.cons_append]
    rfl

lemma reverse_mapRange {α : Type*} (f : ℕ → α) (k : ℕ) :
    (mapRange f k).reverse = mapRange (fun i ↦ f (k - 1 - i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mapRange, List.reverse_append, List.reverse_singleton, List.singleton_append, ih,
      mapRange_succ_left]
    have h0 : k + 1 - 1 - 0 = k := by omega
    have hfun : (fun i ↦ f (k + 1 - 1 - (i + 1))) = (fun i ↦ f (k - 1 - i)) := by
      funext i
      congr 1
      omega
    rw [h0, hfun]

lemma mapRange_map {α β : Type*} (f : ℕ → α) (g : α → β) (k : ℕ) :
    (mapRange f k).map g = mapRange (fun i ↦ g (f i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mapRange, List.map_append, ih, List.map_singleton]
    rfl

lemma mapRange_congr {α : Type*} {f g : ℕ → α} {k : ℕ} (h : ∀ i < k, f i = g i) :
    mapRange f k = mapRange g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mapRange, mapRange, ih (fun i hi ↦ h i (by omega)), h k (by omega)]

lemma card_filter_lt_fin {n M : ℕ} (hMn : M ≤ n) :
    (Finset.univ.filter (fun k : Fin n ↦ k.1 < M)).card = M := by
  have h : (Finset.univ.filter (fun k : Fin n ↦ k.1 < M)).card = (Finset.range M).card := by
    refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr hk
    · intro k₁ _ k₂ _ heq
      exact Fin.ext heq
    · intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hjM
  rw [h, Finset.card_range]

/-! ### Section 2: Boolean Coxeter words, Matsumoto commutation, and heap-ideal bijection -/

lemma isReducedWordD_of_nodup {n : ℕ} (hn : 2 ≤ n) {ω : List (Fin n)} (hnd : ω.Nodup) :
    IsReducedWordD hn ω := by
  induction ω with
  | nil =>
    simp [IsReducedWordD, lengthD_one]
  | cons k tl ih =>
    rw [List.nodup_cons] at hnd
    have hred_tl : IsReducedWordD hn tl := ih hnd.2
    have hnd_desc : ¬ isLeftDescentD hn (wordProdD hn tl) k := by
      intro hdesc
      have hmem_para : wordProdD hn tl ∈ parabolicSubgroupD hn tl.toFinset :=
        wordProdD_mem_parabolic hn (fun j hj ↦ List.mem_toFinset.mpr hj)
      have hsupp_sub : suppD hn (wordProdD hn tl) ⊆ tl.toFinset :=
        (mem_parabolicSubgroupD_iff_suppD_subset hn tl.toFinset (wordProdD hn tl)).mp hmem_para
      have hk_supp : k ∈ suppD hn (wordProdD hn tl) := by
        simp only [suppD, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨simpleRootD hn k, hdesc, ?_⟩
        rw [rootCoeffD_simpleRootD]
        simp
      exact hnd.1 (List.mem_toFinset.mp (hsupp_sub hk_supp))
    unfold IsReducedWordD at hred_tl ⊢
    rw [wordProdD_cons, lengthD_simpleD_mul_of_not_isLeftDescentD hn hnd_desc, hred_tl,
      List.length_cons]

lemma suppD_wordProdD_of_isReducedWordD {n : ℕ} (hn : 2 ≤ n) {ω : List (Fin n)}
    (hred : IsReducedWordD hn ω) : suppD hn (wordProdD hn ω) = ω.toFinset := by
  apply Finset.Subset.antisymm
  · exact (mem_parabolicSubgroupD_iff_suppD_subset hn ω.toFinset (wordProdD hn ω)).mp
      (wordProdD_mem_parabolic hn (fun j hj ↦ List.mem_toFinset.mpr hj))
  · intro k hk
    exact mem_suppD_of_mem_isReducedWordD hn hred k (List.mem_toFinset.mp hk)

lemma braidStepD_nodup_iff {n : ℕ} {ω₁ ω₂ : List (Fin n)} (h : BraidStepD ω₁ ω₂) :
    ω₁.Nodup ↔ ω₂.Nodup := by
  cases h with
  | comm pre suf i j hne _ =>
    have hmem : ∀ x : Fin n, x ∈ ([i, j] : List (Fin n)) ↔ x ∈ ([j, i] : List (Fin n)) := by
      intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    have hnd_ij : ([i, j] : List (Fin n)).Nodup := by
      rw [List.nodup_cons, List.mem_singleton]
      exact ⟨hne, List.nodup_singleton j⟩
    have hnd_ji : ([j, i] : List (Fin n)).Nodup := by
      rw [List.nodup_cons, List.mem_singleton]
      exact ⟨hne.symm, List.nodup_singleton i⟩
    simp only [nodup_append_iff, List.mem_append, hnd_ij, hnd_ji, hmem]
  | braid pre suf i j _ =>
    have hnot1 : ¬ (pre ++ [i, j, i] ++ suf).Nodup := by
      intro hnd
      have hmid : ([i, j, i] : List (Fin n)).Nodup :=
        ((nodup_append_iff.mp hnd).1 |> nodup_append_iff.mp).2.1
      rw [List.nodup_cons] at hmid
      exact hmid.1 (by simp)
    have hnot2 : ¬ (pre ++ [j, i, j] ++ suf).Nodup := by
      intro hnd
      have hmid : ([j, i, j] : List (Fin n)).Nodup :=
        ((nodup_append_iff.mp hnd).1 |> nodup_append_iff.mp).2.1
      rw [List.nodup_cons] at hmid
      exact hmid.1 (by simp)
    exact ⟨fun h1 ↦ absurd h1 hnot1, fun h2 ↦ absurd h2 hnot2⟩

lemma eqvGen_braidStepD_nodup_iff {n : ℕ} {ω₁ ω₂ : List (Fin n)}
    (h : Relation.EqvGen BraidStepD ω₁ ω₂) : ω₁.Nodup ↔ ω₂.Nodup := by
  induction h with
  | rel _ _ hr => exact braidStepD_nodup_iff hr
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma braidStepD_pair_sublist_iff {n : ℕ} {ω₁ ω₂ : List (Fin n)}
    (h : BraidStepD ω₁ ω₂) (hnd : ω₁.Nodup) {a b : Fin n} (hadj : adjD a b) :
    [a, b] <+ ω₁ ↔ [a, b] <+ ω₂ := by
  cases h with
  | comm pre suf i j _ hnadj =>
    have hnot_ij : ¬ ([a, b] <+ [i, j]) := by
      rw [pair_sublist_pair_iff]
      rintro ⟨rfl, rfl⟩
      exact hnadj hadj
    have hnot_ji : ¬ ([a, b] <+ [j, i]) := by
      rw [pair_sublist_pair_iff]
      rintro ⟨rfl, rfl⟩
      exact hnadj (adjD_symm hadj)
    have hmem : ∀ x : Fin n, x ∈ ([i, j] : List (Fin n)) ↔ x ∈ ([j, i] : List (Fin n)) := by
      intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    simp only [pair_sublist_append, List.mem_append, hmem, eq_false hnot_ij, eq_false hnot_ji]
  | braid pre suf i j _ =>
    exfalso
    have hmid : ([i, j, i] : List (Fin n)).Nodup :=
      ((nodup_append_iff.mp hnd).1 |> nodup_append_iff.mp).2.1
    rw [List.nodup_cons] at hmid
    exact hmid.1 (by simp)

lemma eqvGen_braidStepD_pair_sublist_iff {n : ℕ} {ω₁ ω₂ : List (Fin n)}
    (h : Relation.EqvGen BraidStepD ω₁ ω₂) (hnd : ω₁.Nodup) {a b : Fin n} (hadj : adjD a b) :
    [a, b] <+ ω₁ ↔ [a, b] <+ ω₂ := by
  induction h with
  | rel _ _ hr =>
    exact braidStepD_pair_sublist_iff hr hnd hadj
  | refl _ =>
    exact Iff.rfl
  | symm _ _ h' ih =>
    have hnd2 := (eqvGen_braidStepD_nodup_iff h').mpr hnd
    exact (ih hnd2).symm
  | trans _ _ _ h1 _ ih1 ih2 =>
    have hnd2 := (eqvGen_braidStepD_nodup_iff h1).mp hnd
    exact (ih1 hnd).trans (ih2 hnd2)

lemma wordProdD_comm_prefix {n : ℕ} (hn : 2 ≤ n) (a : Fin n) (pre suf : List (Fin n))
    (hcomm : ∀ x ∈ pre, x ≠ a ∧ ¬ adjD x a) :
    wordProdD hn (pre ++ a :: suf) = simpleD hn a * wordProdD hn (pre ++ suf) := by
  induction pre with
  | nil =>
    rw [List.nil_append, List.nil_append, wordProdD_cons]
  | cons x tl ih =>
    have hx := hcomm x List.mem_cons_self
    have htl := ih (fun y hy ↦ hcomm y (List.mem_cons_of_mem x hy))
    rw [List.cons_append, wordProdD_cons, htl, List.cons_append, wordProdD_cons, ← mul_assoc,
      ← mul_assoc, simpleD_mul_comm_of_not_adjD hn hx.1 hx.2]

lemma wordProdD_eq_of_same_adj_sublist {n : ℕ} (hn : 2 ≤ n) {ω₁ ω₂ : List (Fin n)}
    (hnd₁ : ω₁.Nodup) (hnd₂ : ω₂.Nodup)
    (hmem : ∀ x : Fin n, x ∈ ω₁ ↔ x ∈ ω₂)
    (hadj : ∀ a b : Fin n, adjD a b → ([a, b] <+ ω₁ ↔ [a, b] <+ ω₂)) :
    wordProdD hn ω₁ = wordProdD hn ω₂ := by
  induction ω₁ generalizing ω₂ with
  | nil =>
    cases ω₂ with
    | nil => rfl
    | cons y _ =>
      exfalso
      have hy : y ∈ ([] : List (Fin n)) := (hmem y).mpr List.mem_cons_self
      exact List.not_mem_nil hy
  | cons a tl₁ ih =>
    rw [List.nodup_cons] at hnd₁
    have ha₂ : a ∈ ω₂ := (hmem a).mp List.mem_cons_self
    rcases exists_split_of_mem ha₂ with ⟨pre, suf, rfl⟩
    have hnd_split := nodup_append_iff.mp hnd₂
    have hnd_asuf := List.nodup_cons.mp hnd_split.2.1
    have ha_not_pre : a ∉ pre := fun hp ↦ hnd_split.2.2 a hp List.mem_cons_self
    have hcomm : ∀ x ∈ pre, x ≠ a ∧ ¬ adjD x a := by
      intro x hx
      refine ⟨fun heq ↦ ha_not_pre (heq ▸ hx), fun hxa ↦ ?_⟩
      have hsub₂ : [x, a] <+ pre ++ a :: suf := by
        rw [pair_sublist_append]
        right
        right
        exact ⟨hx, List.mem_cons_self⟩
      have hsub₁ : [x, a] <+ a :: tl₁ := (hadj x a hxa).mpr hsub₂
      rw [pair_sublist_cons] at hsub₁
      rcases hsub₁ with htl | ⟨heq, _⟩
      · exact hnd₁.1 (pair_sublist_mem_right htl)
      · exact ha_not_pre (heq ▸ hx)
    have hnd_ps : (pre ++ suf).Nodup := by
      rw [nodup_append_iff]
      exact ⟨hnd_split.1, hnd_asuf.2,
        fun x hx hs ↦ hnd_split.2.2 x hx (List.mem_cons_of_mem a hs)⟩
    have ha_not_ps : a ∉ pre ++ suf := by
      rw [List.mem_append]
      rintro (hp | hs)
      · exact ha_not_pre hp
      · exact hnd_asuf.1 hs
    have hmem' : ∀ x : Fin n, x ∈ tl₁ ↔ x ∈ pre ++ suf := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        exact ⟨fun h ↦ absurd h hnd₁.1, fun h ↦ absurd h ha_not_ps⟩
      · have hx := hmem x
        simp only [List.mem_cons, List.mem_append] at hx ⊢
        tauto
    have hadj' : ∀ u v : Fin n, adjD u v → ([u, v] <+ tl₁ ↔ [u, v] <+ pre ++ suf) := by
      intro u v huv
      by_cases hua : u = a
      · subst hua
        exact ⟨fun h ↦ absurd (pair_sublist_mem_left h) hnd₁.1,
          fun h ↦ absurd (pair_sublist_mem_left h) ha_not_ps⟩
      · by_cases hva : v = a
        · subst hva
          exact ⟨fun h ↦ absurd (pair_sublist_mem_right h) hnd₁.1,
            fun h ↦ absurd (pair_sublist_mem_right h) ha_not_ps⟩
        · have h1 : [u, v] <+ a :: tl₁ ↔ [u, v] <+ tl₁ := by
            rw [pair_sublist_cons]
            constructor
            · rintro (h | ⟨heq, _⟩)
              · exact h
              · exact absurd heq hua
            · intro h
              left
              exact h
          have h2 : [u, v] <+ pre ++ a :: suf ↔ [u, v] <+ pre ++ suf := by
            rw [pair_sublist_append, pair_sublist_append, pair_sublist_cons, List.mem_cons]
            constructor
            · rintro (hp | (hs | ⟨heq, _⟩) | ⟨hu, hvs⟩)
              · left; exact hp
              · right; left; exact hs
              · exact absurd heq hua
              · rcases hvs with rfl | hvs'
                · exact absurd rfl hva
                · right; right; exact ⟨hu, hvs'⟩
            · rintro (hp | hs | ⟨hu, hvs⟩)
              · left; exact hp
              · right; left; left; exact hs
              · right; right; exact ⟨hu, Or.inr hvs⟩
          exact h1.symm.trans ((hadj u v huv).trans h2)
    rw [wordProdD_cons, wordProdD_comm_prefix hn a pre suf hcomm,
      ih hnd₁.2 hnd_ps hmem' hadj']

/-- Order ideal of the heap poset of a word `ω`: closed downward along `adjD`-edges oriented
by `ω`. -/
def IsHeapIdeal {n : ℕ} (ω : List (Fin n)) (I : Finset (Fin n)) : Prop :=
  I ⊆ ω.toFinset ∧ ∀ a b : Fin n, adjD a b → [a, b] <+ ω → b ∈ I → a ∈ I

instance {n : ℕ} (ω : List (Fin n)) (I : Finset (Fin n)) : Decidable (IsHeapIdeal ω I) :=
  decidable_of_iff
    (I ⊆ ω.toFinset ∧
      ∀ a b : Fin n, adjD a b → occursBefore a b ω = true → b ∈ I → a ∈ I)
    (by simp only [IsHeapIdeal, occursBefore_eq_true_iff])

/-- The set of all heap order ideals of `ω`. -/
def heapIdeals {n : ℕ} (ω : List (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun I ↦ IsHeapIdeal ω I

/-- The right weak Bruhat lower interval `[1, w]_R`. -/
def intervalD {n : ℕ} (w : PermD n) : Finset (PermD n) :=
  Finset.univ.filter fun x ↦ weakLED x w

lemma coeff_sum_X_pow_intervalD {n : ℕ} (w : PermD n) (k : ℕ) :
    (∑ x ∈ intervalD w, (Polynomial.X : ℤ[X]) ^ lengthD x).coeff k =
      ((intervalRankD w k).card : ℤ) := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext x
  simp only [intervalD, intervalRankD, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩

/-- Auxiliary Matsumoto characterization of every element `u ≤_R w` when `w = wordProdD hn ω`
for a `Nodup` (boolean) word `ω`. -/
lemma boolean_weakLED_word_data {n : ℕ} (hn : 2 ≤ n) {ω : List (Fin n)} (hnd : ω.Nodup)
    {u : PermD n} (hu : weakLED u (wordProdD hn ω)) :
    ∃ ωu ωv : List (Fin n),
      IsReducedWordD hn ωu ∧ wordProdD hn ωu = u ∧
      (ωu ++ ωv).Nodup ∧
      Relation.EqvGen BraidStepD (ωu ++ ωv) ω ∧
      suppD hn u = ωu.toFinset ∧
      lengthD u = (suppD hn u).card := by
  rcases exists_isReducedWordD hn u with ⟨ωu, hred_u, hprod_u⟩
  rcases exists_isReducedWordD hn (u⁻¹ * wordProdD hn ω) with ⟨ωv, hred_v, hprod_v⟩
  have hprod_uv : wordProdD hn (ωu ++ ωv) = wordProdD hn ω := by
    rw [wordProdD_append, hprod_u, hprod_v, mul_inv_cancel_left]
  have hred_uv : IsReducedWordD hn (ωu ++ ωv) := by
    unfold IsReducedWordD at hred_u hred_v ⊢
    rw [hprod_uv, List.length_append, ← hred_u, ← hred_v, hprod_u, hprod_v]
    exact hu.symm
  have hred_ω : IsReducedWordD hn ω := isReducedWordD_of_nodup hn hnd
  have heqv : Relation.EqvGen BraidStepD (ωu ++ ωv) ω :=
    matsumotoD hn hred_uv hred_ω hprod_uv
  have hnd_uv : (ωu ++ ωv).Nodup := (eqvGen_braidStepD_nodup_iff heqv).mpr hnd
  have hnd_u : ωu.Nodup := (nodup_append_iff.mp hnd_uv).1
  have hsupp_u : suppD hn u = ωu.toFinset := by
    rw [← hprod_u]
    exact suppD_wordProdD_of_isReducedWordD hn hred_u
  have hlen_u : lengthD u = (suppD hn u).card := by
    rw [hsupp_u, List.toFinset_card_of_nodup hnd_u, ← hprod_u]
    exact hred_u
  exact ⟨ωu, ωv, hred_u, hprod_u, hnd_uv, heqv, hsupp_u, hlen_u⟩

/-- Rank-generating polynomial bijection for boolean intervals:
for any `Nodup` word `ω` and `w = wordProdD hn ω`, `u ↦ suppD hn u` bijects `[1, w]_R`
with `heapIdeals ω` while preserving `lengthD u = I.card`. -/
theorem sum_X_pow_intervalD_eq_sum_heapIdeals {n : ℕ} (hn : 2 ≤ n)
    {ω : List (Fin n)} (hnd : ω.Nodup) :
    ∑ x ∈ intervalD (wordProdD hn ω), (Polynomial.X : ℤ[X]) ^ lengthD x =
      ∑ I ∈ heapIdeals ω, (Polynomial.X : ℤ[X]) ^ I.card := by
  refine Finset.sum_bij (fun u _ ↦ suppD hn u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [intervalD, heapIdeals, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases boolean_weakLED_word_data hn hnd hu with
      ⟨ωu, ωv, _, _, hnd_uv, heqv, hsupp_u, _⟩
    have hdisj := (nodup_append_iff.mp hnd_uv).2.2
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [hsupp_u, List.mem_toFinset] at hk
      exact List.mem_toFinset.mpr
        ((eqvGen_braidStepD_mem_iff heqv k).mp (List.mem_append.mpr (Or.inl hk)))
    · intro a b hadj hab hb
      rw [hsupp_u, List.mem_toFinset] at hb ⊢
      have hab_uv : [a, b] <+ ωu ++ ωv :=
        (eqvGen_braidStepD_pair_sublist_iff heqv hnd_uv hadj).mpr hab
      rw [pair_sublist_append] at hab_uv
      rcases hab_uv with hu_ab | hv_ab | ⟨ha_u, _⟩
      · exact pair_sublist_mem_left hu_ab
      · exact absurd (pair_sublist_mem_right hv_ab) (hdisj b hb)
      · exact ha_u
  · intro u₁ hu₁ u₂ hu₂ hsupp_eq
    simp only [intervalD, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    rcases boolean_weakLED_word_data hn hnd hu₁ with
      ⟨ωu₁, ωv₁, _, hprod₁, hnd_uv₁, heqv₁, hsupp₁, _⟩
    rcases boolean_weakLED_word_data hn hnd hu₂ with
      ⟨ωu₂, ωv₂, _, hprod₂, hnd_uv₂, heqv₂, hsupp₂, _⟩
    have hnd_u₁ := (nodup_append_iff.mp hnd_uv₁).1
    have hnd_u₂ := (nodup_append_iff.mp hnd_uv₂).1
    have hdisj₁ := (nodup_append_iff.mp hnd_uv₁).2.2
    have hdisj₂ := (nodup_append_iff.mp hnd_uv₂).2.2
    have hmem : ∀ x : Fin n, x ∈ ωu₁ ↔ x ∈ ωu₂ := by
      intro x
      rw [← List.mem_toFinset, ← hsupp₁, hsupp_eq, hsupp₂, List.mem_toFinset]
    have hadj_iff : ∀ a b : Fin n, adjD a b → ([a, b] <+ ωu₁ ↔ [a, b] <+ ωu₂) := by
      intro a b hadj
      constructor
      · intro h1
        have ha₂ : a ∈ ωu₂ := (hmem a).mp (pair_sublist_mem_left h1)
        have hb₂ : b ∈ ωu₂ := (hmem b).mp (pair_sublist_mem_right h1)
        have h_uv₁ : [a, b] <+ ωu₁ ++ ωv₁ := by
          rw [pair_sublist_append]
          left
          exact h1
        have h_ω : [a, b] <+ ω :=
          (eqvGen_braidStepD_pair_sublist_iff heqv₁ hnd_uv₁ hadj).mp h_uv₁
        have h_uv₂ : [a, b] <+ ωu₂ ++ ωv₂ :=
          (eqvGen_braidStepD_pair_sublist_iff heqv₂ hnd_uv₂ hadj).mpr h_ω
        rw [pair_sublist_append] at h_uv₂
        rcases h_uv₂ with h2 | hv | ⟨_, hbv⟩
        · exact h2
        · exact absurd (pair_sublist_mem_right hv) (hdisj₂ b hb₂)
        · exact absurd hbv (hdisj₂ b hb₂)
      · intro h2
        have ha₁ : a ∈ ωu₁ := (hmem a).mpr (pair_sublist_mem_left h2)
        have hb₁ : b ∈ ωu₁ := (hmem b).mpr (pair_sublist_mem_right h2)
        have h_uv₂ : [a, b] <+ ωu₂ ++ ωv₂ := by
          rw [pair_sublist_append]
          left
          exact h2
        have h_ω : [a, b] <+ ω :=
          (eqvGen_braidStepD_pair_sublist_iff heqv₂ hnd_uv₂ hadj).mp h_uv₂
        have h_uv₁ : [a, b] <+ ωu₁ ++ ωv₁ :=
          (eqvGen_braidStepD_pair_sublist_iff heqv₁ hnd_uv₁ hadj).mpr h_ω
        rw [pair_sublist_append] at h_uv₁
        rcases h_uv₁ with h1 | hv | ⟨_, hbv⟩
        · exact h1
        · exact absurd (pair_sublist_mem_right hv) (hdisj₁ b hb₁)
        · exact absurd hbv (hdisj₁ b hb₁)
    rw [← hprod₁, ← hprod₂]
    exact wordProdD_eq_of_same_adj_sublist hn hnd_u₁ hnd_u₂ hmem hadj_iff
  · intro I hI
    simp only [heapIdeals, Finset.mem_filter, Finset.mem_univ, true_and] at hI
    let pI : Fin n → Bool := fun x ↦ decide (x ∈ I)
    let pNotI : Fin n → Bool := fun x ↦ decide (x ∉ I)
    let ωu : List (Fin n) := ω.filter pI
    let ωv : List (Fin n) := ω.filter pNotI
    have hnd_u : ωu.Nodup := hnd.filter pI
    have hnd_v : ωv.Nodup := hnd.filter pNotI
    have hnd_uv : (ωu ++ ωv).Nodup := by
      rw [nodup_append_iff]
      refine ⟨hnd_u, hnd_v, fun a ha hv ↦ ?_⟩
      have haI : a ∈ I := decide_eq_true_iff.mp (List.mem_filter.mp ha).2
      have haNotI : a ∉ I := decide_eq_true_iff.mp (List.mem_filter.mp hv).2
      exact haNotI haI
    have hmem_uv : ∀ x : Fin n, x ∈ ωu ++ ωv ↔ x ∈ ω := by
      intro x
      rw [List.mem_append]
      simp only [ωu, ωv, List.mem_filter, pI, pNotI, decide_eq_true_iff]
      by_cases hx : x ∈ I
      · exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ Or.inl ⟨h, hx⟩⟩
      · exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ Or.inr ⟨h, hx⟩⟩
    have hadj_uv : ∀ a b : Fin n, adjD a b → ([a, b] <+ ωu ++ ωv ↔ [a, b] <+ ω) := by
      intro a b hadj
      by_cases haI : a ∈ I <;> by_cases hbI : b ∈ I
      · have hpa : pI a = true := decide_eq_true_iff.mpr haI
        have hpb : pI b = true := decide_eq_true_iff.mpr hbI
        have hbv : b ∉ ωv := fun h ↦
          (decide_eq_true_iff.mp (List.mem_filter.mp h).2) hbI
        rw [pair_sublist_append, pair_sublist_filter pI hpa hpb]
        constructor
        · rintro (h | h | ⟨_, h⟩)
          · exact h
          · exact absurd (pair_sublist_mem_right h) hbv
          · exact absurd h hbv
        · intro h
          left
          exact h
      · have hpa : pI a = true := decide_eq_true_iff.mpr haI
        have hpb : pNotI b = true := decide_eq_true_iff.mpr hbI
        have hav : a ∉ ωv := fun h ↦
          (decide_eq_true_iff.mp (List.mem_filter.mp h).2) haI
        have hbu : b ∉ ωu := fun h ↦
          hbI (decide_eq_true_iff.mp (List.mem_filter.mp h).2)
        rw [pair_sublist_append]
        constructor
        · rintro (h | h | ⟨hau, hbv⟩)
          · exact absurd (pair_sublist_mem_right h) hbu
          · exact absurd (pair_sublist_mem_left h) hav
          · have haω : a ∈ ω := (List.mem_filter.mp hau).1
            have hbω : b ∈ ω := (List.mem_filter.mp hbv).1
            rcases pair_sublist_or_of_mem_of_ne haω hbω (adjD_ne hadj) with hab | hba
            · exact hab
            · exact absurd (hI.2 b a (adjD_symm hadj) hba haI) hbI
        · intro hab
          right
          right
          exact ⟨List.mem_filter.mpr ⟨pair_sublist_mem_left hab, hpa⟩,
            List.mem_filter.mpr ⟨pair_sublist_mem_right hab, hpb⟩⟩
      · have hau : a ∉ ωu := fun h ↦
          haI (decide_eq_true_iff.mp (List.mem_filter.mp h).2)
        have hbv : b ∉ ωv := fun h ↦
          (decide_eq_true_iff.mp (List.mem_filter.mp h).2) hbI
        rw [pair_sublist_append]
        constructor
        · rintro (h | h | ⟨h, _⟩)
          · exact absurd (pair_sublist_mem_left h) hau
          · exact absurd (pair_sublist_mem_right h) hbv
          · exact absurd h hau
        · intro hab
          exact absurd (hI.2 a b hadj hab hbI) haI
      · have hpa : pNotI a = true := decide_eq_true_iff.mpr haI
        have hpb : pNotI b = true := decide_eq_true_iff.mpr hbI
        have hau : a ∉ ωu := fun h ↦
          haI (decide_eq_true_iff.mp (List.mem_filter.mp h).2)
        rw [pair_sublist_append, pair_sublist_filter pNotI hpa hpb]
        constructor
        · rintro (h | h | ⟨h, _⟩)
          · exact absurd (pair_sublist_mem_left h) hau
          · exact h
          · exact absurd h hau
        · intro h
          right
          left
          exact h
    have hprod_eq : wordProdD hn (ωu ++ ωv) = wordProdD hn ω :=
      wordProdD_eq_of_same_adj_sublist hn hnd_uv hnd hmem_uv hadj_uv
    have hred_u : IsReducedWordD hn ωu := isReducedWordD_of_nodup hn hnd_u
    have hred_v : IsReducedWordD hn ωv := isReducedWordD_of_nodup hn hnd_v
    have hred_uv : IsReducedWordD hn (ωu ++ ωv) := isReducedWordD_of_nodup hn hnd_uv
    refine ⟨wordProdD hn ωu, ?_, ?_⟩
    · simp only [intervalD, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmul : wordProdD hn ωu * wordProdD hn ωv = wordProdD hn ω := by
        rw [← wordProdD_append, hprod_eq]
      have hinv_eq : (wordProdD hn ωu)⁻¹ * wordProdD hn ω = wordProdD hn ωv := by
        rw [← hmul, inv_mul_cancel_left]
      unfold weakLED
      rw [hinv_eq]
      unfold IsReducedWordD at hred_u hred_v hred_uv
      rw [hred_u, hred_v, ← hprod_eq, hred_uv, List.length_append]
    · rw [suppD_wordProdD_of_isReducedWordD hn hred_u]
      ext x
      simp only [ωu, pI, List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
      exact ⟨And.right, fun hx ↦ ⟨List.mem_toFinset.mp (hI.1 hx), hx⟩⟩
  · intro u hu
    simp only [intervalD, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases boolean_weakLED_word_data hn hnd hu with ⟨_, _, _, _, _, _, _, hlen_u⟩
    rw [hlen_u]

/-! ### Section 3: Lightweight 2×2 polynomial matrices and pure-`ℤ[X]` palindromicity engine -/

/-- 2-component vector over `ℤ[X]`. -/
@[ext]
structure Vec2 where
  x : ℤ[X]
  y : ℤ[X]

/-- 2×2 matrix over `ℤ[X]`. -/
@[ext]
structure Mat2 where
  a : ℤ[X]
  b : ℤ[X]
  c : ℤ[X]
  d : ℤ[X]

noncomputable def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

noncomputable def Mat2.mul (P Q : Mat2) : Mat2 :=
  ⟨P.a * Q.a + P.b * Q.c, P.a * Q.b + P.b * Q.d,
   P.c * Q.a + P.d * Q.c, P.c * Q.b + P.d * Q.d⟩

def Mat2.transpose (P : Mat2) : Mat2 := ⟨P.a, P.c, P.b, P.d⟩

noncomputable def Vec2.rowMul (v : Vec2) (P : Mat2) : Vec2 :=
  ⟨v.x * P.a + v.y * P.c, v.x * P.b + v.y * P.d⟩

noncomputable def Mat2.mulVec (P : Mat2) (v : Vec2) : Vec2 :=
  ⟨P.a * v.x + P.b * v.y, P.c * v.x + P.d * v.y⟩

noncomputable def Vec2.dot (v w : Vec2) : ℤ[X] := v.x * w.x + v.y * w.y

noncomputable def Vec2.smul (s : ℤ[X]) (v : Vec2) : Vec2 := ⟨s * v.x, s * v.y⟩

noncomputable def quadForm (v : Vec2) (P : Mat2) (w : Vec2) : ℤ[X] :=
  Vec2.dot (Vec2.rowMul v P) w

lemma Mat2.mul_assoc (P Q R : Mat2) : (P.mul Q).mul R = P.mul (Q.mul R) := by
  ext <;> simp only [Mat2.mul] <;> ring

lemma Mat2.one_mul (P : Mat2) : Mat2.one.mul P = P := by
  ext <;> simp only [Mat2.one, Mat2.mul] <;> ring

lemma Mat2.mul_one (P : Mat2) : P.mul Mat2.one = P := by
  ext <;> simp only [Mat2.one, Mat2.mul] <;> ring

lemma Mat2.transpose_one : Mat2.one.transpose = Mat2.one := by
  ext <;> rfl

lemma Mat2.transpose_mul (P Q : Mat2) :
    (P.mul Q).transpose = Q.transpose.mul P.transpose := by
  ext <;> simp only [Mat2.mul, Mat2.transpose] <;> ring

lemma Vec2.rowMul_one (v : Vec2) : Vec2.rowMul v Mat2.one = v := by
  ext <;> simp only [Vec2.rowMul, Mat2.one] <;> ring

lemma Vec2.rowMul_mul (v : Vec2) (P Q : Mat2) :
    Vec2.rowMul v (P.mul Q) = Vec2.rowMul (Vec2.rowMul v P) Q := by
  ext <;> simp only [Vec2.rowMul, Mat2.mul] <;> ring

lemma Vec2.rowMul_smul (s : ℤ[X]) (v : Vec2) (P : Mat2) :
    Vec2.rowMul (Vec2.smul s v) P = Vec2.smul s (Vec2.rowMul v P) := by
  ext <;> simp only [Vec2.rowMul, Vec2.smul] <;> ring

lemma Vec2.dot_smul_left (s : ℤ[X]) (v w : Vec2) :
    Vec2.dot (Vec2.smul s v) w = s * Vec2.dot v w := by
  simp only [Vec2.dot, Vec2.smul]
  ring

lemma Vec2.dot_smul_right (s : ℤ[X]) (v w : Vec2) :
    Vec2.dot v (Vec2.smul s w) = s * Vec2.dot v w := by
  simp only [Vec2.dot, Vec2.smul]
  ring

lemma quadForm_eq_dot_mulVec (v : Vec2) (P : Mat2) (w : Vec2) :
    quadForm v P w = Vec2.dot v (P.mulVec w) := by
  simp only [quadForm, Vec2.dot, Vec2.rowMul, Mat2.mulVec]
  ring

lemma quadForm_transpose (v : Vec2) (P : Mat2) (w : Vec2) :
    quadForm v P.transpose w = quadForm w P v := by
  simp only [quadForm, Vec2.dot, Vec2.rowMul, Mat2.transpose]
  ring

lemma quadForm_mul_left (v : Vec2) (A B : Mat2) (w : Vec2) :
    quadForm (Vec2.rowMul v A) B w = quadForm v (A.mul B) w := by
  simp only [quadForm, Vec2.rowMul_mul]

lemma quadForm_mul_right (v : Vec2) (A B : Mat2) (w : Vec2) :
    quadForm v A (B.mulVec w) = quadForm v (A.mul B) w := by
  simp only [quadForm, Vec2.dot, Vec2.rowMul, Mat2.mul, Mat2.mulVec]
  ring

lemma quadForm_smul_left (s : ℤ[X]) (v : Vec2) (P : Mat2) (w : Vec2) :
    quadForm (Vec2.smul s v) P w = s * quadForm v P w := by
  rw [quadForm, Vec2.rowMul_smul, Vec2.dot_smul_left, quadForm]

lemma quadForm_smul_right (s : ℤ[X]) (v : Vec2) (P : Mat2) (w : Vec2) :
    quadForm v P (Vec2.smul s w) = s * quadForm v P w := by
  rw [quadForm, Vec2.dot_smul_right, quadForm]

/-- Transfer matrix `M_0(X) = [[1, 0], [1, X]]` (for tail step `t + 2 ≺ t + 3`). -/
noncomputable def M0 : Mat2 := ⟨1, 0, 1, Polynomial.X⟩

/-- Transfer matrix `M_1(X) = [[1, X], [0, X]]` (for tail step `t + 3 ≺ t + 2`). -/
noncomputable def M1 : Mat2 := ⟨1, Polynomial.X, 0, Polynomial.X⟩

/-- Indexed transfer matrix `M(b)`. -/
noncomputable def M (b : Bool) : Mat2 := if b then M1 else M0

@[simp] lemma M_false : M false = M0 := rfl
@[simp] lemma M_true : M true = M1 := rfl

noncomputable def initRow : Vec2 := ⟨1, Polynomial.X ^ 2⟩
noncomputable def ones : Vec2 := ⟨1, 1⟩
noncomputable def uVec : Vec2 := ⟨1, Polynomial.X⟩
noncomputable def DMat : Mat2 := ⟨1, 0, 0, Polynomial.X⟩
noncomputable def JMat : Mat2 := ⟨0, 1, 1, 0⟩
noncomputable def GMat : Mat2 :=
  ⟨1 - Polynomial.X, Polynomial.X, Polynomial.X, Polynomial.X ^ 2 - Polynomial.X⟩

/-- Ordered product of transfer matrices along a Boolean direction list. -/
noncomputable def prodM : List Bool → Mat2
  | [] => Mat2.one
  | b :: bs => (M b).mul (prodM bs)

lemma prodM_append (l₁ l₂ : List Bool) : prodM (l₁ ++ l₂) = (prodM l₁).mul (prodM l₂) := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, prodM, Mat2.one_mul]
  | cons b bs ih =>
    rw [List.cons_append, prodM, prodM, ih, Mat2.mul_assoc]

lemma prodM_singleton (b : Bool) : prodM [b] = M b := by
  rw [prodM, prodM, Mat2.mul_one]

/-- Identity A (single step): `D * M(b) = M(!b)^T * D`. -/
lemma DMat_mul_M (b : Bool) : DMat.mul (M b) = (M (!b)).transpose.mul DMat := by
  cases b with
  | false =>
    rw [Bool.not_false, M_false, M_true]
    ext <;> simp only [DMat, M0, M1, Mat2.mul, Mat2.transpose] <;> ring
  | true =>
    rw [Bool.not_true, M_true, M_false]
    ext <;> simp only [DMat, M0, M1, Mat2.mul, Mat2.transpose] <;> ring

/-- Identity A (list product): `D * prodM ds = (prodM (ds.map not).reverse)^T * D`. -/
lemma DMat_mul_prodM (ds : List Bool) :
    DMat.mul (prodM ds) = (prodM (ds.map Bool.not).reverse).transpose.mul DMat := by
  induction ds with
  | nil =>
    rw [List.map_nil, List.reverse_nil, prodM, Mat2.transpose_one, Mat2.mul_one, Mat2.one_mul]
  | cons b bs ih =>
    rw [prodM, ← Mat2.mul_assoc, DMat_mul_M b, Mat2.mul_assoc, ih, ← Mat2.mul_assoc,
      ← Mat2.transpose_mul, ← prodM_singleton (!b), ← prodM_append]
    simp only [List.map_cons, List.reverse_cons]

lemma rowMul_uVec_DMat : Vec2.rowMul uVec DMat = initRow := by
  ext <;> simp only [Vec2.rowMul, uVec, DMat, initRow] <;> ring

lemma mulVec_DMat_ones : DMat.mulVec ones = uVec := by
  ext <;> simp only [Mat2.mulVec, DMat, ones, uVec] <;> ring

/-- Under anti-palindromicity `ds.reverse = ds.map Bool.not`, `D`-sliding symmetrizes
the boundary vectors: `quadForm initRow (prodM ds) ones = quadForm uVec (prodM ds) uVec`. -/
lemma quadForm_initRow_ones_eq_uVec {ds : List Bool} (hanti : ds.reverse = ds.map Bool.not) :
    quadForm initRow (prodM ds) ones = quadForm uVec (prodM ds) uVec := by
  have hrev : (ds.map Bool.not).reverse = ds := by
    rw [← hanti, List.reverse_reverse]
  have hD : DMat.mul (prodM ds) = (prodM ds).transpose.mul DMat := by
    have h := DMat_mul_prodM ds
    rwa [hrev] at h
  calc
    quadForm initRow (prodM ds) ones
        = quadForm (Vec2.rowMul uVec DMat) (prodM ds) ones := by rw [rowMul_uVec_DMat]
    _ = quadForm uVec (DMat.mul (prodM ds)) ones := quadForm_mul_left uVec DMat (prodM ds) ones
    _ = quadForm uVec ((prodM ds).transpose.mul DMat) ones := by rw [hD]
    _ = quadForm uVec (prodM ds).transpose (DMat.mulVec ones) :=
          (quadForm_mul_right uVec (prodM ds).transpose DMat ones).symm
    _ = quadForm uVec (prodM ds).transpose uVec := by rw [mulVec_DMat_ones]
    _ = quadForm uVec (prodM ds) uVec := quadForm_transpose uVec (prodM ds) uVec

/-- Entrywise degree bound for `Mat2`. -/
def Mat2.degLe (k : ℕ) (P : Mat2) : Prop :=
  P.a.natDegree ≤ k ∧ P.b.natDegree ≤ k ∧ P.c.natDegree ≤ k ∧ P.d.natDegree ≤ k

/-- Entrywise polynomial reflection at degree `k` for `Mat2`. -/
noncomputable def Mat2.reflect (k : ℕ) (P : Mat2) : Mat2 :=
  ⟨P.a.reflect k, P.b.reflect k, P.c.reflect k, P.d.reflect k⟩

lemma Mat2.degLe_one : Mat2.one.degLe 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Mat2.one]

lemma Mat2.degLe_M (b : Bool) : (M b).degLe 1 := by
  cases b with
  | false =>
    rw [M_false]
    exact ⟨by simp [M0], by simp [M0], by simp [M0], Polynomial.natDegree_X_le⟩
  | true =>
    rw [M_true]
    exact ⟨by simp [M1], Polynomial.natDegree_X_le, by simp [M1], Polynomial.natDegree_X_le⟩

lemma natDegree_mul_add_mul_le {k₁ k₂ : ℕ} {p₁ p₂ q₁ q₂ : ℤ[X]}
    (hp₁ : p₁.natDegree ≤ k₁) (hp₂ : p₂.natDegree ≤ k₁)
    (hq₁ : q₁.natDegree ≤ k₂) (hq₂ : q₂.natDegree ≤ k₂) :
    (p₁ * q₁ + p₂ * q₂).natDegree ≤ k₁ + k₂ := by
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (le_trans Polynomial.natDegree_mul_le (add_le_add hp₁ hq₁))
      (le_trans Polynomial.natDegree_mul_le (add_le_add hp₂ hq₂)))

lemma Mat2.degLe_mul {k₁ k₂ : ℕ} {P Q : Mat2} (hP : P.degLe k₁) (hQ : Q.degLe k₂) :
    (P.mul Q).degLe (k₁ + k₂) := by
  exact ⟨natDegree_mul_add_mul_le hP.1 hP.2.1 hQ.1 hQ.2.2.1,
    natDegree_mul_add_mul_le hP.1 hP.2.1 hQ.2.1 hQ.2.2.2,
    natDegree_mul_add_mul_le hP.2.2.1 hP.2.2.2 hQ.1 hQ.2.2.1,
    natDegree_mul_add_mul_le hP.2.2.1 hP.2.2.2 hQ.2.1 hQ.2.2.2⟩

lemma Mat2.degLe_prodM (ds : List Bool) : (prodM ds).degLe ds.length := by
  induction ds with
  | nil => exact Mat2.degLe_one
  | cons b bs ih =>
    rw [prodM, List.length_cons, add_comm]
    exact Mat2.degLe_mul (Mat2.degLe_M b) ih

lemma Mat2.reflect_mul {k₁ k₂ : ℕ} {P Q : Mat2} (hP : P.degLe k₁) (hQ : Q.degLe k₂) :
    (P.mul Q).reflect (k₁ + k₂) = (P.reflect k₁).mul (Q.reflect k₂) := by
  ext
  · simp only [Mat2.reflect, Mat2.mul, Polynomial.reflect_add,
      Polynomial.reflect_mul P.a Q.a hP.1 hQ.1,
      Polynomial.reflect_mul P.b Q.c hP.2.1 hQ.2.2.1]
  · simp only [Mat2.reflect, Mat2.mul, Polynomial.reflect_add,
      Polynomial.reflect_mul P.a Q.b hP.1 hQ.2.1,
      Polynomial.reflect_mul P.b Q.d hP.2.1 hQ.2.2.2]
  · simp only [Mat2.reflect, Mat2.mul, Polynomial.reflect_add,
      Polynomial.reflect_mul P.c Q.a hP.2.2.1 hQ.1,
      Polynomial.reflect_mul P.d Q.c hP.2.2.2 hQ.2.2.1]
  · simp only [Mat2.reflect, Mat2.mul, Polynomial.reflect_add,
      Polynomial.reflect_mul P.c Q.b hP.2.2.1 hQ.2.1,
      Polynomial.reflect_mul P.d Q.d hP.2.2.2 hQ.2.2.2]

lemma JMat_mul_JMat : JMat.mul JMat = Mat2.one := by
  ext <;> simp only [JMat, Mat2.mul, Mat2.one] <;> ring

lemma Mat2.reflect_one : Mat2.one.reflect 0 = Mat2.one := by
  ext <;> simp [Mat2.one, Mat2.reflect]

/-- Identity B (single step): `(M b).reflect 1 = J * M (!b) * J`. -/
lemma Mat2.reflect_M (b : Bool) :
    (M b).reflect 1 = (JMat.mul (M (!b))).mul JMat := by
  cases b with
  | false =>
    rw [Bool.not_false, M_false, M_true]
    ext <;> simp [M0, M1, JMat, Mat2.mul, Mat2.reflect]
  | true =>
    rw [Bool.not_true, M_true, M_false]
    ext <;> simp [M0, M1, JMat, Mat2.mul, Mat2.reflect]

/-- Identity B (list product): `(prodM ds).reflect ds.length = J * prodM (ds.map not) * J`. -/
lemma Mat2.reflect_prodM (ds : List Bool) :
    (prodM ds).reflect ds.length = (JMat.mul (prodM (ds.map Bool.not))).mul JMat := by
  induction ds with
  | nil =>
    rw [List.map_nil, List.length_nil, prodM, Mat2.reflect_one, Mat2.mul_one, JMat_mul_JMat]
  | cons b bs ih =>
    rw [prodM, List.length_cons, add_comm,
      Mat2.reflect_mul (Mat2.degLe_M b) (Mat2.degLe_prodM bs),
      Mat2.reflect_M b, ih, List.map_cons, prodM]
    calc
      ((JMat.mul (M (!b))).mul JMat).mul ((JMat.mul (prodM (bs.map Bool.not))).mul JMat)
          = ((JMat.mul (M (!b))).mul (JMat.mul JMat)).mul
              ((prodM (bs.map Bool.not)).mul JMat) := by
            simp only [Mat2.mul_assoc]
      _ = (JMat.mul ((M (!b)).mul (prodM (bs.map Bool.not)))).mul JMat := by
            rw [JMat_mul_JMat, Mat2.mul_one]
            simp only [Mat2.mul_assoc]

lemma natDegree_quadForm_uVec_le {k : ℕ} {P : Mat2} (hP : P.degLe k) :
    (quadForm uVec P uVec).natDegree ≤ k + 2 := by
  have heq : quadForm uVec P uVec =
      P.a + P.b * Polynomial.X + P.c * Polynomial.X + P.d * Polynomial.X ^ 2 := by
    simp only [quadForm, Vec2.dot, Vec2.rowMul, uVec]
    ring
  rw [heq]
  have ha : P.a.natDegree ≤ k + 2 := le_trans hP.1 (by omega)
  have hb : (P.b * Polynomial.X).natDegree ≤ k + 2 :=
    le_trans Polynomial.natDegree_mul_le
      (le_trans (add_le_add hP.2.1 Polynomial.natDegree_X_le) (by omega))
  have hc : (P.c * Polynomial.X).natDegree ≤ k + 2 :=
    le_trans Polynomial.natDegree_mul_le
      (le_trans (add_le_add hP.2.2.1 Polynomial.natDegree_X_le) (by omega))
  have hd : (P.d * Polynomial.X ^ 2).natDegree ≤ k + 2 :=
    le_trans Polynomial.natDegree_mul_le
      (add_le_add hP.2.2.2 (Polynomial.natDegree_X_pow_le 2))
  exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
    (le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (le_trans (Polynomial.natDegree_add_le _ _) (max_le ha hb)) hc)) hd)

lemma quadForm_uVec_reflect {k : ℕ} {P : Mat2} (hP : P.degLe k) :
    (quadForm uVec P uVec).reflect (k + 2) =
      quadForm uVec ((JMat.mul (P.reflect k)).mul JMat) uVec := by
  have heq : quadForm uVec P uVec =
      P.a * 1 + P.b * Polynomial.X + P.c * Polynomial.X + P.d * Polynomial.X ^ 2 := by
    simp only [quadForm, Vec2.dot, Vec2.rowMul, uVec]
    ring
  have h1 : ((1 : ℤ[X]).natDegree) ≤ 2 := by
    rw [Polynomial.natDegree_one]
    omega
  have hXdeg : (Polynomial.X : ℤ[X]).natDegree ≤ 2 :=
    le_trans Polynomial.natDegree_X_le (by omega)
  have hX2 : (Polynomial.X : ℤ[X]).reflect 2 = Polynomial.X := by
    have h := Polynomial.reflect_monomial (R := ℤ) 2 1
    rw [pow_one, Polynomial.revAt_le (by omega), show 2 - 1 = 1 by rfl, pow_one] at h
    exact h
  have hX2sq : (Polynomial.X ^ 2 : ℤ[X]).reflect 2 = 1 := by
    have h := Polynomial.reflect_monomial (R := ℤ) 2 2
    rw [Polynomial.revAt_le (by omega), show 2 - 2 = 0 by rfl, pow_zero] at h
    exact h
  rw [heq, Polynomial.reflect_add, Polynomial.reflect_add, Polynomial.reflect_add,
    Polynomial.reflect_mul P.a (1 : ℤ[X]) hP.1 h1,
    Polynomial.reflect_mul P.b Polynomial.X hP.2.1 hXdeg,
    Polynomial.reflect_mul P.c Polynomial.X hP.2.2.1 hXdeg,
    Polynomial.reflect_mul P.d (Polynomial.X ^ 2) hP.2.2.2 (Polynomial.natDegree_X_pow_le 2),
    Polynomial.reflect_one 2, hX2, hX2sq]
  simp only [quadForm, Vec2.dot, Vec2.rowMul, Mat2.mul, Mat2.reflect, JMat, uVec]
  ring

/-- Reflection identity on `quadForm uVec (prodM ds) uVec`:
reflecting at degree `ds.length + 2` flips every bit in `ds`. -/
lemma quadForm_uVec_prodM_reflect (ds : List Bool) :
    (quadForm uVec (prodM ds) uVec).reflect (ds.length + 2) =
      quadForm uVec (prodM (ds.map Bool.not)) uVec := by
  rw [quadForm_uVec_reflect (Mat2.degLe_prodM ds), Mat2.reflect_prodM ds]
  have hJ : (JMat.mul ((JMat.mul (prodM (ds.map Bool.not))).mul JMat)).mul JMat =
      prodM (ds.map Bool.not) := by
    calc
      (JMat.mul ((JMat.mul (prodM (ds.map Bool.not))).mul JMat)).mul JMat
          = (JMat.mul JMat).mul ((prodM (ds.map Bool.not)).mul (JMat.mul JMat)) := by
            simp only [Mat2.mul_assoc]
      _ = prodM (ds.map Bool.not) := by
            rw [JMat_mul_JMat, Mat2.one_mul, Mat2.mul_one]
  rw [hJ]

/-- Identity C (single step): `G * M b = (M b)^T * G`. -/
lemma GMat_mul_M (b : Bool) : GMat.mul (M b) = (M b).transpose.mul GMat := by
  cases b with
  | false =>
    rw [M_false]
    ext <;> simp only [GMat, M0, Mat2.mul, Mat2.transpose] <;> ring
  | true =>
    rw [M_true]
    ext <;> simp only [GMat, M1, Mat2.mul, Mat2.transpose] <;> ring

/-- Identity C (list product): `G * prodM ds = (prodM ds.reverse)^T * G`. -/
lemma GMat_mul_prodM (ds : List Bool) :
    GMat.mul (prodM ds) = (prodM ds.reverse).transpose.mul GMat := by
  induction ds with
  | nil =>
    rw [List.reverse_nil, prodM, Mat2.transpose_one, Mat2.mul_one, Mat2.one_mul]
  | cons b bs ih =>
    rw [prodM, ← Mat2.mul_assoc, GMat_mul_M b, Mat2.mul_assoc, ih, ← Mat2.mul_assoc,
      ← Mat2.transpose_mul, ← prodM_singleton b, ← prodM_append, List.reverse_cons]

lemma rowMul_uVec_GMat :
    Vec2.rowMul uVec GMat = Vec2.smul (1 - Polynomial.X + Polynomial.X ^ 2) uVec := by
  ext <;> simp only [Vec2.rowMul, Vec2.smul, uVec, GMat] <;> ring

lemma mulVec_GMat_uVec :
    GMat.mulVec uVec = Vec2.smul (1 - Polynomial.X + Polynomial.X ^ 2) uVec := by
  ext <;> simp only [Mat2.mulVec, Vec2.smul, uVec, GMat] <;> ring

lemma one_sub_X_add_X_sq_ne_zero :
    (1 - Polynomial.X + Polynomial.X ^ 2 : ℤ[X]) ≠ 0 := by
  intro h
  have h0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) h
  have hsq : (Polynomial.X ^ 2 : ℤ[X]).coeff 0 = 0 := by
    rw [Polynomial.coeff_X_pow]
    exact ite_eq_right (by omega)
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
    Polynomial.coeff_X_zero, hsq, Polynomial.coeff_zero] at h0
  omega

/-- Reversal invariance of `quadForm uVec (prodM ds) uVec` via the `G`-intertwining identity. -/
lemma quadForm_uVec_prodM_reverse (ds : List Bool) :
    quadForm uVec (prodM ds) uVec = quadForm uVec (prodM ds.reverse) uVec := by
  have hmul : (1 - Polynomial.X + Polynomial.X ^ 2) * quadForm uVec (prodM ds) uVec =
      (1 - Polynomial.X + Polynomial.X ^ 2) * quadForm uVec (prodM ds.reverse) uVec := by
    calc
      (1 - Polynomial.X + Polynomial.X ^ 2) * quadForm uVec (prodM ds) uVec
          = quadForm (Vec2.smul (1 - Polynomial.X + Polynomial.X ^ 2) uVec) (prodM ds) uVec :=
            (quadForm_smul_left _ uVec (prodM ds) uVec).symm
      _ = quadForm (Vec2.rowMul uVec GMat) (prodM ds) uVec := by rw [← rowMul_uVec_GMat]
      _ = quadForm uVec (GMat.mul (prodM ds)) uVec := quadForm_mul_left uVec GMat (prodM ds) uVec
      _ = quadForm uVec ((prodM ds.reverse).transpose.mul GMat) uVec := by rw [GMat_mul_prodM]
      _ = quadForm uVec (prodM ds.reverse).transpose (GMat.mulVec uVec) :=
            (quadForm_mul_right uVec (prodM ds.reverse).transpose GMat uVec).symm
      _ = quadForm uVec (prodM ds.reverse).transpose
            (Vec2.smul (1 - Polynomial.X + Polynomial.X ^ 2) uVec) := by rw [mulVec_GMat_uVec]
      _ = (1 - Polynomial.X + Polynomial.X ^ 2) *
            quadForm uVec (prodM ds.reverse).transpose uVec :=
            quadForm_smul_right _ uVec (prodM ds.reverse).transpose uVec
      _ = (1 - Polynomial.X + Polynomial.X ^ 2) * quadForm uVec (prodM ds.reverse) uVec := by
            rw [quadForm_transpose]
  exact mul_left_cancel₀ one_sub_X_add_X_sq_ne_zero hmul

/-- Pure-`ℤ[X]` anti-palindromic transfer-matrix reflection theorem:
for any anti-palindromic direction list `ds`, `f := quadForm initRow (prodM ds) ones`
has `natDegree ≤ ds.length + 2` and is palindromic at degree `ds.length + 2`. -/
theorem transfer_matrix_palindromic {ds : List Bool} (hanti : ds.reverse = ds.map Bool.not) :
    (quadForm initRow (prodM ds) ones).natDegree ≤ ds.length + 2 ∧
      (quadForm initRow (prodM ds) ones).reflect (ds.length + 2) =
        quadForm initRow (prodM ds) ones := by
  rw [quadForm_initRow_ones_eq_uVec hanti]
  refine ⟨natDegree_quadForm_uVec_le (Mat2.degLe_prodM ds), ?_⟩
  rw [quadForm_uVec_prodM_reflect ds, ← hanti, ← quadForm_uVec_prodM_reverse ds]

/-! ### Section 4: Prefix-DP to 2×2 transfer matrix for fork-split Coxeter heaps -/

/-- Prefix vertex set `{0, 1, ..., t + 2} ⊆ Fin n`. -/
def prefixSet (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ k.1 ≤ t + 2

/-- Prefix heap order ideal restricted to `{0, 1, ..., t + 2}`. -/
def IsPrefixHeapIdeal {n : ℕ} (ω : List (Fin n)) (t : ℕ) (I : Finset (Fin n)) : Prop :=
  I ⊆ prefixSet n t ∧
    ∀ a b : Fin n, a.1 ≤ t + 2 → b.1 ≤ t + 2 → adjD a b → [a, b] <+ ω → b ∈ I → a ∈ I

instance {n : ℕ} (ω : List (Fin n)) (t : ℕ) (I : Finset (Fin n)) :
    Decidable (IsPrefixHeapIdeal ω t I) :=
  decidable_of_iff
    (I ⊆ prefixSet n t ∧
      ∀ a b : Fin n, a.1 ≤ t + 2 → b.1 ≤ t + 2 → adjD a b →
        occursBefore a b ω = true → b ∈ I → a ∈ I)
    (by simp only [IsPrefixHeapIdeal, occursBefore_eq_true_iff])

def prefixIdeals {n : ℕ} (ω : List (Fin n)) (t : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun I ↦ IsPrefixHeapIdeal ω t I

def prefixIdealsOut {n : ℕ} (ω : List (Fin n)) (t : ℕ) (ht : t + 2 < n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun I ↦ IsPrefixHeapIdeal ω t I ∧ (⟨t + 2, ht⟩ : Fin n) ∉ I

def prefixIdealsIn {n : ℕ} (ω : List (Fin n)) (t : ℕ) (ht : t + 2 < n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun I ↦ IsPrefixHeapIdeal ω t I ∧ (⟨t + 2, ht⟩ : Fin n) ∈ I

noncomputable def prefixPolyOut {n : ℕ} (ω : List (Fin n)) (t : ℕ) (ht : t + 2 < n) : ℤ[X] :=
  ∑ I ∈ prefixIdealsOut ω t ht, (Polynomial.X : ℤ[X]) ^ I.card

noncomputable def prefixPolyIn {n : ℕ} (ω : List (Fin n)) (t : ℕ) (ht : t + 2 < n) : ℤ[X] :=
  ∑ I ∈ prefixIdealsIn ω t ht, (Polynomial.X : ℤ[X]) ^ I.card

lemma sum_prefixIdeals_eq_out_add_in {n : ℕ} (ω : List (Fin n)) (t : ℕ) (ht : t + 2 < n) :
    ∑ I ∈ prefixIdeals ω t, (Polynomial.X : ℤ[X]) ^ I.card =
      prefixPolyOut ω t ht + prefixPolyIn ω t ht := by
  have hdisj : Disjoint (prefixIdealsOut ω t ht) (prefixIdealsIn ω t ht) := by
    rw [Finset.disjoint_left]
    intro I h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hunion : prefixIdeals ω t = prefixIdealsOut ω t ht ∪ prefixIdealsIn ω t ht := by
    ext I
    simp only [prefixIdeals, prefixIdealsOut, prefixIdealsIn, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hunion, Finset.sum_union hdisj, prefixPolyOut, prefixPolyIn]

/-- Tail edge orientation at index `i`: `true` iff `i + 3` precedes `i + 2` in `ω`. -/
def tailDirAt {n : ℕ} (ω : List (Fin n)) (i : ℕ) : Bool :=
  if hi : i + 3 < n then occursBefore ⟨i + 3, hi⟩ ⟨i + 2, by omega⟩ ω else false

/-- Prefix list of tail orientations of length `t`. -/
def tailDirs {n : ℕ} (ω : List (Fin n)) (t : ℕ) : List Bool :=
  mapRange (tailDirAt ω) t

lemma adjD_of_le_two_zero {n : ℕ} (hn : 2 < n) {a : Fin n}
    (ha : a.1 ≤ 2) (hadj : adjD a ⟨0, by omega⟩) : a = ⟨2, hn⟩ := by
  unfold adjD at hadj
  apply Fin.ext
  dsimp only at hadj ⊢
  omega

lemma adjD_of_le_two_one {n : ℕ} (hn : 2 < n) {a : Fin n}
    (ha : a.1 ≤ 2) (hadj : adjD a ⟨1, by omega⟩) : a = ⟨2, hn⟩ := by
  unfold adjD at hadj
  apply Fin.ext
  dsimp only at hadj ⊢
  omega

lemma adjD_of_le_two_two {n : ℕ} (hn : 2 < n) {a : Fin n}
    (ha : a.1 ≤ 2) (hadj : adjD a ⟨2, hn⟩) :
    a = ⟨0, Nat.lt_trans (Nat.zero_lt_succ 1) hn⟩ ∨
      a = ⟨1, Nat.lt_trans (Nat.lt_succ_self 1) hn⟩ := by
  unfold adjD at hadj
  dsimp only at hadj
  have hval : a.1 = 0 ∨ a.1 = 1 := by omega
  rcases hval with h0 | h1
  · left; exact Fin.ext h0
  · right; exact Fin.ext h1

lemma adjD_of_le_succ_three {n : ℕ} {t : ℕ} (ht : t + 3 < n) {a : Fin n}
    (ha : a.1 ≤ t + 3) (hadj : adjD a ⟨t + 3, ht⟩) : a = ⟨t + 2, Nat.lt_of_succ_lt ht⟩ := by
  unfold adjD at hadj
  apply Fin.ext
  dsimp only at hadj ⊢
  omega

lemma prefixDP_base {n : ℕ} (hn2 : 2 < n) {ω : List (Fin n)} (hnd : ω.Nodup)
    (hfork : ([⟨0, by omega⟩, ⟨2, hn2⟩] <+ ω ∧ [⟨2, hn2⟩, ⟨1, by omega⟩] <+ ω) ∨
             ([⟨1, by omega⟩, ⟨2, hn2⟩] <+ ω ∧ [⟨2, hn2⟩, ⟨0, by omega⟩] <+ ω)) :
    (⟨prefixPolyOut ω 0 hn2, prefixPolyIn ω 0 hn2⟩ : Vec2) =
      Vec2.smul (1 + Polynomial.X) initRow := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, hn2⟩
  have h01 : v0 ≠ v1 := by intro h; have := congr_arg Fin.val h; simp [v0, v1] at this
  have h02 : v0 ≠ v2 := by intro h; have := congr_arg Fin.val h; simp [v0, v2] at this
  have h12 : v1 ≠ v2 := by intro h; have := congr_arg Fin.val h; simp [v1, v2] at this
  have hadj02 : adjD v0 v2 := by unfold adjD; left; exact ⟨rfl, rfl⟩
  have hadj20 : adjD v2 v0 := adjD_symm hadj02
  have hadj12 : adjD v1 v2 := by unfold adjD; right; right; left; exact ⟨by simp [v1], by simp [v1, v2]⟩
  have hadj21 : adjD v2 v1 := adjD_symm hadj12
  have hmem_le2 : ∀ x : Fin n, x.1 ≤ 2 → x = v0 ∨ x = v1 ∨ x = v2 := by
    intro x hx
    have hval : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by omega
    rcases hval with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  rcases hfork with ⟨h02_sub, h21_sub⟩ | ⟨h12_sub, h20_sub⟩
  · have hnot20 : ¬ ([v2, v0] <+ ω) := pair_sublist_asymm_of_nodup hnd h02_sub
    have hnot12 : ¬ ([v1, v2] <+ ω) := pair_sublist_asymm_of_nodup hnd h21_sub
    have hout_eq : prefixIdealsOut ω 0 hn2 = ({∅, {v0}} : Finset (Finset (Fin n))) := by
      ext I
      simp only [prefixIdealsOut, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [IsPrefixHeapIdeal]
      constructor
      · rintro ⟨⟨hsub, hcl⟩, hv2⟩
        have hv1 : v1 ∉ I := fun h ↦
          hv2 (hcl v2 v1 (by simp [v2]) (by simp [v1]) hadj21 h21_sub h)
        by_cases hv0 : v0 ∈ I
        · right
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            have hxle : x.1 ≤ 2 := (Finset.mem_filter.mp (hsub hx)).2
            rcases hmem_le2 x hxle with rfl | rfl | rfl
            · rfl
            · exact absurd hx hv1
            · exact absurd hx hv2
          · rintro rfl
            exact hv0
        · left
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have hxle : x.1 ≤ 2 := (Finset.mem_filter.mp (hsub hx)).2
          rcases hmem_le2 x hxle with rfl | rfl | rfl
          · exact hv0 hx
          · exact hv1 hx
          · exact hv2 hx
      · rintro (rfl | rfl)
        · refine ⟨⟨Finset.empty_subset _, ?_⟩, Finset.notMem_empty v2⟩
          intro _ _ _ _ _ _ hb
          exact absurd hb (Finset.notMem_empty _)
        · refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro x hx
            rw [Finset.mem_singleton] at hx
            subst hx
            simp [prefixSet, v0]
          · intro a b ha _ hadj hab hb
            rw [Finset.mem_singleton] at hb
            subst hb
            have ha2 : a = v2 := adjD_of_le_two_zero hn2 ha hadj
            subst ha2
            exact absurd hab hnot20
          · rw [Finset.mem_singleton]
            exact h02.symm
    have hin_eq : prefixIdealsIn ω 0 hn2 = ({{v0, v2}, {v0, v1, v2}} : Finset (Finset (Fin n))) := by
      ext I
      simp only [prefixIdealsIn, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [IsPrefixHeapIdeal]
      constructor
      · rintro ⟨⟨hsub, hcl⟩, hv2⟩
        have hv0 : v0 ∈ I := hcl v0 v2 (by simp [v0]) (by simp [v2]) hadj02 h02_sub hv2
        by_cases hv1 : v1 ∈ I
        · right
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            exact hmem_le2 x (Finset.mem_filter.mp (hsub hx)).2
          · rintro (rfl | rfl | rfl)
            · exact hv0
            · exact hv1
            · exact hv2
        · left
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            rcases hmem_le2 x (Finset.mem_filter.mp (hsub hx)).2 with rfl | rfl | rfl
            · left; rfl
            · exact absurd hx hv1
            · right; rfl
          · rintro (rfl | rfl)
            · exact hv0
            · exact hv2
      · rintro (rfl | rfl)
        · refine ⟨⟨?_, ?_⟩, by simp [v2]⟩
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · simp [prefixSet, v0]
            · simp [prefixSet, v2]
          · intro a b ha _ hadj hab hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢
            rcases hb with rfl | rfl
            · have ha2 : a = v2 := adjD_of_le_two_zero hn2 ha hadj
              subst ha2
              exact absurd hab hnot20
            · rcases adjD_of_le_two_two hn2 ha hadj with rfl | rfl
              · left; rfl
              · exact absurd hab hnot12
        · refine ⟨⟨?_, ?_⟩, by simp [v2]⟩
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · simp [prefixSet, v0]
            · simp [prefixSet, v1]
            · simp [prefixSet, v2]
          · intro a _ ha _ _ _ _
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hmem_le2 a ha
    have hne_out : (∅ : Finset (Fin n)) ≠ {v0} := by
      intro h
      have : v0 ∈ (∅ : Finset (Fin n)) := h ▸ Finset.mem_singleton_self v0
      exact Finset.notMem_empty v0 this
    have hne_in : ({v0, v2} : Finset (Fin n)) ≠ {v0, v1, v2} := by
      intro h
      have hv1_mem : v1 ∈ ({v0, v2} : Finset (Fin n)) := by
        rw [h]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1_mem
      rcases hv1_mem with h1 | h2
      · exact h01 h1.symm
      · exact h12 h2
    have hcard02 : ({v0, v2} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [h02]), Finset.card_singleton]
    have hcard012 : ({v0, v1, v2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    ext
    · simp only [prefixPolyOut, hout_eq, Finset.sum_pair hne_out, Finset.card_empty,
        Finset.card_singleton, Vec2.smul, initRow]
      ring
    · simp only [prefixPolyIn, hin_eq, Finset.sum_pair hne_in, hcard02, hcard012,
        Vec2.smul, initRow]
      ring
  · have hnot21 : ¬ ([v2, v1] <+ ω) := pair_sublist_asymm_of_nodup hnd h12_sub
    have hnot02 : ¬ ([v0, v2] <+ ω) := pair_sublist_asymm_of_nodup hnd h20_sub
    have hout_eq : prefixIdealsOut ω 0 hn2 = ({∅, {v1}} : Finset (Finset (Fin n))) := by
      ext I
      simp only [prefixIdealsOut, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [IsPrefixHeapIdeal]
      constructor
      · rintro ⟨⟨hsub, hcl⟩, hv2⟩
        have hv0 : v0 ∉ I := fun h ↦
          hv2 (hcl v2 v0 (by simp [v2]) (by simp [v0]) hadj20 h20_sub h)
        by_cases hv1 : v1 ∈ I
        · right
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            have hxle : x.1 ≤ 2 := (Finset.mem_filter.mp (hsub hx)).2
            rcases hmem_le2 x hxle with rfl | rfl | rfl
            · exact absurd hx hv0
            · rfl
            · exact absurd hx hv2
          · rintro rfl
            exact hv1
        · left
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have hxle : x.1 ≤ 2 := (Finset.mem_filter.mp (hsub hx)).2
          rcases hmem_le2 x hxle with rfl | rfl | rfl
          · exact hv0 hx
          · exact hv1 hx
          · exact hv2 hx
      · rintro (rfl | rfl)
        · refine ⟨⟨Finset.empty_subset _, ?_⟩, Finset.notMem_empty v2⟩
          intro _ _ _ _ _ _ hb
          exact absurd hb (Finset.notMem_empty _)
        · refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro x hx
            rw [Finset.mem_singleton] at hx
            subst hx
            simp [prefixSet, v1]
          · intro a b ha _ hadj hab hb
            rw [Finset.mem_singleton] at hb
            subst hb
            have ha2 : a = v2 := adjD_of_le_two_one hn2 ha hadj
            subst ha2
            exact absurd hab hnot21
          · rw [Finset.mem_singleton]
            exact h12.symm
    have hin_eq : prefixIdealsIn ω 0 hn2 = ({{v1, v2}, {v0, v1, v2}} : Finset (Finset (Fin n))) := by
      ext I
      simp only [prefixIdealsIn, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [IsPrefixHeapIdeal]
      constructor
      · rintro ⟨⟨hsub, hcl⟩, hv2⟩
        have hv1 : v1 ∈ I := hcl v1 v2 (by simp [v1]) (by simp [v2]) hadj12 h12_sub hv2
        by_cases hv0 : v0 ∈ I
        · right
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            exact hmem_le2 x (Finset.mem_filter.mp (hsub hx)).2
          · rintro (rfl | rfl | rfl)
            · exact hv0
            · exact hv1
            · exact hv2
        · left
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            rcases hmem_le2 x (Finset.mem_filter.mp (hsub hx)).2 with rfl | rfl | rfl
            · exact absurd hx hv0
            · left; rfl
            · right; rfl
          · rintro (rfl | rfl)
            · exact hv1
            · exact hv2
      · rintro (rfl | rfl)
        · refine ⟨⟨?_, ?_⟩, by simp [v2]⟩
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · simp [prefixSet, v1]
            · simp [prefixSet, v2]
          · intro a b ha _ hadj hab hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢
            rcases hb with rfl | rfl
            · have ha2 : a = v2 := adjD_of_le_two_one hn2 ha hadj
              subst ha2
              exact absurd hab hnot21
            · rcases adjD_of_le_two_two hn2 ha hadj with rfl | rfl
              · exact absurd hab hnot02
              · left; rfl
        · refine ⟨⟨?_, ?_⟩, by simp [v2]⟩
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · simp [prefixSet, v0]
            · simp [prefixSet, v1]
            · simp [prefixSet, v2]
          · intro a _ ha _ _ _ _
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hmem_le2 a ha
    have hne_out : (∅ : Finset (Fin n)) ≠ {v1} := by
      intro h
      have : v1 ∈ (∅ : Finset (Fin n)) := h ▸ Finset.mem_singleton_self v1
      exact Finset.notMem_empty v1 this
    have hne_in : ({v1, v2} : Finset (Fin n)) ≠ {v0, v1, v2} := by
      intro h
      have hv0_mem : v0 ∈ ({v1, v2} : Finset (Fin n)) := by
        rw [h]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv0_mem
      rcases hv0_mem with h1 | h2
      · exact h01 h1
      · exact h02 h2
    have hcard12 : ({v1, v2} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hcard012 : ({v0, v1, v2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    ext
    · simp only [prefixPolyOut, hout_eq, Finset.sum_pair hne_out, Finset.card_empty,
        Finset.card_singleton, Vec2.smul, initRow]
      ring
    · simp only [prefixPolyIn, hin_eq, Finset.sum_pair hne_in, hcard12, hcard012,
        Vec2.smul, initRow]
      ring

lemma prefixDP_step {n : ℕ} {ω : List (Fin n)} (hnd : ω.Nodup) {t : ℕ} (ht : t + 3 < n)
    (hmem_t : (⟨t + 2, by omega⟩ : Fin n) ∈ ω)
    (hmem_t1 : (⟨t + 3, ht⟩ : Fin n) ∈ ω) :
    (⟨prefixPolyOut ω (t + 1) ht, prefixPolyIn ω (t + 1) ht⟩ : Vec2) =
      Vec2.rowMul ⟨prefixPolyOut ω t (by omega), prefixPolyIn ω t (by omega)⟩
        (M (tailDirAt ω t)) := by
  let vt : Fin n := ⟨t + 2, by omega⟩
  let vt1 : Fin n := ⟨t + 3, ht⟩
  have hne : vt ≠ vt1 := by
    intro h
    have := congr_arg Fin.val h
    dsimp only [vt, vt1] at this
    omega
  have hadj_fwd : adjD vt vt1 := by
    unfold adjD
    right; right; left
    dsimp only [vt, vt1]
    exact ⟨by omega, by omega⟩
  have hadj_bwd : adjD vt1 vt := adjD_symm hadj_fwd
  have hdir_eq : tailDirAt ω t = occursBefore vt1 vt ω := by
    unfold tailDirAt
    exact dite_eq_left ht
  rw [hdir_eq]
  cases hdir : occursBefore vt1 vt ω with
  | false =>
    have hnot_bwd : ¬ ([vt1, vt] <+ ω) := by
      intro h
      rw [← occursBefore_eq_true_iff, hdir] at h
      cases h
    have hfwd : [vt, vt1] <+ ω := by
      rcases pair_sublist_or_of_mem_of_ne hmem_t hmem_t1 hne with h | h
      · exact h
      · exact absurd h hnot_bwd
    have hout_eq : prefixIdealsOut ω (t + 1) ht = prefixIdeals ω t := by
      ext I
      simp only [prefixIdealsOut, prefixIdeals, Finset.mem_filter,
        Finset.mem_univ, true_and]
      dsimp only [IsPrefixHeapIdeal]
      constructor
      · rintro ⟨⟨hsub, hcl⟩, hnot_vt1⟩
        refine ⟨?_, fun a b ha hb hadj hab hbm ↦ hcl a b (by omega) (by omega) hadj hab hbm⟩
        intro x hx
        have hxle : x.1 ≤ t + 3 := (Finset.mem_filter.mp (hsub hx)).2
        have hxne : x.1 ≠ t + 3 := by
          intro heq
          have hxv : x = vt1 := Fin.ext heq
          rw [hxv] at hx
          exact hnot_vt1 hx
        simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · rintro ⟨hsub, hcl⟩
        have hnot_vt1 : vt1 ∉ I := by
          intro h
          have hle : vt1.1 ≤ t + 2 := (Finset.mem_filter.mp (hsub h)).2
          dsimp only [vt1] at hle
          omega
        refine ⟨⟨?_, ?_⟩, hnot_vt1⟩
        · intro x hx
          have hxle : x.1 ≤ t + 2 := (Finset.mem_filter.mp (hsub hx)).2
          simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro a b ha _ hadj hab hbm
          have hble : b.1 ≤ t + 2 := (Finset.mem_filter.mp (hsub hbm)).2
          by_cases hale : a.1 ≤ t + 2
          · exact hcl a b hale hble hadj hab hbm
          · have ha_eq : a = vt1 := Fin.ext (by dsimp only [vt1]; omega)
            subst ha_eq
            have hb_eq : b = vt := adjD_of_le_succ_three ht (by omega) (adjD_symm hadj)
            subst hb_eq
            exact absurd hab hnot_bwd
    have hpoly_out : prefixPolyOut ω (t + 1) ht =
        prefixPolyOut ω t (by omega) + prefixPolyIn ω t (by omega) := by
      rw [prefixPolyOut, hout_eq, sum_prefixIdeals_eq_out_add_in ω t (by omega)]
    have hpoly_in : prefixPolyIn ω (t + 1) ht = Polynomial.X * prefixPolyIn ω t (by omega) := by
      rw [prefixPolyIn, prefixPolyIn, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun I' _ ↦ insert vt1 I') ?_ ?_ ?_ ?_
      · intro I' hI'
        simp only [prefixIdealsIn, Finset.mem_filter, Finset.mem_univ,
          true_and] at hI' ⊢
        dsimp only [IsPrefixHeapIdeal] at hI' ⊢
        rcases hI' with ⟨⟨hsub, hcl⟩, hvt_mem⟩
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self vt1 I'⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [vt1]
            omega
          · have hxle : x.1 ≤ t + 2 := (Finset.mem_filter.mp (hsub hx')).2
            simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        · intro a b ha _ hadj hab hbm
          by_cases hale : a.1 ≤ t + 2
          · rcases Finset.mem_insert.mp hbm with rfl | hb'
            · have ha_eq : a = vt := adjD_of_le_succ_three ht ha hadj
              subst ha_eq
              exact Finset.mem_insert_of_mem hvt_mem
            · have hble : b.1 ≤ t + 2 := (Finset.mem_filter.mp (hsub hb')).2
              exact Finset.mem_insert_of_mem (hcl a b hale hble hadj hab hb')
          · have ha_eq : a = vt1 := Fin.ext (by dsimp only [vt1]; omega)
            subst ha_eq
            exact Finset.mem_insert_self vt1 I'
      · intro I₁ hI₁ I₂ hI₂ heq
        simp only [prefixIdealsIn, Finset.mem_filter, Finset.mem_univ,
          true_and] at hI₁ hI₂
        dsimp only [IsPrefixHeapIdeal] at hI₁ hI₂
        have hnot1 : vt1 ∉ I₁ := fun h ↦ by
          have := (Finset.mem_filter.mp (hI₁.1.1 h)).2
          dsimp only [vt1] at this
          omega
        have hnot2 : vt1 ∉ I₂ := fun h ↦ by
          have := (Finset.mem_filter.mp (hI₂.1.1 h)).2
          dsimp only [vt1] at this
          omega
        have := congr_arg (fun S ↦ S.erase vt1) heq
        rwa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at this
      · intro I hI
        simp only [prefixIdealsIn, Finset.mem_filter, Finset.mem_univ,
          true_and] at hI
        dsimp only [IsPrefixHeapIdeal] at hI
        rcases hI with ⟨⟨hsub, hcl⟩, hvt1_mem⟩
        refine ⟨I.erase vt1, ?_, Finset.insert_erase hvt1_mem⟩
        simp only [prefixIdealsIn, Finset.mem_filter, Finset.mem_univ,
          true_and]
        dsimp only [IsPrefixHeapIdeal]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxne, hxI⟩
          have hxle : x.1 ≤ t + 3 := (Finset.mem_filter.mp (hsub hxI)).2
          have hxne_val : x.1 ≠ t + 3 := fun heq ↦ hxne (Fin.ext heq)
          simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro a b ha hb hadj hab hbm
          have ha_mem : a ∈ I :=
            hcl a b (by omega) (by omega) hadj hab (Finset.mem_of_mem_erase hbm)
          have hane : a ≠ vt1 := by
            intro heq
            subst heq
            dsimp only [vt1] at ha
            omega
          exact Finset.mem_erase.mpr ⟨hane, ha_mem⟩
        · have hvt_mem : vt ∈ I :=
            hcl vt vt1 (by dsimp only [vt]; omega) (by dsimp only [vt1]; omega)
              hadj_fwd hfwd hvt1_mem
          exact Finset.mem_erase.mpr ⟨hne, hvt_mem⟩
      · intro I' hI'
        simp only [prefixIdealsIn, Finset.mem_filter, Finset.mem_univ,
          true_and] at hI'
        dsimp only [IsPrefixHeapIdeal] at hI'
        have hnot : vt1 ∉ I' := fun h ↦ by
          have := (Finset.mem_filter.mp (hI'.1.1 h)).2
          dsimp only [vt1] at this
          omega
        rw [Finset.card_insert_of_notMem hnot, pow_succ']
    rw [M_false]
    ext
    · simp only [hpoly_out, Vec2.rowMul, M0]
      ring
    · simp only [hpoly_in, Vec2.rowMul, M0]
      ring
  | true =>
    have hbwd : [vt1, vt] <+ ω := (occursBefore_eq_true_iff vt1 vt ω).mp hdir
    have hnot_fwd : ¬ ([vt, vt1] <+ ω) := pair_sublist_asymm_of_nodup hnd hbwd
    have hout_eq : prefixIdealsOut ω (t + 1) ht = prefixIdealsOut ω t (by omega) := by
      ext I
      simp only [prefixIdealsOut, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [IsPrefixHeapIdeal]
      constructor
      · rintro ⟨⟨hsub, hcl⟩, hnot_vt1⟩
        have hnot_vt : vt ∉ I := fun h ↦
          hnot_vt1 (hcl vt1 vt (by dsimp only [vt1]; omega) (by dsimp only [vt]; omega)
            hadj_bwd hbwd h)
        refine ⟨⟨?_, fun a b ha hb hadj hab hbm ↦ hcl a b (by omega) (by omega) hadj hab hbm⟩,
          hnot_vt⟩
        intro x hx
        have hxle : x.1 ≤ t + 3 := (Finset.mem_filter.mp (hsub hx)).2
        have hxne : x.1 ≠ t + 3 := by
          intro heq
          have hxv : x = vt1 := Fin.ext heq
          rw [hxv] at hx
          exact hnot_vt1 hx
        simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · rintro ⟨⟨hsub, hcl⟩, hnot_vt⟩
        have hnot_vt1 : vt1 ∉ I := fun h ↦ by
          have := (Finset.mem_filter.mp (hsub h)).2
          dsimp only [vt1] at this
          omega
        refine ⟨⟨?_, ?_⟩, hnot_vt1⟩
        · intro x hx
          have hxle : x.1 ≤ t + 2 := (Finset.mem_filter.mp (hsub hx)).2
          simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro a b ha _ hadj hab hbm
          have hble : b.1 ≤ t + 2 := (Finset.mem_filter.mp (hsub hbm)).2
          by_cases hale : a.1 ≤ t + 2
          · exact hcl a b hale hble hadj hab hbm
          · have ha_eq : a = vt1 := Fin.ext (by dsimp only [vt1]; omega)
            subst ha_eq
            have hb_eq : b = vt := adjD_of_le_succ_three ht (by omega) (adjD_symm hadj)
            subst hb_eq
            exact absurd hbm hnot_vt
    have hpoly_out : prefixPolyOut ω (t + 1) ht = prefixPolyOut ω t (by omega) := by
      rw [prefixPolyOut, prefixPolyOut, hout_eq]
    have hpoly_in : prefixPolyIn ω (t + 1) ht =
        Polynomial.X * (prefixPolyOut ω t (by omega) + prefixPolyIn ω t (by omega)) := by
      rw [← sum_prefixIdeals_eq_out_add_in ω t (by omega), prefixPolyIn, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun I' _ ↦ insert vt1 I') ?_ ?_ ?_ ?_
      · intro I' hI'
        simp only [prefixIdeals, prefixIdealsIn, Finset.mem_filter,
          Finset.mem_univ, true_and] at hI' ⊢
        dsimp only [IsPrefixHeapIdeal] at hI' ⊢
        rcases hI' with ⟨hsub, hcl⟩
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self vt1 I'⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [vt1]
            omega
          · have hxle : x.1 ≤ t + 2 := (Finset.mem_filter.mp (hsub hx')).2
            simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        · intro a b ha _ hadj hab hbm
          by_cases hale : a.1 ≤ t + 2
          · rcases Finset.mem_insert.mp hbm with rfl | hb'
            · have ha_eq : a = vt := adjD_of_le_succ_three ht ha hadj
              subst ha_eq
              exact absurd hab hnot_fwd
            · have hble : b.1 ≤ t + 2 := (Finset.mem_filter.mp (hsub hb')).2
              exact Finset.mem_insert_of_mem (hcl a b hale hble hadj hab hb')
          · have ha_eq : a = vt1 := Fin.ext (by dsimp only [vt1]; omega)
            subst ha_eq
            exact Finset.mem_insert_self vt1 I'
      · intro I₁ hI₁ I₂ hI₂ heq
        simp only [prefixIdeals, Finset.mem_filter, Finset.mem_univ,
          true_and] at hI₁ hI₂
        dsimp only [IsPrefixHeapIdeal] at hI₁ hI₂
        have hnot1 : vt1 ∉ I₁ := fun h ↦ by
          have := (Finset.mem_filter.mp (hI₁.1 h)).2
          dsimp only [vt1] at this
          omega
        have hnot2 : vt1 ∉ I₂ := fun h ↦ by
          have := (Finset.mem_filter.mp (hI₂.1 h)).2
          dsimp only [vt1] at this
          omega
        have := congr_arg (fun S ↦ S.erase vt1) heq
        rwa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at this
      · intro I hI
        simp only [prefixIdealsIn, Finset.mem_filter, Finset.mem_univ,
          true_and] at hI
        dsimp only [IsPrefixHeapIdeal] at hI
        rcases hI with ⟨⟨hsub, hcl⟩, hvt1_mem⟩
        refine ⟨I.erase vt1, ?_, Finset.insert_erase hvt1_mem⟩
        simp only [prefixIdeals, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [IsPrefixHeapIdeal]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxne, hxI⟩
          have hxle : x.1 ≤ t + 3 := (Finset.mem_filter.mp (hsub hxI)).2
          have hxne_val : x.1 ≠ t + 3 := fun heq ↦ hxne (Fin.ext heq)
          simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro a b ha hb hadj hab hbm
          have ha_mem : a ∈ I :=
            hcl a b (by omega) (by omega) hadj hab (Finset.mem_of_mem_erase hbm)
          have hane : a ≠ vt1 := by
            intro heq
            subst heq
            dsimp only [vt1] at ha
            omega
          exact Finset.mem_erase.mpr ⟨hane, ha_mem⟩
      · intro I' hI'
        simp only [prefixIdeals, Finset.mem_filter, Finset.mem_univ,
          true_and] at hI'
        dsimp only [IsPrefixHeapIdeal] at hI'
        have hnot : vt1 ∉ I' := fun h ↦ by
          have := (Finset.mem_filter.mp (hI'.1 h)).2
          dsimp only [vt1] at this
          omega
        rw [Finset.card_insert_of_notMem hnot, pow_succ']
    rw [M_true]
    ext
    · simp only [hpoly_out, Vec2.rowMul, M1]
      ring
    · simp only [hpoly_in, Vec2.rowMul, M1]
      ring

lemma prefixDP_eq {n : ℕ} {m : ℕ} (hm : 2 ≤ m) (hmn : 2 * m + 1 ≤ n)
    {ω : List (Fin n)} (hnd : ω.Nodup)
    (hmem : ∀ k : Fin n, k.1 < 2 * m + 1 → k ∈ ω)
    (hfork : ([⟨0, by omega⟩, ⟨2, by omega⟩] <+ ω ∧ [⟨2, by omega⟩, ⟨1, by omega⟩] <+ ω) ∨
             ([⟨1, by omega⟩, ⟨2, by omega⟩] <+ ω ∧ [⟨2, by omega⟩, ⟨0, by omega⟩] <+ ω)) :
    ∀ t (_ht : t ≤ 2 * m - 2),
      (⟨prefixPolyOut ω t (by omega), prefixPolyIn ω t (by omega)⟩ : Vec2) =
        Vec2.smul (1 + Polynomial.X) (Vec2.rowMul initRow (prodM (tailDirs ω t))) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [tailDirs, mapRange, prodM, Vec2.rowMul_one]
    exact prefixDP_base (by omega) hnd hfork
  | succ t ih =>
    intro ht
    have hstep := prefixDP_step hnd (t := t) (by omega)
      (hmem ⟨t + 2, by omega⟩ (by dsimp only; omega))
      (hmem ⟨t + 3, by omega⟩ (by dsimp only; omega))
    rw [hstep, ih (by omega), Vec2.rowMul_smul, ← Vec2.rowMul_mul, ← prodM_singleton,
      ← prodM_append]
    rfl

/-! ### Section 5: Main definitions and rank-symmetry theorems (CONJ-0003) -/

/-- Anti-palindromic fork-split odd-rank parabolic Coxeter element in `W(D_n)`:
a boolean Coxeter element `w` of the connected odd-rank standard parabolic subgroup
`W_{K_m}` (`K_m = {0, 1, ..., 2m}`, `m ≥ 2`, `ℓ_D(w) = 2m + 1`) whose heap orientation
(read from any reduced word `ω` of `w`) places `0` and `1` on opposite sides of the
branch vertex `2` and is anti-palindromic along the tail `2 - 3 - ... - 2m`. -/
def IsAntiPalForkCoxeterD {n : ℕ} (hn : 2 ≤ n) (w : PermD n) : Prop :=
  ∃ (m : ℕ) (_hm : 2 ≤ m) (_hmn : 2 * m + 1 ≤ n) (ω : List (Fin n)),
    IsReducedWordD hn ω ∧ wordProdD hn ω = w ∧
    suppD hn w = Finset.univ.filter (fun k : Fin n ↦ k.1 < 2 * m + 1) ∧
    lengthD w = 2 * m + 1 ∧
    (([⟨0, by omega⟩, ⟨2, by omega⟩] <+ ω ∧ [⟨2, by omega⟩, ⟨1, by omega⟩] <+ ω) ∨
     ([⟨1, by omega⟩, ⟨2, by omega⟩] <+ ω ∧ [⟨2, by omega⟩, ⟨0, by omega⟩] <+ ω)) ∧
    (∀ i (_hi : i < 2 * m - 2),
      [⟨i + 2, by omega⟩, ⟨i + 3, by omega⟩] <+ ω ↔
        [⟨2 * m - i, by omega⟩, ⟨2 * m - 1 - i, by omega⟩] <+ ω)

/-- Extended recursive stabilized parabolic closure in `W(D_n)` generated from
support-diagram-twisted involutions and anti-palindromic fork-split odd-rank
parabolic Coxeter elements under stabilized parabolic factorizations on `w` or `w⁻¹`. -/
inductive ExtendedStabilizedParabolicFamilyD {n : ℕ} (hn : 2 ≤ n) : PermD n → Prop
  | twisted {w : PermD n} :
      IsDiagramTwistedInvolutionD hn w → ExtendedStabilizedParabolicFamilyD hn w
  | antiPalForkCoxeter {w : PermD n} :
      IsAntiPalForkCoxeterD hn w → ExtendedStabilizedParabolicFamilyD hn w
  | split_self {w u v : PermD n} :
      IsStabilizedParabolicSplitD hn w u v →
      ExtendedStabilizedParabolicFamilyD hn u →
      ExtendedStabilizedParabolicFamilyD hn v →
      ExtendedStabilizedParabolicFamilyD hn w
  | split_inv {w u v : PermD n} :
      IsStabilizedParabolicSplitD hn w⁻¹ u v →
      ExtendedStabilizedParabolicFamilyD hn u →
      ExtendedStabilizedParabolicFamilyD hn v →
      ExtendedStabilizedParabolicFamilyD hn w

/-- Every anti-palindromic fork-split odd-rank parabolic Coxeter element has a
rank-symmetric right weak Bruhat lower interval `[1, w]_R` (`26_D(a)`). -/
theorem isRankSymmetricD_of_isAntiPalForkCoxeterD {n : ℕ} (hn : 2 ≤ n) {w : PermD n}
    (hw : IsAntiPalForkCoxeterD hn w) : IsRankSymmetricD w := by
  rcases hw with ⟨m, hm, hmn, ω, hred, hprod, hsupp, hlen, hfork, hantipal⟩
  have htoFinset : ω.toFinset = Finset.univ.filter (fun k : Fin n ↦ k.1 < 2 * m + 1) := by
    rw [← suppD_wordProdD_of_isReducedWordD hn hred, hprod, hsupp]
  have hlen_ω : ω.length = 2 * m + 1 := by
    unfold IsReducedWordD at hred
    rw [hprod, hlen] at hred
    exact hred.symm
  have hnd : ω.Nodup := by
    apply nodup_of_toFinset_card_eq_length
    rw [htoFinset, card_filter_lt_fin hmn, hlen_ω]
  have hmem_iff : ∀ k : Fin n, k ∈ ω ↔ k.1 < 2 * m + 1 := by
    intro k
    rw [← List.mem_toFinset, htoFinset]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let ds : List Bool := tailDirs ω (2 * m - 2)
  have hds_len : ds.length = 2 * m - 2 := length_mapRange (tailDirAt ω) (2 * m - 2)
  have hds_anti : ds.reverse = ds.map Bool.not := by
    dsimp only [ds, tailDirs]
    rw [reverse_mapRange, mapRange_map]
    apply mapRange_congr
    intro i hi
    have hhi1 : (2 * m - 2 - 1 - i) + 3 < n := by omega
    have hhi2 : i + 3 < n := by omega
    have h1 : tailDirAt ω (2 * m - 2 - 1 - i) =
        occursBefore ⟨2 * m - i, by omega⟩ ⟨2 * m - 1 - i, by omega⟩ ω := by
      unfold tailDirAt
      rw [dite_eq_left hhi1]
      have ha : (⟨(2 * m - 2 - 1 - i) + 3, hhi1⟩ : Fin n) = ⟨2 * m - i, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hb : (⟨(2 * m - 2 - 1 - i) + 2, by omega⟩ : Fin n) = ⟨2 * m - 1 - i, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [ha, hb]
    have h2 : tailDirAt ω i =
        occursBefore ⟨i + 3, hhi2⟩ ⟨i + 2, by omega⟩ ω := by
      unfold tailDirAt
      exact dite_eq_left hhi2
    rw [h1, h2]
    have hne_i : (⟨i + 2, by omega⟩ : Fin n) ≠ ⟨i + 3, hhi2⟩ := by
      intro h
      have := congr_arg Fin.val h
      dsimp only at this
      omega
    cases ha : occursBefore ⟨2 * m - i, by omega⟩ ⟨2 * m - 1 - i, by omega⟩ ω with
    | false =>
      cases hb : occursBefore ⟨i + 3, hhi2⟩ ⟨i + 2, by omega⟩ ω with
      | false =>
        exfalso
        have hnot1 : ¬ ([⟨i + 3, hhi2⟩, ⟨i + 2, by omega⟩] <+ ω) := by
          intro h
          rw [← occursBefore_eq_true_iff, hb] at h
          cases h
        have hnot2 : ¬ ([⟨2 * m - i, by omega⟩, ⟨2 * m - 1 - i, by omega⟩] <+ ω) := by
          intro h
          rw [← occursBefore_eq_true_iff, ha] at h
          cases h
        rcases pair_sublist_or_of_mem_of_ne
            ((hmem_iff ⟨i + 2, by omega⟩).mpr (by dsimp only; omega))
            ((hmem_iff ⟨i + 3, hhi2⟩).mpr (by dsimp only; omega)) hne_i with hfwd | hbwd
        · exact hnot2 ((hantipal i hi).mp hfwd)
        · exact hnot1 hbwd
      | true => rfl
    | true =>
      cases hb : occursBefore ⟨i + 3, hhi2⟩ ⟨i + 2, by omega⟩ ω with
      | false => rfl
      | true =>
        exfalso
        have h1_sub : [⟨2 * m - i, by omega⟩, ⟨2 * m - 1 - i, by omega⟩] <+ ω :=
          (occursBefore_eq_true_iff _ _ ω).mp ha
        have h2_sub : [⟨i + 3, hhi2⟩, ⟨i + 2, by omega⟩] <+ ω :=
          (occursBefore_eq_true_iff _ _ ω).mp hb
        have hfwd : [⟨i + 2, by omega⟩, ⟨i + 3, hhi2⟩] <+ ω := (hantipal i hi).mpr h1_sub
        exact pair_sublist_asymm_of_nodup hnd hfwd h2_sub
  have hheap_eq_prefix : heapIdeals ω = prefixIdeals ω (2 * m - 2) := by
    ext I
    simp only [heapIdeals, prefixIdeals, Finset.mem_filter,
      Finset.mem_univ, true_and]
    dsimp only [IsHeapIdeal, IsPrefixHeapIdeal]
    have hset_eq : ω.toFinset = prefixSet n (2 * m - 2) := by
      rw [htoFinset]
      ext k
      simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    rw [hset_eq]
    constructor
    · rintro ⟨hsub, hcl⟩
      exact ⟨hsub, fun a b _ _ hadj hab hb ↦ hcl a b hadj hab hb⟩
    · rintro ⟨hsub, hcl⟩
      refine ⟨hsub, fun a b hadj hab hb ↦ ?_⟩
      have ha_lt : a.1 ≤ (2 * m - 2) + 2 := by
        have := (hmem_iff a).mp (pair_sublist_mem_left hab)
        omega
      have hb_lt : b.1 ≤ (2 * m - 2) + 2 := by
        have := (hmem_iff b).mp (pair_sublist_mem_right hab)
        omega
      exact hcl a b ha_lt hb_lt hadj hab hb
  let f : ℤ[X] := quadForm initRow (prodM ds) ones
  have hpoly_eq : ∑ x ∈ intervalD w, (Polynomial.X : ℤ[X]) ^ lengthD x =
      (1 + Polynomial.X) * f := by
    rw [← hprod, sum_X_pow_intervalD_eq_sum_heapIdeals hn hnd, hheap_eq_prefix,
      sum_prefixIdeals_eq_out_add_in ω (2 * m - 2) (by omega)]
    have hdp := prefixDP_eq hm hmn hnd (fun k hk ↦ (hmem_iff k).mpr hk) hfork (2 * m - 2) le_rfl
    have hdot :
        prefixPolyOut ω (2 * m - 2) (by omega) + prefixPolyIn ω (2 * m - 2) (by omega) =
          Vec2.dot ⟨prefixPolyOut ω (2 * m - 2) (by omega),
            prefixPolyIn ω (2 * m - 2) (by omega)⟩ ones := by
      simp only [Vec2.dot, ones]
      ring
    rw [hdot, hdp, Vec2.dot_smul_left]
    rfl
  rcases transfer_matrix_palindromic hds_anti with ⟨hf_deg, hf_refl⟩
  have h1X_deg : (1 + Polynomial.X : ℤ[X]).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le 1 Polynomial.X)
      (max_le (by rw [Polynomial.natDegree_one]; omega) Polynomial.natDegree_X_le)
  have h1X_refl : (1 + Polynomial.X : ℤ[X]).reflect 1 = 1 + Polynomial.X := by
    rw [Polynomial.reflect_add, Polynomial.reflect_one 1, pow_one, Polynomial.reflect_one_X,
      add_comm]
  have hdeg_sum : 1 + (ds.length + 2) = lengthD w := by
    rw [hds_len, hlen]
    omega
  have hfull_refl : ((1 + Polynomial.X) * f).reflect (lengthD w) = (1 + Polynomial.X) * f := by
    rw [← hdeg_sum, Polynomial.reflect_mul (1 + Polynomial.X) f h1X_deg hf_deg,
      h1X_refl, hf_refl]
  intro k hk
  have hcoeff : ((intervalRankD w k).card : ℤ) = ((intervalRankD w (lengthD w - k)).card : ℤ) := by
    rw [← coeff_sum_X_pow_intervalD w k, ← coeff_sum_X_pow_intervalD w (lengthD w - k),
      hpoly_eq]
    conv_lhs => rw [← hfull_refl]
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le hk]
  omega

/-- Main theorem (CONJ-0003): every element in the extended stabilized parabolic closure
`ExtendedStabilizedParabolicFamilyD hn` has a rank-symmetric right weak Bruhat lower interval
`[1, w]_R` (`26_D(a)`). -/
theorem isRankSymmetricD_of_extendedStabilizedParabolicFamilyD {n : ℕ} (hn : 2 ≤ n)
    {w : PermD n} (hw : ExtendedStabilizedParabolicFamilyD hn w) :
    IsRankSymmetricD w := by
  induction hw with
  | twisted h =>
    exact isRankSymmetricD_of_isDiagramTwistedInvolutionD hn h
  | antiPalForkCoxeter h =>
    exact isRankSymmetricD_of_isAntiPalForkCoxeterD hn h
  | split_self hsplit _ _ ihu ihv =>
    exact isRankSymmetricD_of_isStabilizedParabolicSplitD hn hsplit ihu ihv
  | split_inv hsplit _ _ ihu ihv =>
    exact (isRankSymmetricD_inv_iff _).mp
      (isRankSymmetricD_of_isStabilizedParabolicSplitD hn hsplit ihu ihv)

/-- `ExtendedStabilizedParabolicFamilyD` strictly extends `InStabilizedParabolicFamilyD`
(CONJ-0001). -/
theorem inStabilizedParabolicFamilyD_to_extended {n : ℕ} (hn : 2 ≤ n) {w : PermD n}
    (hw : InStabilizedParabolicFamilyD hn w) :
    ExtendedStabilizedParabolicFamilyD hn w := by
  induction hw with
  | twisted h =>
    exact ExtendedStabilizedParabolicFamilyD.twisted h
  | split_self hsplit _ _ ihu ihv =>
    exact ExtendedStabilizedParabolicFamilyD.split_self hsplit ihu ihv
  | split_inv hsplit _ _ ihu ihv =>
    exact ExtendedStabilizedParabolicFamilyD.split_inv hsplit ihu ihv

end WeakBruhat
end
