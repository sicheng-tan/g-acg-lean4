module

public import Frontier.Runs.Run_phase3_b3_no_peeling_2r.ThreeHookedSpectrum
public import Mathlib.Data.List.GetD

/-!
# Canonical 1-Indexed Sequence Equivalence for Three-Hooked `m`-Near Skolem Sequences

This file proves the formal equivalence and explicit computable bijection between:
* the pair-partition representation `Frontier.NearSkolem.IsThreeHookedNearSkolem`, and
* the canonical 1-indexed sequence representation `Frontier.NearSkolem.IsThreeHookedNearSkolemSeq`,

for order-`(2m - 1)` `m`-near Skolem sequences with three hooks at 1-indexed positions `(m, 2m, 3m)`
(Problem #29, Silvesan–Shalaby, *Des. Codes Cryptogr.* 2012).

Main results:
* `Frontier.NearSkolem.pairsToSeq_spec`: converting a valid pair partition yields a valid sequence.
* `Frontier.NearSkolem.seqToPairs_spec`: extracting pairs from a valid sequence yields a valid pair
  partition.
* `Frontier.NearSkolem.pairsToSeq_seqToPairs`: `pairsToSeq m (seqToPairs m S) = S` on valid
  sequences.
* `Frontier.NearSkolem.seqToPairs_pairsToSeq_toFinset`:
  `(seqToPairs m (pairsToSeq m P)).toFinset = P.toFinset` on valid pair partitions.
* `Frontier.NearSkolem.exists_threeHookedNearSkolemSeq_iff_pairs`: equivalence of existence.
* `Frontier.NearSkolem.exists_threeHookedNearSkolemSeq_iff`: complete existence spectrum
  `ExistsThreeHookedNearSkolemSeq m ↔ 4 ≤ m` for all `m ≥ 2`.
-/

@[expose] public section

namespace Frontier.NearSkolem

/-- Canonical 1-indexed sequence specification for an order-`(2m - 1)` `m`-near Skolem sequence
with three hooks (zeros) at 1-indexed positions `(m, 2m, 3m)`. -/
def IsThreeHookedNearSkolemSeq (m : ℕ) (S : List ℕ) : Prop :=
  S.length = 4 * m - 1 ∧
  (∀ i, 1 ≤ i → i ≤ 4 * m - 1 →
    (S.getD (i - 1) 0 = 0 ↔ i = m ∨ i = 2 * m ∨ i = 3 * m)) ∧
  (∀ d ∈ nearSkolemDiffs m,
    ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ 4 * m - 1 ∧ b - a = d ∧
      ∀ i, 1 ≤ i → i ≤ 4 * m - 1 → (S.getD (i - 1) 0 = d ↔ i = a ∨ i = b)) ∧
  (∀ i, 1 ≤ i → i ≤ 4 * m - 1 →
    S.getD (i - 1) 0 = 0 ∨ S.getD (i - 1) 0 ∈ nearSkolemDiffs m)

/-- Existence of a canonical 1-indexed three-hooked `m`-near Skolem sequence. -/
def ExistsThreeHookedNearSkolemSeq (m : ℕ) : Prop :=
  ∃ S : List ℕ, IsThreeHookedNearSkolemSeq m S

/-- Computable conversion from a pair-partition witness `P` to a 1-indexed sequence `S`. -/
def pairsToSeq (m : ℕ) (P : List (ℕ × ℕ)) : List ℕ :=
  (List.range' 1 (4 * m - 1)).map fun i =>
    match P.find? (fun p => p.1 == i || p.2 == i) with
    | some p => p.2 - p.1
    | none => 0

/-- Computable extraction of the pair-partition witness from a 1-indexed sequence `S`. -/
def seqToPairs (m : ℕ) (S : List ℕ) : List (ℕ × ℕ) :=
  ((List.range' 1 (2 * m - 1)).filter (· ≠ m)).map fun d =>
    let idxs := (List.range' 1 (4 * m - 1)).filter (fun i => S.getD (i - 1) 0 == d)
    (idxs.getD 0 0, idxs.getD 1 0)

/-! ### Generic Constructive List Helpers -/

lemma eq_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : f x = f y) :
    x = y := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨ha, has⟩
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, hy', hxy.symm⟩) ha
    · exact absurd (List.mem_map.mpr ⟨x, hx', hxy⟩) ha
    · exact ih has hx' hy'

lemma pairwise_lt_range' (s n : ℕ) : (List.range' s n).Pairwise (· < ·) := by
  induction n generalizing s with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range'_succ, List.pairwise_cons]
    refine ⟨?_, ih (s + 1)⟩
    intro y hy
    rw [List.mem_range'_1] at hy
    omega

lemma eq_pair_of_pairwise_lt {l : List ℕ} (hpw : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a < b) (hmem : ∀ x, x ∈ l ↔ x = a ∨ x = b) :
    l = [a, b] := by
  match l with
  | [] =>
    exact absurd ((hmem a).mpr (Or.inl rfl)) List.not_mem_nil
  | [x] =>
    have ha := (hmem a).mpr (Or.inl rfl)
    have hb := (hmem b).mpr (Or.inr rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    omega
  | [x, y] =>
    rw [List.pairwise_cons] at hpw
    have hxy : x < y := hpw.1 y List.mem_cons_self
    have hx := (hmem x).mp List.mem_cons_self
    have hy := (hmem y).mp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hEq : x = a ∧ y = b := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
    rw [hEq.1, hEq.2]
  | x :: y :: z :: _ =>
    rw [List.pairwise_cons] at hpw
    have hxy : x < y := hpw.1 y List.mem_cons_self
    have hpw2 := hpw.2
    rw [List.pairwise_cons] at hpw2
    have hyz : y < z := hpw2.1 z List.mem_cons_self
    have hx := (hmem x).mp List.mem_cons_self
    have hy := (hmem y).mp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hz := (hmem z).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> omega

lemma getD_pair_eq {l : List ℕ} {a b : ℕ} (h : l = [a, b]) :
    (l.getD 0 0, l.getD 1 0) = (a, b) := by
  subst h
  rfl

lemma getD_map_range' (f : ℕ → ℕ) (s n k : ℕ) (hk : k < n) :
    ((List.range' s n).map f).getD k 0 = f (s + k) := by
  induction n generalizing s k with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ, List.map_cons]
    cases k with
    | zero => rfl
    | succ k =>
      change ((List.range' (s + 1) n).map f).getD k 0 = f (s + (k + 1))
      rw [ih (s + 1) k (by omega)]
      congr 1
      omega

lemma getD_map_range'_one (f : ℕ → ℕ) (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    ((List.range' 1 n).map f).getD (i - 1) 0 = f i := by
  rw [getD_map_range' f 1 n (i - 1) (by omega)]
  congr 1
  omega

lemma find?_eq_some_of_unique {α : Type*} {l : List α} {pred : α → Bool} {p : α}
    (hp : p ∈ l) (hpred : pred p = true) (huniq : ∀ q ∈ l, pred q = true → q = p) :
    l.find? pred = some p := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons a as ih =>
    cases ha : pred a
    · have hna : ¬ (pred a = true) := by
        rw [ha]
        decide
      rw [List.find?_cons_of_neg hna]
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [ha] at hpred
        exact absurd hpred (by decide)
      · exact ih hp' (fun q hq hqpred => huniq q (List.mem_cons_of_mem _ hq) hqpred)
    · rw [List.find?_cons_of_pos ha]
      have hap : a = p := huniq a List.mem_cons_self ha
      rw [hap]

lemma find?_eq_none_of_forall_false {α : Type*} {l : List α} {pred : α → Bool}
    (h : ∀ q ∈ l, pred q = false) :
    l.find? pred = none := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hna : ¬ (pred a = true) := by
      rw [h a List.mem_cons_self]
      decide
    rw [List.find?_cons_of_neg hna]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma of_find?_eq_some {α : Type*} {l : List α} {pred : α → Bool} {p : α}
    (h : l.find? pred = some p) : p ∈ l ∧ pred p = true := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    cases ha : pred a
    · have hna : ¬ (pred a = true) := by
        rw [ha]
        decide
      rw [List.find?_cons_of_neg hna] at h
      obtain ⟨hmem, hpred⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, hpred⟩
    · rw [List.find?_cons_of_pos ha] at h
      injection h with hap
      subst hap
      exact ⟨List.mem_cons_self, ha⟩

/-! ### Forward Conversion (`pairsToSeq`) -/

lemma find?_pair_eq_some {P : List (ℕ × ℕ)}
    (hnd : (P.flatMap fun p => [p.1, p.2]).Nodup)
    {p : ℕ × ℕ} {i : ℕ} (hp : p ∈ P) (hi : p.1 = i ∨ p.2 = i) :
    P.find? (fun q => q.1 == i || q.2 == i) = some p := by
  apply find?_eq_some_of_unique hp
  · simp only [Bool.or_eq_true, beq_iff_eq]
    exact hi
  · intro q hq hqpred
    simp only [Bool.or_eq_true, beq_iff_eq] at hqpred
    by_contra hne
    have hdisj := nodup_flatMap_pair_disjoint hnd hq hp hne
    rcases hi with rfl | rfl <;> rcases hqpred with h1 | h2
    · exact hdisj.1 h1
    · exact hdisj.2.2.1 h2
    · exact hdisj.2.1 h1
    · exact hdisj.2.2.2 h2

lemma find?_pair_eq_none {m : ℕ} {P : List (ℕ × ℕ)}
    (hEeq : (P.flatMap fun p => [p.1, p.2]).toFinset = nearSkolemPositions m)
    {i : ℕ} (hi : i ∉ nearSkolemPositions m) :
    P.find? (fun q => q.1 == i || q.2 == i) = none := by
  apply find?_eq_none_of_forall_false
  intro q hq
  have hq1 : q.1 ∈ nearSkolemPositions m := by
    rw [← hEeq, List.mem_toFinset]
    exact List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_self⟩
  have hq2 : q.2 ∈ nearSkolemPositions m := by
    rw [← hEeq, List.mem_toFinset]
    exact List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have hne1 : q.1 ≠ i := fun h => hi (h ▸ hq1)
  have hne2 : q.2 ≠ i := fun h => hi (h ▸ hq2)
  cases h1 : (q.1 == i)
  · cases h2 : (q.2 == i)
    · rfl
    · exact absurd (beq_iff_eq.mp h2) hne2
  · exact absurd (beq_iff_eq.mp h1) hne1

lemma pairsToSeq_getD_eq_diff_iff {m : ℕ} {P : List (ℕ × ℕ)}
    (h : IsThreeHookedNearSkolem m P) {p : ℕ × ℕ} (hp : p ∈ P)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 4 * m - 1) :
    (pairsToSeq m P).getD (i - 1) 0 = p.2 - p.1 ↔ i = p.1 ∨ i = p.2 := by
  obtain ⟨hlt, hEnodup, _, hDnodup, _⟩ := h
  rw [pairsToSeq, getD_map_range'_one _ _ i hi1 hi2]
  constructor
  · intro heq
    generalize hfind : P.find? (fun q => q.1 == i || q.2 == i) = opt at heq
    cases opt with
    | none =>
      have h0 : 0 = p.2 - p.1 := heq
      have hltp := hlt p hp
      omega
    | some q =>
      have hqeq : q.2 - q.1 = p.2 - p.1 := heq
      obtain ⟨hq, hqpred⟩ := of_find?_eq_some hfind
      simp only [Bool.or_eq_true, beq_iff_eq] at hqpred
      have hqp : q = p := eq_of_nodup_map hDnodup hq hp hqeq
      subst hqp
      rcases hqpred with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
  · intro hi
    have hhi : p.1 = i ∨ p.2 = i := hi.imp Eq.symm Eq.symm
    rw [find?_pair_eq_some hEnodup hp hhi]

theorem pairsToSeq_spec {m : ℕ} {P : List (ℕ × ℕ)} (h : IsThreeHookedNearSkolem m P) :
    IsThreeHookedNearSkolemSeq m (pairsToSeq m P) := by
  have hP := h
  obtain ⟨hlt, hEnodup, hEeq, _, hDeq⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pairsToSeq, List.length_map, List.length_range']
  · intro i hi1 hi2
    rw [pairsToSeq, getD_map_range'_one _ _ i hi1 hi2]
    by_cases hhook : i = m ∨ i = 2 * m ∨ i = 3 * m
    · have hnotmem : i ∉ nearSkolemPositions m := by
        simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]
        intro hmem
        exact hmem.2 hhook
      rw [find?_pair_eq_none hEeq hnotmem]
      exact ⟨fun _ => hhook, fun _ => rfl⟩
    · have hmem : i ∈ nearSkolemPositions m := by
        simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨⟨hi1, hi2⟩, hhook⟩
      rw [← hEeq, List.mem_toFinset, List.mem_flatMap] at hmem
      obtain ⟨p, hp, hpi⟩ := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
      have hhi : p.1 = i ∨ p.2 = i := hpi.imp Eq.symm Eq.symm
      rw [find?_pair_eq_some hEnodup hp hhi]
      have hltp := hlt p hp
      constructor
      · intro hzero
        have hzero' : p.2 - p.1 = 0 := hzero
        omega
      · intro hhook'
        exact absurd hhook' hhook
  · intro d hd
    rw [← hDeq, List.mem_toFinset, List.mem_map] at hd
    obtain ⟨p, hp, hpd⟩ := hd
    have hp1 : p.1 ∈ nearSkolemPositions m := by
      rw [← hEeq, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self⟩
    have hp2 : p.2 ∈ nearSkolemPositions m := by
      rw [← hEeq, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_of_mem _ List.mem_cons_self⟩
    simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc] at hp1 hp2
    refine ⟨p.1, p.2, hp1.1.1, hlt p hp, hp2.1.2, hpd, ?_⟩
    intro i hi1 hi2
    rw [← hpd]
    exact pairsToSeq_getD_eq_diff_iff hP hp hi1 hi2
  · intro i hi1 hi2
    rw [pairsToSeq, getD_map_range'_one _ _ i hi1 hi2]
    cases hfind : P.find? (fun q => q.1 == i || q.2 == i) with
    | none => exact Or.inl rfl
    | some q =>
      right
      obtain ⟨hq, _⟩ := of_find?_eq_some hfind
      rw [← hDeq, List.mem_toFinset]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩

/-! ### Reverse Conversion (`seqToPairs`) -/

lemma diffList_nodup (m : ℕ) :
    ((List.range' 1 (2 * m - 1)).filter (· ≠ m)).Nodup :=
  (List.Pairwise.filter _ (pairwise_lt_range' 1 (2 * m - 1))).imp fun h => Nat.ne_of_lt h

lemma diffList_toFinset (m : ℕ) :
    ((List.range' 1 (2 * m - 1)).filter (· ≠ m)).toFinset = nearSkolemDiffs m := by
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq,
    nearSkolemDiffs, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩

lemma filter_idxs_eq_pair {m d a b : ℕ} {S : List ℕ}
    (ha1 : 1 ≤ a) (hab : a < b) (hb2 : b ≤ 4 * m - 1)
    (hiff : ∀ i, 1 ≤ i → i ≤ 4 * m - 1 → (S.getD (i - 1) 0 = d ↔ i = a ∨ i = b)) :
    (List.range' 1 (4 * m - 1)).filter (fun i => S.getD (i - 1) 0 == d) = [a, b] := by
  apply eq_pair_of_pairwise_lt (List.Pairwise.filter _ (pairwise_lt_range' 1 (4 * m - 1))) hab
  intro x
  simp only [List.mem_filter, List.mem_range'_1, beq_iff_eq]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hxd⟩
    exact (hiff x hx1 (by omega)).mp hxd
  · intro hx
    rcases hx with hxa | hxb
    · rw [hxa]
      exact ⟨⟨ha1, by omega⟩, (hiff a ha1 (by omega)).mpr (Or.inl rfl)⟩
    · rw [hxb]
      exact ⟨⟨by omega, by omega⟩, (hiff b (by omega) hb2).mpr (Or.inr rfl)⟩

theorem seqToPairs_spec {m : ℕ} {S : List ℕ} (h : IsThreeHookedNearSkolemSeq m S) :
    IsThreeHookedNearSkolem m (seqToPairs m S) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hnil : seqToPairs 0 S = [] := rfl
    rw [hnil]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact absurd hp List.not_mem_nil
    · exact List.nodup_nil
    · ext x
      rw [List.flatMap_nil, List.toFinset_nil]
      constructor
      · intro hx
        exact absurd hx (Finset.notMem_empty x)
      · intro hx
        simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc] at hx
        rcases hx with ⟨⟨h1, h2⟩, _⟩
        omega
    · exact List.nodup_nil
    · ext d
      rw [List.map_nil, List.toFinset_nil]
      constructor
      · intro hd
        exact absurd hd (Finset.notMem_empty d)
      · intro hd
        simp only [nearSkolemDiffs, Finset.mem_sdiff, Finset.mem_Icc] at hd
        rcases hd with ⟨⟨h1, h2⟩, _⟩
        omega
  · have hm : 1 ≤ m := by omega
    obtain ⟨_, hzero, hdiff, hval⟩ := h
    have hLlen : ((List.range' 1 (2 * m - 1)).filter (· ≠ m)).length = 2 * m - 2 := by
      rw [← List.toFinset_card_of_nodup (diffList_nodup m), diffList_toFinset m,
        card_nearSkolemDiffs hm]
    apply IsThreeHookedNearSkolem.of_length_and_surj hm (seqToPairs m S)
    · rw [seqToPairs, List.length_map, hLlen]
    · intro x hx
      simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at hx
      obtain ⟨⟨hx1, hx2⟩, hxhook⟩ := hx
      set d := S.getD (x - 1) 0
      have hd0 : d ≠ 0 := by
        intro h0
        exact hxhook ((hzero x hx1 hx2).mp h0)
      have hdmem : d ∈ nearSkolemDiffs m := by
        rcases hval x hx1 hx2 with h0 | hd'
        · exact absurd h0 hd0
        · exact hd'
      obtain ⟨a, b, ha1, hab, hb2, _, hiff⟩ := hdiff d hdmem
      have hxab : x = a ∨ x = b := (hiff x hx1 hx2).mp rfl
      have hidxs := filter_idxs_eq_pair ha1 hab hb2 hiff
      have hdL : d ∈ (List.range' 1 (2 * m - 1)).filter (· ≠ m) := by
        rw [← List.mem_toFinset, diffList_toFinset m]
        exact hdmem
      refine ⟨(a, b), ?_, hxab.imp Eq.symm Eq.symm⟩
      rw [seqToPairs, List.mem_map]
      exact ⟨d, hdL, getD_pair_eq hidxs⟩
    · intro d hdmem
      obtain ⟨a, b, ha1, hab, hb2, hba, hiff⟩ := hdiff d hdmem
      have hidxs := filter_idxs_eq_pair ha1 hab hb2 hiff
      have hdL : d ∈ (List.range' 1 (2 * m - 1)).filter (· ≠ m) := by
        rw [← List.mem_toFinset, diffList_toFinset m]
        exact hdmem
      refine ⟨(a, b), ?_, hba⟩
      rw [seqToPairs, List.mem_map]
      exact ⟨d, hdL, getD_pair_eq hidxs⟩

/-! ### Round-Trip Bijection and Complete Spectrum Theorem -/

theorem pairsToSeq_seqToPairs {m : ℕ} {S : List ℕ} (h : IsThreeHookedNearSkolemSeq m S) :
    pairsToSeq m (seqToPairs m S) = S := by
  have hP : IsThreeHookedNearSkolem m (seqToPairs m S) := seqToPairs_spec h
  have hS' : IsThreeHookedNearSkolemSeq m (pairsToSeq m (seqToPairs m S)) := pairsToSeq_spec hP
  obtain ⟨hlen, hzero, hdiff, hval⟩ := h
  apply List.ext_getElem
  · rw [hS'.1, hlen]
  · intro k hk1 hk2
    have hki1 : 1 ≤ k + 1 := by omega
    have hki2 : k + 1 ≤ 4 * m - 1 := by omega
    have hsub : k + 1 - 1 = k := by omega
    rw [← List.getD_eq_getElem _ 0 hk1, ← List.getD_eq_getElem _ 0 hk2, ← hsub]
    by_cases hhook : k + 1 = m ∨ k + 1 = 2 * m ∨ k + 1 = 3 * m
    · rw [(hS'.2.1 (k + 1) hki1 hki2).mpr hhook, (hzero (k + 1) hki1 hki2).mpr hhook]
    · set d := S.getD (k + 1 - 1) 0
      have hd0 : d ≠ 0 := by
        intro h0
        exact hhook ((hzero (k + 1) hki1 hki2).mp h0)
      have hdmem : d ∈ nearSkolemDiffs m := by
        rcases hval (k + 1) hki1 hki2 with h0 | hd'
        · exact absurd h0 hd0
        · exact hd'
      obtain ⟨a, b, ha1, hab, hb2, hba, hiff⟩ := hdiff d hdmem
      have hkab : k + 1 = a ∨ k + 1 = b := (hiff (k + 1) hki1 hki2).mp rfl
      have hidxs := filter_idxs_eq_pair ha1 hab hb2 hiff
      have hdL : d ∈ (List.range' 1 (2 * m - 1)).filter (· ≠ m) := by
        rw [← List.mem_toFinset, diffList_toFinset m]
        exact hdmem
      have habP : (a, b) ∈ seqToPairs m S := by
        rw [seqToPairs, List.mem_map]
        exact ⟨d, hdL, getD_pair_eq hidxs⟩
      rw [pairsToSeq, getD_map_range'_one _ _ (k + 1) hki1 hki2,
        find?_pair_eq_some hP.2.1 habP (hkab.imp Eq.symm Eq.symm)]
      exact hba

theorem seqToPairs_pairsToSeq_toFinset {m : ℕ} {P : List (ℕ × ℕ)}
    (h : IsThreeHookedNearSkolem m P) :
    (seqToPairs m (pairsToSeq m P)).toFinset = P.toFinset := by
  have hP := h
  obtain ⟨hlt, _, hEeq, _, hDeq⟩ := h
  ext p
  simp only [List.mem_toFinset]
  constructor
  · intro hp
    rw [seqToPairs, List.mem_map] at hp
    obtain ⟨d, hdL, hdp⟩ := hp
    have hdmem : d ∈ nearSkolemDiffs m := by
      rw [← diffList_toFinset m, List.mem_toFinset]
      exact hdL
    rw [← hDeq, List.mem_toFinset, List.mem_map] at hdmem
    obtain ⟨q, hq, hqd⟩ := hdmem
    have hq1 : q.1 ∈ nearSkolemPositions m := by
      rw [← hEeq, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_self⟩
    have hq2 : q.2 ∈ nearSkolemPositions m := by
      rw [← hEeq, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_of_mem _ List.mem_cons_self⟩
    simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc] at hq1 hq2
    have hiff : ∀ i, 1 ≤ i → i ≤ 4 * m - 1 →
        ((pairsToSeq m P).getD (i - 1) 0 = d ↔ i = q.1 ∨ i = q.2) := by
      intro i hi1 hi2
      rw [← hqd]
      exact pairsToSeq_getD_eq_diff_iff hP hq hi1 hi2
    have hidxs := filter_idxs_eq_pair hq1.1.1 (hlt q hq) hq2.1.2 hiff
    have hqp : q = p := (getD_pair_eq hidxs).symm.trans hdp
    rw [← hqp]
    exact hq
  · intro hp
    have hdmem : p.2 - p.1 ∈ nearSkolemDiffs m := by
      rw [← hDeq, List.mem_toFinset]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hdL : p.2 - p.1 ∈ (List.range' 1 (2 * m - 1)).filter (· ≠ m) := by
      rw [← List.mem_toFinset, diffList_toFinset m]
      exact hdmem
    have hp1 : p.1 ∈ nearSkolemPositions m := by
      rw [← hEeq, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self⟩
    have hp2 : p.2 ∈ nearSkolemPositions m := by
      rw [← hEeq, List.mem_toFinset]
      exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_of_mem _ List.mem_cons_self⟩
    simp only [nearSkolemPositions, Finset.mem_sdiff, Finset.mem_Icc] at hp1 hp2
    have hiff : ∀ i, 1 ≤ i → i ≤ 4 * m - 1 →
        ((pairsToSeq m P).getD (i - 1) 0 = p.2 - p.1 ↔ i = p.1 ∨ i = p.2) :=
      fun i hi1 hi2 => pairsToSeq_getD_eq_diff_iff hP hp hi1 hi2
    have hidxs := filter_idxs_eq_pair hp1.1.1 (hlt p hp) hp2.1.2 hiff
    rw [seqToPairs, List.mem_map]
    exact ⟨p.2 - p.1, hdL, getD_pair_eq hidxs⟩

theorem exists_threeHookedNearSkolemSeq_iff_pairs (m : ℕ) :
    ExistsThreeHookedNearSkolemSeq m ↔ ExistsThreeHookedNearSkolem m := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨seqToPairs m S, seqToPairs_spec hS⟩
  · rintro ⟨P, hP⟩
    exact ⟨pairsToSeq m P, pairsToSeq_spec hP⟩

/-- Complete non-degenerate existence spectrum theorem in canonical 1-indexed sequence form
for Problem #29 (Silvesan–Shalaby DCC 2012): for all `m ≥ 2`, an order-`(2m - 1)` `m`-near
Skolem sequence with three hooks at `(m, 2m, 3m)` exists iff `m ≥ 4`. -/
theorem exists_threeHookedNearSkolemSeq_iff (m : ℕ) (hm : 2 ≤ m) :
    ExistsThreeHookedNearSkolemSeq m ↔ 4 ≤ m :=
  (exists_threeHookedNearSkolemSeq_iff_pairs m).trans (exists_threeHookedNearSkolem_iff m hm)

end Frontier.NearSkolem

end
