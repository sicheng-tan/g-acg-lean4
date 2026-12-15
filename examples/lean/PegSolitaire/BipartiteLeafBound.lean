/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Bipartite Leaf-Class Bound for Peg Solitaire on Graphs and Trees

This module defines peg solitaire on finite simple graphs, develops a lightweight
weighted pagoda potential engine, and proves the bipartite leaf-class necessary condition
for peg solitaire solvability on graphs of order `n ≥ 4`:

* `Frontier.PegSolitaire.bipartite_leaf_card_add_endpoints_le`: for any bipartite graph
  `G` with bipartition `(A, B)` and order `n ≥ 4`, any solution starting with initial hole `h`
  and ending with final peg `f` satisfies
  `(leavesIn G B).card + (if h ∈ A then 1 else 0) + (if f ∈ A then 1 else 0) ≤ A.card`.
* `Frontier.PegSolitaire.bipartite_leaf_card_le_other_class`: for any peg-solvable bipartite
  graph `G` with bipartition `(A, B)` of order `n ≥ 4`,
  `(leavesIn G A).card ≤ B.card ∧ (leavesIn G B).card ≤ A.card`.
* `Frontier.PegSolitaire.tree_bipartite_leaf_card_le`: specialization to finite trees of
  order `n ≥ 4`.
-/

@[expose] public section

namespace Frontier.PegSolitaire

/-! ### Core Peg Solitaire Definitions -/

/-- A directed peg solitaire jump `x → y → z` in a simple graph `G`. -/
structure Jump {V : Type*} (G : SimpleGraph V) where
  x : V
  y : V
  z : V
  adj_xy : G.Adj x y
  adj_yz : G.Adj y z
  ne_xz : x ≠ z

/-- A jump `j` is legal on peg configuration `P` if `x` and `y` hold pegs and `z` is empty. -/
def Jump.Legal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (j : Jump G) (P : Finset V) : Prop :=
  j.x ∈ P ∧ j.y ∈ P ∧ j.z ∉ P

/-- The peg configuration obtained by executing jump `j` on `P`. -/
def Jump.apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (j : Jump G) (P : Finset V) : Finset V :=
  insert j.z ((P.erase j.x).erase j.y)

/-- A valid sequence of legal jumps transforming peg configuration `P` into `Q`. -/
inductive ValidSeq {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    List (Jump G) → Finset V → Finset V → Prop
  | nil (P : Finset V) : ValidSeq G [] P P
  | cons {j : Jump G} {js : List (Jump G)} {P Q : Finset V}
      (hleg : j.Legal P) (hrest : ValidSeq G js (j.apply P) Q) :
      ValidSeq G (j :: js) P Q

/-- A finite graph `G` is peg-solvable if some initial hole `h` can be reduced to a single peg `f`. -/
def IsSolvable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (h f : V) (js : List (Jump G)), ValidSeq G js (Finset.univ.erase h) {f}

/-- The finset of degree-1 vertices (leaves) of `G` contained in `S`. -/
def leavesIn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset V :=
  S.filter (fun v => G.degree v = 1)

/-- Linear pagoda potential of a peg configuration `P` with respect to vertex weights `w`. -/
def potential {V : Type*} (w : V → ℤ) (P : Finset V) : ℤ :=
  ∑ v ∈ P, w v

/-! ### Basic Jump and Potential Lemmas -/

section BasicLemmas

variable {V : Type*} {G : SimpleGraph V}

lemma Jump.ne_xy (j : Jump G) : j.x ≠ j.y :=
  j.adj_xy.ne

lemma Jump.ne_yz (j : Jump G) : j.y ≠ j.z :=
  j.adj_yz.ne

/-- The jumped-over vertex `j.y` has at least two distinct neighbors (`j.x` and `j.z`),
so its degree is at least `2`. -/
lemma Jump.two_le_degree_mid [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (j : Jump G) : 2 ≤ G.degree j.y := by
  rw [← G.card_neighborFinset_eq_degree]
  have hsub : ({j.x, j.z} : Finset V) ⊆ G.neighborFinset j.y := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [SimpleGraph.mem_neighborFinset]
    rcases hv with rfl | rfl
    · exact j.adj_xy.symm
    · exact j.adj_yz
  calc
    2 = ({j.x, j.z} : Finset V).card := (Finset.card_pair j.ne_xz).symm
    _ ≤ (G.neighborFinset j.y).card := Finset.card_le_card hsub

/-- Executing a legal jump reduces the number of pegs by exactly `1`. -/
lemma Jump.card_apply [DecidableEq V] {j : Jump G} {P : Finset V}
    (hleg : j.Legal P) : (j.apply P).card + 1 = P.card := by
  rcases hleg with ⟨hx, hy, hz⟩
  have hy' : j.y ∈ P.erase j.x := Finset.mem_erase.mpr ⟨j.ne_xy.symm, hy⟩
  have hz' : j.z ∉ (P.erase j.x).erase j.y := fun h =>
    hz (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  unfold Jump.apply
  rw [Finset.card_insert_of_notMem hz']
  have h1 : ((P.erase j.x).erase j.y).card + 1 = (P.erase j.x).card :=
    Finset.card_erase_add_one hy'
  have h2 : (P.erase j.x).card + 1 = P.card :=
    Finset.card_erase_add_one hx
  omega

/-- Universal one-step pagoda potential identity for a legal jump. -/
lemma potential_apply_eq [DecidableEq V] (w : V → ℤ) {j : Jump G} {P : Finset V}
    (hleg : j.Legal P) :
    potential w (j.apply P) = potential w P + w j.z - w j.x - w j.y := by
  rcases hleg with ⟨hx, hy, hz⟩
  have hy' : j.y ∈ P.erase j.x := Finset.mem_erase.mpr ⟨j.ne_xy.symm, hy⟩
  have hz' : j.z ∉ (P.erase j.x).erase j.y := fun h =>
    hz (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  unfold potential Jump.apply
  rw [Finset.sum_insert hz']
  have h1 : w j.y + ∑ v ∈ (P.erase j.x).erase j.y, w v = ∑ v ∈ P.erase j.x, w v :=
    Finset.add_sum_erase (P.erase j.x) w hy'
  have h2 : w j.x + ∑ v ∈ P.erase j.x, w v = ∑ v ∈ P, w v :=
    Finset.add_sum_erase P w hx
  omega

end BasicLemmas

/-! ### ValidSeq Structural Lemmas -/

section ValidSeqLemmas

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Every jump in a valid sequence reduces the peg count by `1`. -/
lemma ValidSeq.card_add_length {js : List (Jump G)} {P Q : Finset V}
    (h : ValidSeq G js P Q) : Q.card + js.length = P.card := by
  induction h with
  | nil => simp
  | cons hleg _ ih =>
    have hstep := Jump.card_apply hleg
    simp only [List.length_cons]
    omega

/-- A nonempty valid sequence can be split before its last jump. -/
lemma ValidSeq.exists_last {js : List (Jump G)} {P Q : Finset V}
    (h : ValidSeq G js P Q) (hne : js ≠ []) :
    ∃ (init : List (Jump G)) (j₂ : Jump G) (P₂ : Finset V),
      js = init ++ [j₂] ∧ ValidSeq G init P P₂ ∧ j₂.Legal P₂ ∧ j₂.apply P₂ = Q := by
  induction h with
  | nil => exact (hne rfl).elim
  | @cons j js P _ hleg hrest ih =>
    cases js with
    | nil =>
      cases hrest
      exact ⟨[], j, P, rfl, ValidSeq.nil P, hleg, rfl⟩
    | cons j' js' =>
      obtain ⟨init, j₂, P₂, hjs, hinit, hleg₂, happ₂⟩ := ih (List.cons_ne_nil j' js')
      exact ⟨j :: init, j₂, P₂, by rw [List.cons_append, hjs],
        ValidSeq.cons hleg hinit, hleg₂, happ₂⟩

/-- A valid sequence of length at least `2` splits into a distinct first jump, a middle
valid sequence, and a distinct last jump. -/
lemma ValidSeq.split_first_last {js : List (Jump G)} {P Q : Finset V}
    (h : ValidSeq G js P Q) (hlen : 2 ≤ js.length) :
    ∃ (j₁ : Jump G) (mid : List (Jump G)) (j₂ : Jump G) (P₂ : Finset V),
      js = j₁ :: (mid ++ [j₂]) ∧ j₁.Legal P ∧
      ValidSeq G mid (j₁.apply P) P₂ ∧ j₂.Legal P₂ ∧ j₂.apply P₂ = Q := by
  induction h with
  | nil => simp at hlen
  | @cons j₁ js' _ _ hleg₁ hrest _ =>
    have hne : js' ≠ [] := by
      intro hnil
      subst hnil
      simp at hlen
    obtain ⟨mid, j₂, P₂, hjs', hmid, hleg₂, happ₂⟩ := hrest.exists_last hne
    exact ⟨j₁, mid, j₂, P₂, by rw [hjs'], hleg₁, hmid, hleg₂, happ₂⟩

/-- If every legal jump non-decreases `potential w`, then so does any valid jump sequence. -/
lemma ValidSeq.potential_le_of_step (w : V → ℤ)
    (hstep : ∀ (j : Jump G) (P : Finset V), j.Legal P → potential w P ≤ potential w (j.apply P))
    {js : List (Jump G)} {P Q : Finset V} (h : ValidSeq G js P Q) :
    potential w P ≤ potential w Q := by
  induction h with
  | nil => exact le_rfl
  | cons hleg _ ih => exact le_trans (hstep _ _ hleg) ih

end ValidSeqLemmas

/-! ### Bipartite Leaf Potential and Main Theorems -/

section BipartiteBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The pagoda weight associated with color classes `(A, B)`:
`+1` on leaves in `B`, `-1` on vertices in `A`, and `0` elsewhere. -/
def bipartiteLeafWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (v : V) : ℤ :=
  (if v ∈ leavesIn G B then (1 : ℤ) else 0) - (if v ∈ A then (1 : ℤ) else 0)

private lemma sum_univ_indicator_int (S : Finset V) :
    (∑ v ∈ (Finset.univ : Finset V), if v ∈ S then (1 : ℤ) else 0) = (S.card : ℤ) := by
  rw [Finset.sum_boole (fun v => v ∈ S) Finset.univ, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Single-step monotonicity with strict `+1` bonus whenever a jump lands in `leavesIn G B`. -/
lemma bipartite_leaf_step_bound
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (j : Jump G) (P : Finset V) (hleg : j.Legal P) :
    potential (bipartiteLeafWeight G A B) P +
      (if j.z ∈ leavesIn G B then (1 : ℤ) else 0) ≤
    potential (bipartiteLeafWeight G A B) (j.apply P) := by
  rw [potential_apply_eq (bipartiteLeafWeight G A B) hleg]
  have hdisj : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
  have hnotA_of_B : ∀ v ∈ B, v ∉ A := fun v hv => Finset.disjoint_right.mp hdisj hv
  have hnotL_of_A : ∀ v ∈ A, v ∉ leavesIn G B := fun v hv hL =>
    hnotA_of_B v (Finset.mem_filter.mp hL).1 hv
  have hmid_notL : j.y ∉ leavesIn G B := by
    intro hyL
    have hdeg1 : G.degree j.y = 1 := (Finset.mem_filter.mp hyL).2
    have hdeg2 : 2 ≤ G.degree j.y := j.two_le_degree_mid
    omega
  rcases hbip.mem_of_adj j.adj_xy with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
  · have hxA' : j.x ∈ A := hxA
    have hyB' : j.y ∈ B := hyB
    have hzA' : j.z ∈ A := hbip.mem_of_mem_adj' hyB j.adj_yz.symm
    have hxL : j.x ∉ leavesIn G B := hnotL_of_A j.x hxA'
    have hzL : j.z ∉ leavesIn G B := hnotL_of_A j.z hzA'
    have hyA : j.y ∉ A := hnotA_of_B j.y hyB'
    have hwx : bipartiteLeafWeight G A B j.x = -1 := by
      unfold bipartiteLeafWeight; rw [ite_eq_right hxL, ite_eq_left hxA']; omega
    have hwy : bipartiteLeafWeight G A B j.y = 0 := by
      unfold bipartiteLeafWeight; rw [ite_eq_right hmid_notL, ite_eq_right hyA]; omega
    have hwz : bipartiteLeafWeight G A B j.z = -1 := by
      unfold bipartiteLeafWeight; rw [ite_eq_right hzL, ite_eq_left hzA']; omega
    rw [hwx, hwy, hwz, ite_eq_right hzL]
    omega
  · have hxB' : j.x ∈ B := hxB
    have hyA' : j.y ∈ A := hyA
    have hzB' : j.z ∈ B := hbip.mem_of_mem_adj hyA j.adj_yz
    have hxA : j.x ∉ A := hnotA_of_B j.x hxB'
    have hzA : j.z ∉ A := hnotA_of_B j.z hzB'
    have hwy : bipartiteLeafWeight G A B j.y = -1 := by
      unfold bipartiteLeafWeight; rw [ite_eq_right hmid_notL, ite_eq_left hyA']; omega
    have hwx : bipartiteLeafWeight G A B j.x ≤ 1 := by
      unfold bipartiteLeafWeight
      rw [ite_eq_right hxA]
      by_cases hxL : j.x ∈ leavesIn G B
      · rw [ite_eq_left hxL]; omega
      · rw [ite_eq_right hxL]; omega
    have hwz : bipartiteLeafWeight G A B j.z =
        (if j.z ∈ leavesIn G B then (1 : ℤ) else 0) := by
      unfold bipartiteLeafWeight; rw [ite_eq_right hzA]; omega
    omega

/-- Potential of the full vertex set under `bipartiteLeafWeight`. -/
lemma potential_univ_bipartiteLeafWeight
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    potential (bipartiteLeafWeight G A B) Finset.univ =
      ((leavesIn G B).card : ℤ) - (A.card : ℤ) := by
  unfold potential bipartiteLeafWeight
  rw [Finset.sum_sub_distrib, sum_univ_indicator_int (leavesIn G B), sum_univ_indicator_int A]

/-- Sharpened endpoint-sensitive bipartite leaf-class bound: for any bipartite graph `G` with
bipartition `(A, B)` of order `n ≥ 4` and any peg solitaire solution from initial hole `h`
to final peg `f`, `(leavesIn G B).card + [h ∈ A] + [f ∈ A] ≤ A.card`. -/
theorem bipartite_leaf_card_add_endpoints_le
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcard : 4 ≤ Fintype.card V) {h f : V} {js : List (Jump G)}
    (hseq : ValidSeq G js (Finset.univ.erase h) {f}) :
    (leavesIn G B).card + (if h ∈ A then 1 else 0) + (if f ∈ A then 1 else 0) ≤ A.card := by
  have hlen : 2 ≤ js.length := by
    have hcnt := hseq.card_add_length
    have herase : (Finset.univ.erase h).card + 1 = Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_erase_add_one (Finset.mem_univ h)
    have hsing : ({f} : Finset V).card = 1 := Finset.card_singleton f
    omega
  obtain ⟨j₁, mid, j₂, P₂, _, hleg₁, hmid, hleg₂, happ₂⟩ := hseq.split_first_last hlen
  have hz₁ : j₁.z = h := by
    by_contra hne
    exact hleg₁.2.2 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁.z⟩)
  have hz₂ : j₂.z = f := by
    have hmem : j₂.z ∈ j₂.apply P₂ := Finset.mem_insert_self j₂.z _
    rw [happ₂, Finset.mem_singleton] at hmem
    exact hmem
  let w := bipartiteLeafWeight G A B
  have hstep1 : potential w (Finset.univ.erase h) +
      (if h ∈ leavesIn G B then (1 : ℤ) else 0) ≤
      potential w (j₁.apply (Finset.univ.erase h)) := by
    have hb : potential w (Finset.univ.erase h) +
        (if j₁.z ∈ leavesIn G B then (1 : ℤ) else 0) ≤
        potential w (j₁.apply (Finset.univ.erase h)) :=
      bipartite_leaf_step_bound G A B hbip j₁ (Finset.univ.erase h) hleg₁
    rw [hz₁] at hb
    exact hb
  have hstep_mid : potential w (j₁.apply (Finset.univ.erase h)) ≤ potential w P₂ := by
    refine hmid.potential_le_of_step w (fun j P hleg => ?_)
    have hb : potential w P + (if j.z ∈ leavesIn G B then (1 : ℤ) else 0) ≤
        potential w (j.apply P) :=
      bipartite_leaf_step_bound G A B hbip j P hleg
    have hnonneg : (0 : ℤ) ≤ if j.z ∈ leavesIn G B then (1 : ℤ) else 0 := by
      by_cases hL : j.z ∈ leavesIn G B
      · rw [ite_eq_left hL]; omega
      · rw [ite_eq_right hL]
    omega
  have hstep2 : potential w P₂ + (if f ∈ leavesIn G B then (1 : ℤ) else 0) ≤
      potential w {f} := by
    have hb : potential w P₂ + (if j₂.z ∈ leavesIn G B then (1 : ℤ) else 0) ≤
        potential w (j₂.apply P₂) :=
      bipartite_leaf_step_bound G A B hbip j₂ P₂ hleg₂
    rw [hz₂, happ₂] at hb
    exact hb
  have hstart : potential w (Finset.univ.erase h) =
      ((leavesIn G B).card : ℤ) - (A.card : ℤ) - w h := by
    have huniv : potential w Finset.univ = ((leavesIn G B).card : ℤ) - (A.card : ℤ) :=
      potential_univ_bipartiteLeafWeight G A B
    have hadd : w h + potential w (Finset.univ.erase h) = potential w Finset.univ :=
      Finset.add_sum_erase Finset.univ w (Finset.mem_univ h)
    omega
  have hend : potential w {f} = w f := Finset.sum_singleton w f
  have hchain : ((leavesIn G B).card : ℤ) - (A.card : ℤ) - w h +
      (if h ∈ leavesIn G B then (1 : ℤ) else 0) +
      (if f ∈ leavesIn G B then (1 : ℤ) else 0) ≤ w f := by
    omega
  have hwh : w h = (if h ∈ leavesIn G B then (1 : ℤ) else 0) - (if h ∈ A then (1 : ℤ) else 0) :=
    rfl
  have hwf : w f = (if f ∈ leavesIn G B then (1 : ℤ) else 0) - (if f ∈ A then (1 : ℤ) else 0) :=
    rfl
  rw [hwh, hwf] at hchain
  have hfinal : ((leavesIn G B).card : ℤ) + (if h ∈ A then (1 : ℤ) else 0) +
      (if f ∈ A then (1 : ℤ) else 0) ≤ (A.card : ℤ) := by
    omega
  by_cases hh : h ∈ A
  · by_cases hf : f ∈ A
    · rw [ite_eq_left hh] at hfinal ⊢; rw [ite_eq_left hf] at hfinal ⊢; omega
    · rw [ite_eq_left hh] at hfinal ⊢; rw [ite_eq_right hf] at hfinal ⊢; omega
  · by_cases hf : f ∈ A
    · rw [ite_eq_right hh] at hfinal ⊢; rw [ite_eq_left hf] at hfinal ⊢; omega
    · rw [ite_eq_right hh] at hfinal ⊢; rw [ite_eq_right hf] at hfinal ⊢; omega

/-- **Bipartite Leaf-Class Bound**: For every peg-solvable bipartite graph `G` with bipartition
`(A, B)` of order `n ≥ 4`, the number of leaves in each color class is at most the size of
the opposite color class. -/
theorem bipartite_leaf_card_le_other_class
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcard : 4 ≤ Fintype.card V) (hsolv : IsSolvable G) :
    (leavesIn G A).card ≤ B.card ∧ (leavesIn G B).card ≤ A.card := by
  rcases hsolv with ⟨h, f, js, hseq⟩
  have hBA := bipartite_leaf_card_add_endpoints_le G A B hbip hcard hseq
  have hAB := bipartite_leaf_card_add_endpoints_le G B A hbip.symm hcard hseq
  constructor <;> omega

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  cases x with
  | mk n hn =>
    match n, hn with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
    | _ + 2, hn => omega

/-- **Tree Bipartite Leaf-Class Bound**: Every peg-solvable tree of order `n ≥ 4` has a
spanning bipartition `(A, B)` with `|L_A| ≤ |B|` and `|L_B| ≤ |A|`. -/
theorem tree_bipartite_leaf_card_le
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (hcard : 4 ≤ Fintype.card V) (hsolv : IsSolvable G) :
    ∃ A B : Finset V, G.IsBipartiteWith (A : Set V) (B : Set V) ∧
      A ∪ B = Finset.univ ∧
      (leavesIn G A).card ≤ B.card ∧ (leavesIn G B).card ≤ A.card := by
  let c : G.Coloring (Fin 2) := hT.coloringTwo
  let A : Finset V := Finset.univ.filter (fun v => c v = 0)
  let B : Finset V := Finset.univ.filter (fun v => c v = 1)
  have hbip : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hvA hvB
      have h0 : c v = 0 := (Finset.mem_filter.mp hvA).2
      have h1 : c v = 1 := (Finset.mem_filter.mp hvB).2
      have h01 : (0 : Fin 2) = 1 := h0.symm.trans h1
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
      omega
    · intro u v hadj
      have hne : c u ≠ c v := c.valid hadj
      rcases fin2_cases (c u) with hu | hu <;> rcases fin2_cases (c v) with hv | hv
      · exact (hne (hu.trans hv.symm)).elim
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
      · exact (hne (hu.trans hv.symm)).elim
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases fin2_cases (c v) with hv | hv
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  obtain ⟨hAB, hBA⟩ := bipartite_leaf_card_le_other_class G A B hbip hcard hsolv
  exact ⟨A, B, hbip, hunion, hAB, hBA⟩

end BipartiteBound

end Frontier.PegSolitaire

end
