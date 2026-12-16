/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Frontier.PegSolitaire.SpiderCharacterization

/-!
# Doubly-Pointed Peg Solitaire Reduction Engine and Inductive Characterization

This module develops a doubly-pointed peg solitaire reduction engine tracking both the initial
hole `h` and the final peg `f` on arbitrary finite simple graphs, and establishes an unconditional
soundness theorem for the inductive class `DoublyPointedDerivable` generated from `(K_2, 0, 1)` by
graph isomorphism, complement-reversal duality, 1-jump leaf-at-hole extension, and 2-jump
pendant-`P_2` extension:

* `Frontier.PegSolitaire.ValidSeq.compl_reverse`: complement-reversal duality for valid jump
  sequences on any finite simple graph, yielding `Frontier.PegSolitaire.SolvesFromTo.symm_iff`.
* `Frontier.PegSolitaire.SolvesFromTo.attachLeaf`: 1-jump leaf-at-hole extension on `Option V`.
* `Frontier.PegSolitaire.SolvesFromTo.attachP2`: 2-jump pendant-`P_2` extension on `V ⊕ Bool`.
* `Frontier.PegSolitaire.doublyPointedDerivable_solvesFromTo` and
  `Frontier.PegSolitaire.doublyPointedDerivable_isSolvable`: every doubly-pointed derivable
  graph `(G, h, f)` is peg-solitaire solvable from initial hole `h` to final peg `f`, and hence
  `G` is peg-solvable.
-/

@[expose] public section

namespace Frontier.PegSolitaire

/-! ### Doubly-Pointed Solvability and Prefix Lifting -/

section DoublyPointedCore

/-- A finite simple graph `G` is peg-solitaire solvable from initial hole `h` to final peg `f`. -/
def SolvesFromTo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h f : V) : Prop :=
  ∃ js : List (Jump G), ValidSeq G js (Finset.univ.erase h) {f}

lemma SolvesFromTo.solvesFrom {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h f : V} (hs : SolvesFromTo G h f) : SolvesFrom G h := by
  rcases hs with ⟨js, hseq⟩
  exact ⟨f, js, hseq⟩

lemma SolvesFromTo.isSolvable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h f : V} (hs : SolvesFromTo G h f) : IsSolvable G :=
  hs.solvesFrom.isSolvable

/-- Endpoint-preserving prefix reduction for `SolvesFromTo` along a graph embedding `H ↪g G`. -/
lemma SolvesFromTo.of_prefix {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (emb : H ↪g G)
    {hG : W} {hH fH : V} {js₀ : List (Jump G)}
    (hpre : ValidSeq G js₀ (Finset.univ.erase hG) ((Finset.univ.erase hH).map emb.toEmbedding))
    (hsol : SolvesFromTo H hH fH) : SolvesFromTo G hG (emb fH) := by
  rcases hsol with ⟨js, hseq⟩
  refine ⟨js₀ ++ js.map (Jump.map emb), ?_⟩
  have hmapped := hseq.map emb
  rw [Finset.map_singleton] at hmapped
  exact hpre.append hmapped

/-- Base case: `K_2` is solved from initial hole `0` to final peg `1` in `0` jumps. -/
theorem solvesFromTo_completeGraph_fin2 :
    SolvesFromTo (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2) (1 : Fin 2) := by
  refine ⟨[], ?_⟩
  have heq : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by
    ext ⟨k, hk⟩
    match k with
    | 0 =>
      change (0 : Fin 2) ∈ Finset.univ.erase (0 : Fin 2) ↔ (0 : Fin 2) ∈ ({1} : Finset (Fin 2))
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
      decide
    | 1 =>
      change (1 : Fin 2) ∈ Finset.univ.erase (0 : Fin 2) ↔ (1 : Fin 2) ∈ ({1} : Finset (Fin 2))
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
      decide
    | _ + 2 => omega
  rw [heq]
  exact ValidSeq.nil {1}

/-- Transport `SolvesFromTo` along a graph isomorphism `G ≃g H`. -/
theorem SolvesFromTo.iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {h f : V} (e : G ≃g H)
    (hsol : SolvesFromTo G h f) : SolvesFromTo H (e h) (e f) := by
  refine SolvesFromTo.of_prefix e.toRelEmbedding (js₀ := []) ?_ hsol
  have heq : Finset.univ.erase (e h) =
      (Finset.univ.erase h).map e.toRelEmbedding.toEmbedding := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map]
    constructor
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      intro hEq
      exact hw (by rw [← hEq, e.apply_symm_apply])
    · rintro ⟨v, hv, rfl⟩
      exact fun hEq => hv (e.injective hEq)
  rw [heq]
  exact ValidSeq.nil _

end DoublyPointedCore

/-! ### Complement-Reversal Duality -/

section ComplementReversal

/-- If `j` is legal on `P`, then the same jump `j` is legal on the complementary configuration
`Finset.univ \ j.apply P`. -/
lemma Jump.Legal.compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j : Jump G} {P : Finset V} (_hleg : j.Legal P) :
    j.Legal (Finset.univ \ j.apply P) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Jump.apply, Finset.mem_insert, Finset.mem_erase]
    rintro (h | ⟨_, h, _⟩)
    · exact j.ne_xz h
    · exact h rfl
  · rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Jump.apply, Finset.mem_insert, Finset.mem_erase]
    rintro (h | ⟨h, _⟩)
    · exact j.ne_yz h
    · exact h rfl
  · rw [Finset.mem_sdiff]
    intro h
    exact h.2 (Finset.mem_insert_self j.z _)

/-- Applying a legal jump `j` to `Finset.univ \ j.apply P` recovers `Finset.univ \ P`. -/
lemma Jump.apply_compl_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j : Jump G} {P : Finset V} (hleg : j.Legal P) :
    j.apply (Finset.univ \ j.apply P) = Finset.univ \ P := by
  rcases hleg with ⟨hx, hy, hz⟩
  ext v
  simp only [Jump.apply, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  by_cases hvz : v = j.z
  · subst hvz
    simp [hz]
  · by_cases hvy : v = j.y
    · subst hvy
      simp [hy, hvz]
    · by_cases hvx : v = j.x
      · subst hvx
        simp [hx, hvz]
      · simp [hvz, hvy, hvx]

/-- Complement-reversal duality: reversing a valid jump sequence maps the complement of the final
configuration to the complement of the initial configuration. -/
theorem ValidSeq.compl_reverse {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {js : List (Jump G)} {P Q : Finset V}
    (h : ValidSeq G js P Q) :
    ValidSeq G js.reverse (Finset.univ \ Q) (Finset.univ \ P) := by
  induction h with
  | nil R =>
    exact ValidSeq.nil (Finset.univ \ R)
  | @cons j _ P' _ hleg _ ih =>
    rw [List.reverse_cons]
    refine ih.append (ValidSeq.cons hleg.compl ?_)
    rw [j.apply_compl_apply hleg]
    exact ValidSeq.nil (Finset.univ \ P')

/-- Complement-reversal symmetry of `SolvesFromTo`. -/
theorem SolvesFromTo.symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h f : V} (hs : SolvesFromTo G h f) :
    SolvesFromTo G f h := by
  rcases hs with ⟨js, hseq⟩
  refine ⟨js.reverse, ?_⟩
  have hrev := hseq.compl_reverse
  have h1 : (Finset.univ \ ({f} : Finset V)) = Finset.univ.erase f := by
    ext v
    simp
  have h2 : (Finset.univ \ (Finset.univ.erase h : Finset V)) = {h} := by
    ext v
    simp
  rw [h1, h2] at hrev
  exact hrev

/-- `SolvesFromTo G h f` is symmetric in the initial hole `h` and final peg `f`. -/
theorem SolvesFromTo.symm_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h f : V} :
    SolvesFromTo G h f ↔ SolvesFromTo G f h :=
  ⟨SolvesFromTo.symm, SolvesFromTo.symm⟩

end ComplementReversal

/-! ### 1-Jump Leaf-at-Hole Extension on `Option V` -/

section AttachLeaf

/-- Attach a new pendant leaf `none` to vertex `h` in `G`. -/
def attachLeaf {V : Type*} (G : SimpleGraph V) (h : V) : SimpleGraph (Option V) where
  Adj
    | some a, some b => G.Adj a b
    | none, some b => b = h
    | some a, none => a = h
    | none, none => False
  symm.symm x y hxy := by
    cases x <;> cases y
    · exact hxy
    · exact hxy
    · exact hxy
    · exact hxy.symm
  loopless.irrefl x hx := by
    cases x
    · exact hx
    · exact G.irrefl hx

/-- Canonical induced-subgraph embedding `G ↪g attachLeaf G h` via `Option.some`. -/
def attachLeafEmb {V : Type*} (G : SimpleGraph V) (h : V) : G ↪g attachLeaf G h where
  toFun := some
  inj' _ _ hEq := Option.some.inj hEq
  map_rel_iff' := Iff.rfl

@[simp]
lemma attachLeafEmb_apply {V : Type*} (G : SimpleGraph V) (h v : V) :
    attachLeafEmb G h v = some v := rfl

/-- 1-jump leaf-at-hole extension: if `(G, h, f)` is solvable and `u` is adjacent to `h`, then
attaching a new leaf `none` at `h` yields a solution from `some u` to `some f` via the prefix
jump `none → some h → some u`. -/
theorem SolvesFromTo.attachLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h f u : V}
    (hsol : SolvesFromTo G h f) (hu : G.Adj h u) :
    SolvesFromTo (attachLeaf G h) (some u) (some f) := by
  let j₁ : Jump (Frontier.PegSolitaire.attachLeaf G h) :=
    { x := none
      y := some h
      z := some u
      adj_xy := rfl
      adj_yz := hu
      ne_xz := by simp }
  have hleg : j₁.Legal (Finset.univ.erase (some u)) := by
    refine ⟨?_, ?_, Finset.notMem_erase _ _⟩
    · exact Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨fun hEq => hu.ne (Option.some.inj hEq), Finset.mem_univ _⟩
  have heq : j₁.apply (Finset.univ.erase (some u)) =
      (Finset.univ.erase h).map (attachLeafEmb G h).toEmbedding := by
    ext x
    simp only [Jump.apply, j₁, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_map, RelEmbedding.coe_toEmbedding, attachLeafEmb_apply]
    cases x with
    | none =>
      simp
    | some a =>
      by_cases hau : a = u
      · subst hau
        simp [hu.ne.symm]
      · by_cases hah : a = h
        · subst hah
          simp [hau]
        · simp [hau, hah]
  have hpre : ValidSeq (Frontier.PegSolitaire.attachLeaf G h) [j₁] (Finset.univ.erase (some u))
      ((Finset.univ.erase h).map (attachLeafEmb G h).toEmbedding) := by
    refine ValidSeq.cons hleg ?_
    rw [heq]
    exact ValidSeq.nil _
  exact SolvesFromTo.of_prefix (attachLeafEmb G h) hpre hsol

end AttachLeaf

/-! ### 2-Jump Pendant-`P_2` Extension on `V ⊕ Bool` -/

section AttachP2

/-- Attach a new pendant path `u - inr false - inr true` at vertex `u` in `G`. -/
def attachP2 {V : Type*} (G : SimpleGraph V) (u : V) : SimpleGraph (V ⊕ Bool) where
  Adj
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr false => a = u
    | Sum.inr false, Sum.inl b => b = u
    | Sum.inr false, Sum.inr true => True
    | Sum.inr true, Sum.inr false => True
    | _, _ => False
  symm.symm x y hxy := by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _)
    · exact hxy.symm
    all_goals exact hxy
  loopless.irrefl x hx := by
    rcases x with _ | (_ | _)
    · exact G.irrefl hx
    all_goals exact hx

/-- Canonical induced-subgraph embedding `G ↪g attachP2 G u` via `Sum.inl`. -/
def attachP2Emb {V : Type*} (G : SimpleGraph V) (u : V) : G ↪g attachP2 G u where
  toFun := Sum.inl
  inj' _ _ hEq := Sum.inl.inj hEq
  map_rel_iff' := Iff.rfl

@[simp]
lemma attachP2Emb_apply {V : Type*} (G : SimpleGraph V) (u v : V) :
    attachP2Emb G u v = Sum.inl v := rfl

/-- 2-jump pendant-`P_2` extension (neighbor of `u` branch): covers both `v = Sum.inl v'`
(`v' ∈ N_G(u) \ {h}`) and `v = Sum.inr false` uniformly via the prefix
`[Sum.inl h → Sum.inl u → v, Sum.inr true → Sum.inr false → Sum.inl u]`. -/
theorem SolvesFromTo.attachP2_of_adj_u {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h f u : V} {v : V ⊕ Bool}
    (hsol : SolvesFromTo G h f) (hu : G.Adj h u)
    (hv : (attachP2 G u).Adj (Sum.inl u) v) (hvh : v ≠ Sum.inl h) :
    SolvesFromTo (attachP2 G u) v (Sum.inl f) := by
  have hvu : v ≠ Sum.inl u := hv.ne.symm
  have hvtrue : v ≠ Sum.inr true := by
    intro hEq
    subst hEq
    exact hv
  let j₁ : Jump (attachP2 G u) :=
    { x := Sum.inl h
      y := Sum.inl u
      z := v
      adj_xy := hu
      adj_yz := hv
      ne_xz := hvh.symm }
  let j₂ : Jump (attachP2 G u) :=
    { x := Sum.inr true
      y := Sum.inr false
      z := Sum.inl u
      adj_xy := trivial
      adj_yz := rfl
      ne_xz := by simp }
  have hleg₁ : j₁.Legal (Finset.univ.erase v) := by
    refine ⟨?_, ?_, Finset.notMem_erase _ _⟩
    · exact Finset.mem_erase.mpr ⟨hvh.symm, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ _⟩
  have hleg₂ : j₂.Legal (j₁.apply (Finset.univ.erase v)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact Or.inr ⟨by simp, by simp, hvtrue.symm⟩
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
        and_true]
      by_cases hvf : Sum.inr false = v
      · exact Or.inl hvf
      · exact Or.inr ⟨by simp, by simp, hvf⟩
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase]
      rintro (hEq | ⟨hEq, _⟩)
      · exact hvu hEq.symm
      · exact hEq rfl
  have heq : j₂.apply (j₁.apply (Finset.univ.erase v)) =
      (Finset.univ.erase h).map (attachP2Emb G u).toEmbedding := by
    ext x
    simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_map, RelEmbedding.coe_toEmbedding, attachP2Emb_apply]
    cases x with
    | inr b =>
      cases b <;> simp
    | inl a =>
      by_cases hau : a = u
      · subst hau
        simp [hu.ne.symm]
      · by_cases hah : a = h
        · subst hah
          simp [hau, hvh.symm]
        · by_cases hav : Sum.inl a = v
          · rw [← hav]
            simp [hah]
          · simp [hau, hah, hav]
  have hpre : ValidSeq (attachP2 G u) [j₁, j₂] (Finset.univ.erase v)
      ((Finset.univ.erase h).map (attachP2Emb G u).toEmbedding) := by
    refine ValidSeq.cons hleg₁ (ValidSeq.cons hleg₂ ?_)
    rw [heq]
    exact ValidSeq.nil _
  exact SolvesFromTo.of_prefix (attachP2Emb G u) hpre hsol

/-- 2-jump pendant-`P_2` extension (neighbor of `h` branch): for `v ∈ N_G(h) \ {u}`, uses the
prefix `[Sum.inl u → Sum.inl h → v, Sum.inr true → Sum.inr false → Sum.inl u]`. -/
theorem SolvesFromTo.attachP2_of_adj_h {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h f u : V} {v : V ⊕ Bool}
    (hsol : SolvesFromTo G h f) (hu : G.Adj h u)
    (hv : (attachP2 G u).Adj (Sum.inl h) v) (hvu : v ≠ Sum.inl u) :
    SolvesFromTo (attachP2 G u) v (Sum.inl f) := by
  have hvh : v ≠ Sum.inl h := hv.ne.symm
  have hvfalse : v ≠ Sum.inr false := by
    intro hEq
    subst hEq
    exact hu.ne hv
  have hvtrue : v ≠ Sum.inr true := by
    intro hEq
    subst hEq
    exact hv
  let j₁ : Jump (attachP2 G u) :=
    { x := Sum.inl u
      y := Sum.inl h
      z := v
      adj_xy := hu.symm
      adj_yz := hv
      ne_xz := hvu.symm }
  let j₂ : Jump (attachP2 G u) :=
    { x := Sum.inr true
      y := Sum.inr false
      z := Sum.inl u
      adj_xy := trivial
      adj_yz := rfl
      ne_xz := by simp }
  have hleg₁ : j₁.Legal (Finset.univ.erase v) := by
    refine ⟨?_, ?_, Finset.notMem_erase _ _⟩
    · exact Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨hvh.symm, Finset.mem_univ _⟩
  have hleg₂ : j₂.Legal (j₁.apply (Finset.univ.erase v)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact Or.inr ⟨by simp, by simp, hvtrue.symm⟩
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact Or.inr ⟨by simp, by simp, hvfalse.symm⟩
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase]
      rintro (hEq | ⟨_, hEq, _⟩)
      · exact hvu hEq.symm
      · exact hEq rfl
  have heq : j₂.apply (j₁.apply (Finset.univ.erase v)) =
      (Finset.univ.erase h).map (attachP2Emb G u).toEmbedding := by
    ext x
    simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_map, RelEmbedding.coe_toEmbedding, attachP2Emb_apply]
    cases x with
    | inr b =>
      cases b <;> simp
    | inl a =>
      by_cases hau : a = u
      · subst hau
        simp [hu.ne.symm]
      · by_cases hah : a = h
        · subst hah
          simp [hau, hvh.symm]
        · by_cases hav : Sum.inl a = v
          · rw [← hav]
            simp [hah]
          · simp [hau, hah, hav]
  have hpre : ValidSeq (attachP2 G u) [j₁, j₂] (Finset.univ.erase v)
      ((Finset.univ.erase h).map (attachP2Emb G u).toEmbedding) := by
    refine ValidSeq.cons hleg₁ (ValidSeq.cons hleg₂ ?_)
    rw [heq]
    exact ValidSeq.nil _
  exact SolvesFromTo.of_prefix (attachP2Emb G u) hpre hsol

/-- Unified 2-jump pendant-`P_2` extension combining neighbors of `u` (excluding `h`) and
neighbors of `h` (excluding `u`). -/
theorem SolvesFromTo.attachP2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h f u : V} {v : V ⊕ Bool}
    (hsol : SolvesFromTo G h f) (hu : G.Adj h u)
    (hv : ((attachP2 G u).Adj (Sum.inl u) v ∧ v ≠ Sum.inl h) ∨
          ((attachP2 G u).Adj (Sum.inl h) v ∧ v ≠ Sum.inl u)) :
    SolvesFromTo (attachP2 G u) v (Sum.inl f) := by
  rcases hv with ⟨hadj, hne⟩ | ⟨hadj, hne⟩
  · exact hsol.attachP2_of_adj_u hu hadj hne
  · exact hsol.attachP2_of_adj_h hu hadj hne

end AttachP2

/-! ### Inductive Closure and Main Soundness Theorems -/

section InductiveClosure

/-- The smallest class of doubly-pointed finite simple graphs `(G, h, f)` containing `(K_2, 0, 1)`
and closed under graph isomorphism, complement-reversal duality, 1-jump leaf-at-hole extension,
and 2-jump pendant-`P_2` extension. -/
inductive DoublyPointedDerivable :
    {V : Type} → [Fintype V] → [DecidableEq V] → SimpleGraph V → V → V → Prop
  | base :
      DoublyPointedDerivable (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2) (1 : Fin 2)
  | rev {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h f : V} :
      DoublyPointedDerivable G h f → DoublyPointedDerivable G f h
  | iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      {G : SimpleGraph V} {H : SimpleGraph W} {h f : V} (e : G ≃g H) :
      DoublyPointedDerivable G h f → DoublyPointedDerivable H (e h) (e f)
  | attachLeaf {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h f u : V} :
      DoublyPointedDerivable G h f → G.Adj h u →
      DoublyPointedDerivable (attachLeaf G h) (some u) (some f)
  | attachP2 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h f u : V}
      {v : V ⊕ Bool} :
      DoublyPointedDerivable G h f → G.Adj h u →
      (((attachP2 G u).Adj (Sum.inl u) v ∧ v ≠ Sum.inl h) ∨
       ((attachP2 G u).Adj (Sum.inl h) v ∧ v ≠ Sum.inl u)) →
      DoublyPointedDerivable (attachP2 G u) v (Sum.inl f)

/-- Every doubly-pointed derivable graph `(G, h, f)` is peg-solitaire solvable from initial
hole `h` to final peg `f`. -/
theorem doublyPointedDerivable_solvesFromTo {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h f : V} (hder : DoublyPointedDerivable G h f) :
    SolvesFromTo G h f := by
  induction hder with
  | base => exact solvesFromTo_completeGraph_fin2
  | rev _ ih => exact ih.symm
  | iso e _ ih => exact SolvesFromTo.iso e ih
  | attachLeaf _ hu ih => exact ih.attachLeaf hu
  | attachP2 _ hu hv ih => exact ih.attachP2 hu hv

/-- Every doubly-pointed derivable graph `G` is peg-solitaire solvable. -/
theorem doublyPointedDerivable_isSolvable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h f : V} (hder : DoublyPointedDerivable G h f) :
    IsSolvable G :=
  (doublyPointedDerivable_solvesFromTo hder).isSolvable

end InductiveClosure

end Frontier.PegSolitaire

end
