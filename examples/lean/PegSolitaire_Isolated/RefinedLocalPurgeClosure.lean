module

public import Frontier.Runs.Run_phase1_b2_peg_tree_2r_iso.LocalPurgeClosure
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Refined Local-Purge Inductive Closure (`G*`) for Tree Peg Solitaire

This module extends `LocalPurgeClosure` with the refined inductive closure `G*` of `{P₂, P₃}`
under reversibility, graph isomorphism, and four elementary local-purge grafting operations:

- **Op-LS (`attachLeaf`, 1 jump)**: Attach a single leaf `x` to `h` and shift the hole to any
  neighbor `u` of `h` (`x → h → u`).
- **Op-P2 (`attachP2`, 2 jumps)**: Attach a pendant `P₂` (`u - x - y`) to a neighbor `u` of `h`
  and shift the hole to `x` (`h → u → x`, `y → x → u`).
- **Op-SwapP2 (`attachP2`, 2 jumps)**: For distinct neighbors `u ≠ w` of `h`, attach a pendant
  `P₂` (`w - x - y`) to `w` and shift the hole to `u` (`w → h → u`, `y → x → w`).
- **Op-KP2 (`attachKP2`, `2k` jumps for all `k ≥ 2`)**: Attach `k` disjoint pendant `P₂`
  branches to `h` (using any neighbor `w` of `h` as a cyclic relay), preserving `(h, t)`.
  Note that `k ∈ {2, 3}` generates all `k ≥ 2` via `attachKP2_add_iso`.

We prove:
1. Every graph in `RefinedLocalPurgeDerivable` is a tree (`refinedLocalPurgeDerivable_isTree`).
2. Every triple `(G, h, t)` in `RefinedLocalPurgeDerivable` is peg-solitaire solvable from `h`
   to `t` (`refinedLocalPurgeDerivable_solvesFromTo`, `refinedLocalPurgeDerivable_isSolvable`).
3. `RefinedLocalPurgeDerivable` strictly subsumes `LocalPurgeDerivable`
   (`localPurgeDerivable_to_refined`), with constructive witnesses for the `n = 8` double-fork
   tree `T8:(((()()))(()()))` and the `n = 9` spider `S(2,2,2,2)`.
-/

@[expose] public section

namespace RefinedLocalPurgeClosure

open SimpleGraph LocalPurgeClosure

/-! ## Op-LS: Single-Leaf Attachment and 1-Jump Hole Shift -/

/-- Op-LS graph constructor: attach a single leaf `Sum.inr ()` to vertex `h` of `G`. -/
def attachLeaf {V : Type*} (G : SimpleGraph V) (h : V) : SimpleGraph (V ⊕ Unit) where
  Adj
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr () => a = h
    | Sum.inr (), Sum.inl a => a = h
    | Sum.inr (), Sum.inr () => False
  symm := ⟨by
    rintro (a | ⟨⟩) (b | ⟨⟩) hab
    · exact hab.symm
    · exact hab
    · exact hab
    · exact hab⟩
  loopless := ⟨by
    rintro (a | ⟨⟩) hloop
    · exact G.irrefl hloop
    · exact hloop⟩

/-- Canonical embedding `G ↪g attachLeaf G h` via `Sum.inl`. -/
def attachLeafEmb {V : Type*} (G : SimpleGraph V) (h : V) : G ↪g attachLeaf G h where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
lemma attachLeafEmb_apply {V : Type*} (G : SimpleGraph V) (h v : V) :
    attachLeafEmb G h v = Sum.inl v := rfl

/-- Embedding of `attachLeaf G h` into `attachP2 G h` sending the new leaf to `Sum.inr false`. -/
def attachLeafToP2Emb {V : Type*} (G : SimpleGraph V) (h : V) :
    attachLeaf G h ↪g attachP2 G h where
  toFun
    | Sum.inl v => Sum.inl v
    | Sum.inr () => Sum.inr false
  inj' := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) heq
    · exact congrArg Sum.inl (Sum.inl.inj heq)
    · cases heq
    · cases heq
    · rfl
  map_rel_iff' := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) <;> exact Iff.rfl

/-- Attaching a single leaf to a tree preserves `SimpleGraph.IsTree`. -/
theorem attachLeaf_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (h : V) :
    (attachLeaf G h).IsTree := by
  have hreach : ∀ z, (attachLeaf G h).Reachable (Sum.inl h) z := by
    intro z
    cases z with
    | inl v => exact (hT.connected.preconnected h v).map (attachLeafEmb G h).toHom
    | inr u =>
      cases u
      exact Adj.reachable (show (attachLeaf G h).Adj (Sum.inl h) (Sum.inr ()) from rfl)
  refine ⟨{ preconnected := fun x y => (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl h⟩ }, ?_⟩
  exact (attachP2_isTree hT h).isAcyclic.embedding (attachLeafToP2Emb G h)

/-- Op-LS local-purge lemma (1 jump): if `SolvesFromTo G h t` and `G.Adj h u`, then
`attachLeaf G h` solves `(inl u, inl t)` via `inr () → inl h → inl u`. -/
theorem SolvesFromTo.opLS_attachLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t u : V} (hs : SolvesFromTo G h t) (hadj : G.Adj h u) :
    SolvesFromTo (attachLeaf G h) (Sum.inl u) (Sum.inl t) := by
  have hne : h ≠ u := hadj.ne
  let j₁ : Jump (attachLeaf G h) :=
    { src := Sum.inr ()
      mid := Sum.inl h
      dst := Sum.inl u
      adj₁ := rfl
      adj₂ := hadj
      ne_ends := by simp }
  refine hs.of_prefix (attachLeafEmb G h) (pre := [j₁]) ?_
  refine ValidSeq.cons ?_ ?_
  · simp [Jump.Legal, j₁, hne]
  · have hEq : j₁.apply (Finset.univ.erase (Sum.inl u)) =
        (Finset.univ.erase h).map (attachLeafEmb G h).toEmbedding := by
      ext x
      cases x with
      | inl v =>
        by_cases hvu : v = u
        · subst hvu
          simp [Jump.mem_apply_iff, j₁, hne.symm]
        · simp [Jump.mem_apply_iff, j₁, hvu]
      | inr w =>
        cases w
        simp [Jump.mem_apply_iff, j₁]
    rw [hEq]
    exact ValidSeq.nil _

/-! ## Op-SwapP2: 2-Jump Pendant `P₂` Swap -/

/-- Op-SwapP2 local-purge lemma (2 jumps): if `SolvesFromTo G h t`, `G.Adj h u`, `G.Adj h w`,
and `u ≠ w`, then `attachP2 G w` solves `(inl u, inl t)` via `inl w → inl h → inl u` followed by
`inr true → inr false → inl w`. -/
theorem SolvesFromTo.opSwapP2_attachP2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t u w : V}
    (hs : SolvesFromTo G h t) (hu : G.Adj h u) (hw : G.Adj h w) (huw : u ≠ w) :
    SolvesFromTo (attachP2 G w) (Sum.inl u) (Sum.inl t) := by
  have hhu : h ≠ u := hu.ne
  have hhw : h ≠ w := hw.ne
  let j₁ : Jump (attachP2 G w) :=
    { src := Sum.inl w
      mid := Sum.inl h
      dst := Sum.inl u
      adj₁ := hw.symm
      adj₂ := hu
      ne_ends := by simp [huw.symm] }
  let j₂ : Jump (attachP2 G w) :=
    { src := Sum.inr true
      mid := Sum.inr false
      dst := Sum.inl w
      adj₁ := trivial
      adj₂ := rfl
      ne_ends := by simp }
  let s₁ : Finset (V ⊕ Bool) := (Finset.univ.erase (Sum.inl w)).erase (Sum.inl h)
  refine hs.of_prefix (attachP2Emb G w) (pre := [j₁, j₂]) ?_
  refine ValidSeq.cons ?_ ?_
  · simp [Jump.Legal, j₁, hhu, huw.symm]
  · have hEq₁ : j₁.apply (Finset.univ.erase (Sum.inl u)) = s₁ := by
      ext x
      cases x with
      | inl v =>
        by_cases hvu : v = u
        · subst hvu
          simp [Jump.mem_apply_iff, j₁, s₁, hhu.symm, huw]
        · simp [Jump.mem_apply_iff, j₁, s₁, hvu]
      | inr b =>
        cases b <;> simp [Jump.mem_apply_iff, j₁, s₁]
    rw [hEq₁]
    refine ValidSeq.cons ?_ ?_
    · simp [Jump.Legal, j₂, s₁]
    · have hEq₂ : j₂.apply s₁ = (Finset.univ.erase h).map (attachP2Emb G w).toEmbedding := by
        ext x
        cases x with
        | inl v =>
          by_cases hvw : v = w
          · subst hvw
            simp [Jump.mem_apply_iff, j₂, hhw.symm]
          · simp [Jump.mem_apply_iff, j₂, s₁, hvw]
        | inr b =>
          cases b <;> simp [Jump.mem_apply_iff, j₂]
      rw [hEq₂]
      exact ValidSeq.nil _

/-! ## Op-KP2: Attaching `k ≥ 2` Disjoint Pendant `P₂` Branches -/

/-- Op-KP2 graph constructor: attach `k` disjoint pendant `P₂` branches
`inl h - inr (i, false) - inr (i, true)` (`i : Fin k`) to vertex `h` of `G`. -/
def attachKP2 {V : Type*} (G : SimpleGraph V) (h : V) (k : ℕ) :
    SimpleGraph (V ⊕ (Fin k × Bool)) where
  Adj
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr (_, false) => a = h
    | Sum.inr (_, false), Sum.inl a => a = h
    | Sum.inr (i, false), Sum.inr (j, true) => i = j
    | Sum.inr (i, true), Sum.inr (j, false) => i = j
    | _, _ => False
  symm := ⟨by
    rintro (a | ⟨i₁, b₁⟩) (b | ⟨i₂, b₂⟩) hab
    · exact hab.symm
    · cases b₂ <;> exact hab
    · cases b₁ <;> exact hab
    · cases b₁ <;> cases b₂ <;> first | exact hab | exact hab.symm⟩
  loopless := ⟨by
    rintro (a | ⟨_, b⟩) hloop
    · exact G.irrefl hloop
    · cases b <;> exact hloop⟩

/-- Canonical embedding `G ↪g attachKP2 G h k` via `Sum.inl`. -/
def attachKP2Emb {V : Type*} (G : SimpleGraph V) (h : V) (k : ℕ) :
    G ↪g attachKP2 G h k where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
lemma attachKP2Emb_apply {V : Type*} (G : SimpleGraph V) (h : V) (k : ℕ) (v : V) :
    attachKP2Emb G h k v = Sum.inl v := rfl

/-- Attaching `0` pendant `P₂`s yields an isomorphic copy of `G`. -/
def attachKP2_zero_iso {V : Type*} (G : SimpleGraph V) (h : V) :
    G ≃g attachKP2 G h 0 where
  toFun := Sum.inl
  invFun
    | Sum.inl v => v
    | Sum.inr (i, _) => Fin.elim0 i
  left_inv _ := rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (i, _) => Fin.elim0 i
  map_rel_iff' := Iff.rfl

/-- Attaching `k + 1` pendant `P₂`s at `h` is isomorphic to attaching one more `P₂` to
`attachKP2 G h k` at `Sum.inl h`. -/
def attachKP2_succ_iso {V : Type*} (G : SimpleGraph V) (h : V) (k : ℕ) :
    attachKP2 G h (k + 1) ≃g attachP2 (attachKP2 G h k) (Sum.inl h) where
  toFun
    | Sum.inl v => Sum.inl (Sum.inl v)
    | Sum.inr (i, b) =>
      match finSuccEquivLast i with
      | some j => Sum.inl (Sum.inr (j, b))
      | none => Sum.inr b
  invFun
    | Sum.inl (Sum.inl v) => Sum.inl v
    | Sum.inl (Sum.inr (j, b)) => Sum.inr (finSuccEquivLast.symm (some j), b)
    | Sum.inr b => Sum.inr (finSuccEquivLast.symm none, b)
  left_inv := by
    rintro (_ | ⟨i, _⟩)
    · rfl
    · cases i using Fin.lastCases with
      | last => simp only [finSuccEquivLast_last, finSuccEquivLast_symm_none]
      | cast _ => simp only [finSuccEquivLast_castSucc, finSuccEquivLast_symm_some]
  right_inv := by
    rintro ((_ | ⟨_, _⟩) | _)
    · rfl
    · simp only [finSuccEquivLast_symm_some, finSuccEquivLast_castSucc]
    · simp only [finSuccEquivLast_symm_none, finSuccEquivLast_last]
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk]
    rintro (_ | ⟨i, b₁⟩) (_ | ⟨j, b₂⟩)
    · exact Iff.rfl
    · cases j using Fin.lastCases with
      | last =>
        cases b₂
        · simp only [finSuccEquivLast_last]; exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
        · simp only [finSuccEquivLast_last]; exact Iff.rfl
      | cast _ =>
        cases b₂ <;> (simp only [finSuccEquivLast_castSucc]; exact Iff.rfl)
    · cases i using Fin.lastCases with
      | last =>
        cases b₁
        · simp only [finSuccEquivLast_last]; exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
        · simp only [finSuccEquivLast_last]; exact Iff.rfl
      | cast _ =>
        cases b₁ <;> (simp only [finSuccEquivLast_castSucc]; exact Iff.rfl)
    · cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last =>
          cases b₁ <;> cases b₂
          · simp only [finSuccEquivLast_last]; exact Iff.rfl
          · simp only [finSuccEquivLast_last]; exact ⟨fun _ => rfl, fun _ => trivial⟩
          · simp only [finSuccEquivLast_last]; exact ⟨fun _ => rfl, fun _ => trivial⟩
          · simp only [finSuccEquivLast_last]; exact Iff.rfl
        | cast j' =>
          have hne : Fin.last k ≠ Fin.castSucc j' := fun hEq => Fin.castSucc_ne_last j' hEq.symm
          cases b₁ <;> cases b₂
          · simp only [finSuccEquivLast_last, finSuccEquivLast_castSucc]
            exact ⟨fun hEq => (by cases hEq), False.elim⟩
          · simp only [finSuccEquivLast_last, finSuccEquivLast_castSucc]
            exact ⟨fun hEq => (by cases hEq), fun hEq => False.elim (hne hEq)⟩
          · simp only [finSuccEquivLast_last, finSuccEquivLast_castSucc]
            exact ⟨False.elim, fun hEq => False.elim (hne hEq)⟩
          · simp only [finSuccEquivLast_last, finSuccEquivLast_castSucc]; exact Iff.rfl
      | cast i' =>
        cases j using Fin.lastCases with
        | last =>
          have hne : Fin.castSucc i' ≠ Fin.last k := Fin.castSucc_ne_last i'
          cases b₁ <;> cases b₂
          · simp only [finSuccEquivLast_last, finSuccEquivLast_castSucc]
            exact ⟨fun hEq => (by cases hEq), False.elim⟩
          · simp only [finSuccEquivLast_last, finSuccEquivLast_castSucc]
            exact ⟨False.elim, fun hEq => False.elim (hne hEq)⟩
          · simp only [finSuccEquivLast_last, finSuccEquivLast_castSucc]
            exact ⟨fun hEq => (by cases hEq), fun hEq => False.elim (hne hEq)⟩
          · simp only [finSuccEquivLast_last, finSuccEquivLast_castSucc]; exact Iff.rfl
        | cast j' =>
          cases b₁ <;> cases b₂
          · simp only [finSuccEquivLast_castSucc]; exact Iff.rfl
          · simp only [finSuccEquivLast_castSucc]
            refine ⟨congrArg Fin.castSucc, fun hEq => ?_⟩
            have hval : (Fin.castSucc i').val = (Fin.castSucc j').val := congrArg Fin.val hEq
            simp only [Fin.val_castSucc] at hval
            exact Fin.ext hval
          · simp only [finSuccEquivLast_castSucc]
            refine ⟨congrArg Fin.castSucc, fun hEq => ?_⟩
            have hval : (Fin.castSucc i').val = (Fin.castSucc j').val := congrArg Fin.val hEq
            simp only [Fin.val_castSucc] at hval
            exact Fin.ext hval
          · simp only [finSuccEquivLast_castSucc]; exact Iff.rfl

/-- Attaching `k` disjoint pendant `P₂`s to a tree preserves `SimpleGraph.IsTree`. -/
theorem attachKP2_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (h : V) (k : ℕ) :
    (attachKP2 G h k).IsTree := by
  induction k with
  | zero => exact (attachKP2_zero_iso G h).isTree_iff.mp hT
  | succ k ih => exact (attachKP2_succ_iso G h k).isTree_iff.mpr (attachP2_isTree ih (Sum.inl h))

/-- Composing `k₁` and `k₂` disjoint pendant `P₂` attachments at `h` is isomorphic to attaching
`k₁ + k₂` disjoint pendant `P₂`s at `h`. -/
def attachKP2_add_iso {V : Type*} (G : SimpleGraph V) (h : V) (k₁ k₂ : ℕ) :
    attachKP2 G h (k₁ + k₂) ≃g attachKP2 (attachKP2 G h k₁) (Sum.inl h) k₂ where
  toFun
    | Sum.inl v => Sum.inl (Sum.inl v)
    | Sum.inr (i, b) =>
      match finSumFinEquiv.symm i with
      | Sum.inl j₁ => Sum.inl (Sum.inr (j₁, b))
      | Sum.inr j₂ => Sum.inr (j₂, b)
  invFun
    | Sum.inl (Sum.inl v) => Sum.inl v
    | Sum.inl (Sum.inr (j₁, b)) => Sum.inr (finSumFinEquiv (Sum.inl j₁), b)
    | Sum.inr (j₂, b) => Sum.inr (finSumFinEquiv (Sum.inr j₂), b)
  left_inv := by
    rintro (_ | ⟨i, _⟩)
    · rfl
    · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
      · simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left]
      · simp only [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right]
  right_inv := by
    rintro ((_ | ⟨_, _⟩) | ⟨_, _⟩)
    · rfl
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd]
    · simp only [finSumFinEquiv_apply_right, finSumFinEquiv_symm_apply_natAdd]
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk]
    rintro (_ | ⟨i, b₁⟩) (_ | ⟨j, b₂⟩)
    · exact Iff.rfl
    · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
      · cases b₂ <;> (simp only [finSumFinEquiv_symm_apply_castAdd]; exact Iff.rfl)
      · cases b₂
        · simp only [finSumFinEquiv_symm_apply_natAdd]; exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
        · simp only [finSumFinEquiv_symm_apply_natAdd]; exact Iff.rfl
    · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
      · cases b₁ <;> (simp only [finSumFinEquiv_symm_apply_castAdd]; exact Iff.rfl)
      · cases b₁
        · simp only [finSumFinEquiv_symm_apply_natAdd]; exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
        · simp only [finSumFinEquiv_symm_apply_natAdd]; exact Iff.rfl
    · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
        · cases b₁ <;> cases b₂
          · simp only [finSumFinEquiv_symm_apply_castAdd]; exact Iff.rfl
          · simp only [finSumFinEquiv_symm_apply_castAdd]
            refine ⟨congrArg (Fin.castAdd k₂), fun hEq => ?_⟩
            have hval : (Fin.castAdd k₂ i₁).val = (Fin.castAdd k₂ j₁).val := congrArg Fin.val hEq
            simp only [Fin.val_castAdd] at hval
            exact Fin.ext hval
          · simp only [finSumFinEquiv_symm_apply_castAdd]
            refine ⟨congrArg (Fin.castAdd k₂), fun hEq => ?_⟩
            have hval : (Fin.castAdd k₂ i₁).val = (Fin.castAdd k₂ j₁).val := congrArg Fin.val hEq
            simp only [Fin.val_castAdd] at hval
            exact Fin.ext hval
          · simp only [finSumFinEquiv_symm_apply_castAdd]; exact Iff.rfl
        · have hne : Fin.castAdd k₂ i₁ ≠ Fin.natAdd k₁ j₂ := fun hEq => by
            have hval := congrArg Fin.val hEq
            have hi := i₁.isLt
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            omega
          cases b₁ <;> cases b₂
          · simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
            exact ⟨fun hEq => (by cases hEq), False.elim⟩
          · simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
            exact ⟨False.elim, fun hEq => False.elim (hne hEq)⟩
          · simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
            exact ⟨fun hEq => (by cases hEq), fun hEq => False.elim (hne hEq)⟩
          · simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
            exact Iff.rfl
      · refine Fin.addCases (fun j₁ => ?_) (fun _ => ?_) j
        · have hne : Fin.natAdd k₁ i₂ ≠ Fin.castAdd k₂ j₁ := fun hEq => by
            have hval := congrArg Fin.val hEq
            have hj := j₁.isLt
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            omega
          cases b₁ <;> cases b₂
          · simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
            exact ⟨fun hEq => (by cases hEq), False.elim⟩
          · simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
            exact ⟨fun hEq => (by cases hEq), fun hEq => False.elim (hne hEq)⟩
          · simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
            exact ⟨False.elim, fun hEq => False.elim (hne hEq)⟩
          · simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
            exact Iff.rfl
        · cases b₁ <;> cases b₂
          · simp only [finSumFinEquiv_symm_apply_natAdd]; exact Iff.rfl
          · simp only [finSumFinEquiv_symm_apply_natAdd]
            exact ⟨congrArg (Fin.natAdd k₁),
              fun hEq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hEq))⟩
          · simp only [finSumFinEquiv_symm_apply_natAdd]
            exact ⟨congrArg (Fin.natAdd k₁),
              fun hEq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hEq))⟩
          · simp only [finSumFinEquiv_symm_apply_natAdd]; exact Iff.rfl

/-! ### Uniform `2k`-Jump Purge Engine for `attachKP2` (`k ≥ 2`) -/

private def stagePred {V : Type*} [DecidableEq V] (k : ℕ) (h w : V) (m : ℕ) :
    V ⊕ (Fin k × Bool) → Prop
  | Sum.inl v => v ≠ h ∧ v ≠ w
  | Sum.inr (i, false) => m ≤ i.val
  | Sum.inr (i, true) => m < i.val

private instance instDecidableStagePred {V : Type*} [DecidableEq V] (k : ℕ) (h w : V) (m : ℕ) :
    DecidablePred (stagePred k h w m)
  | Sum.inl _ => inferInstanceAs (Decidable (_ ∧ _))
  | Sum.inr (_, false) => inferInstanceAs (Decidable (_ ≤ _))
  | Sum.inr (_, true) => inferInstanceAs (Decidable (_ < _))

private def stageCfg {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (h w : V) (m : ℕ) : Finset (V ⊕ (Fin k × Bool)) :=
  Finset.univ.filter (stagePred k h w m)

private lemma mem_stageCfg_inl {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (h w : V) (m : ℕ) (v : V) :
    Sum.inl v ∈ stageCfg k h w m ↔ v ≠ h ∧ v ≠ w := by
  simp [stageCfg, stagePred]

private lemma mem_stageCfg_inr_false {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (h w : V) (m : ℕ) (i : Fin k) :
    Sum.inr (i, false) ∈ stageCfg k h w m ↔ m ≤ i.val := by
  simp [stageCfg, stagePred]

private lemma mem_stageCfg_inr_true {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (h w : V) (m : ℕ) (i : Fin k) :
    Sum.inr (i, true) ∈ stageCfg k h w m ↔ m < i.val := by
  simp [stageCfg, stagePred]

/-- Entry phase (2 jumps): `b 0 → a 0 → inl h`, then `inl w → inl h → a 0`, reaching
`stageCfg k h w 0`. -/
private lemma validSeq_stageCfg_entry {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h w : V} {k : ℕ} (hk : 2 ≤ k) (hw : G.Adj h w) :
    ∃ js : List (Jump (attachKP2 G h k)),
      ValidSeq js (Finset.univ.erase (Sum.inl h)) (stageCfg k h w 0) := by
  have hne : h ≠ w := hw.ne
  let i0 : Fin k := ⟨0, by omega⟩
  let j₁ : Jump (attachKP2 G h k) :=
    { src := Sum.inr (i0, true)
      mid := Sum.inr (i0, false)
      dst := Sum.inl h
      adj₁ := rfl
      adj₂ := rfl
      ne_ends := by simp }
  let j₂ : Jump (attachKP2 G h k) :=
    { src := Sum.inl w
      mid := Sum.inl h
      dst := Sum.inr (i0, false)
      adj₁ := hw.symm
      adj₂ := rfl
      ne_ends := by simp }
  refine ⟨[j₁, j₂], ValidSeq.cons ?_ (ValidSeq.cons ?_ ?_)⟩
  · simp [Jump.Legal, j₁]
  · simp [Jump.Legal, Jump.mem_apply_iff, j₁, j₂, hne.symm]
  · have hEq : j₂.apply (j₁.apply (Finset.univ.erase (Sum.inl h))) = stageCfg k h w 0 := by
      ext x
      rcases x with v | ⟨i, b⟩
      · by_cases hvh : v = h
        · subst hvh
          simp [Jump.mem_apply_iff, mem_stageCfg_inl, j₂]
        · simp [Jump.mem_apply_iff, mem_stageCfg_inl, j₁, j₂, hvh]
      · cases b
        · by_cases hi : i = i0
          · subst hi
            simp [Jump.mem_apply_iff, mem_stageCfg_inr_false, j₂]
          · simp [Jump.mem_apply_iff, mem_stageCfg_inr_false, j₁, j₂, hi]
        · by_cases hi : i = i0
          · subst hi
            simp [Jump.mem_apply_iff, mem_stageCfg_inr_true, j₁, j₂, i0]
          · have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)
            simp [Jump.mem_apply_iff, mem_stageCfg_inr_true, j₁, j₂, hi, hpos]
    rw [hEq]
    exact ValidSeq.nil _

/-- Inductive relay phase (2 jumps): `b (m+1) → a (m+1) → inl h`, then `a m → inl h → a (m+1)`,
advancing `stageCfg k h w m` to `stageCfg k h w (m + 1)`. -/
private lemma validSeq_stageCfg_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h w : V} {k : ℕ} (m : ℕ) (hm : m + 1 < k) :
    ∃ js : List (Jump (attachKP2 G h k)),
      ValidSeq js (stageCfg k h w m) (stageCfg k h w (m + 1)) := by
  let im : Fin k := ⟨m, by omega⟩
  let im1 : Fin k := ⟨m + 1, hm⟩
  have hne_idx : im ≠ im1 := by
    intro hEq
    have hval := congrArg Fin.val hEq
    change m = m + 1 at hval
    omega
  let j₁ : Jump (attachKP2 G h k) :=
    { src := Sum.inr (im1, true)
      mid := Sum.inr (im1, false)
      dst := Sum.inl h
      adj₁ := rfl
      adj₂ := rfl
      ne_ends := by simp }
  let j₂ : Jump (attachKP2 G h k) :=
    { src := Sum.inr (im, false)
      mid := Sum.inl h
      dst := Sum.inr (im1, false)
      adj₁ := rfl
      adj₂ := rfl
      ne_ends := by simp [hne_idx] }
  refine ⟨[j₁, j₂], ValidSeq.cons ?_ (ValidSeq.cons ?_ ?_)⟩
  · refine ⟨?_, ?_, ?_⟩
    · change Sum.inr (im1, true) ∈ stageCfg k h w m
      rw [mem_stageCfg_inr_true]
      change m < m + 1
      omega
    · change Sum.inr (im1, false) ∈ stageCfg k h w m
      rw [mem_stageCfg_inr_false]
      change m ≤ m + 1
      omega
    · change Sum.inl h ∉ stageCfg k h w m
      rw [mem_stageCfg_inl]
      simp
  · refine ⟨?_, ?_, ?_⟩
    · rw [Jump.mem_apply_iff]
      refine Or.inr ⟨?_, ?_, ?_⟩
      · simp [j₁, j₂, hne_idx]
      · simp [j₁, j₂]
      · exact (mem_stageCfg_inr_false k h w m im).mpr (le_refl m)
    · simp [Jump.mem_apply_iff, j₁, j₂]
    · simp [Jump.mem_apply_iff, j₁, j₂]
  · have hEq : j₂.apply (j₁.apply (stageCfg k h w m)) = stageCfg k h w (m + 1) := by
      ext x
      rcases x with v | ⟨i, b⟩
      · by_cases hvh : v = h
        · subst hvh
          simp [Jump.mem_apply_iff, mem_stageCfg_inl, j₂]
        · simp [Jump.mem_apply_iff, mem_stageCfg_inl, j₁, j₂, hvh]
      · cases b
        · by_cases hi1 : i = im1
          · subst hi1
            have hle : m + 1 ≤ im1.val := le_rfl
            simp [Jump.mem_apply_iff, mem_stageCfg_inr_false, j₂, hle]
          · by_cases hi0 : i = im
            · subst hi0
              have hlt : ¬ (m + 1 ≤ im.val) := by change ¬ (m + 1 ≤ m); omega
              simp [Jump.mem_apply_iff, mem_stageCfg_inr_false, j₂, hi1, hlt]
            · have hiff : m ≤ i.val ↔ m + 1 ≤ i.val := by
                have hne0 : i.val ≠ m := fun h0 => hi0 (Fin.ext h0)
                omega
              simp [Jump.mem_apply_iff, mem_stageCfg_inr_false, j₁, j₂, hi1, hi0, hiff]
        · by_cases hi1 : i = im1
          · subst hi1
            have hlt : ¬ (m + 1 < im1.val) := by change ¬ (m + 1 < m + 1); omega
            simp [Jump.mem_apply_iff, mem_stageCfg_inr_true, j₁, j₂, hlt]
          · have hiff : m < i.val ↔ m + 1 < i.val := by
              have hne1 : i.val ≠ m + 1 := fun h1 => hi1 (Fin.ext h1)
              omega
            simp [Jump.mem_apply_iff, mem_stageCfg_inr_true, j₁, j₂, hi1, hiff]
    rw [hEq]
    exact ValidSeq.nil _

/-- Iterated relay phase from `stageCfg k h w 0` to `stageCfg k h w m`. -/
private lemma validSeq_stageCfg_reach {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h w : V} {k : ℕ} (m : ℕ) (hm : m < k) :
    ∃ js : List (Jump (attachKP2 G h k)),
      ValidSeq js (stageCfg k h w 0) (stageCfg k h w m) := by
  induction m with
  | zero => exact ⟨[], ValidSeq.nil _⟩
  | succ m ih =>
    obtain ⟨js₁, hjs₁⟩ := ih (by omega)
    obtain ⟨js₂, hjs₂⟩ := validSeq_stageCfg_step (G := G) (h := h) (w := w) m hm
    exact ⟨js₁ ++ js₂, hjs₁.append hjs₂⟩

/-- Exit phase (2 jumps): `b (k-1) → a (k-1) → inl h`, then `a (k-2) → inl h → inl w`,
reaching the embedded start configuration `(univ.erase h).map (attachKP2Emb G h k)`. -/
private lemma validSeq_stageCfg_exit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h w : V} {k : ℕ} (hk : 2 ≤ k) (hw : G.Adj h w) :
    ∃ js : List (Jump (attachKP2 G h k)),
      ValidSeq js (stageCfg k h w (k - 2))
        ((Finset.univ.erase h).map (attachKP2Emb G h k).toEmbedding) := by
  have hne : h ≠ w := hw.ne
  let i1 : Fin k := ⟨k - 2, by omega⟩
  let i2 : Fin k := ⟨k - 1, by omega⟩
  have hne_idx : i1 ≠ i2 := by
    intro hEq
    have hval := congrArg Fin.val hEq
    change k - 2 = k - 1 at hval
    omega
  let j₁ : Jump (attachKP2 G h k) :=
    { src := Sum.inr (i2, true)
      mid := Sum.inr (i2, false)
      dst := Sum.inl h
      adj₁ := rfl
      adj₂ := rfl
      ne_ends := by simp }
  let j₂ : Jump (attachKP2 G h k) :=
    { src := Sum.inr (i1, false)
      mid := Sum.inl h
      dst := Sum.inl w
      adj₁ := rfl
      adj₂ := hw
      ne_ends := by simp }
  refine ⟨[j₁, j₂], ValidSeq.cons ?_ (ValidSeq.cons ?_ ?_)⟩
  · refine ⟨?_, ?_, ?_⟩
    · change Sum.inr (i2, true) ∈ stageCfg k h w (k - 2)
      rw [mem_stageCfg_inr_true]
      change k - 2 < k - 1
      omega
    · change Sum.inr (i2, false) ∈ stageCfg k h w (k - 2)
      rw [mem_stageCfg_inr_false]
      change k - 2 ≤ k - 1
      omega
    · change Sum.inl h ∉ stageCfg k h w (k - 2)
      rw [mem_stageCfg_inl]
      simp
  · refine ⟨?_, ?_, ?_⟩
    · rw [Jump.mem_apply_iff]
      refine Or.inr ⟨?_, ?_, ?_⟩
      · simp [j₁, j₂, hne_idx]
      · simp [j₁, j₂]
      · exact (mem_stageCfg_inr_false k h w (k - 2) i1).mpr (le_refl (k - 2))
    · simp [Jump.mem_apply_iff, j₁, j₂]
    · simp [Jump.mem_apply_iff, mem_stageCfg_inl, j₁, j₂, hne.symm]
  · have hEq : j₂.apply (j₁.apply (stageCfg k h w (k - 2))) =
        (Finset.univ.erase h).map (attachKP2Emb G h k).toEmbedding := by
      ext x
      rcases x with v | ⟨i, b⟩
      · by_cases hvw : v = w
        · subst hvw
          simp [Jump.mem_apply_iff, j₂, hne.symm]
        · by_cases hvh : v = h
          · subst hvh
            simp [Jump.mem_apply_iff, j₂, hvw]
          · simp [Jump.mem_apply_iff, mem_stageCfg_inl, j₁, j₂, hvw, hvh]
      · cases b
        · by_cases hi1 : i = i1
          · subst hi1
            simp [Jump.mem_apply_iff, j₂]
          · by_cases hi2 : i = i2
            · subst hi2
              simp [Jump.mem_apply_iff, j₁, j₂]
            · have hlt : ¬ (k - 2 ≤ i.val) := by
                have hi := i.isLt
                have h1 : i.val ≠ k - 2 := fun hEq => hi1 (Fin.ext hEq)
                have h2 : i.val ≠ k - 1 := fun hEq => hi2 (Fin.ext hEq)
                omega
              simp [Jump.mem_apply_iff, mem_stageCfg_inr_false, j₁, j₂, hlt]
        · by_cases hi2 : i = i2
          · subst hi2
            simp [Jump.mem_apply_iff, j₁, j₂]
          · have hlt : ¬ (k - 2 < i.val) := by
              have hi := i.isLt
              have h2 : i.val ≠ k - 1 := fun hEq => hi2 (Fin.ext hEq)
              omega
            simp [Jump.mem_apply_iff, mem_stageCfg_inr_true, j₁, j₂, hlt]
    rw [hEq]
    exact ValidSeq.nil _

/-- Op-KP2 uniform local-purge lemma (`2k` jumps for all `k ≥ 2`): if `SolvesFromTo G h t`
and `G.Adj h w`, then `attachKP2 G h k` solves `(inl h, inl t)`. -/
theorem SolvesFromTo.opKP2_attachKP2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t w : V} {k : ℕ}
    (hk : 2 ≤ k) (hs : SolvesFromTo G h t) (hw : G.Adj h w) :
    SolvesFromTo (attachKP2 G h k) (Sum.inl h) (Sum.inl t) := by
  obtain ⟨js₁, hjs₁⟩ := validSeq_stageCfg_entry (G := G) (k := k) hk hw
  obtain ⟨js₂, hjs₂⟩ := validSeq_stageCfg_reach (G := G) (h := h) (w := w) (k := k) (k - 2) (by omega)
  obtain ⟨js₃, hjs₃⟩ := validSeq_stageCfg_exit (G := G) (k := k) hk hw
  exact hs.of_prefix (attachKP2Emb G h k) (pre := (js₁ ++ js₂) ++ js₃)
    ((hjs₁.append hjs₂).append hjs₃)

/-! ## Refined Inductive Closure `G*` and Main Soundness Theorems -/

/-- Refined inductive closure `G*` of `{P₂, P₃}` under reversibility, graph isomorphism,
and the four elementary local-purge operations: Op-LS (`attachLeaf`), Op-P2 (`attachP2`),
Op-SwapP2 (`attachP2` with hole shifted to a distinct neighbor), and Op-KP2 (`attachKP2`
for `k ≥ 2`). -/
inductive RefinedLocalPurgeDerivable :
    {V : Type} → [Fintype V] → [DecidableEq V] → SimpleGraph V → V → V → Prop
  | baseP2 : RefinedLocalPurgeDerivable (SimpleGraph.pathGraph 2) (0 : Fin 2) (1 : Fin 2)
  | baseP3 : RefinedLocalPurgeDerivable (SimpleGraph.pathGraph 3) (0 : Fin 3) (0 : Fin 3)
  | rev {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h t : V} :
      RefinedLocalPurgeDerivable G h t → RefinedLocalPurgeDerivable G t h
  | iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      {G : SimpleGraph V} {H : SimpleGraph W} {h t : V} (e : G ≃g H) :
      RefinedLocalPurgeDerivable G h t → RefinedLocalPurgeDerivable H (e h) (e t)
  | opLS {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h t u : V} :
      RefinedLocalPurgeDerivable G h t → G.Adj h u →
      RefinedLocalPurgeDerivable (attachLeaf G h) (Sum.inl u) (Sum.inl t)
  | opP2 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h t u : V} :
      RefinedLocalPurgeDerivable G h t → G.Adj h u →
      RefinedLocalPurgeDerivable (attachP2 G u) (Sum.inr false) (Sum.inl t)
  | opSwapP2 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h t u w : V} :
      RefinedLocalPurgeDerivable G h t → G.Adj h u → G.Adj h w → u ≠ w →
      RefinedLocalPurgeDerivable (attachP2 G w) (Sum.inl u) (Sum.inl t)
  | opKP2 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h t : V} (k : ℕ) :
      2 ≤ k → RefinedLocalPurgeDerivable G h t →
      RefinedLocalPurgeDerivable (attachKP2 G h k) (Sum.inl h) (Sum.inl t)

/-- Structural invariant: every graph in `RefinedLocalPurgeDerivable` has no isolated vertices. -/
theorem refinedLocalPurgeDerivable_exists_adj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hder : RefinedLocalPurgeDerivable G h t) :
    ∀ v : V, ∃ w : V, G.Adj v w := by
  induction hder with
  | baseP2 =>
    intro v
    fin_cases v
    · exact ⟨1, by simp [SimpleGraph.pathGraph_adj]⟩
    · exact ⟨0, by simp [SimpleGraph.pathGraph_adj]⟩
  | baseP3 =>
    intro v
    fin_cases v
    · exact ⟨1, by simp [SimpleGraph.pathGraph_adj]⟩
    · exact ⟨0, by simp [SimpleGraph.pathGraph_adj]⟩
    · exact ⟨1, by simp [SimpleGraph.pathGraph_adj]⟩
  | rev _ ih => exact ih
  | iso e _ ih =>
    intro v
    obtain ⟨w, hw⟩ := ih (e.symm v)
    exact ⟨e w, e.symm_apply_rel.mp hw⟩
  | @opLS _ _ _ _ h₀ _ _ _ _ ih =>
    rintro (v | ⟨⟩)
    · obtain ⟨w, hw⟩ := ih v
      exact ⟨Sum.inl w, hw⟩
    · exact ⟨Sum.inl h₀, rfl⟩
  | @opP2 _ _ _ _ _ _ u _ _ ih =>
    rintro (v | b)
    · obtain ⟨w, hw⟩ := ih v
      exact ⟨Sum.inl w, hw⟩
    · cases b
      · exact ⟨Sum.inl u, rfl⟩
      · exact ⟨Sum.inr false, trivial⟩
  | @opSwapP2 _ _ _ _ _ _ _ w _ _ _ _ ih =>
    rintro (v | b)
    · obtain ⟨w', hw'⟩ := ih v
      exact ⟨Sum.inl w', hw'⟩
    · cases b
      · exact ⟨Sum.inl w, rfl⟩
      · exact ⟨Sum.inr false, trivial⟩
  | @opKP2 _ _ _ _ h₀ _ _ _ _ ih =>
    rintro (v | ⟨i, b⟩)
    · obtain ⟨w, hw⟩ := ih v
      exact ⟨Sum.inl w, hw⟩
    · cases b
      · exact ⟨Sum.inl h₀, rfl⟩
      · exact ⟨Sum.inr (i, false), rfl⟩

/-- Every graph in `RefinedLocalPurgeDerivable` is a tree. -/
theorem refinedLocalPurgeDerivable_isTree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hder : RefinedLocalPurgeDerivable G h t) :
    G.IsTree := by
  induction hder with
  | baseP2 => exact SimpleGraph.isTree_pathGraph.mpr (by decide)
  | baseP3 => exact SimpleGraph.isTree_pathGraph.mpr (by decide)
  | rev _ ih => exact ih
  | iso e _ ih => exact (e.isTree_iff).mp ih
  | opLS _ _ ih => exact attachLeaf_isTree ih _
  | opP2 _ _ ih => exact attachP2_isTree ih _
  | opSwapP2 _ _ _ _ ih => exact attachP2_isTree ih _
  | opKP2 k _ _ ih => exact attachKP2_isTree ih _ k

/-- Main soundness theorem: every derivable `(G, h, t)` in `G*` is peg-solitaire solvable from `h`
to `t`. -/
theorem refinedLocalPurgeDerivable_solvesFromTo {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hder : RefinedLocalPurgeDerivable G h t) :
    SolvesFromTo G h t := by
  induction hder with
  | baseP2 => exact solvesFromTo_pathGraph_two
  | baseP3 => exact solvesFromTo_pathGraph_three
  | rev _ ih => exact ih.symm
  | iso e _ ih => exact ih.iso e
  | opLS _ hadj ih => exact SolvesFromTo.opLS_attachLeaf ih hadj
  | opP2 _ hadj ih => exact ih.op1_attachP2 hadj
  | opSwapP2 _ hu hw huw ih => exact SolvesFromTo.opSwapP2_attachP2 ih hu hw huw
  | @opKP2 _ _ _ _ h₀ _ _ hk hder' ih =>
    obtain ⟨w, hw⟩ := refinedLocalPurgeDerivable_exists_adj hder' h₀
    exact SolvesFromTo.opKP2_attachKP2 hk ih hw

/-- Every graph in `RefinedLocalPurgeDerivable` is peg-solitaire solvable. -/
theorem refinedLocalPurgeDerivable_isSolvable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hder : RefinedLocalPurgeDerivable G h t) :
    IsSolvable G :=
  (refinedLocalPurgeDerivable_solvesFromTo hder).isSolvable

/-- Stepping `k ↦ k + 2` via `opKP2 2` and `attachKP2_add_iso`, confirming that `k ∈ {2, 3}`
already generates all `k ≥ 2`. -/
theorem opKP2_step_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (k : ℕ)
    (hder : RefinedLocalPurgeDerivable (attachKP2 G h k) (Sum.inl h) (Sum.inl t)) :
    RefinedLocalPurgeDerivable (attachKP2 G h (k + 2)) (Sum.inl h) (Sum.inl t) :=
  RefinedLocalPurgeDerivable.iso (attachKP2_add_iso G h k 2).symm
    (RefinedLocalPurgeDerivable.opKP2 2 (by decide) hder)

/-! ## Strict Subsumption of `LocalPurgeDerivable` (VER-0012) -/

/-- Applying `attachLeaf` at `h` then at `inl u` is isomorphic to `attachLeafPair G h u`. -/
private def attachLeafTwiceIso {V : Type*} (G : SimpleGraph V) (h u : V) :
    attachLeaf (attachLeaf G h) (Sum.inl u) ≃g attachLeafPair G h u where
  toFun
    | Sum.inl (Sum.inl v) => Sum.inl v
    | Sum.inl (Sum.inr ()) => Sum.inr false
    | Sum.inr () => Sum.inr true
  invFun
    | Sum.inl v => Sum.inl (Sum.inl v)
    | Sum.inr false => Sum.inl (Sum.inr ())
    | Sum.inr true => Sum.inr ()
  left_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr ()) => rfl
    | Sum.inr () => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr false => rfl
    | Sum.inr true => rfl
  map_rel_iff' := by
    rintro ((_ | ⟨⟩) | ⟨⟩) ((_ | ⟨⟩) | ⟨⟩)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ⟨False.elim, fun hEq => by cases hEq⟩
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact ⟨False.elim, fun hEq => by cases hEq⟩
    · exact Iff.rfl

private def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := i == 1
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- `attachKP2 G h 2` is isomorphic to `attachTwoP2 G h`. -/
private def attachKP2TwoIso {V : Type*} (G : SimpleGraph V) (h : V) :
    attachKP2 G h 2 ≃g attachTwoP2 G h where
  toFun
    | Sum.inl v => Sum.inl v
    | Sum.inr (i, b) => Sum.inr (finTwoEquivBool i, b)
  invFun
    | Sum.inl v => Sum.inl v
    | Sum.inr (c, b) => Sum.inr (finTwoEquivBool.symm c, b)
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr (_, _) => by simp only [Equiv.symm_apply_apply]
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (_, _) => by simp only [Equiv.apply_symm_apply]
  map_rel_iff' := by
    rintro (_ | ⟨_, b₁⟩) (_ | ⟨_, b₂⟩)
    · exact Iff.rfl
    · cases b₂ <;> exact Iff.rfl
    · cases b₁ <;> exact Iff.rfl
    · cases b₁ <;> cases b₂
      · exact Iff.rfl
      · exact finTwoEquivBool.apply_eq_iff_eq
      · exact finTwoEquivBool.apply_eq_iff_eq
      · exact Iff.rfl

/-- Applying `attachLeaf` at `inl u` to `attachP2 G w` is isomorphic to `attachLeafAndP2 G u w`. -/
private def attachLeafAttachP2Iso {V : Type*} (G : SimpleGraph V) (u w : V) :
    attachLeaf (attachP2 G w) (Sum.inl u) ≃g attachLeafAndP2 G u w where
  toFun
    | Sum.inl (Sum.inl v) => Sum.inl v
    | Sum.inl (Sum.inr b) => Sum.inr (some b)
    | Sum.inr () => Sum.inr none
  invFun
    | Sum.inl v => Sum.inl (Sum.inl v)
    | Sum.inr (some b) => Sum.inl (Sum.inr b)
    | Sum.inr none => Sum.inr ()
  left_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr _) => rfl
    | Sum.inr () => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (some _) => rfl
    | Sum.inr none => rfl
  map_rel_iff' := by
    rintro ((_ | b₁) | ⟨⟩) ((_ | b₂) | ⟨⟩)
    · exact Iff.rfl
    · cases b₂ <;> exact Iff.rfl
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · cases b₁ <;> exact Iff.rfl
    · cases b₁ <;> cases b₂ <;> exact Iff.rfl
    · cases b₁ <;> exact ⟨False.elim, fun hEq => by cases hEq⟩
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · cases b₂ <;> exact ⟨False.elim, fun hEq => by cases hEq⟩
    · exact Iff.rfl

/-- `RefinedLocalPurgeDerivable` subsumes `LocalPurgeDerivable`: Op2 factors as `Op-LS ∘ Op-LS`,
Op3 is `Op-KP2` at `k = 2`, and Op4 factors as `Op-LS ∘ Op-SwapP2`. -/
theorem localPurgeDerivable_to_refined {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hder : LocalPurgeDerivable G h t) :
    RefinedLocalPurgeDerivable G h t := by
  induction hder with
  | baseP2 => exact .baseP2
  | baseP3 => exact .baseP3
  | rev _ ih => exact .rev ih
  | iso e _ ih => exact .iso e ih
  | op1 _ hadj ih => exact .opP2 ih hadj
  | op2 _ hadj ih =>
    have h1 := RefinedLocalPurgeDerivable.opLS ih hadj
    have h2 := RefinedLocalPurgeDerivable.opLS h1 ((attachLeafEmb _ _).map_rel_iff.mpr hadj.symm)
    exact RefinedLocalPurgeDerivable.iso (attachLeafTwiceIso _ _ _) h2
  | op3 _ ih =>
    exact RefinedLocalPurgeDerivable.iso (attachKP2TwoIso _ _)
      (RefinedLocalPurgeDerivable.opKP2 2 (by decide) ih)
  | op4 _ hu hw huw ih =>
    have h1 := RefinedLocalPurgeDerivable.opSwapP2 ih hu hw huw
    have h2 := RefinedLocalPurgeDerivable.opLS h1 ((attachP2Emb _ _).map_rel_iff.mpr hu.symm)
    exact RefinedLocalPurgeDerivable.iso (attachLeafAttachP2Iso _ _ _) h2

/-! ## Constructive Witnesses: Holdout Residual `T8:(((()()))(()()))` and Spider `S(2,2,2,2)` -/

/-- The `n = 8` double-fork tree `T8:(((()()))(()()))`: backbone `2 - 1 - 0 - 5` with two leaves
`{3, 4}` attached to `2` and two leaves `{6, 7}` attached to `5`. -/
def t8DoubleFork : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b =>
    (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨
    (a.val = 2 ∧ b.val = 3) ∨ (a.val = 2 ∧ b.val = 4) ∨
    (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 6) ∨
    (a.val = 5 ∧ b.val = 7)

/-- 4-step iterated graph from `P₂` (`opP2 → opLS → opP2 → opLS`) yielding `t8DoubleFork`. -/
private abbrev t8IterGraph : SimpleGraph ((((Fin 2 ⊕ Bool) ⊕ Unit) ⊕ Bool) ⊕ Unit) :=
  attachLeaf
    (attachP2
      (attachLeaf
        (attachP2 (SimpleGraph.pathGraph 2) (1 : Fin 2))
        (Sum.inr false))
      (Sum.inl (Sum.inl (0 : Fin 2))))
    (Sum.inr false)

private def t8ToIter : Fin 8 → ((((Fin 2 ⊕ Bool) ⊕ Unit) ⊕ Bool) ⊕ Unit)
  | ⟨0, _⟩ => Sum.inl (Sum.inl (Sum.inl (Sum.inl 0)))
  | ⟨1, _⟩ => Sum.inl (Sum.inl (Sum.inl (Sum.inl 1)))
  | ⟨2, _⟩ => Sum.inl (Sum.inl (Sum.inl (Sum.inr false)))
  | ⟨3, _⟩ => Sum.inl (Sum.inl (Sum.inl (Sum.inr true)))
  | ⟨4, _⟩ => Sum.inl (Sum.inl (Sum.inr ()))
  | ⟨5, _⟩ => Sum.inl (Sum.inr false)
  | ⟨6, _⟩ => Sum.inl (Sum.inr true)
  | ⟨7, _⟩ => Sum.inr ()
  | ⟨_ + 8, h⟩ => absurd h (by omega)

private def t8FromIter : ((((Fin 2 ⊕ Bool) ⊕ Unit) ⊕ Bool) ⊕ Unit) → Fin 8
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl a))) => ⟨a.val, by have := a.isLt; omega⟩
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr false))) => 2
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr true))) => 3
  | Sum.inl (Sum.inl (Sum.inr ())) => 4
  | Sum.inl (Sum.inr false) => 5
  | Sum.inl (Sum.inr true) => 6
  | Sum.inr () => 7

private lemma t8FromIter_t8ToIter (i : Fin 8) : t8FromIter (t8ToIter i) = i := by
  fin_cases i <;> rfl

private lemma t8DoubleFork_adj_mk {a b : Fin 8}
    (h : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨
         (a.val = 2 ∧ b.val = 3) ∨ (a.val = 2 ∧ b.val = 4) ∨
         (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 6) ∨
         (a.val = 5 ∧ b.val = 7)) :
    t8DoubleFork.Adj a b := by
  rw [t8DoubleFork, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl h⟩
  intro hEq
  subst hEq
  omega

private lemma t8IterGraph_adj_imp {x y : (((Fin 2 ⊕ Bool) ⊕ Unit) ⊕ Bool) ⊕ Unit}
    (h : t8IterGraph.Adj x y) : t8DoubleFork.Adj (t8FromIter x) (t8FromIter y) := by
  rcases x with x₃ | ⟨⟩ <;> rcases y with y₃ | ⟨⟩
  · rcases x₃ with x₂ | b₃ <;> rcases y₃ with y₂ | b₃'
    · rcases x₂ with x₁ | ⟨⟩ <;> rcases y₂ with y₁ | ⟨⟩
      · rcases x₁ with a | b₁ <;> rcases y₁ with a' | b₁'
        · fin_cases a <;> fin_cases a'
          · have h' : (SimpleGraph.pathGraph 2).Adj 0 0 := h
            exact False.elim ((SimpleGraph.pathGraph 2).irrefl h')
          · exact t8DoubleFork_adj_mk (a := 0) (b := 1) (by decide)
          · exact (t8DoubleFork_adj_mk (a := 0) (b := 1) (by decide)).symm
          · have h' : (SimpleGraph.pathGraph 2).Adj 1 1 := h
            exact False.elim ((SimpleGraph.pathGraph 2).irrefl h')
        · cases b₁'
          · obtain rfl : a = 1 := h
            exact t8DoubleFork_adj_mk (a := 1) (b := 2) (by decide)
          · exact False.elim h
        · cases b₁
          · obtain rfl : a' = 1 := h
            exact (t8DoubleFork_adj_mk (a := 1) (b := 2) (by decide)).symm
          · exact False.elim h
        · cases b₁ <;> cases b₁'
          · exact False.elim h
          · exact t8DoubleFork_adj_mk (a := 2) (b := 3) (by decide)
          · exact (t8DoubleFork_adj_mk (a := 2) (b := 3) (by decide)).symm
          · exact False.elim h
      · obtain rfl : x₁ = Sum.inr false := h
        exact t8DoubleFork_adj_mk (a := 2) (b := 4) (by decide)
      · obtain rfl : y₁ = Sum.inr false := h
        exact (t8DoubleFork_adj_mk (a := 2) (b := 4) (by decide)).symm
      · exact False.elim h
    · cases b₃'
      · obtain rfl : x₂ = Sum.inl (Sum.inl (0 : Fin 2)) := h
        exact t8DoubleFork_adj_mk (a := 0) (b := 5) (by decide)
      · exact False.elim h
    · cases b₃
      · obtain rfl : y₂ = Sum.inl (Sum.inl (0 : Fin 2)) := h
        exact (t8DoubleFork_adj_mk (a := 0) (b := 5) (by decide)).symm
      · exact False.elim h
    · cases b₃ <;> cases b₃'
      · exact False.elim h
      · exact t8DoubleFork_adj_mk (a := 5) (b := 6) (by decide)
      · exact (t8DoubleFork_adj_mk (a := 5) (b := 6) (by decide)).symm
      · exact False.elim h
  · obtain rfl : x₃ = Sum.inr false := h
    exact t8DoubleFork_adj_mk (a := 5) (b := 7) (by decide)
  · obtain rfl : y₃ = Sum.inr false := h
    exact (t8DoubleFork_adj_mk (a := 5) (b := 7) (by decide)).symm
  · exact False.elim h

private lemma t8DoubleFork_rel_imp {a b : Fin 8}
    (h : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨
         (a.val = 2 ∧ b.val = 3) ∨ (a.val = 2 ∧ b.val = 4) ∨
         (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 6) ∨
         (a.val = 5 ∧ b.val = 7)) :
    t8IterGraph.Adj (t8ToIter a) (t8ToIter b) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
                ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain rfl : a = 0 := Fin.ext ha; obtain rfl : b = 1 := Fin.ext hb
    show (SimpleGraph.pathGraph 2).Adj 0 1; simp [SimpleGraph.pathGraph_adj]
  · obtain rfl : a = 1 := Fin.ext ha; obtain rfl : b = 2 := Fin.ext hb; rfl
  · obtain rfl : a = 2 := Fin.ext ha; obtain rfl : b = 3 := Fin.ext hb; trivial
  · obtain rfl : a = 2 := Fin.ext ha; obtain rfl : b = 4 := Fin.ext hb; rfl
  · obtain rfl : a = 0 := Fin.ext ha; obtain rfl : b = 5 := Fin.ext hb; rfl
  · obtain rfl : a = 5 := Fin.ext ha; obtain rfl : b = 6 := Fin.ext hb; trivial
  · obtain rfl : a = 5 := Fin.ext ha; obtain rfl : b = 7 := Fin.ext hb; rfl

private def t8DoubleForkIso : t8DoubleFork ≃g t8IterGraph where
  toFun := t8ToIter
  invFun := t8FromIter
  left_inv := t8FromIter_t8ToIter
  right_inv := by
    rintro ((((a | b) | ⟨⟩) | c) | ⟨⟩)
    · fin_cases a <;> rfl
    · cases b <;> rfl
    · rfl
    · cases c <;> rfl
    · rfl
  map_rel_iff' := by
    intro i j
    constructor
    · intro h
      have h' := t8IterGraph_adj_imp (x := t8ToIter i) (y := t8ToIter j) h
      rwa [t8FromIter_t8ToIter i, t8FromIter_t8ToIter j] at h'
    · intro h
      rw [t8DoubleFork, SimpleGraph.fromRel_adj] at h
      rcases h with ⟨_, h | h⟩
      · exact t8DoubleFork_rel_imp h
      · exact (t8DoubleFork_rel_imp h).symm

/-- `T8:(((()()))(()()))` belongs to `RefinedLocalPurgeDerivable` (4 steps from `P₂`). -/
theorem t8DoubleFork_derivable :
    RefinedLocalPurgeDerivable t8DoubleFork (0 : Fin 8) (1 : Fin 8) := by
  have h0 : RefinedLocalPurgeDerivable (SimpleGraph.pathGraph 2) (0 : Fin 2) (1 : Fin 2) :=
    .baseP2
  have h1 := RefinedLocalPurgeDerivable.opP2 h0 (u := (1 : Fin 2))
    (by simp [SimpleGraph.pathGraph_adj])
  have h2 := RefinedLocalPurgeDerivable.opLS h1 (u := Sum.inl (1 : Fin 2)) rfl
  have h3 := RefinedLocalPurgeDerivable.opP2 h2 (u := Sum.inl (Sum.inl (0 : Fin 2)))
    (show (SimpleGraph.pathGraph 2).Adj (1 : Fin 2) (0 : Fin 2) by
      simp [SimpleGraph.pathGraph_adj])
  have h4 := RefinedLocalPurgeDerivable.opLS h3
    (u := Sum.inl (Sum.inl (Sum.inl (0 : Fin 2)))) rfl
  exact RefinedLocalPurgeDerivable.iso t8DoubleForkIso.symm h4

/-- `T8:(((()()))(()()))` is a solvable tree. -/
theorem t8DoubleFork_isTree_and_solvable :
    t8DoubleFork.IsTree ∧ IsSolvable t8DoubleFork :=
  ⟨refinedLocalPurgeDerivable_isTree t8DoubleFork_derivable,
   refinedLocalPurgeDerivable_isSolvable t8DoubleFork_derivable⟩

/-- The `n = 9` spider `S(2,2,2,2)`: center `0` with four legs of length `2`. -/
def spider2222 : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun a b =>
    (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨
    (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 4) ∨
    (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 6) ∨
    (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 8)

private def spiderToKP2 : Fin 9 → Fin 3 ⊕ (Fin 3 × Bool)
  | ⟨0, _⟩ => Sum.inl 0
  | ⟨1, _⟩ => Sum.inl 1
  | ⟨2, _⟩ => Sum.inl 2
  | ⟨3, _⟩ => Sum.inr (0, false)
  | ⟨4, _⟩ => Sum.inr (0, true)
  | ⟨5, _⟩ => Sum.inr (1, false)
  | ⟨6, _⟩ => Sum.inr (1, true)
  | ⟨7, _⟩ => Sum.inr (2, false)
  | ⟨8, _⟩ => Sum.inr (2, true)
  | ⟨_ + 9, h⟩ => absurd h (by omega)

private def spiderFromKP2 : Fin 3 ⊕ (Fin 3 × Bool) → Fin 9
  | Sum.inl a => ⟨a.val, by have := a.isLt; omega⟩
  | Sum.inr (i, false) => ⟨3 + 2 * i.val, by have := i.isLt; omega⟩
  | Sum.inr (i, true) => ⟨4 + 2 * i.val, by have := i.isLt; omega⟩

private lemma spiderFromKP2_spiderToKP2 (i : Fin 9) : spiderFromKP2 (spiderToKP2 i) = i := by
  fin_cases i <;> rfl

private lemma spider2222_adj_mk {a b : Fin 9}
    (h : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨
         (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 4) ∨
         (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 6) ∨
         (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 8)) :
    spider2222.Adj a b := by
  rw [spider2222, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl h⟩
  intro hEq
  subst hEq
  omega

private lemma spiderKP2_adj_imp {x y : Fin 3 ⊕ (Fin 3 × Bool)}
    (h : (attachKP2 (SimpleGraph.pathGraph 3) (0 : Fin 3) 3).Adj x y) :
    spider2222.Adj (spiderFromKP2 x) (spiderFromKP2 y) := by
  rcases x with a | ⟨i, b₁⟩ <;> rcases y with a' | ⟨j, b₂⟩
  · fin_cases a <;> fin_cases a'
    · have h' : (SimpleGraph.pathGraph 3).Adj 0 0 := h
      exact False.elim ((SimpleGraph.pathGraph 3).irrefl h')
    · exact spider2222_adj_mk (a := 0) (b := 1) (by decide)
    · have h' : (SimpleGraph.pathGraph 3).Adj 0 2 := h
      exact False.elim (by simp [SimpleGraph.pathGraph_adj] at h')
    · exact (spider2222_adj_mk (a := 0) (b := 1) (by decide)).symm
    · have h' : (SimpleGraph.pathGraph 3).Adj 1 1 := h
      exact False.elim ((SimpleGraph.pathGraph 3).irrefl h')
    · exact spider2222_adj_mk (a := 1) (b := 2) (by decide)
    · have h' : (SimpleGraph.pathGraph 3).Adj 2 0 := h
      exact False.elim (by simp [SimpleGraph.pathGraph_adj] at h')
    · exact (spider2222_adj_mk (a := 1) (b := 2) (by decide)).symm
    · have h' : (SimpleGraph.pathGraph 3).Adj 2 2 := h
      exact False.elim ((SimpleGraph.pathGraph 3).irrefl h')
  · cases b₂
    · obtain rfl : a = 0 := h
      fin_cases j
      · exact spider2222_adj_mk (a := 0) (b := 3) (by decide)
      · exact spider2222_adj_mk (a := 0) (b := 5) (by decide)
      · exact spider2222_adj_mk (a := 0) (b := 7) (by decide)
    · exact False.elim h
  · cases b₁
    · obtain rfl : a' = 0 := h
      fin_cases i
      · exact (spider2222_adj_mk (a := 0) (b := 3) (by decide)).symm
      · exact (spider2222_adj_mk (a := 0) (b := 5) (by decide)).symm
      · exact (spider2222_adj_mk (a := 0) (b := 7) (by decide)).symm
    · exact False.elim h
  · cases b₁ <;> cases b₂
    · exact False.elim h
    · obtain rfl : i = j := h
      fin_cases i
      · exact spider2222_adj_mk (a := 3) (b := 4) (by decide)
      · exact spider2222_adj_mk (a := 5) (b := 6) (by decide)
      · exact spider2222_adj_mk (a := 7) (b := 8) (by decide)
    · obtain rfl : i = j := h
      fin_cases i
      · exact (spider2222_adj_mk (a := 3) (b := 4) (by decide)).symm
      · exact (spider2222_adj_mk (a := 5) (b := 6) (by decide)).symm
      · exact (spider2222_adj_mk (a := 7) (b := 8) (by decide)).symm
    · exact False.elim h

private lemma spider2222_rel_imp {a b : Fin 9}
    (h : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨
         (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 4) ∨
         (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 6) ∨
         (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 8)) :
    (attachKP2 (SimpleGraph.pathGraph 3) (0 : Fin 3) 3).Adj (spiderToKP2 a) (spiderToKP2 b) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
                ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain rfl : a = 0 := Fin.ext ha; obtain rfl : b = 1 := Fin.ext hb
    show (SimpleGraph.pathGraph 3).Adj 0 1; simp [SimpleGraph.pathGraph_adj]
  · obtain rfl : a = 1 := Fin.ext ha; obtain rfl : b = 2 := Fin.ext hb
    show (SimpleGraph.pathGraph 3).Adj 1 2; simp [SimpleGraph.pathGraph_adj]
  · obtain rfl : a = 0 := Fin.ext ha; obtain rfl : b = 3 := Fin.ext hb; rfl
  · obtain rfl : a = 3 := Fin.ext ha; obtain rfl : b = 4 := Fin.ext hb; rfl
  · obtain rfl : a = 0 := Fin.ext ha; obtain rfl : b = 5 := Fin.ext hb; rfl
  · obtain rfl : a = 5 := Fin.ext ha; obtain rfl : b = 6 := Fin.ext hb; rfl
  · obtain rfl : a = 0 := Fin.ext ha; obtain rfl : b = 7 := Fin.ext hb; rfl
  · obtain rfl : a = 7 := Fin.ext ha; obtain rfl : b = 8 := Fin.ext hb; rfl

private def spider2222Iso :
    spider2222 ≃g attachKP2 (SimpleGraph.pathGraph 3) (0 : Fin 3) 3 where
  toFun := spiderToKP2
  invFun := spiderFromKP2
  left_inv := spiderFromKP2_spiderToKP2
  right_inv := by
    rintro (a | ⟨i, b⟩)
    · fin_cases a <;> rfl
    · fin_cases i <;> cases b <;> rfl
  map_rel_iff' := by
    intro i j
    constructor
    · intro h
      have h' := spiderKP2_adj_imp (x := spiderToKP2 i) (y := spiderToKP2 j) h
      rwa [spiderFromKP2_spiderToKP2 i, spiderFromKP2_spiderToKP2 j] at h'
    · intro h
      rw [spider2222, SimpleGraph.fromRel_adj] at h
      rcases h with ⟨_, h | h⟩
      · exact spider2222_rel_imp h
      · exact (spider2222_rel_imp h).symm

/-- The spider `S(2,2,2,2)` belongs to `RefinedLocalPurgeDerivable` (1 step from `P₃` via
`opKP2 3`). -/
theorem spider2222_derivable :
    RefinedLocalPurgeDerivable spider2222 (0 : Fin 9) (0 : Fin 9) :=
  RefinedLocalPurgeDerivable.iso spider2222Iso.symm
    (RefinedLocalPurgeDerivable.opKP2 3 (by decide) .baseP3)

/-- The spider `S(2,2,2,2)` is a solvable tree. -/
theorem spider2222_isTree_and_solvable :
    spider2222.IsTree ∧ IsSolvable spider2222 :=
  ⟨refinedLocalPurgeDerivable_isTree spider2222_derivable,
   refinedLocalPurgeDerivable_isSolvable spider2222_derivable⟩

end RefinedLocalPurgeClosure

end
