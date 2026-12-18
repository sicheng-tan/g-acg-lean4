module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FinCases

/-!
# Local-Purge Inductive Closure for Tree Peg Solitaire

This module formalizes peg solitaire on finite simple graphs and proves that every graph
in the inductive closure of `{P₂, P₃}` under reversibility, graph isomorphism, and four
local-purge grafting operations (Op1–Op4) is both a tree (`SimpleGraph.IsTree`) and
peg-solitaire solvable (`SolvesFromTo` / `IsSolvable`).

## Operations
- **Base cases**: `P₂ = SimpleGraph.pathGraph 2` solves `(0, 1)` in 0 jumps;
  `P₃ = SimpleGraph.pathGraph 3` solves `(0, 0)` in 1 jump (and `(2, 2)` by reversal).
- **Reversibility**: `(h, t) ↦ (t, h)` by reversing the jump list and complementing states.
- **Isomorphism**: `G ≃g H` transports `(h, t) ↦ (e h, e t)`.
- **Op1 (`attachP2`)**: Attach a pendant `P₂` (`u - x - y`) to a neighbor `u` of `h` (2-jump purge).
- **Op2 (`attachLeafPair`)**: Attach leaves `x` to `h` and `y` to a neighbor `u` of `h` (2-jump purge).
- **Op3 (`attachTwoP2`)**: Attach two disjoint pendant `P₂`s to `h` (4-jump purge using any neighbor `w` of `h`).
- **Op4 (`attachLeafAndP2`)**: For distinct neighbors `u ≠ w` of `h`, attach a leaf to `u` and
  a pendant `P₂` to `w` (3-jump purge).
-/

@[expose] public section

namespace LocalPurgeClosure

open SimpleGraph

/-! ## Core Peg Solitaire Engine -/

/-- A peg solitaire jump `src → mid → dst` along a 2-edge path in `G` with distinct endpoints. -/
structure Jump {V : Type*} (G : SimpleGraph V) where
  src : V
  mid : V
  dst : V
  adj₁ : G.Adj src mid
  adj₂ : G.Adj mid dst
  ne_ends : src ≠ dst

/-- A jump is legal on peg configuration `s` when `src, mid ∈ s` and `dst ∉ s`. -/
def Jump.Legal {V : Type*} {G : SimpleGraph V} (j : Jump G) (s : Finset V) : Prop :=
  j.src ∈ s ∧ j.mid ∈ s ∧ j.dst ∉ s

/-- Applying a jump removes pegs at `src` and `mid` and places a peg at `dst`. -/
def Jump.apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (j : Jump G) (s : Finset V) : Finset V :=
  insert j.dst ((s.erase j.src).erase j.mid)

/-- Push a jump forward along a graph embedding `e : G ↪g H`. -/
def Jump.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) (j : Jump G) : Jump H where
  src := e j.src
  mid := e j.mid
  dst := e j.dst
  adj₁ := e.map_rel_iff.mpr j.adj₁
  adj₂ := e.map_rel_iff.mpr j.adj₂
  ne_ends := fun h => j.ne_ends (e.injective h)

lemma Jump.mem_apply_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (j : Jump G) (s : Finset V) (x : V) :
    x ∈ j.apply s ↔ x = j.dst ∨ (x ≠ j.mid ∧ x ≠ j.src ∧ x ∈ s) := by
  simp [Jump.apply]

lemma Jump.legal_map {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H)
    {j : Jump G} {s : Finset V} (h : j.Legal s) :
    (j.map e).Legal (s.map e.toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.mem_map_of_mem _ h.1
  · exact Finset.mem_map_of_mem _ h.2.1
  · intro hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨x, hx, hEq⟩ := hmem
    exact h.2.2 (e.injective hEq ▸ hx)

lemma Jump.apply_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H)
    (j : Jump G) (s : Finset V) :
    (j.map e).apply (s.map e.toEmbedding) = (j.apply s).map e.toEmbedding := by
  ext y
  simp only [Jump.mem_apply_iff, Jump.map, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro (rfl | ⟨hmid, hsrc, ⟨x, hx, rfl⟩⟩)
    · exact ⟨j.dst, Or.inl rfl, rfl⟩
    · refine ⟨x, Or.inr ⟨?_, ?_, hx⟩, rfl⟩
      · exact fun h => hmid (congrArg e h)
      · exact fun h => hsrc (congrArg e h)
  · rintro ⟨x, rfl | ⟨hmid, hsrc, hx⟩, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_, ⟨x, hx, rfl⟩⟩
      · exact fun h => hmid (e.injective h)
      · exact fun h => hsrc (e.injective h)

lemma Jump.legal_compl_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j : Jump G} {s : Finset V} :
    j.Legal (j.apply s)ᶜ := by
  have hmd : j.mid ≠ j.dst := j.adj₂.ne
  refine ⟨?_, ?_, ?_⟩
  · simp [Jump.mem_apply_iff, j.ne_ends]
  · simp [Jump.mem_apply_iff, hmd]
  · simp [Jump.mem_apply_iff]

lemma Jump.apply_compl_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j : Jump G} {s : Finset V} (hleg : j.Legal s) :
    j.apply (j.apply s)ᶜ = sᶜ := by
  ext x
  simp only [Jump.mem_apply_iff, Finset.mem_compl]
  by_cases hxd : x = j.dst
  · subst hxd
    simp [hleg.2.2]
  · by_cases hxm : x = j.mid
    · subst hxm
      simp [hxd, hleg.2.1]
    · by_cases hxs : x = j.src
      · subst hxs
        simp [hxd, hleg.1]
      · simp [hxd, hxm, hxs]

/-- A valid sequence of peg solitaire jumps transforming configuration `s` to `s'`. -/
inductive ValidSeq {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    List (Jump G) → Finset V → Finset V → Prop
  | nil (s : Finset V) : ValidSeq [] s s
  | cons {j : Jump G} {js : List (Jump G)} {s s' : Finset V}
      (hleg : j.Legal s) (hrest : ValidSeq js (j.apply s) s') :
      ValidSeq (j :: js) s s'

lemma ValidSeq.append {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {js₁ js₂ : List (Jump G)} {s₁ s₂ s₃ : Finset V}
    (h₁ : ValidSeq js₁ s₁ s₂) (h₂ : ValidSeq js₂ s₂ s₃) :
    ValidSeq (js₁ ++ js₂) s₁ s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hleg _ ih => exact ValidSeq.cons hleg (ih h₂)

lemma ValidSeq.map_emb {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H)
    {js : List (Jump G)} {s s' : Finset V} (h : ValidSeq js s s') :
    ValidSeq (js.map (Jump.map e)) (s.map e.toEmbedding) (s'.map e.toEmbedding) := by
  induction h with
  | nil _ => exact ValidSeq.nil _
  | cons hleg _ ih =>
    refine ValidSeq.cons (Jump.legal_map e hleg) ?_
    rw [Jump.apply_map]
    exact ih

lemma ValidSeq.reverse_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {js : List (Jump G)} {s s' : Finset V}
    (h : ValidSeq js s s') :
    ValidSeq js.reverse s'ᶜ sᶜ := by
  induction h with
  | nil _ => exact ValidSeq.nil _
  | cons hleg _ ih =>
    rw [List.reverse_cons]
    refine ih.append ?_
    refine ValidSeq.cons Jump.legal_compl_apply ?_
    rw [Jump.apply_compl_apply hleg]
    exact ValidSeq.nil _

/-- `SolvesFromTo G h t` means peg solitaire on `G` starting with a single hole at `h`
can end with a single peg at `t`. -/
def SolvesFromTo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h t : V) : Prop :=
  ∃ js : List (Jump G), ValidSeq js (Finset.univ.erase h) {t}

/-- A finite simple graph `G` is peg-solitaire solvable if some pair `(h, t)` solves it. -/
def IsSolvable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∃ h t : V, SolvesFromTo G h t

theorem SolvesFromTo.isSolvable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hs : SolvesFromTo G h t) :
    IsSolvable G :=
  ⟨h, t, hs⟩

/-- Reversibility lemma: `(h, t)` is solvable iff `(t, h)` is solvable. -/
theorem SolvesFromTo.symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hs : SolvesFromTo G h t) :
    SolvesFromTo G t h := by
  obtain ⟨js, hseq⟩ := hs
  refine ⟨js.reverse, ?_⟩
  have hrev := hseq.reverse_compl
  have h1 : ({t} : Finset V)ᶜ = Finset.univ.erase t := by
    ext x
    simp
  have h2 : (Finset.univ.erase h : Finset V)ᶜ = {h} := by
    ext x
    simp
  rw [h1, h2] at hrev
  exact hrev

/-- Prefix reduction lemma: if a prefix of jumps in `H` from `univ.erase h'` reaches the
embedded start configuration `(univ.erase h).map e`, then `SolvesFromTo G h t` lifts to
`SolvesFromTo H h' (e t)`. -/
theorem SolvesFromTo.of_prefix {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H)
    {h t : V} {h' : W} (hs : SolvesFromTo G h t)
    {pre : List (Jump H)}
    (hpre : ValidSeq pre (Finset.univ.erase h') ((Finset.univ.erase h).map e.toEmbedding)) :
    SolvesFromTo H h' (e t) := by
  obtain ⟨js, hseq⟩ := hs
  refine ⟨pre ++ js.map (Jump.map e), hpre.append ?_⟩
  have hmap := hseq.map_emb e
  rw [Finset.map_singleton] at hmap
  exact hmap

/-- Graph isomorphism preserves `SolvesFromTo`. -/
theorem SolvesFromTo.iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {h t : V} (hs : SolvesFromTo G h t) :
    SolvesFromTo H (e h) (e t) := by
  refine hs.of_prefix e.toRelEmbedding (pre := []) ?_
  have hEq : Finset.univ.erase (e h) = (Finset.univ.erase h).map e.toRelEmbedding.toEmbedding := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map]
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      intro hEq'
      exact hy (by rw [← e.apply_symm_apply y, hEq'])
    · rintro ⟨x, hx, rfl⟩
      exact fun hEq' => hx (e.injective hEq')
  rw [hEq]
  exact ValidSeq.nil _

/-! ## Base Cases: `P₂` and `P₃` -/

/-- `P₂` solves `(0, 1)` in 0 jumps. -/
theorem solvesFromTo_pathGraph_two :
    SolvesFromTo (SimpleGraph.pathGraph 2) (0 : Fin 2) (1 : Fin 2) := by
  refine ⟨[], ?_⟩
  have hEq : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by
    ext x
    fin_cases x <;> simp
  rw [hEq]
  exact ValidSeq.nil _

/-- `P₃` solves `(0, 0)` in 1 jump (`2 → 1 → 0`). -/
theorem solvesFromTo_pathGraph_three :
    SolvesFromTo (SimpleGraph.pathGraph 3) (0 : Fin 3) (0 : Fin 3) := by
  let j : Jump (SimpleGraph.pathGraph 3) :=
    { src := 2
      mid := 1
      dst := 0
      adj₁ := by simp [SimpleGraph.pathGraph_adj]
      adj₂ := by simp [SimpleGraph.pathGraph_adj]
      ne_ends := by decide }
  refine ⟨[j], ValidSeq.cons ?_ ?_⟩
  · exact ⟨Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩,
      Finset.notMem_erase _ _⟩
  · have hEq : j.apply (Finset.univ.erase (0 : Fin 3)) = {0} := by
      ext x
      fin_cases x <;> simp [Jump.apply, j]
    rw [hEq]
    exact ValidSeq.nil _

/-- `P₃` also solves `(2, 2)` via path reversal isomorphism. -/
theorem solvesFromTo_pathGraph_three_two :
    SolvesFromTo (SimpleGraph.pathGraph 3) (2 : Fin 3) (2 : Fin 3) := by
  let revIso : SimpleGraph.pathGraph 3 ≃g SimpleGraph.pathGraph 3 :=
    { toFun := fun i => ⟨2 - i.val, by omega⟩
      invFun := fun i => ⟨2 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by change 2 - (2 - i.val) = i.val; omega)
      right_inv := fun i => Fin.ext (by change 2 - (2 - i.val) = i.val; omega)
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj] }
  have h0 : revIso (0 : Fin 3) = 2 := Fin.ext rfl
  rw [← h0]
  exact solvesFromTo_pathGraph_three.iso revIso

/-! ## Four Local-Purge Grafting Operations -/

/-- Op1: attach a pendant `P₂` (`inl u - inr false - inr true`) to vertex `u` of `G`. -/
def attachP2 {V : Type*} (G : SimpleGraph V) (u : V) : SimpleGraph (V ⊕ Bool) where
  Adj
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr false => a = u
    | Sum.inr false, Sum.inl a => a = u
    | Sum.inr false, Sum.inr true => True
    | Sum.inr true, Sum.inr false => True
    | _, _ => False
  symm := ⟨by
    rintro (a | b₁) (c | b₂) hab
    · exact hab.symm
    · cases b₂ <;> exact hab
    · cases b₁ <;> exact hab
    · cases b₁ <;> cases b₂ <;> exact hab⟩
  loopless := ⟨by
    rintro (a | b) hloop
    · exact G.irrefl hloop
    · cases b <;> exact hloop⟩

/-- Canonical embedding `G ↪g attachP2 G u` via `Sum.inl`. -/
def attachP2Emb {V : Type*} (G : SimpleGraph V) (u : V) : G ↪g attachP2 G u where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
lemma attachP2Emb_apply {V : Type*} (G : SimpleGraph V) (u v : V) :
    attachP2Emb G u v = Sum.inl v := rfl

/-- Op1 local-purge lemma (2 jumps): if `SolvesFromTo G h t` and `G.Adj h u`, then
`attachP2 G u` solves `(inr false, inl t)`. -/
theorem SolvesFromTo.op1_attachP2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t u : V} (hs : SolvesFromTo G h t) (hadj : G.Adj h u) :
    SolvesFromTo (attachP2 G u) (Sum.inr false) (Sum.inl t) := by
  have hne : h ≠ u := hadj.ne
  let j₁ : Jump (attachP2 G u) :=
    { src := Sum.inl h
      mid := Sum.inl u
      dst := Sum.inr false
      adj₁ := hadj
      adj₂ := rfl
      ne_ends := by simp }
  let j₂ : Jump (attachP2 G u) :=
    { src := Sum.inr true
      mid := Sum.inr false
      dst := Sum.inl u
      adj₁ := trivial
      adj₂ := rfl
      ne_ends := by simp }
  let s₁ : Finset (V ⊕ Bool) := (Finset.univ.erase (Sum.inl h)).erase (Sum.inl u)
  refine hs.of_prefix (attachP2Emb G u) (pre := [j₁, j₂]) ?_
  refine ValidSeq.cons ?_ ?_
  · simp [Jump.Legal, j₁]
  · have hEq₁ : j₁.apply (Finset.univ.erase (Sum.inr false)) = s₁ := by
      ext x
      cases x with
      | inl _ => simp [Jump.mem_apply_iff, j₁, s₁]
      | inr b => cases b <;> simp [Jump.mem_apply_iff, j₁, s₁]
    rw [hEq₁]
    refine ValidSeq.cons ?_ ?_
    · simp [Jump.Legal, j₂, s₁]
    · have hEq₂ : j₂.apply s₁ = (Finset.univ.erase h).map (attachP2Emb G u).toEmbedding := by
        ext x
        cases x with
        | inl v =>
          by_cases hvu : v = u
          · subst hvu
            simp [Jump.mem_apply_iff, j₂, s₁, hne.symm]
          · simp [Jump.mem_apply_iff, j₂, s₁, hvu]
        | inr b =>
          cases b <;> simp [Jump.mem_apply_iff, j₂, s₁]
      rw [hEq₂]
      exact ValidSeq.nil _

/-- Op2: attach leaf `inr false` to `inl h` and leaf `inr true` to `inl u`. -/
def attachLeafPair {V : Type*} (G : SimpleGraph V) (h u : V) : SimpleGraph (V ⊕ Bool) where
  Adj
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr false => a = h
    | Sum.inr false, Sum.inl a => a = h
    | Sum.inl a, Sum.inr true => a = u
    | Sum.inr true, Sum.inl a => a = u
    | _, _ => False
  symm := ⟨by
    rintro (a | b₁) (c | b₂) hab
    · exact hab.symm
    · cases b₂ <;> exact hab
    · cases b₁ <;> exact hab
    · cases b₁ <;> cases b₂ <;> exact hab⟩
  loopless := ⟨by
    rintro (a | b) hloop
    · exact G.irrefl hloop
    · cases b <;> exact hloop⟩

/-- Canonical embedding `G ↪g attachLeafPair G h u` via `Sum.inl`. -/
def attachLeafPairEmb {V : Type*} (G : SimpleGraph V) (h u : V) :
    G ↪g attachLeafPair G h u where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
lemma attachLeafPairEmb_apply {V : Type*} (G : SimpleGraph V) (h u v : V) :
    attachLeafPairEmb G h u v = Sum.inl v := rfl

/-- Op2 local-purge lemma (2 jumps): if `SolvesFromTo G h t` and `G.Adj h u`, then
`attachLeafPair G h u` solves `(inl h, inl t)`. -/
theorem SolvesFromTo.op2_attachLeafPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t u : V} (hs : SolvesFromTo G h t) (hadj : G.Adj h u) :
    SolvesFromTo (attachLeafPair G h u) (Sum.inl h) (Sum.inl t) := by
  have hne : h ≠ u := hadj.ne
  let j₁ : Jump (attachLeafPair G h u) :=
    { src := Sum.inr true
      mid := Sum.inl u
      dst := Sum.inl h
      adj₁ := rfl
      adj₂ := hadj.symm
      ne_ends := by simp }
  let j₂ : Jump (attachLeafPair G h u) :=
    { src := Sum.inr false
      mid := Sum.inl h
      dst := Sum.inl u
      adj₁ := rfl
      adj₂ := hadj
      ne_ends := by simp }
  let s₁ : Finset (V ⊕ Bool) := (Finset.univ.erase (Sum.inr true)).erase (Sum.inl u)
  refine hs.of_prefix (attachLeafPairEmb G h u) (pre := [j₁, j₂]) ?_
  refine ValidSeq.cons ?_ ?_
  · simp [Jump.Legal, j₁, hne.symm]
  · have hEq₁ : j₁.apply (Finset.univ.erase (Sum.inl h)) = s₁ := by
      ext x
      cases x with
      | inl v =>
        by_cases hvh : v = h
        · subst hvh
          simp [Jump.mem_apply_iff, j₁, s₁, hne]
        · simp [Jump.mem_apply_iff, j₁, s₁, hvh]
      | inr b =>
        cases b <;> simp [Jump.mem_apply_iff, j₁, s₁]
    rw [hEq₁]
    refine ValidSeq.cons ?_ ?_
    · simp [Jump.Legal, j₂, s₁, hne]
    · have hEq₂ : j₂.apply s₁ =
          (Finset.univ.erase h).map (attachLeafPairEmb G h u).toEmbedding := by
        ext x
        cases x with
        | inl v =>
          by_cases hvu : v = u
          · subst hvu
            simp [Jump.mem_apply_iff, j₂, s₁, hne.symm]
          · simp [Jump.mem_apply_iff, j₂, s₁, hvu]
        | inr b =>
          cases b <;> simp [Jump.mem_apply_iff, j₂, s₁]
      rw [hEq₂]
      exact ValidSeq.nil _

/-- Op3: attach two disjoint pendant `P₂` branches to `h`:
`inl h - inr (false, false) - inr (false, true)` and
`inl h - inr (true, false) - inr (true, true)`. -/
def attachTwoP2 {V : Type*} (G : SimpleGraph V) (h : V) :
    SimpleGraph (V ⊕ (Bool × Bool)) where
  Adj
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr (_, false) => a = h
    | Sum.inr (_, false), Sum.inl a => a = h
    | Sum.inr (c₁, false), Sum.inr (c₂, true) => c₁ = c₂
    | Sum.inr (c₁, true), Sum.inr (c₂, false) => c₁ = c₂
    | _, _ => False
  symm := ⟨by
    rintro (a | ⟨c₁, d₁⟩) (b | ⟨c₂, d₂⟩) hab
    · exact hab.symm
    · cases d₂ <;> exact hab
    · cases d₁ <;> exact hab
    · cases d₁ <;> cases d₂ <;> first | exact hab | exact hab.symm⟩
  loopless := ⟨by
    rintro (a | ⟨_, d⟩) hloop
    · exact G.irrefl hloop
    · cases d <;> exact hloop⟩

/-- Canonical embedding `G ↪g attachTwoP2 G h` via `Sum.inl`. -/
def attachTwoP2Emb {V : Type*} (G : SimpleGraph V) (h : V) : G ↪g attachTwoP2 G h where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
lemma attachTwoP2Emb_apply {V : Type*} (G : SimpleGraph V) (h v : V) :
    attachTwoP2Emb G h v = Sum.inl v := rfl

/-- Op3 local-purge lemma (4 jumps): if `SolvesFromTo G h t` and `G.Adj h w`, then
`attachTwoP2 G h` solves `(inl h, inl t)`. -/
theorem SolvesFromTo.op3_attachTwoP2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t w : V} (hs : SolvesFromTo G h t) (hadj : G.Adj h w) :
    SolvesFromTo (attachTwoP2 G h) (Sum.inl h) (Sum.inl t) := by
  have hne : h ≠ w := hadj.ne
  let a₁ : V ⊕ (Bool × Bool) := Sum.inr (false, false)
  let a₂ : V ⊕ (Bool × Bool) := Sum.inr (false, true)
  let b₁ : V ⊕ (Bool × Bool) := Sum.inr (true, false)
  let b₂ : V ⊕ (Bool × Bool) := Sum.inr (true, true)
  let j₁ : Jump (attachTwoP2 G h) :=
    { src := a₂
      mid := a₁
      dst := Sum.inl h
      adj₁ := rfl
      adj₂ := rfl
      ne_ends := by simp [a₂] }
  let j₂ : Jump (attachTwoP2 G h) :=
    { src := Sum.inl w
      mid := Sum.inl h
      dst := a₁
      adj₁ := hadj.symm
      adj₂ := rfl
      ne_ends := by simp [a₁] }
  let j₃ : Jump (attachTwoP2 G h) :=
    { src := b₂
      mid := b₁
      dst := Sum.inl h
      adj₁ := rfl
      adj₂ := rfl
      ne_ends := by simp [b₂] }
  let j₄ : Jump (attachTwoP2 G h) :=
    { src := a₁
      mid := Sum.inl h
      dst := Sum.inl w
      adj₁ := rfl
      adj₂ := hadj
      ne_ends := by simp [a₁] }
  let s₁ : Finset (V ⊕ (Bool × Bool)) := (Finset.univ.erase a₂).erase a₁
  let s₂ : Finset (V ⊕ (Bool × Bool)) := ((Finset.univ.erase a₂).erase (Sum.inl w)).erase (Sum.inl h)
  let s₃ : Finset (V ⊕ (Bool × Bool)) :=
    (((Finset.univ.erase a₂).erase (Sum.inl w)).erase b₂).erase b₁
  refine hs.of_prefix (attachTwoP2Emb G h) (pre := [j₁, j₂, j₃, j₄]) ?_
  refine ValidSeq.cons ?_ ?_
  · simp [Jump.Legal, j₁, a₁, a₂]
  · have hEq₁ : j₁.apply (Finset.univ.erase (Sum.inl h)) = s₁ := by
      ext x
      cases x with
      | inl v =>
        by_cases hvh : v = h
        · subst hvh
          simp [Jump.mem_apply_iff, j₁, s₁, a₁, a₂]
        · simp [Jump.mem_apply_iff, j₁, s₁, a₁, a₂, hvh]
      | inr p =>
        rcases p with ⟨c, d⟩
        cases c <;> cases d <;> simp [Jump.mem_apply_iff, j₁, s₁, a₁, a₂]
    rw [hEq₁]
    refine ValidSeq.cons ?_ ?_
    · simp [Jump.Legal, j₂, s₁, a₁, a₂]
    · have hEq₂ : j₂.apply s₁ = s₂ := by
        ext x
        cases x with
        | inl _ => simp [Jump.mem_apply_iff, j₂, s₁, s₂, a₁, a₂]
        | inr p =>
          rcases p with ⟨c, d⟩
          cases c <;> cases d <;> simp [Jump.mem_apply_iff, j₂, s₁, s₂, a₁, a₂]
      rw [hEq₂]
      refine ValidSeq.cons ?_ ?_
      · simp [Jump.Legal, j₃, s₂, a₂, b₁, b₂]
      · have hEq₃ : j₃.apply s₂ = s₃ := by
          ext x
          cases x with
          | inl v =>
            by_cases hvh : v = h
            · subst hvh
              simp [Jump.mem_apply_iff, j₃, s₂, s₃, a₂, b₁, b₂, hne]
            · simp [Jump.mem_apply_iff, j₃, s₂, s₃, a₂, b₁, b₂, hvh]
          | inr p =>
            rcases p with ⟨c, d⟩
            cases c <;> cases d <;> simp [Jump.mem_apply_iff, j₃, s₂, s₃, a₂, b₁, b₂]
        rw [hEq₃]
        refine ValidSeq.cons ?_ ?_
        · simp [Jump.Legal, j₄, s₃, a₁, a₂, b₁, b₂, hne]
        · have hEq₄ : j₄.apply s₃ =
              (Finset.univ.erase h).map (attachTwoP2Emb G h).toEmbedding := by
            ext x
            cases x with
            | inl v =>
              by_cases hvw : v = w
              · subst hvw
                simp [Jump.mem_apply_iff, j₄, s₃, a₁, a₂, b₁, b₂, hne.symm]
              · simp [Jump.mem_apply_iff, j₄, s₃, a₁, a₂, b₁, b₂, hvw]
            | inr p =>
              rcases p with ⟨c, d⟩
              cases c <;> cases d <;>
                simp [Jump.mem_apply_iff, j₄, s₃, a₁, a₂, b₁, b₂]
          rw [hEq₄]
          exact ValidSeq.nil _

/-- Op4: attach a leaf `inr none` to `inl u` and a pendant `P₂`
`inl w - inr (some false) - inr (some true)` to `inl w`. -/
def attachLeafAndP2 {V : Type*} (G : SimpleGraph V) (u w : V) :
    SimpleGraph (V ⊕ Option Bool) where
  Adj
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr none => a = u
    | Sum.inr none, Sum.inl a => a = u
    | Sum.inl a, Sum.inr (some false) => a = w
    | Sum.inr (some false), Sum.inl a => a = w
    | Sum.inr (some false), Sum.inr (some true) => True
    | Sum.inr (some true), Sum.inr (some false) => True
    | _, _ => False
  symm := ⟨by
    rintro (a | o₁) (b | o₂) hab
    · exact hab.symm
    · rcases o₂ with _ | b₂
      · exact hab
      · cases b₂ <;> exact hab
    · rcases o₁ with _ | b₁
      · exact hab
      · cases b₁ <;> exact hab
    · rcases o₁ with _ | b₁ <;> rcases o₂ with _ | b₂
      · exact hab
      · cases b₂ <;> exact hab
      · cases b₁ <;> exact hab
      · cases b₁ <;> cases b₂ <;> exact hab⟩
  loopless := ⟨by
    rintro (a | o) hloop
    · exact G.irrefl hloop
    · rcases o with _ | b
      · exact hloop
      · cases b <;> exact hloop⟩

/-- Canonical embedding `G ↪g attachLeafAndP2 G u w` via `Sum.inl`. -/
def attachLeafAndP2Emb {V : Type*} (G : SimpleGraph V) (u w : V) :
    G ↪g attachLeafAndP2 G u w where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
lemma attachLeafAndP2Emb_apply {V : Type*} (G : SimpleGraph V) (u w v : V) :
    attachLeafAndP2Emb G u w v = Sum.inl v := rfl

/-- Op4 local-purge lemma (3 jumps): if `SolvesFromTo G h t`, `G.Adj h u`, `G.Adj h w`,
and `u ≠ w`, then `attachLeafAndP2 G u w` solves `(inl h, inl t)`. -/
theorem SolvesFromTo.op4_attachLeafAndP2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t u w : V}
    (hs : SolvesFromTo G h t) (hu : G.Adj h u) (hw : G.Adj h w) (huw : u ≠ w) :
    SolvesFromTo (attachLeafAndP2 G u w) (Sum.inl h) (Sum.inl t) := by
  have hhu : h ≠ u := hu.ne
  have hhw : h ≠ w := hw.ne
  let vx : V ⊕ Option Bool := Sum.inr none
  let va : V ⊕ Option Bool := Sum.inr (some false)
  let vb : V ⊕ Option Bool := Sum.inr (some true)
  let j₁ : Jump (attachLeafAndP2 G u w) :=
    { src := vx
      mid := Sum.inl u
      dst := Sum.inl h
      adj₁ := rfl
      adj₂ := hu.symm
      ne_ends := by simp [vx] }
  let j₂ : Jump (attachLeafAndP2 G u w) :=
    { src := Sum.inl w
      mid := Sum.inl h
      dst := Sum.inl u
      adj₁ := hw.symm
      adj₂ := hu
      ne_ends := by simp [huw.symm] }
  let j₃ : Jump (attachLeafAndP2 G u w) :=
    { src := vb
      mid := va
      dst := Sum.inl w
      adj₁ := trivial
      adj₂ := rfl
      ne_ends := by simp [vb] }
  let s₁ : Finset (V ⊕ Option Bool) := (Finset.univ.erase vx).erase (Sum.inl u)
  let s₂ : Finset (V ⊕ Option Bool) := ((Finset.univ.erase vx).erase (Sum.inl w)).erase (Sum.inl h)
  refine hs.of_prefix (attachLeafAndP2Emb G u w) (pre := [j₁, j₂, j₃]) ?_
  refine ValidSeq.cons ?_ ?_
  · simp [Jump.Legal, j₁, vx, hhu.symm]
  · have hEq₁ : j₁.apply (Finset.univ.erase (Sum.inl h)) = s₁ := by
      ext x
      cases x with
      | inl v =>
        by_cases hvh : v = h
        · subst hvh
          simp [Jump.mem_apply_iff, j₁, s₁, vx, hhu]
        · simp [Jump.mem_apply_iff, j₁, s₁, vx, hvh]
      | inr o =>
        rcases o with _ | b
        · simp [Jump.mem_apply_iff, j₁, s₁, vx]
        · cases b <;> simp [Jump.mem_apply_iff, j₁, s₁, vx]
    rw [hEq₁]
    refine ValidSeq.cons ?_ ?_
    · simp [Jump.Legal, j₂, s₁, vx, hhu, huw.symm]
    · have hEq₂ : j₂.apply s₁ = s₂ := by
        ext x
        cases x with
        | inl v =>
          by_cases hvu : v = u
          · subst hvu
            simp [Jump.mem_apply_iff, j₂, s₁, s₂, vx, hhu.symm, huw]
          · simp [Jump.mem_apply_iff, j₂, s₁, s₂, vx, hvu]
        | inr o =>
          rcases o with _ | b
          · simp [Jump.mem_apply_iff, j₂, s₁, s₂, vx]
          · cases b <;> simp [Jump.mem_apply_iff, j₂, s₁, s₂, vx]
      rw [hEq₂]
      refine ValidSeq.cons ?_ ?_
      · simp [Jump.Legal, j₃, s₂, vx, va, vb]
      · have hEq₃ : j₃.apply s₂ =
            (Finset.univ.erase h).map (attachLeafAndP2Emb G u w).toEmbedding := by
          ext x
          cases x with
          | inl v =>
            by_cases hvw : v = w
            · subst hvw
              simp [Jump.mem_apply_iff, j₃, s₂, vx, va, vb, hhw.symm]
            · simp [Jump.mem_apply_iff, j₃, s₂, vx, va, vb, hvw]
          | inr o =>
            rcases o with _ | b
            · simp [Jump.mem_apply_iff, j₃, s₂, vx, va, vb]
            · cases b <;> simp [Jump.mem_apply_iff, j₃, s₂, vx, va, vb]
        rw [hEq₃]
        exact ValidSeq.nil _

/-! ## Tree Preservation Helpers -/

private lemma not_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hiso : ∀ w, ¬ G.Adj v w) : ¬ G.Reachable u v := by
  intro hreach
  obtain ⟨q⟩ := hreach.symm
  cases q with
  | nil => exact hne rfl
  | cons hadj _ => exact hiso _ hadj

private def inlEmb (V α : Type*) : V ↪ V ⊕ α :=
  ⟨Sum.inl, Sum.inl_injective⟩

private lemma inlEmb_apply {V α : Type*} (v : V) : inlEmb V α v = Sum.inl v := rfl

private def mapInlHom {V α : Type*} (G : SimpleGraph V) :
    G →g G.map (inlEmb V α) where
  toFun := Sum.inl
  map_rel' h := (map_adj_apply (f := inlEmb V α)).mpr h

private def liftMapInlWalk {V α : Type*} {G : SimpleGraph V} :
    ∀ {x y : V ⊕ α}, (G.map (inlEmb V α)).Walk x y →
      ∀ {a b : V}, x = Sum.inl a → y = Sum.inl b → G.Walk a b
  | _, _, .nil, _, _, rfl, hb => by
    cases hb
    exact .nil
  | _, _, .cons (v := Sum.inl _) hadj rest, _, _, rfl, hb =>
    .cons ((map_adj_apply (f := inlEmb V α)).mp hadj) (liftMapInlWalk rest rfl hb)
  | _, _, .cons (v := Sum.inr _) hadj _, _, _, _, _ =>
    False.elim (by simp [inlEmb_apply] at hadj)

private lemma liftMapInlWalk_map {V α : Type*} {G : SimpleGraph V} :
    ∀ {x y : V ⊕ α} (p : (G.map (inlEmb V α)).Walk x y)
      {a b : V} (ha : x = Sum.inl a) (hb : y = Sum.inl b),
      (liftMapInlWalk p ha hb).map (mapInlHom G) = p.copy ha hb
  | _, _, .nil, _, _, rfl, hb => by
    cases hb
    rfl
  | _, _, .cons (v := Sum.inl _) hadj rest, _, _, rfl, rfl =>
    congrArg (Walk.cons hadj) (liftMapInlWalk_map rest rfl rfl)
  | _, _, .cons (v := Sum.inr _) hadj _, _, _, _, _ =>
    False.elim (by simp [inlEmb_apply] at hadj)

private lemma isAcyclic_map_inl {V α : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    (G.map (inlEmb V α)).IsAcyclic := by
  intro x c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons hadj rest =>
    cases x with
    | inr _ => simp [inlEmb_apply] at hadj
    | inl a =>
      let q : G.Walk a a := liftMapInlWalk (Walk.cons hadj rest) rfl rfl
      have hmap : q.map (mapInlHom G) = Walk.cons hadj rest :=
        liftMapInlWalk_map (Walk.cons hadj rest) rfl rfl
      rw [← hmap] at hc
      exact hG q hc.of_map

private lemma attachP2_eq_sup {V : Type*} (G : SimpleGraph V) (u : V) :
    attachP2 G u =
      (G.map (inlEmb V Bool) ⊔ edge (Sum.inl u) (Sum.inr false)) ⊔
        edge (Sum.inr false) (Sum.inr true) := by
  ext x y
  cases x with
  | inl _ =>
    cases y with
    | inl _ => simp [attachP2, inlEmb_apply, edge_adj]
    | inr b => cases b <;> simp [attachP2, inlEmb_apply, edge_adj]
  | inr a =>
    cases y with
    | inl _ => cases a <;> simp [attachP2, inlEmb_apply, edge_adj]
    | inr b => cases a <;> cases b <;> simp [attachP2, inlEmb_apply, edge_adj]

private lemma attachLeafPair_eq_sup {V : Type*} (G : SimpleGraph V) (h u : V) :
    attachLeafPair G h u =
      (G.map (inlEmb V Bool) ⊔ edge (Sum.inl h) (Sum.inr false)) ⊔
        edge (Sum.inl u) (Sum.inr true) := by
  ext x y
  cases x with
  | inl _ =>
    cases y with
    | inl _ => simp [attachLeafPair, inlEmb_apply, edge_adj]
    | inr b => cases b <;> simp [attachLeafPair, inlEmb_apply, edge_adj]
  | inr a =>
    cases y with
    | inl _ => cases a <;> simp [attachLeafPair, inlEmb_apply, edge_adj]
    | inr b => cases a <;> cases b <;> simp [attachLeafPair, inlEmb_apply, edge_adj]

private lemma attachTwoP2_eq_sup {V : Type*} (G : SimpleGraph V) (h : V) :
    attachTwoP2 G h =
      (((G.map (inlEmb V (Bool × Bool)) ⊔ edge (Sum.inl h) (Sum.inr (false, false))) ⊔
        edge (Sum.inr (false, false)) (Sum.inr (false, true))) ⊔
        edge (Sum.inl h) (Sum.inr (true, false))) ⊔
        edge (Sum.inr (true, false)) (Sum.inr (true, true)) := by
  ext x y
  cases x with
  | inl _ =>
    cases y with
    | inl _ => simp [attachTwoP2, inlEmb_apply, edge_adj]
    | inr p =>
      rcases p with ⟨c, d⟩
      cases c <;> cases d <;> simp [attachTwoP2, inlEmb_apply, edge_adj]
  | inr p =>
    cases y with
    | inl _ =>
      rcases p with ⟨c, d⟩
      cases c <;> cases d <;> simp [attachTwoP2, inlEmb_apply, edge_adj]
    | inr q =>
      rcases p with ⟨c₁, d₁⟩
      rcases q with ⟨c₂, d₂⟩
      cases c₁ <;> cases d₁ <;> cases c₂ <;> cases d₂ <;>
        simp [attachTwoP2, inlEmb_apply, edge_adj]

private lemma attachLeafAndP2_eq_sup {V : Type*} (G : SimpleGraph V) (u w : V) :
    attachLeafAndP2 G u w =
      ((G.map (inlEmb V (Option Bool)) ⊔ edge (Sum.inl u) (Sum.inr none)) ⊔
        edge (Sum.inl w) (Sum.inr (some false))) ⊔
        edge (Sum.inr (some false)) (Sum.inr (some true)) := by
  ext x y
  cases x with
  | inl _ =>
    cases y with
    | inl _ => simp [attachLeafAndP2, inlEmb_apply, edge_adj]
    | inr o =>
      rcases o with _ | b
      · simp [attachLeafAndP2, inlEmb_apply, edge_adj]
      · cases b <;> simp [attachLeafAndP2, inlEmb_apply, edge_adj]
  | inr o =>
    cases y with
    | inl _ =>
      rcases o with _ | a
      · simp [attachLeafAndP2, inlEmb_apply, edge_adj]
      · cases a <;> simp [attachLeafAndP2, inlEmb_apply, edge_adj]
    | inr o' =>
      rcases o with _ | a <;> rcases o' with _ | b
      · simp [attachLeafAndP2]
      · cases b <;> simp [attachLeafAndP2, inlEmb_apply, edge_adj]
      · cases a <;> simp [attachLeafAndP2, inlEmb_apply, edge_adj]
      · cases a <;> cases b <;> simp [attachLeafAndP2, inlEmb_apply, edge_adj]

theorem attachP2_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (u : V) :
    (attachP2 G u).IsTree := by
  have hreach : ∀ z, (attachP2 G u).Reachable (Sum.inl u) z := by
    have hreach_inl : ∀ v : V, (attachP2 G u).Reachable (Sum.inl u) (Sum.inl v) := fun v =>
      (hT.connected.preconnected u v).map (attachP2Emb G u).toHom
    intro z
    cases z with
    | inl v => exact hreach_inl v
    | inr b =>
      cases b
      · exact Adj.reachable (show (attachP2 G u).Adj (Sum.inl u) (Sum.inr false) from rfl)
      · exact (Adj.reachable (show (attachP2 G u).Adj (Sum.inl u) (Sum.inr false) from rfl)).trans
          (Adj.reachable (show (attachP2 G u).Adj (Sum.inr false) (Sum.inr true) from trivial))
  refine ⟨{ preconnected := fun x y => (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl u⟩ }, ?_⟩
  rw [attachP2_eq_sup]
  have h0 : (G.map (inlEmb V Bool)).IsAcyclic := isAcyclic_map_inl hT.isAcyclic
  have h1 : (G.map (inlEmb V Bool) ⊔ edge (Sum.inl u) (Sum.inr false)).IsAcyclic :=
    h0.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
      simp [inlEmb_apply] at hz
  exact h1.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
    simp [inlEmb_apply, edge_adj] at hz

theorem attachLeafPair_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (h u : V) :
    (attachLeafPair G h u).IsTree := by
  have hreach : ∀ z, (attachLeafPair G h u).Reachable (Sum.inl h) z := by
    have hreach_inl : ∀ v : V, (attachLeafPair G h u).Reachable (Sum.inl h) (Sum.inl v) := fun v =>
      (hT.connected.preconnected h v).map (attachLeafPairEmb G h u).toHom
    intro z
    cases z with
    | inl v => exact hreach_inl v
    | inr b =>
      cases b
      · exact Adj.reachable (show (attachLeafPair G h u).Adj (Sum.inl h) (Sum.inr false) from rfl)
      · exact (hreach_inl u).trans
          (Adj.reachable (show (attachLeafPair G h u).Adj (Sum.inl u) (Sum.inr true) from rfl))
  refine ⟨{ preconnected := fun x y => (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl h⟩ }, ?_⟩
  rw [attachLeafPair_eq_sup]
  have h0 : (G.map (inlEmb V Bool)).IsAcyclic := isAcyclic_map_inl hT.isAcyclic
  have h1 : (G.map (inlEmb V Bool) ⊔ edge (Sum.inl h) (Sum.inr false)).IsAcyclic :=
    h0.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
      simp [inlEmb_apply] at hz
  exact h1.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
    simp [inlEmb_apply, edge_adj] at hz

theorem attachTwoP2_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (h : V) :
    (attachTwoP2 G h).IsTree := by
  have hreach : ∀ z, (attachTwoP2 G h).Reachable (Sum.inl h) z := by
    have hreach_inl : ∀ v : V, (attachTwoP2 G h).Reachable (Sum.inl h) (Sum.inl v) := fun v =>
      (hT.connected.preconnected h v).map (attachTwoP2Emb G h).toHom
    intro z
    cases z with
    | inl v => exact hreach_inl v
    | inr p =>
      rcases p with ⟨c, d⟩
      cases c <;> cases d
      · exact Adj.reachable (show (attachTwoP2 G h).Adj (Sum.inl h) (Sum.inr (false, false)) from rfl)
      · exact (Adj.reachable (show (attachTwoP2 G h).Adj (Sum.inl h) (Sum.inr (false, false)) from rfl)).trans
          (Adj.reachable (show (attachTwoP2 G h).Adj (Sum.inr (false, false)) (Sum.inr (false, true)) from rfl))
      · exact Adj.reachable (show (attachTwoP2 G h).Adj (Sum.inl h) (Sum.inr (true, false)) from rfl)
      · exact (Adj.reachable (show (attachTwoP2 G h).Adj (Sum.inl h) (Sum.inr (true, false)) from rfl)).trans
          (Adj.reachable (show (attachTwoP2 G h).Adj (Sum.inr (true, false)) (Sum.inr (true, true)) from rfl))
  refine ⟨{ preconnected := fun x y => (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl h⟩ }, ?_⟩
  rw [attachTwoP2_eq_sup]
  have h0 : (G.map (inlEmb V (Bool × Bool))).IsAcyclic := isAcyclic_map_inl hT.isAcyclic
  have h1 : (G.map (inlEmb V (Bool × Bool)) ⊔ edge (Sum.inl h) (Sum.inr (false, false))).IsAcyclic :=
    h0.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
      simp [inlEmb_apply] at hz
  have h2 :
      ((G.map (inlEmb V (Bool × Bool)) ⊔ edge (Sum.inl h) (Sum.inr (false, false))) ⊔
        edge (Sum.inr (false, false)) (Sum.inr (false, true))).IsAcyclic :=
    h1.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
      simp [inlEmb_apply, edge_adj] at hz
  have h3 :
      (((G.map (inlEmb V (Bool × Bool)) ⊔ edge (Sum.inl h) (Sum.inr (false, false))) ⊔
        edge (Sum.inr (false, false)) (Sum.inr (false, true))) ⊔
        edge (Sum.inl h) (Sum.inr (true, false))).IsAcyclic :=
    h2.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
      simp [inlEmb_apply, edge_adj] at hz
  exact h3.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
    simp [inlEmb_apply, edge_adj] at hz

theorem attachLeafAndP2_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (u w : V) :
    (attachLeafAndP2 G u w).IsTree := by
  have hreach : ∀ z, (attachLeafAndP2 G u w).Reachable (Sum.inl u) z := by
    have hreach_inl : ∀ v : V, (attachLeafAndP2 G u w).Reachable (Sum.inl u) (Sum.inl v) := fun v =>
      (hT.connected.preconnected u v).map (attachLeafAndP2Emb G u w).toHom
    intro z
    cases z with
    | inl v => exact hreach_inl v
    | inr o =>
      rcases o with _ | b
      · exact Adj.reachable (show (attachLeafAndP2 G u w).Adj (Sum.inl u) (Sum.inr none) from rfl)
      · cases b
        · exact (hreach_inl w).trans
            (Adj.reachable (show (attachLeafAndP2 G u w).Adj (Sum.inl w) (Sum.inr (some false)) from rfl))
        · exact ((hreach_inl w).trans
            (Adj.reachable (show (attachLeafAndP2 G u w).Adj (Sum.inl w) (Sum.inr (some false)) from rfl))).trans
            (Adj.reachable (show (attachLeafAndP2 G u w).Adj (Sum.inr (some false)) (Sum.inr (some true)) from trivial))
  refine ⟨{ preconnected := fun x y => (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl u⟩ }, ?_⟩
  rw [attachLeafAndP2_eq_sup]
  have h0 : (G.map (inlEmb V (Option Bool))).IsAcyclic := isAcyclic_map_inl hT.isAcyclic
  have h1 : (G.map (inlEmb V (Option Bool)) ⊔ edge (Sum.inl u) (Sum.inr none)).IsAcyclic :=
    h0.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
      simp [inlEmb_apply] at hz
  have h2 :
      ((G.map (inlEmb V (Option Bool)) ⊔ edge (Sum.inl u) (Sum.inr none)) ⊔
        edge (Sum.inl w) (Sum.inr (some false))).IsAcyclic :=
    h1.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
      simp [inlEmb_apply, edge_adj] at hz
  exact h2.sup_edge_of_not_reachable <| not_reachable_of_isolated (by simp) fun _ hz => by
    simp [inlEmb_apply, edge_adj] at hz

/-! ## Inductive Closure and Main Theorems -/

/-- The inductive closure of `{P₂, P₃}` under reversibility, isomorphism, and the four
local-purge grafting operations (Op1–Op4). -/
inductive LocalPurgeDerivable :
    {V : Type} → [Fintype V] → [DecidableEq V] → SimpleGraph V → V → V → Prop
  | baseP2 : LocalPurgeDerivable (SimpleGraph.pathGraph 2) (0 : Fin 2) (1 : Fin 2)
  | baseP3 : LocalPurgeDerivable (SimpleGraph.pathGraph 3) (0 : Fin 3) (0 : Fin 3)
  | rev {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h t : V} :
      LocalPurgeDerivable G h t → LocalPurgeDerivable G t h
  | iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      {G : SimpleGraph V} {H : SimpleGraph W} {h t : V} (e : G ≃g H) :
      LocalPurgeDerivable G h t → LocalPurgeDerivable H (e h) (e t)
  | op1 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h t u : V} :
      LocalPurgeDerivable G h t → G.Adj h u →
      LocalPurgeDerivable (attachP2 G u) (Sum.inr false) (Sum.inl t)
  | op2 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h t u : V} :
      LocalPurgeDerivable G h t → G.Adj h u →
      LocalPurgeDerivable (attachLeafPair G h u) (Sum.inl h) (Sum.inl t)
  | op3 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h t : V} :
      LocalPurgeDerivable G h t →
      LocalPurgeDerivable (attachTwoP2 G h) (Sum.inl h) (Sum.inl t)
  | op4 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h t u w : V} :
      LocalPurgeDerivable G h t → G.Adj h u → G.Adj h w → u ≠ w →
      LocalPurgeDerivable (attachLeafAndP2 G u w) (Sum.inl h) (Sum.inl t)

/-- Structural invariant: every graph in `LocalPurgeDerivable` has no isolated vertices. -/
theorem localPurgeDerivable_exists_adj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hder : LocalPurgeDerivable G h t) :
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
  | @op1 _ _ _ _ _ _ u _ _ ih =>
    rintro (v | b)
    · obtain ⟨w, hw⟩ := ih v
      exact ⟨Sum.inl w, hw⟩
    · cases b
      · exact ⟨Sum.inl u, rfl⟩
      · exact ⟨Sum.inr false, trivial⟩
  | @op2 _ _ _ _ h₀ _ u _ _ ih =>
    rintro (v | b)
    · obtain ⟨w, hw⟩ := ih v
      exact ⟨Sum.inl w, hw⟩
    · cases b
      · exact ⟨Sum.inl h₀, rfl⟩
      · exact ⟨Sum.inl u, rfl⟩
  | @op3 _ _ _ _ h₀ _ _ ih =>
    rintro (v | ⟨c, d⟩)
    · obtain ⟨w, hw⟩ := ih v
      exact ⟨Sum.inl w, hw⟩
    · cases d
      · exact ⟨Sum.inl h₀, rfl⟩
      · exact ⟨Sum.inr (c, false), rfl⟩
  | @op4 _ _ _ _ _ _ u w _ _ _ _ ih =>
    rintro (v | o)
    · obtain ⟨w', hw'⟩ := ih v
      exact ⟨Sum.inl w', hw'⟩
    · rcases o with _ | b
      · exact ⟨Sum.inl u, rfl⟩
      · cases b
        · exact ⟨Sum.inl w, rfl⟩
        · exact ⟨Sum.inr (some false), trivial⟩

/-- Every graph in `LocalPurgeDerivable` is a tree. -/
theorem localPurgeDerivable_isTree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hder : LocalPurgeDerivable G h t) :
    G.IsTree := by
  induction hder with
  | baseP2 => exact SimpleGraph.isTree_pathGraph.mpr (by decide)
  | baseP3 => exact SimpleGraph.isTree_pathGraph.mpr (by decide)
  | rev _ ih => exact ih
  | iso e _ ih => exact (e.isTree_iff).mp ih
  | op1 _ _ ih => exact attachP2_isTree ih _
  | op2 _ _ ih => exact attachLeafPair_isTree ih _ _
  | op3 _ ih => exact attachTwoP2_isTree ih _
  | op4 _ _ _ _ ih => exact attachLeafAndP2_isTree ih _ _

/-- Main soundness theorem: every derivable `(G, h, t)` is peg-solitaire solvable from `h` to `t`. -/
theorem localPurgeDerivable_solvesFromTo {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hder : LocalPurgeDerivable G h t) :
    SolvesFromTo G h t := by
  induction hder with
  | baseP2 => exact solvesFromTo_pathGraph_two
  | baseP3 => exact solvesFromTo_pathGraph_three
  | rev _ ih => exact ih.symm
  | iso e _ ih => exact ih.iso e
  | op1 _ hadj ih => exact ih.op1_attachP2 hadj
  | op2 _ hadj ih => exact ih.op2_attachLeafPair hadj
  | @op3 _ _ _ _ h₀ _ hder' ih =>
    obtain ⟨w, hw⟩ := localPurgeDerivable_exists_adj hder' h₀
    exact ih.op3_attachTwoP2 hw
  | op4 _ hu hw huw ih => exact ih.op4_attachLeafAndP2 hu hw huw

/-- Every graph in `LocalPurgeDerivable` is peg-solitaire solvable. -/
theorem localPurgeDerivable_isSolvable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h t : V} (hder : LocalPurgeDerivable G h t) :
    IsSolvable G :=
  (localPurgeDerivable_solvesFromTo hder).isSolvable

end LocalPurgeClosure

end
