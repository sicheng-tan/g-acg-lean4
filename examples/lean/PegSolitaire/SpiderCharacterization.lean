/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Frontier.PegSolitaire.BipartiteLeafBound

/-!
# Exact Peg Solitaire Characterization for Spiders `S(2^a, 1^b)` and `S(3, 2^a, 1^b)`

This module establishes the sharp parity-modulated characterization of peg solitaire solvability
for the two infinite spider families:

* `Frontier.PegSolitaire.spider21_isSolvable_iff`: for `a ≥ 2` and `a + b ≥ 3`,
  `IsSolvable (spider21Graph a b) ↔ b ≤ a + a % 2`.
* `Frontier.PegSolitaire.spider321_isSolvable_iff`: for `a ≥ 1` and `a + b ≥ 2`,
  `IsSolvable (spider321Graph a b) ↔ b ≤ a + a % 2`.

To achieve this, we build a reusable structural reduction and parity-pagoda engine extending
`Frontier.PegSolitaire.BipartiteLeafBound`:

* Subgraph lifting via `SimpleGraph.Embedding`: `ValidSeq.append`, `ValidSeq.map`,
  `SolvesFromSet.of_prefix`, `SolvesFrom.of_prefix`.
* Graph-agnostic local purge gadgets: `validSeq_purge_two_leg2` (4 jumps) and
  `validSeq_purge_two_leg2_two_leg1` (6 jumps).
* Mod-2 pagoda invariance `ValidSeq.potential_mod_two_eq` and the sharpened bipartite
  leaf bound `bipartite_leaf_card_add_endpoints_and_nonleaf_src_le`.
-/

@[expose] public section

namespace Frontier.PegSolitaire

/-! ### Reusable Peg Solitaire Reduction Engine -/

section ReductionEngine

/-- A graph `G` is solvable from a specific starting peg configuration `P`. -/
def SolvesFromSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∃ (f : V) (js : List (Jump G)), ValidSeq G js P {f}

/-- A finite graph `G` is solvable from initial hole `h`. -/
def SolvesFrom {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (h : V) : Prop :=
  SolvesFromSet G (Finset.univ.erase h)

lemma SolvesFrom.isSolvable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {h : V}
    (hs : SolvesFrom G h) : IsSolvable G := by
  rcases hs with ⟨f, js, hseq⟩
  exact ⟨h, f, js, hseq⟩

/-- Concatenation of two valid jump sequences. -/
lemma ValidSeq.append {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {js₁ js₂ : List (Jump G)} {P Q R : Finset V}
    (h₁ : ValidSeq G js₁ P Q) (h₂ : ValidSeq G js₂ Q R) :
    ValidSeq G (js₁ ++ js₂) P R := by
  induction h₁ with
  | nil => exact h₂
  | cons hleg _ ih => exact ValidSeq.cons hleg (ih h₂)

/-- Transport a jump along a graph embedding `H ↪g G`. -/
def Jump.map {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (emb : H ↪g G) (j : Jump H) : Jump G where
  x := emb j.x
  y := emb j.y
  z := emb j.z
  adj_xy := emb.map_rel_iff.mpr j.adj_xy
  adj_yz := emb.map_rel_iff.mpr j.adj_yz
  ne_xz := fun h => j.ne_xz (emb.injective h)

lemma Jump.Legal.map {V W : Type*} [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (emb : H ↪g G)
    {j : Jump H} {P : Finset V} (hleg : j.Legal P) :
    (j.map emb).Legal (P.map emb.toEmbedding) := by
  rcases hleg with ⟨hx, hy, hz⟩
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.mem_map.mpr ⟨j.x, hx, rfl⟩
  · exact Finset.mem_map.mpr ⟨j.y, hy, rfl⟩
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨u, hu, heq⟩
    have : u = j.z := emb.injective heq
    subst this
    exact hz hu

lemma Jump.apply_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (emb : H ↪g G)
    (j : Jump H) (P : Finset V) :
    (j.map emb).apply (P.map emb.toEmbedding) = (j.apply P).map emb.toEmbedding := by
  ext w
  simp only [Jump.apply, Jump.map, Finset.mem_insert, Finset.mem_erase, Finset.mem_map,
    RelEmbedding.coe_toEmbedding]
  constructor
  · rintro (rfl | ⟨hwy, hwx, u, hu, rfl⟩)
    · exact ⟨j.z, Or.inl rfl, rfl⟩
    · refine ⟨u, Or.inr ⟨?_, ?_, hu⟩, rfl⟩
      · intro h; exact hwy (congrArg emb h)
      · intro h; exact hwx (congrArg emb h)
  · rintro ⟨u, (rfl | ⟨huy, hux, hu⟩), rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_, u, hu, rfl⟩
      · intro h; exact huy (emb.injective h)
      · intro h; exact hux (emb.injective h)

/-- Transport a valid jump sequence along a graph embedding `H ↪g G`. -/
lemma ValidSeq.map {V W : Type*} [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (emb : H ↪g G)
    {js : List (Jump H)} {P Q : Finset V} (h : ValidSeq H js P Q) :
    ValidSeq G (js.map (Jump.map emb)) (P.map emb.toEmbedding) (Q.map emb.toEmbedding) := by
  induction h with
  | nil => exact ValidSeq.nil _
  | cons hleg _ ih =>
    refine ValidSeq.cons (hleg.map emb) ?_
    rw [Jump.apply_map]
    exact ih

/-- Prefix reduction for `SolvesFromSet` along a graph embedding `H ↪g G`. -/
lemma SolvesFromSet.of_prefix {V W : Type*} [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (emb : H ↪g G)
    {P_G : Finset W} {P_H : Finset V} {js₀ : List (Jump G)}
    (hpre : ValidSeq G js₀ P_G (P_H.map emb.toEmbedding))
    (hsol : SolvesFromSet H P_H) : SolvesFromSet G P_G := by
  rcases hsol with ⟨f, js, hseq⟩
  refine ⟨emb f, js₀ ++ js.map (Jump.map emb), ?_⟩
  have hmapped := hseq.map emb
  rw [Finset.map_singleton] at hmapped
  exact hpre.append hmapped

/-- Prefix reduction for `SolvesFrom` along a graph embedding `H ↪g G`. -/
lemma SolvesFrom.of_prefix {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph V} {G : SimpleGraph W} (emb : H ↪g G)
    {hG : W} {hH : V} {js₀ : List (Jump G)}
    (hpre : ValidSeq G js₀ (Finset.univ.erase hG) ((Finset.univ.erase hH).map emb.toEmbedding))
    (hsol : SolvesFrom H hH) : SolvesFrom G hG :=
  SolvesFromSet.of_prefix emb hpre hsol

/-! ### Boolean State Checker for Finite Base Cases (Zero `native_decide`) -/

/-- Execute one jump on a boolean vertex-occupancy function. -/
def stepBool {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (j : Jump G) (s : V → Bool) : V → Bool :=
  fun v => if v = j.z then true else if v = j.y then false else if v = j.x then false else s v

/-- Executable kernel-reducible checker for a jump sequence ending in `{f}`. -/
def checkSeqBool {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (allV : List V) (f : V) : List (Jump G) → (V → Bool) → Bool
  | [], s => allV.all (fun v => s v == decide (v = f))
  | j :: js, s => s j.x && s j.y && !s j.z && checkSeqBool allV f js (stepBool j s)

lemma validSeq_of_checkSeqBool {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (allV : List V) (hall : ∀ v : V, v ∈ allV) (f : V)
    (js : List (Jump G)) (s : V → Bool)
    (hcheck : checkSeqBool allV f js s = true) :
    ValidSeq G js (Finset.univ.filter (fun v => s v = true)) {f} := by
  induction js generalizing s with
  | nil =>
    simp only [checkSeqBool, List.all_eq_true, beq_iff_eq] at hcheck
    have heq : Finset.univ.filter (fun v => s v = true) = {f} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hcheck v (hall v)]
      simp
    rw [heq]
    exact ValidSeq.nil {f}
  | cons j js ih =>
    simp only [checkSeqBool, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
    rcases hcheck with ⟨⟨⟨hx, hy⟩, hz⟩, hrest⟩
    have hleg : j.Legal (Finset.univ.filter (fun v => s v = true)) := by
      refine ⟨?_, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      · intro hmem
        have := (Finset.mem_filter.mp hmem).2
        rw [hz] at this
        exact Bool.false_ne_true this
    have happ : j.apply (Finset.univ.filter (fun v => s v = true)) =
        Finset.univ.filter (fun v => stepBool j s v = true) := by
      ext v
      simp only [Jump.apply, stepBool, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hvz : v = j.z
      · subst hvz; simp
      · by_cases hvy : v = j.y
        · subst hvy; simp [hvz]
        · by_cases hvx : v = j.x
          · subst hvx; simp [hvz, hvy]
          · simp [hvz, hvy, hvx]
    refine ValidSeq.cons hleg ?_
    rw [happ]
    exact ih (stepBool j s) hrest

end ReductionEngine

/-! ### Universal Local Leg-Purge Gadgets -/

section LocalPurgeGadgets

/-- Universal 4-jump two-2-leg purge: erases two full 2-legs `{u₁, v₁, u₂, v₂}` attached to `r`
while preserving `r ∈ P` and buffer hole `u₀ ∉ P`. -/
lemma validSeq_purge_two_leg2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r u₀ u₁ v₁ u₂ v₂ : V}
    (hnodup : ([r, u₀, u₁, v₁, u₂, v₂] : List V).Nodup)
    (hru₀ : G.Adj r u₀)
    (hru₁ : G.Adj r u₁) (hu₁v₁ : G.Adj u₁ v₁)
    (hru₂ : G.Adj r u₂) (hu₂v₂ : G.Adj u₂ v₂)
    (P : Finset V) (hu₀P : u₀ ∉ P)
    (hrP : r ∈ P) (hu₁P : u₁ ∈ P) (hv₁P : v₁ ∈ P) (hu₂P : u₂ ∈ P) (hv₂P : v₂ ∈ P) :
    ∃ js : List (Jump G),
      ValidSeq G js P (P \ {u₁, v₁, u₂, v₂}) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false,
    not_or, ← ne_eq, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hru₀_ne, hru₁_ne, hrv₁_ne, hru₂_ne, hrv₂_ne⟩,
    ⟨hu₀u₁_ne, hu₀v₁_ne, hu₀u₂_ne, hu₀v₂_ne⟩,
    ⟨hu₁v₁_ne, hu₁u₂_ne, hu₁v₂_ne⟩,
    ⟨hv₁u₂_ne, hv₁v₂_ne⟩,
    hu₂v₂_ne⟩
  let j₁ : Jump G := ⟨u₁, r, u₀, hru₁.symm, hru₀, hu₀u₁_ne.symm⟩
  let j₂ : Jump G := ⟨v₂, u₂, r, hu₂v₂.symm, hru₂.symm, hrv₂_ne.symm⟩
  let j₃ : Jump G := ⟨u₀, r, u₁, hru₀.symm, hru₁, hu₀u₁_ne⟩
  let j₄ : Jump G := ⟨v₁, u₁, r, hu₁v₁.symm, hru₁.symm, hrv₁_ne.symm⟩
  refine ⟨[j₁, j₂, j₃, j₄], ?_⟩
  have h1 : j₁.Legal P := ⟨hu₁P, hrP, hu₀P⟩
  have h2 : j₂.Legal (j₁.apply P) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Jump.apply, j₁, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hrv₂_ne.symm, hu₁v₂_ne.symm, hv₂P⟩
    · simp only [Jump.apply, j₁, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hru₂_ne.symm, hu₁u₂_ne.symm, hu₂P⟩
    · simp only [Jump.apply, j₁, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨h, _⟩)
      · exact hru₀_ne h
      · exact h rfl
  have h3 : j₃.Legal (j₂.apply (j₁.apply P)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hu₀u₂_ne, hu₀v₂_ne, Or.inl rfl⟩
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert]
      exact Or.inl rfl
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨_, _, h | ⟨_, h, _⟩⟩)
      · exact hru₁_ne.symm h
      · exact hu₀u₁_ne.symm h
      · exact h rfl
  have h4 : j₄.Legal (j₃.apply (j₂.apply (j₁.apply P))) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Jump.apply, j₁, j₂, j₃, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hrv₁_ne.symm, hu₀v₁_ne.symm,
        Or.inr ⟨hv₁u₂_ne, hv₁v₂_ne, Or.inr ⟨hrv₁_ne.symm, hu₁v₁_ne.symm, hv₁P⟩⟩⟩
    · simp only [Jump.apply, j₁, j₂, j₃, Finset.mem_insert]
      exact Or.inl rfl
    · simp only [Jump.apply, j₁, j₂, j₃, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨h, _⟩)
      · exact hru₁_ne h
      · exact h rfl
  have hend : j₄.apply (j₃.apply (j₂.apply (j₁.apply P))) = P \ {u₁, v₁, u₂, v₂} := by
    ext x
    simp only [Jump.apply, j₁, j₂, j₃, j₄, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_sdiff, Finset.mem_singleton]
    by_cases hxr : x = r
    · subst hxr; simp [hrP, hru₁_ne, hrv₁_ne, hru₂_ne, hrv₂_ne]
    · by_cases hxu₀ : x = u₀
      · subst hxu₀; simp [hu₀P, hru₀_ne.symm, hu₀u₁_ne, hu₀v₁_ne]
      · by_cases hxu₁ : x = u₁
        · subst hxu₁; simp [hru₁_ne.symm]
        · by_cases hxv₁ : x = v₁
          · subst hxv₁; simp [hrv₁_ne.symm, hu₁v₁_ne.symm]
          · by_cases hxu₂ : x = u₂
            · subst hxu₂; simp [hru₂_ne.symm, hu₁u₂_ne.symm, hv₁u₂_ne.symm, hu₀u₂_ne.symm]
            · by_cases hxv₂ : x = v₂
              · subst hxv₂; simp [hrv₂_ne.symm, hu₁v₂_ne.symm, hv₁v₂_ne.symm, hu₀v₂_ne.symm, hu₂v₂_ne.symm]
              · simp [hxr, hxu₀, hxu₁, hxv₁, hxu₂, hxv₂]
  refine ValidSeq.cons h1 (ValidSeq.cons h2 (ValidSeq.cons h3 (ValidSeq.cons h4 ?_)))
  rw [hend]
  exact ValidSeq.nil _

/-- Universal 6-jump two-2-leg + two-1-leg purge: erases `{u₁, v₁, u₂, v₂, w₁, w₂}` attached to `r`
while preserving `r ∈ P`, `v₀ ∈ P`, and buffer hole `u₀ ∉ P` along a length-2 buffer `r ~ u₀ ~ v₀`. -/
lemma validSeq_purge_two_leg2_two_leg1 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r u₀ v₀ u₁ v₁ u₂ v₂ w₁ w₂ : V}
    (hnodup : ([r, u₀, v₀, u₁, v₁, u₂, v₂, w₁, w₂] : List V).Nodup)
    (hru₀ : G.Adj r u₀) (hu₀v₀ : G.Adj u₀ v₀)
    (hru₁ : G.Adj r u₁) (hu₁v₁ : G.Adj u₁ v₁)
    (hru₂ : G.Adj r u₂) (hu₂v₂ : G.Adj u₂ v₂)
    (hrw₁ : G.Adj r w₁) (hrw₂ : G.Adj r w₂)
    (P : Finset V) (hu₀P : u₀ ∉ P)
    (hrP : r ∈ P) (hv₀P : v₀ ∈ P)
    (hu₁P : u₁ ∈ P) (hv₁P : v₁ ∈ P)
    (hu₂P : u₂ ∈ P) (hv₂P : v₂ ∈ P)
    (hw₁P : w₁ ∈ P) (hw₂P : w₂ ∈ P) :
    ∃ js : List (Jump G),
      ValidSeq G js P (P \ {u₁, v₁, u₂, v₂, w₁, w₂}) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false,
    not_or, ← ne_eq, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hru₀_ne, hrv₀_ne, hru₁_ne, hrv₁_ne, hru₂_ne, hrv₂_ne, hrw₁_ne, hrw₂_ne⟩,
    ⟨hu₀v₀_ne, hu₀u₁_ne, hu₀v₁_ne, hu₀u₂_ne, hu₀v₂_ne, hu₀w₁_ne, hu₀w₂_ne⟩,
    ⟨hv₀u₁_ne, hv₀v₁_ne, hv₀u₂_ne, hv₀v₂_ne, hv₀w₁_ne, hv₀w₂_ne⟩,
    ⟨hu₁v₁_ne, hu₁u₂_ne, hu₁v₂_ne, hu₁w₁_ne, hu₁w₂_ne⟩,
    ⟨hv₁u₂_ne, hv₁v₂_ne, hv₁w₁_ne, hv₁w₂_ne⟩,
    ⟨hu₂v₂_ne, hu₂w₁_ne, hu₂w₂_ne⟩,
    ⟨hv₂w₁_ne, hv₂w₂_ne⟩,
    hw₁w₂_ne⟩
  let j₁ : Jump G := ⟨w₁, r, u₀, hrw₁.symm, hru₀, hu₀w₁_ne.symm⟩
  let j₂ : Jump G := ⟨v₀, u₀, r, hu₀v₀.symm, hru₀.symm, hrv₀_ne.symm⟩
  let j₃ : Jump G := ⟨w₂, r, u₀, hrw₂.symm, hru₀, hu₀w₂_ne.symm⟩
  let j₄ : Jump G := ⟨v₁, u₁, r, hu₁v₁.symm, hru₁.symm, hrv₁_ne.symm⟩
  let j₅ : Jump G := ⟨r, u₀, v₀, hru₀, hu₀v₀, hrv₀_ne⟩
  let j₆ : Jump G := ⟨v₂, u₂, r, hu₂v₂.symm, hru₂.symm, hrv₂_ne.symm⟩
  refine ⟨[j₁, j₂, j₃, j₄, j₅, j₆], ?_⟩
  have h1 : j₁.Legal P := ⟨hw₁P, hrP, hu₀P⟩
  have h2 : j₂.Legal (j₁.apply P) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Jump.apply, j₁, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hrv₀_ne.symm, hv₀w₁_ne, hv₀P⟩
    · simp only [Jump.apply, j₁, Finset.mem_insert]
      exact Or.inl rfl
    · simp only [Jump.apply, j₁, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨h, _⟩)
      · exact hru₀_ne h
      · exact h rfl
  have h3 : j₃.Legal (j₂.apply (j₁.apply P)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hu₀w₂_ne.symm, hv₀w₂_ne.symm, Or.inr ⟨hrw₂_ne.symm, hw₁w₂_ne.symm, hw₂P⟩⟩
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert]
      exact Or.inl rfl
    · simp only [Jump.apply, j₁, j₂, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨h, _⟩)
      · exact hru₀_ne.symm h
      · exact h rfl
  have h4 : j₄.Legal (j₃.apply (j₂.apply (j₁.apply P))) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Jump.apply, j₁, j₂, j₃, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hrv₁_ne.symm, hv₁w₂_ne,
        Or.inr ⟨hu₀v₁_ne.symm, hv₀v₁_ne.symm, Or.inr ⟨hrv₁_ne.symm, hv₁w₁_ne, hv₁P⟩⟩⟩
    · simp only [Jump.apply, j₁, j₂, j₃, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hru₁_ne.symm, hu₁w₂_ne,
        Or.inr ⟨hu₀u₁_ne.symm, hv₀u₁_ne.symm, Or.inr ⟨hru₁_ne.symm, hu₁w₁_ne, hu₁P⟩⟩⟩
    · simp only [Jump.apply, j₁, j₂, j₃, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨h, _⟩)
      · exact hru₀_ne h
      · exact h rfl
  have h5 : j₅.Legal (j₄.apply (j₃.apply (j₂.apply (j₁.apply P)))) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Jump.apply, j₁, j₂, j₃, j₄, Finset.mem_insert]
      exact Or.inl rfl
    · simp only [Jump.apply, j₁, j₂, j₃, j₄, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hu₀u₁_ne, hu₀v₁_ne, Or.inl rfl⟩
    · simp only [Jump.apply, j₁, j₂, j₃, j₄, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨_, _, h | ⟨_, _, h | ⟨_, h, _⟩⟩⟩)
      · exact hrv₀_ne.symm h
      · exact hu₀v₀_ne.symm h
      · exact hrv₀_ne.symm h
      · exact h rfl
  have h6 : j₆.Legal (j₅.apply (j₄.apply (j₃.apply (j₂.apply (j₁.apply P))))) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Jump.apply, j₁, j₂, j₃, j₄, j₅, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hu₀v₂_ne.symm, hrv₂_ne.symm,
        Or.inr ⟨hu₁v₂_ne.symm, hv₁v₂_ne.symm,
          Or.inr ⟨hrv₂_ne.symm, hv₂w₂_ne,
            Or.inr ⟨hu₀v₂_ne.symm, hv₀v₂_ne.symm,
              Or.inr ⟨hrv₂_ne.symm, hv₂w₁_ne, hv₂P⟩⟩⟩⟩⟩
    · simp only [Jump.apply, j₁, j₂, j₃, j₄, j₅, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hu₀u₂_ne.symm, hru₂_ne.symm,
        Or.inr ⟨hu₁u₂_ne.symm, hv₁u₂_ne.symm,
          Or.inr ⟨hru₂_ne.symm, hu₂w₂_ne,
            Or.inr ⟨hu₀u₂_ne.symm, hv₀u₂_ne.symm,
              Or.inr ⟨hru₂_ne.symm, hu₂w₁_ne, hu₂P⟩⟩⟩⟩⟩
    · simp only [Jump.apply, j₁, j₂, j₃, j₄, j₅, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨_, h, _⟩)
      · exact hrv₀_ne h
      · exact h rfl
  have hend : j₆.apply (j₅.apply (j₄.apply (j₃.apply (j₂.apply (j₁.apply P))))) =
      P \ {u₁, v₁, u₂, v₂, w₁, w₂} := by
    ext x
    simp only [Jump.apply, j₁, j₂, j₃, j₄, j₅, j₆, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_sdiff, Finset.mem_singleton]
    by_cases hxr : x = r
    · subst hxr; simp [hrP, hru₁_ne, hrv₁_ne, hru₂_ne, hrv₂_ne, hrw₁_ne, hrw₂_ne]
    · by_cases hxu₀ : x = u₀
      · subst hxu₀; simp [hu₀P, hru₀_ne.symm, hu₀v₀_ne]
      · by_cases hxv₀ : x = v₀
        · subst hxv₀
          simp [hv₀P, hrv₀_ne.symm, hv₀u₂_ne, hv₀v₂_ne, hv₀u₁_ne, hv₀v₁_ne, hv₀w₁_ne, hv₀w₂_ne]
        · by_cases hxu₁ : x = u₁
          · subst hxu₁; simp [hru₁_ne.symm, hv₀u₁_ne.symm]
          · by_cases hxv₁ : x = v₁
            · subst hxv₁; simp [hrv₁_ne.symm, hv₀v₁_ne.symm]
            · by_cases hxu₂ : x = u₂
              · subst hxu₂; simp [hru₂_ne.symm]
              · by_cases hxv₂ : x = v₂
                · subst hxv₂; simp [hrv₂_ne.symm, hu₂v₂_ne.symm]
                · by_cases hxw₁ : x = w₁
                  · subst hxw₁
                    simp [hrw₁_ne.symm, hv₀w₁_ne.symm, hu₀w₁_ne.symm]
                  · by_cases hxw₂ : x = w₂
                    · subst hxw₂
                      simp [hrw₂_ne.symm, hv₀w₂_ne.symm, hu₀w₂_ne.symm]
                    · simp [hxr, hxu₀, hxv₀, hxu₁, hxv₁, hxu₂, hxv₂, hxw₁, hxw₂]
  refine ValidSeq.cons h1 (ValidSeq.cons h2 (ValidSeq.cons h3
    (ValidSeq.cons h4 (ValidSeq.cons h5 (ValidSeq.cons h6 ?_)))))
  rw [hend]
  exact ValidSeq.nil _

end LocalPurgeGadgets

/-! ### Parity-Pagoda & Sharpened Bipartite Leaf-Class Necessity Engine -/

section NecessityEngine

/-- Mod-2 linear pagoda potential invariance: if `w(x) + w(y) + w(z)` is even on every jump
`x → y → z`, then `potential w` is invariant modulo `2` across any valid jump sequence. -/
lemma ValidSeq.potential_mod_two_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (w : V → ℤ) (hmod : ∀ j : Jump G, (w j.x + w j.y + w j.z) % 2 = 0)
    {js : List (Jump G)} {P Q : Finset V} (h : ValidSeq G js P Q) :
    potential w Q % 2 = potential w P % 2 := by
  induction h with
  | nil => rfl
  | @cons j _ _ _ hleg _ ih =>
    have hstep := potential_apply_eq w hleg
    have h0 := hmod j
    omega

/-- Sharpened single-step bound: jumping onto a leaf `v ∈ leavesIn G B` whose every incoming
jump starts outside `leavesIn G B` increases `bipartiteLeafWeight` potential by at least `+2`. -/
lemma bipartite_leaf_step_bound_nonleaf_src
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (v : V) (hv : v ∈ leavesIn G B)
    (hsrc : ∀ j : Jump G, j.z = v → j.x ∉ leavesIn G B)
    (j : Jump G) (P : Finset V) (hleg : j.Legal P) :
    potential (bipartiteLeafWeight G A B) P +
      (if j.z ∈ leavesIn G B then (1 : ℤ) else 0) +
      (if j.z = v then (1 : ℤ) else 0) ≤
    potential (bipartiteLeafWeight G A B) (j.apply P) := by
  by_cases hzv : j.z = v
  · rw [potential_apply_eq (bipartiteLeafWeight G A B) hleg]
    have hdisj : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
    have hnotA_of_B : ∀ u ∈ B, u ∉ A := fun _ hu => Finset.disjoint_right.mp hdisj hu
    have hzL : j.z ∈ leavesIn G B := hzv ▸ hv
    have hzB : j.z ∈ B := (Finset.mem_filter.mp hzL).1
    have hyA : j.y ∈ A := hbip.mem_of_mem_adj' hzB j.adj_yz
    have hxB : j.x ∈ B := hbip.mem_of_mem_adj hyA j.adj_xy.symm
    have hzA : j.z ∉ A := hnotA_of_B j.z hzB
    have hxA : j.x ∉ A := hnotA_of_B j.x hxB
    have hxL : j.x ∉ leavesIn G B := hsrc j hzv
    have hyL : j.y ∉ leavesIn G B := by
      intro hmem
      have hdeg1 : G.degree j.y = 1 := (Finset.mem_filter.mp hmem).2
      have hdeg2 : 2 ≤ G.degree j.y := j.two_le_degree_mid
      omega
    have hwx : bipartiteLeafWeight G A B j.x = 0 := by
      unfold bipartiteLeafWeight; rw [ite_eq_right hxL, ite_eq_right hxA]; omega
    have hwy : bipartiteLeafWeight G A B j.y = -1 := by
      unfold bipartiteLeafWeight; rw [ite_eq_right hyL, ite_eq_left hyA]; omega
    have hwz : bipartiteLeafWeight G A B j.z = 1 := by
      unfold bipartiteLeafWeight; rw [ite_eq_left hzL, ite_eq_right hzA]; omega
    rw [hwx, hwy, hwz, ite_eq_left hzL, ite_eq_left hzv]
    omega
  · rw [ite_eq_right hzv, add_zero]
    exact bipartite_leaf_step_bound G A B hbip j P hleg

/-- Sharpened bipartite leaf-class bound accounting for a leaf `v ∈ leavesIn G B` that cannot be
landed on from another leaf in `B`: any solution `(h, f, js)` on a bipartite graph of order
`n ≥ 4` satisfies `|L_B| + [h ∈ A] + [f ∈ A] + [h = v] + [f = v] ≤ |A|`. -/
theorem bipartite_leaf_card_add_endpoints_and_nonleaf_src_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcard : 4 ≤ Fintype.card V)
    (v : V) (hv : v ∈ leavesIn G B)
    (hsrc : ∀ j : Jump G, j.z = v → j.x ∉ leavesIn G B)
    {h f : V} {js : List (Jump G)}
    (hseq : ValidSeq G js (Finset.univ.erase h) {f}) :
    (leavesIn G B).card + (if h ∈ A then 1 else 0) + (if f ∈ A then 1 else 0) +
      (if h = v then 1 else 0) + (if f = v then 1 else 0) ≤ A.card := by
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
      (if h ∈ leavesIn G B then (1 : ℤ) else 0) +
      (if h = v then (1 : ℤ) else 0) ≤
      potential w (j₁.apply (Finset.univ.erase h)) := by
    have hb : potential w (Finset.univ.erase h) +
        (if j₁.z ∈ leavesIn G B then (1 : ℤ) else 0) +
        (if j₁.z = v then (1 : ℤ) else 0) ≤
        potential w (j₁.apply (Finset.univ.erase h)) :=
      bipartite_leaf_step_bound_nonleaf_src G A B hbip v hv hsrc j₁
        (Finset.univ.erase h) hleg₁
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
  have hstep2 : potential w P₂ +
      (if f ∈ leavesIn G B then (1 : ℤ) else 0) +
      (if f = v then (1 : ℤ) else 0) ≤
      potential w {f} := by
    have hb : potential w P₂ +
        (if j₂.z ∈ leavesIn G B then (1 : ℤ) else 0) +
        (if j₂.z = v then (1 : ℤ) else 0) ≤
        potential w (j₂.apply P₂) :=
      bipartite_leaf_step_bound_nonleaf_src G A B hbip v hv hsrc j₂ P₂ hleg₂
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
  have hwh : w h = (if h ∈ leavesIn G B then (1 : ℤ) else 0) - (if h ∈ A then (1 : ℤ) else 0) :=
    rfl
  have hwf : w f = (if f ∈ leavesIn G B then (1 : ℤ) else 0) - (if f ∈ A then (1 : ℤ) else 0) :=
    rfl
  have hfinal : ((leavesIn G B).card : ℤ) + (if h ∈ A then (1 : ℤ) else 0) +
      (if f ∈ A then (1 : ℤ) else 0) +
      (if h = v then (1 : ℤ) else 0) +
      (if f = v then (1 : ℤ) else 0) ≤ (A.card : ℤ) := by
    omega
  have hcast : ∀ (P : Prop) [Decidable P],
      ((if P then (1 : ℕ) else 0 : ℕ) : ℤ) = (if P then (1 : ℤ) else 0) := by
    intro P _
    by_cases hP : P
    · rw [ite_eq_left hP, ite_eq_left hP]; rfl
    · rw [ite_eq_right hP, ite_eq_right hP]; rfl
  have hc1 := hcast (h ∈ A)
  have hc2 := hcast (f ∈ A)
  have hc3 := hcast (h = v)
  have hc4 := hcast (f = v)
  rw [← hc1, ← hc2, ← hc3, ← hc4] at hfinal
  omega

end NecessityEngine

/-! ### Family 1: Diameter-4 Spiders `S(2^a, 1^b)` -/

section Spider21

/-- Vertex type of the diameter-4 spider `S(2^a, 1^b)` with hub, `a` legs of length 2,
and `b` legs of length 1. -/
inductive Spider21V (a b : ℕ) where
  | hub
  | leg2Inner (i : Fin a)
  | leg2Leaf (i : Fin a)
  | leg1 (j : Fin b)
  deriving DecidableEq

/-- Canonical equivalence exhibiting `Fintype (Spider21V a b)`. -/
def spider21Equiv (a b : ℕ) : Spider21V a b ≃ Unit ⊕ Fin a ⊕ Fin a ⊕ Fin b where
  toFun
    | .hub => Sum.inl ()
    | .leg2Inner i => Sum.inr (Sum.inl i)
    | .leg2Leaf i => Sum.inr (Sum.inr (Sum.inl i))
    | .leg1 j => Sum.inr (Sum.inr (Sum.inr j))
  invFun
    | Sum.inl () => .hub
    | Sum.inr (Sum.inl i) => .leg2Inner i
    | Sum.inr (Sum.inr (Sum.inl i)) => .leg2Leaf i
    | Sum.inr (Sum.inr (Sum.inr j)) => .leg1 j
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | i | i | j <;> rfl

instance instFintypeSpider21V (a b : ℕ) : Fintype (Spider21V a b) :=
  Fintype.ofEquiv _ (spider21Equiv a b).symm

lemma card_spider21V (a b : ℕ) : Fintype.card (Spider21V a b) = 1 + 2 * a + b := by
  rw [Fintype.card_congr (spider21Equiv a b)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Exhaustive computable list of all vertices in `Spider21V a b`. -/
def spider21AllV (a b : ℕ) : List (Spider21V a b) :=
  .hub :: ((List.finRange a).map .leg2Inner ++
    (List.finRange a).map .leg2Leaf ++ (List.finRange b).map .leg1)

lemma mem_spider21AllV {a b : ℕ} (v : Spider21V a b) : v ∈ spider21AllV a b := by
  cases v <;> simp [spider21AllV, List.mem_finRange]

/-- Adjacency relation of the spider `S(2^a, 1^b)`. -/
def spider21Adj {a b : ℕ} : Spider21V a b → Spider21V a b → Prop
  | .hub, .leg2Inner _ => True
  | .leg2Inner _, .hub => True
  | .leg2Inner i, .leg2Leaf j => i = j
  | .leg2Leaf i, .leg2Inner j => i = j
  | .hub, .leg1 _ => True
  | .leg1 _, .hub => True
  | _, _ => False

instance instDecidableRelSpider21Adj (a b : ℕ) : DecidableRel (@spider21Adj a b) := fun u v => by
  cases u <;> cases v <;> dsimp only [spider21Adj] <;> infer_instance

/-- The diameter-4 spider simple graph `S(2^a, 1^b)`. -/
def spider21Graph (a b : ℕ) : SimpleGraph (Spider21V a b) where
  Adj := spider21Adj
  symm.symm u v h := by
    cases u <;> cases v <;> simp only [spider21Adj] at h ⊢
    · exact h.symm
    · exact h.symm
  loopless.irrefl u h := by
    cases u <;> exact h

instance instDecidableRelSpider21Graph (a b : ℕ) : DecidableRel (spider21Graph a b).Adj :=
  instDecidableRelSpider21Adj a b

/-! #### Embeddings and Inductive Steps for `spider21Graph` -/

/-- Canonical embedding `S(2^a, 1^b) ↪g S(2^(a+2), 1^b)`. -/
def spider21EmbAdd2A (a b : ℕ) : spider21Graph a b ↪g spider21Graph (a + 2) b where
  toFun
    | .hub => .hub
    | .leg2Inner i => .leg2Inner (Fin.castAdd 2 i)
    | .leg2Leaf i => .leg2Leaf (Fin.castAdd 2 i)
    | .leg1 j => .leg1 j
  inj' u v h := by
    cases u <;> cases v <;> simp_all
  map_rel_iff' {u v} := by
    cases u <;> cases v <;>
      first
      | exact Iff.rfl
      | exact ⟨fun h => by
          have h' : Fin.castAdd 2 _ = Fin.castAdd 2 _ := h
          have hv := congrArg Fin.val h'
          exact Fin.ext hv,
          fun h => congrArg (Fin.castAdd 2) h⟩

/-- Canonical embedding `S(2^a, 1^b) ↪g S(2^(a+2), 1^(b+2))`. -/
def spider21EmbAdd2AB (a b : ℕ) : spider21Graph a b ↪g spider21Graph (a + 2) (b + 2) where
  toFun
    | .hub => .hub
    | .leg2Inner i => .leg2Inner (Fin.castAdd 2 i)
    | .leg2Leaf i => .leg2Leaf (Fin.castAdd 2 i)
    | .leg1 j => .leg1 (Fin.castAdd 2 j)
  inj' u v h := by
    cases u <;> cases v <;> simp_all
  map_rel_iff' {u v} := by
    cases u <;> cases v <;>
      first
      | exact Iff.rfl
      | exact ⟨fun h => by
          have h' : Fin.castAdd 2 _ = Fin.castAdd 2 _ := h
          have hv := congrArg Fin.val h'
          exact Fin.ext hv,
          fun h => congrArg (Fin.castAdd 2) h⟩

private lemma fin_castAdd2_mem_iff {n : ℕ} (i : Fin (n + 2)) :
    (∃ k : Fin n, Fin.castAdd 2 k = i) ↔
      i ≠ ⟨n, by omega⟩ ∧ i ≠ ⟨n + 1, by omega⟩ := by
  constructor
  · rintro ⟨k, rfl⟩
    constructor
    · intro h
      have hv : k.val = n := congrArg Fin.val h
      omega
    · intro h
      have hv : k.val = n + 1 := congrArg Fin.val h
      omega
  · rintro ⟨h1, h2⟩
    have hlt : i.val < n := by
      have hi := i.isLt
      have hn1 : i.val ≠ n := fun heq => h1 (Fin.ext heq)
      have hn2 : i.val ≠ n + 1 := fun heq => h2 (Fin.ext heq)
      omega
    exact ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩

/-- Inductive step `(a, b) → (a + 2, b)` for `spider21Graph` at hole `leg2Inner 0`. -/
lemma spider21_solvesFrom_add2A {a b : ℕ} (ha : 1 ≤ a)
    (hsol : SolvesFrom (spider21Graph a b) (.leg2Inner ⟨0, by omega⟩)) :
    SolvesFrom (spider21Graph (a + 2) b) (.leg2Inner ⟨0, by omega⟩) := by
  let u₀ : Spider21V (a + 2) b := .leg2Inner ⟨0, by omega⟩
  let u₁ : Spider21V (a + 2) b := .leg2Inner ⟨a, by omega⟩
  let v₁ : Spider21V (a + 2) b := .leg2Leaf ⟨a, by omega⟩
  let u₂ : Spider21V (a + 2) b := .leg2Inner ⟨a + 1, by omega⟩
  let v₂ : Spider21V (a + 2) b := .leg2Leaf ⟨a + 1, by omega⟩
  have hnodup : ([.hub, u₀, u₁, v₁, u₂, v₂] : List (Spider21V (a + 2) b)).Nodup := by
    simp [u₀, u₁, v₁, u₂, v₂, Fin.ext_iff]
    omega
  obtain ⟨js₀, hseq₀⟩ := validSeq_purge_two_leg2 (G := spider21Graph (a + 2) b)
    hnodup trivial trivial rfl trivial rfl
    (Finset.univ.erase u₀)
    (Finset.notMem_erase u₀ Finset.univ)
    (Finset.mem_erase.mpr ⟨by simp [u₀], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by
      intro h; have hv : a = 0 := congrArg Fin.val (Spider21V.leg2Inner.inj h); omega,
      Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [v₁, u₀], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by
      intro h; have hv : a + 1 = 0 := congrArg Fin.val (Spider21V.leg2Inner.inj h); omega,
      Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [v₂, u₀], Finset.mem_univ _⟩)
  have heq : (Finset.univ.erase u₀) \ {u₁, v₁, u₂, v₂} =
      (Finset.univ.erase (.leg2Inner ⟨0, by omega⟩)).map (spider21EmbAdd2A a b).toEmbedding := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    cases x with
    | hub =>
      constructor
      · intro _; exact ⟨.hub, by simp, rfl⟩
      · intro _; simp [u₀, u₁, v₁, u₂, v₂]
    | leg2Inner i =>
      constructor
      · intro hx
        have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hx.1 (congrArg Spider21V.leg2Inner h)
        have hi1 : i ≠ ⟨a, by omega⟩ := fun h => hx.2 (by simp [u₁, h])
        have hi2 : i ≠ ⟨a + 1, by omega⟩ := fun h => hx.2 (by simp [u₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff i).mpr ⟨hi1, hi2⟩
        refine ⟨.leg2Inner k, ?_, rfl⟩
        intro hk
        have hk' : k = ⟨0, by omega⟩ := Spider21V.leg2Inner.inj hk
        have hkval : k.val = 0 := congrArg Fin.val hk'
        exact hi0 (Fin.ext hkval)
      · rintro ⟨y, hy, he⟩
        cases y with
        | leg2Inner k =>
          have hik : Fin.castAdd 2 k = i := Spider21V.leg2Inner.inj he
          subst hik
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨?_, ?_⟩
          · intro h0
            have h0' : Fin.castAdd 2 k = ⟨0, by omega⟩ := Spider21V.leg2Inner.inj h0
            have h0val : k.val = 0 := congrArg Fin.val h0'
            exact hy (congrArg Spider21V.leg2Inner (Fin.ext h0val))
          · dsimp only [u₁, v₁, u₂, v₂]
            rintro (h | h | h | h)
            · exact hpair.1 (Spider21V.leg2Inner.inj h)
            · cases h
            · exact hpair.2 (Spider21V.leg2Inner.inj h)
            · cases h
        | _ => cases he
    | leg2Leaf i =>
      constructor
      · intro hx
        have hi1 : i ≠ ⟨a, by omega⟩ := fun h => hx.2 (by simp [v₁, h])
        have hi2 : i ≠ ⟨a + 1, by omega⟩ := fun h => hx.2 (by simp [v₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff i).mpr ⟨hi1, hi2⟩
        exact ⟨.leg2Leaf k, by simp, rfl⟩
      · rintro ⟨y, _, he⟩
        cases y with
        | leg2Leaf k =>
          have hik : Fin.castAdd 2 k = i := Spider21V.leg2Leaf.inj he
          subst hik
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨by simp [u₀], ?_⟩
          dsimp only [u₁, v₁, u₂, v₂]
          rintro (h | h | h | h)
          · cases h
          · exact hpair.1 (Spider21V.leg2Leaf.inj h)
          · cases h
          · exact hpair.2 (Spider21V.leg2Leaf.inj h)
        | _ => cases he
    | leg1 j =>
      constructor
      · intro _; exact ⟨.leg1 j, by simp, rfl⟩
      · intro _; simp [u₀, u₁, v₁, u₂, v₂]
  rw [heq] at hseq₀
  exact SolvesFrom.of_prefix (spider21EmbAdd2A a b) hseq₀ hsol

/-- Inductive step `(a, b) → (a + 2, b + 2)` for `spider21Graph` at hole `leg2Inner 0`. -/
lemma spider21_solvesFrom_add2AB {a b : ℕ} (ha : 1 ≤ a)
    (hsol : SolvesFrom (spider21Graph a b) (.leg2Inner ⟨0, by omega⟩)) :
    SolvesFrom (spider21Graph (a + 2) (b + 2)) (.leg2Inner ⟨0, by omega⟩) := by
  let u₀ : Spider21V (a + 2) (b + 2) := .leg2Inner ⟨0, by omega⟩
  let v₀ : Spider21V (a + 2) (b + 2) := .leg2Leaf ⟨0, by omega⟩
  let u₁ : Spider21V (a + 2) (b + 2) := .leg2Inner ⟨a, by omega⟩
  let v₁ : Spider21V (a + 2) (b + 2) := .leg2Leaf ⟨a, by omega⟩
  let u₂ : Spider21V (a + 2) (b + 2) := .leg2Inner ⟨a + 1, by omega⟩
  let v₂ : Spider21V (a + 2) (b + 2) := .leg2Leaf ⟨a + 1, by omega⟩
  let w₁ : Spider21V (a + 2) (b + 2) := .leg1 ⟨b, by omega⟩
  let w₂ : Spider21V (a + 2) (b + 2) := .leg1 ⟨b + 1, by omega⟩
  have hnodup : ([.hub, u₀, v₀, u₁, v₁, u₂, v₂, w₁, w₂] :
      List (Spider21V (a + 2) (b + 2))).Nodup := by
    simp [u₀, v₀, u₁, v₁, u₂, v₂, w₁, w₂, Fin.ext_iff]
    omega
  obtain ⟨js₀, hseq₀⟩ := validSeq_purge_two_leg2_two_leg1 (G := spider21Graph (a + 2) (b + 2))
    hnodup trivial rfl trivial rfl trivial rfl trivial trivial
    (Finset.univ.erase u₀)
    (Finset.notMem_erase u₀ Finset.univ)
    (Finset.mem_erase.mpr ⟨by simp [u₀], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [v₀, u₀], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by
      intro h; have hv : a = 0 := congrArg Fin.val (Spider21V.leg2Inner.inj h); omega,
      Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [v₁, u₀], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by
      intro h; have hv : a + 1 = 0 := congrArg Fin.val (Spider21V.leg2Inner.inj h); omega,
      Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [v₂, u₀], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [w₁, u₀], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [w₂, u₀], Finset.mem_univ _⟩)
  have heq : (Finset.univ.erase u₀) \ {u₁, v₁, u₂, v₂, w₁, w₂} =
      (Finset.univ.erase (.leg2Inner ⟨0, by omega⟩)).map (spider21EmbAdd2AB a b).toEmbedding := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    cases x with
    | hub =>
      constructor
      · intro _; exact ⟨.hub, by simp, rfl⟩
      · intro _; simp [u₀, u₁, v₁, u₂, v₂, w₁, w₂]
    | leg2Inner i =>
      constructor
      · intro hx
        have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hx.1 (congrArg Spider21V.leg2Inner h)
        have hi1 : i ≠ ⟨a, by omega⟩ := fun h => hx.2 (by simp [u₁, h])
        have hi2 : i ≠ ⟨a + 1, by omega⟩ := fun h => hx.2 (by simp [u₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff i).mpr ⟨hi1, hi2⟩
        refine ⟨.leg2Inner k, ?_, rfl⟩
        intro hk
        have hk' : k = ⟨0, by omega⟩ := Spider21V.leg2Inner.inj hk
        have hkval : k.val = 0 := congrArg Fin.val hk'
        exact hi0 (Fin.ext hkval)
      · rintro ⟨y, hy, he⟩
        cases y with
        | leg2Inner k =>
          have hik : Fin.castAdd 2 k = i := Spider21V.leg2Inner.inj he
          subst hik
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨?_, ?_⟩
          · intro h0
            have h0' : Fin.castAdd 2 k = ⟨0, by omega⟩ := Spider21V.leg2Inner.inj h0
            have h0val : k.val = 0 := congrArg Fin.val h0'
            exact hy (congrArg Spider21V.leg2Inner (Fin.ext h0val))
          · dsimp only [u₁, v₁, u₂, v₂, w₁, w₂]
            rintro (h | h | h | h | h | h)
            · exact hpair.1 (Spider21V.leg2Inner.inj h)
            · cases h
            · exact hpair.2 (Spider21V.leg2Inner.inj h)
            · cases h
            · cases h
            · cases h
        | _ => cases he
    | leg2Leaf i =>
      constructor
      · intro hx
        have hi1 : i ≠ ⟨a, by omega⟩ := fun h => hx.2 (by simp [v₁, h])
        have hi2 : i ≠ ⟨a + 1, by omega⟩ := fun h => hx.2 (by simp [v₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff i).mpr ⟨hi1, hi2⟩
        exact ⟨.leg2Leaf k, by simp, rfl⟩
      · rintro ⟨y, _, he⟩
        cases y with
        | leg2Leaf k =>
          have hik : Fin.castAdd 2 k = i := Spider21V.leg2Leaf.inj he
          subst hik
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨by simp [u₀], ?_⟩
          dsimp only [u₁, v₁, u₂, v₂, w₁, w₂]
          rintro (h | h | h | h | h | h)
          · cases h
          · exact hpair.1 (Spider21V.leg2Leaf.inj h)
          · cases h
          · exact hpair.2 (Spider21V.leg2Leaf.inj h)
          · cases h
          · cases h
        | _ => cases he
    | leg1 j =>
      constructor
      · intro hx
        have hj1 : j ≠ ⟨b, by omega⟩ := fun h => hx.2 (by simp [w₁, h])
        have hj2 : j ≠ ⟨b + 1, by omega⟩ := fun h => hx.2 (by simp [w₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff j).mpr ⟨hj1, hj2⟩
        exact ⟨.leg1 k, by simp, rfl⟩
      · rintro ⟨y, _, he⟩
        cases y with
        | leg1 k =>
          have hjk : Fin.castAdd 2 k = j := Spider21V.leg1.inj he
          subst hjk
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨by simp [u₀], ?_⟩
          dsimp only [u₁, v₁, u₂, v₂, w₁, w₂]
          rintro (h | h | h | h | h | h)
          · cases h
          · cases h
          · cases h
          · cases h
          · exact hpair.1 (Spider21V.leg1.inj h)
          · exact hpair.2 (Spider21V.leg1.inj h)
        | _ => cases he
  rw [heq] at hseq₀
  exact SolvesFrom.of_prefix (spider21EmbAdd2AB a b) hseq₀ hsol

/-- Post-first-jump configuration `univ \ {leg2Inner 0, leg2Leaf 0}` for `S(2^a)` (`b = 0`). -/
def spider21ZeroInit (a : ℕ) (ha : 1 ≤ a) : Finset (Spider21V a 0) :=
  (Finset.univ.erase (.leg2Inner ⟨0, by omega⟩)).erase (.leg2Leaf ⟨0, by omega⟩)

/-- Inductive step `a → a + 2` for `spider21Graph a 0` on `spider21ZeroInit`. -/
lemma spider21_zero_step {a : ℕ} (ha : 1 ≤ a)
    (hsol : SolvesFromSet (spider21Graph a 0) (spider21ZeroInit a ha)) :
    SolvesFromSet (spider21Graph (a + 2) 0) (spider21ZeroInit (a + 2) (by omega)) := by
  let u₀ : Spider21V (a + 2) 0 := .leg2Inner ⟨0, by omega⟩
  let u₁ : Spider21V (a + 2) 0 := .leg2Inner ⟨a, by omega⟩
  let v₁ : Spider21V (a + 2) 0 := .leg2Leaf ⟨a, by omega⟩
  let u₂ : Spider21V (a + 2) 0 := .leg2Inner ⟨a + 1, by omega⟩
  let v₂ : Spider21V (a + 2) 0 := .leg2Leaf ⟨a + 1, by omega⟩
  have hnodup : ([.hub, u₀, u₁, v₁, u₂, v₂] : List (Spider21V (a + 2) 0)).Nodup := by
    simp [u₀, u₁, v₁, u₂, v₂, Fin.ext_iff]
    omega
  obtain ⟨js₀, hseq₀⟩ := validSeq_purge_two_leg2 (G := spider21Graph (a + 2) 0)
    hnodup trivial trivial rfl trivial rfl
    (spider21ZeroInit (a + 2) (by omega))
    (by simp [spider21ZeroInit, u₀])
    (by simp [spider21ZeroInit])
    (Finset.mem_erase.mpr ⟨by simp [u₁], Finset.mem_erase.mpr ⟨by
      intro h; have hv : a = 0 := congrArg Fin.val (Spider21V.leg2Inner.inj h); omega,
      Finset.mem_univ _⟩⟩)
    (Finset.mem_erase.mpr ⟨by
      intro h; have hv : a = 0 := congrArg Fin.val (Spider21V.leg2Leaf.inj h); omega,
      Finset.mem_erase.mpr ⟨by simp [v₁], Finset.mem_univ _⟩⟩)
    (Finset.mem_erase.mpr ⟨by simp [u₂], Finset.mem_erase.mpr ⟨by
      intro h; have hv : a + 1 = 0 := congrArg Fin.val (Spider21V.leg2Inner.inj h); omega,
      Finset.mem_univ _⟩⟩)
    (Finset.mem_erase.mpr ⟨by
      intro h; have hv : a + 1 = 0 := congrArg Fin.val (Spider21V.leg2Leaf.inj h); omega,
      Finset.mem_erase.mpr ⟨by simp [v₂], Finset.mem_univ _⟩⟩)
  have heq : (spider21ZeroInit (a + 2) (by omega)) \ {u₁, v₁, u₂, v₂} =
      (spider21ZeroInit a ha).map (spider21EmbAdd2A a 0).toEmbedding := by
    ext x
    simp only [spider21ZeroInit, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    cases x with
    | hub =>
      constructor
      · intro _; exact ⟨.hub, by simp, rfl⟩
      · intro _; simp [u₁, v₁, u₂, v₂]
    | leg2Inner i =>
      constructor
      · intro hx
        have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hx.1.2 (congrArg Spider21V.leg2Inner h)
        have hi1 : i ≠ ⟨a, by omega⟩ := fun h => hx.2 (by simp [u₁, h])
        have hi2 : i ≠ ⟨a + 1, by omega⟩ := fun h => hx.2 (by simp [u₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff i).mpr ⟨hi1, hi2⟩
        refine ⟨.leg2Inner k, ⟨by simp, ?_⟩, rfl⟩
        intro hk
        have hk' : k = ⟨0, by omega⟩ := Spider21V.leg2Inner.inj hk
        have hkval : k.val = 0 := congrArg Fin.val hk'
        exact hi0 (Fin.ext hkval)
      · rintro ⟨y, hy, he⟩
        cases y with
        | leg2Inner k =>
          have hik : Fin.castAdd 2 k = i := Spider21V.leg2Inner.inj he
          subst hik
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨⟨by simp, ?_⟩, ?_⟩
          · intro h0
            have h0' : Fin.castAdd 2 k = ⟨0, by omega⟩ := Spider21V.leg2Inner.inj h0
            have h0val : k.val = 0 := congrArg Fin.val h0'
            exact hy.2 (congrArg Spider21V.leg2Inner (Fin.ext h0val))
          · dsimp only [u₁, v₁, u₂, v₂]
            rintro (h | h | h | h)
            · exact hpair.1 (Spider21V.leg2Inner.inj h)
            · cases h
            · exact hpair.2 (Spider21V.leg2Inner.inj h)
            · cases h
        | _ => cases he
    | leg2Leaf i =>
      constructor
      · intro hx
        have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hx.1.1 (congrArg Spider21V.leg2Leaf h)
        have hi1 : i ≠ ⟨a, by omega⟩ := fun h => hx.2 (by simp [v₁, h])
        have hi2 : i ≠ ⟨a + 1, by omega⟩ := fun h => hx.2 (by simp [v₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff i).mpr ⟨hi1, hi2⟩
        refine ⟨.leg2Leaf k, ⟨?_, by simp⟩, rfl⟩
        intro hk
        have hk' : k = ⟨0, by omega⟩ := Spider21V.leg2Leaf.inj hk
        have hkval : k.val = 0 := congrArg Fin.val hk'
        exact hi0 (Fin.ext hkval)
      · rintro ⟨y, hy, he⟩
        cases y with
        | leg2Leaf k =>
          have hik : Fin.castAdd 2 k = i := Spider21V.leg2Leaf.inj he
          subst hik
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨⟨?_, by simp⟩, ?_⟩
          · intro h0
            have h0' : Fin.castAdd 2 k = ⟨0, by omega⟩ := Spider21V.leg2Leaf.inj h0
            have h0val : k.val = 0 := congrArg Fin.val h0'
            exact hy.1 (congrArg Spider21V.leg2Leaf (Fin.ext h0val))
          · dsimp only [u₁, v₁, u₂, v₂]
            rintro (h | h | h | h)
            · cases h
            · exact hpair.1 (Spider21V.leg2Leaf.inj h)
            · cases h
            · exact hpair.2 (Spider21V.leg2Leaf.inj h)
        | _ => cases he
    | leg1 j => exact Fin.elim0 j
  rw [heq] at hseq₀
  exact SolvesFromSet.of_prefix (spider21EmbAdd2A a 0) hseq₀ hsol

/-! #### Base Cases and Sufficiency for `spider21Graph` -/

private lemma spider21_zero_base3 :
    SolvesFromSet (spider21Graph 3 0) (spider21ZeroInit 3 (by omega)) := by
  let js : List (Jump (spider21Graph 3 0)) := [
    ⟨.leg2Inner 1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 2, .leg2Inner 2, .hub, rfl, trivial, by decide⟩,
    ⟨.leg2Inner 0, .hub, .leg2Inner 1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 1, .leg2Inner 1, .hub, rfl, trivial, by decide⟩
  ]
  let s₀ : Spider21V 3 0 → Bool := fun v =>
    decide (v ≠ .leg2Inner ⟨0, by omega⟩) && decide (v ≠ .leg2Leaf ⟨0, by omega⟩)
  have hseq := validSeq_of_checkSeqBool (spider21AllV 3 0) mem_spider21AllV .hub js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) = spider21ZeroInit 3 (by omega) := by
    ext v
    simp only [s₀, spider21ZeroInit, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Bool.and_eq_true, decide_eq_true_eq, Finset.mem_erase]
    exact and_comm
  rw [heq] at hseq
  exact ⟨.hub, js, hseq⟩

private lemma spider21_zero_base4 :
    SolvesFromSet (spider21Graph 4 0) (spider21ZeroInit 4 (by omega)) := by
  let js : List (Jump (spider21Graph 4 0)) := [
    ⟨.leg2Inner 1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 2, .leg2Inner 2, .hub, rfl, trivial, by decide⟩,
    ⟨.leg2Inner 0, .hub, .leg2Inner 2, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 3, .leg2Inner 3, .hub, rfl, trivial, by decide⟩,
    ⟨.leg2Inner 2, .hub, .leg2Inner 1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 1, .leg2Inner 1, .hub, rfl, trivial, by decide⟩
  ]
  let s₀ : Spider21V 4 0 → Bool := fun v =>
    decide (v ≠ .leg2Inner ⟨0, by omega⟩) && decide (v ≠ .leg2Leaf ⟨0, by omega⟩)
  have hseq := validSeq_of_checkSeqBool (spider21AllV 4 0) mem_spider21AllV .hub js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) = spider21ZeroInit 4 (by omega) := by
    ext v
    simp only [s₀, spider21ZeroInit, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Bool.and_eq_true, decide_eq_true_eq, Finset.mem_erase]
    exact and_comm
  rw [heq] at hseq
  exact ⟨.hub, js, hseq⟩

private lemma spider21_zero_solvable (a : ℕ) (ha : 3 ≤ a) :
    IsSolvable (spider21Graph a 0) := by
  have hinit : ∀ (k : ℕ) (hk : 3 ≤ k),
      SolvesFromSet (spider21Graph k 0) (spider21ZeroInit k (by omega)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      match k with
      | 0 | 1 | 2 => omega
      | 3 => exact spider21_zero_base3
      | 4 => exact spider21_zero_base4
      | k' + 5 =>
        exact spider21_zero_step (a := k' + 3) (by omega) (ih (k' + 3) (by omega) (by omega))
  obtain ⟨f, js, hseq⟩ := hinit a ha
  let j₀ : Jump (spider21Graph a 0) :=
    ⟨.leg2Leaf ⟨0, by omega⟩, .leg2Inner ⟨0, by omega⟩, .hub, rfl, trivial, by simp⟩
  have hleg : j₀.Legal (Finset.univ.erase .hub) := by
    refine ⟨?_, ?_, Finset.notMem_erase (Spider21V.hub : Spider21V a 0) _⟩ <;> simp [j₀]
  have happ : j₀.apply (Finset.univ.erase .hub) = spider21ZeroInit a (by omega) := by
    ext x
    simp only [Jump.apply, j₀, spider21ZeroInit, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_univ, and_true]
    cases x with
    | hub => simp
    | leg2Inner _ => simp
    | leg2Leaf _ => simp
    | leg1 j => exact Fin.elim0 j
  refine ⟨.hub, f, j₀ :: js, ValidSeq.cons hleg ?_⟩
  rw [happ]
  exact hseq

private lemma spider21_base_1_1 : SolvesFrom (spider21Graph 1 1) (.leg2Inner ⟨0, by omega⟩) := by
  let js : List (Jump (spider21Graph 1 1)) := [
    ⟨.leg1 0, .hub, .leg2Inner 0, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 0, .leg2Inner 0, .hub, rfl, trivial, by decide⟩
  ]
  let s₀ : Spider21V 1 1 → Bool := fun v => decide (v ≠ .leg2Inner ⟨0, by omega⟩)
  have hseq := validSeq_of_checkSeqBool (spider21AllV 1 1) mem_spider21AllV .hub js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) =
      Finset.univ.erase (.leg2Inner ⟨0, by omega⟩) := by
    ext v; simp [s₀]
  rw [heq] at hseq
  exact ⟨.hub, js, hseq⟩

private lemma spider21_base_1_2 : SolvesFrom (spider21Graph 1 2) (.leg2Inner ⟨0, by omega⟩) := by
  let js : List (Jump (spider21Graph 1 2)) := [
    ⟨.leg1 0, .hub, .leg2Inner 0, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 0, .leg2Inner 0, .hub, rfl, trivial, by decide⟩,
    ⟨.leg1 1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩
  ]
  let s₀ : Spider21V 1 2 → Bool := fun v => decide (v ≠ .leg2Inner ⟨0, by omega⟩)
  have hseq := validSeq_of_checkSeqBool (spider21AllV 1 2) mem_spider21AllV (.leg2Inner 0) js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) =
      Finset.univ.erase (.leg2Inner ⟨0, by omega⟩) := by
    ext v; simp [s₀]
  rw [heq] at hseq
  exact ⟨.leg2Inner 0, js, hseq⟩

private lemma spider21_base_2_1 : SolvesFrom (spider21Graph 2 1) (.leg2Inner ⟨0, by omega⟩) := by
  let js : List (Jump (spider21Graph 2 1)) := [
    ⟨.leg2Inner 1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 0, .leg2Inner 0, .hub, rfl, trivial, by decide⟩,
    ⟨.leg1 0, .hub, .leg2Inner 1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 1, .leg2Inner 1, .hub, rfl, trivial, by decide⟩
  ]
  let s₀ : Spider21V 2 1 → Bool := fun v => decide (v ≠ .leg2Inner ⟨0, by omega⟩)
  have hseq := validSeq_of_checkSeqBool (spider21AllV 2 1) mem_spider21AllV .hub js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) =
      Finset.univ.erase (.leg2Inner ⟨0, by omega⟩) := by
    ext v; simp [s₀]
  rw [heq] at hseq
  exact ⟨.hub, js, hseq⟩

private lemma spider21_base_2_2 : SolvesFrom (spider21Graph 2 2) (.leg2Inner ⟨0, by omega⟩) := by
  let js : List (Jump (spider21Graph 2 2)) := [
    ⟨.leg2Inner 1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 0, .leg2Inner 0, .hub, rfl, trivial, by decide⟩,
    ⟨.leg1 0, .hub, .leg2Inner 1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 1, .leg2Inner 1, .hub, rfl, trivial, by decide⟩,
    ⟨.leg1 1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩
  ]
  let s₀ : Spider21V 2 2 → Bool := fun v => decide (v ≠ .leg2Inner ⟨0, by omega⟩)
  have hseq := validSeq_of_checkSeqBool (spider21AllV 2 2) mem_spider21AllV (.leg2Inner 0) js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) =
      Finset.univ.erase (.leg2Inner ⟨0, by omega⟩) := by
    ext v; simp [s₀]
  rw [heq] at hseq
  exact ⟨.leg2Inner 0, js, hseq⟩

private lemma spider21_pos_solvesFrom (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hle : b ≤ a + a % 2) : SolvesFrom (spider21Graph a b) (.leg2Inner ⟨0, by omega⟩) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    match a with
    | 0 => omega
    | 1 =>
      match b with
      | 0 => omega
      | 1 => exact spider21_base_1_1
      | 2 => exact spider21_base_1_2
      | _ + 3 => omega
    | 2 =>
      match b with
      | 0 => omega
      | 1 => exact spider21_base_2_1
      | 2 => exact spider21_base_2_2
      | _ + 3 => omega
    | a' + 3 =>
      by_cases hb3 : 3 ≤ b
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        exact spider21_solvesFrom_add2AB (a := a' + 1) (b := b') (by omega)
          (ih (a' + 1) (by omega) b' (by omega) (by omega) (by omega))
      · exact spider21_solvesFrom_add2A (a := a' + 1) (b := b) (by omega)
          (ih (a' + 1) (by omega) b (by omega) hb (by omega))

private lemma spider21_sufficient (a b : ℕ) (ha : 2 ≤ a) (hab : 3 ≤ a + b)
    (hle : b ≤ a + a % 2) : IsSolvable (spider21Graph a b) := by
  by_cases hb : b = 0
  · subst hb
    exact spider21_zero_solvable a (by omega)
  · exact (spider21_pos_solvesFrom a b (by omega) (by omega) hle).isSolvable

/-! #### Necessity for `spider21Graph` -/

private def spider21A (a b : ℕ) : Finset (Spider21V a b) :=
  insert .hub (Finset.univ.image Spider21V.leg2Leaf)

private def spider21B (a b : ℕ) : Finset (Spider21V a b) :=
  Finset.univ.image Spider21V.leg2Inner ∪ Finset.univ.image Spider21V.leg1

private lemma spider21_isBipartite (a b : ℕ) :
    (spider21Graph a b).IsBipartiteWith (spider21A a b : Set (Spider21V a b))
      (spider21B a b : Set (Spider21V a b)) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v hvA hvB
    simp only [Finset.mem_coe, spider21A, spider21B, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at hvA hvB
    rcases hvA with rfl | ⟨_, rfl⟩ <;> rcases hvB with ⟨_, hj⟩ | ⟨_, hj⟩ <;> simp at hj
  · intro u v hadj
    cases u <;> cases v <;> simp only [spider21Graph, spider21Adj] at hadj
    · exact Or.inl ⟨by simp [spider21A], by simp [spider21B]⟩
    · exact Or.inl ⟨by simp [spider21A], by simp [spider21B]⟩
    · exact Or.inr ⟨by simp [spider21B], by simp [spider21A]⟩
    · exact Or.inr ⟨by simp [spider21B], by simp [spider21A]⟩
    · exact Or.inl ⟨by simp [spider21A], by simp [spider21B]⟩
    · exact Or.inr ⟨by simp [spider21B], by simp [spider21A]⟩

private lemma spider21A_card (a b : ℕ) : (spider21A a b).card = a + 1 := by
  unfold spider21A
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h => Spider21V.leg2Leaf.inj h),
    Finset.card_univ, Fintype.card_fin]

private lemma spider21_degree_leg1 (a b : ℕ) (j : Fin b) :
    (spider21Graph a b).degree (.leg1 j) = 1 := by
  rw [← (spider21Graph a b).card_neighborFinset_eq_degree]
  have hnb : (spider21Graph a b).neighborFinset (.leg1 j) = {.hub} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases u <;> simp [spider21Graph, spider21Adj]
  rw [hnb, Finset.card_singleton]

private lemma spider21_degree_leg2Inner (a b : ℕ) (i : Fin a) :
    (spider21Graph a b).degree (.leg2Inner i) = 2 := by
  rw [← (spider21Graph a b).card_neighborFinset_eq_degree]
  have hnb : (spider21Graph a b).neighborFinset (.leg2Inner i) = {.hub, .leg2Leaf i} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases u <;> simp [spider21Graph, spider21Adj, eq_comm]
  rw [hnb, Finset.card_pair (by simp)]

private lemma spider21_leavesIn_B_card (a b : ℕ) :
    (leavesIn (spider21Graph a b) (spider21B a b)).card = b := by
  have heq : leavesIn (spider21Graph a b) (spider21B a b) = Finset.univ.image Spider21V.leg1 := by
    ext v
    simp only [leavesIn, spider21B, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    cases v with
    | hub => simp
    | leg2Inner _ => simp [spider21_degree_leg2Inner]
    | leg2Leaf _ => simp
    | leg1 _ => simp [spider21_degree_leg1]
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Spider21V.leg1.inj h),
    Finset.card_univ, Fintype.card_fin]

private def spider21Mod3Weight {a b : ℕ} (v : Spider21V a b) : ℤ :=
  if v = .hub then 0 else 1

private lemma spider21Mod3Weight_jump_even {a b : ℕ} (j : Jump (spider21Graph a b)) :
    (spider21Mod3Weight j.x + spider21Mod3Weight j.y + spider21Mod3Weight j.z) % 2 = 0 := by
  rcases j with ⟨x, y, z, hxy, hyz, hxz⟩
  cases y with
  | hub =>
    cases x <;> cases z <;> simp [spider21Graph, spider21Adj] at hxy hyz <;>
      simp [spider21Mod3Weight]
  | leg2Inner _ =>
    cases x <;> cases z <;> simp [spider21Graph, spider21Adj] at hxy hyz
    · exact (hxz rfl).elim
    · simp [spider21Mod3Weight]
    · simp [spider21Mod3Weight]
    · subst hxy hyz; exact (hxz rfl).elim
  | leg2Leaf _ =>
    cases x <;> cases z <;> simp [spider21Graph, spider21Adj] at hxy hyz
    subst hxy hyz; exact (hxz rfl).elim
  | leg1 _ =>
    cases x <;> cases z <;> simp [spider21Graph, spider21Adj] at hxy hyz
    exact (hxz rfl).elim

private lemma spider21_potential_univ (a b : ℕ) :
    potential (@spider21Mod3Weight a b) Finset.univ = 2 * (a : ℤ) + (b : ℤ) := by
  have hfun : ∀ v : Spider21V a b,
      spider21Mod3Weight v = (1 : ℤ) - (if v = .hub then (1 : ℤ) else 0) := by
    intro v; cases v <;> simp [spider21Mod3Weight]
  unfold potential
  simp_rw [hfun]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_spider21V,
    Fintype.sum_ite_eq' (Spider21V.hub : Spider21V a b) (fun _ => (1 : ℤ))]
  simp only [nsmul_eq_mul, mul_one]
  push_cast
  omega

private lemma spider21_necessary (a b : ℕ) (ha : 2 ≤ a)
    (hsolv : IsSolvable (spider21Graph a b)) : b ≤ a + a % 2 := by
  rcases hsolv with ⟨h, f, js, hseq⟩
  have hcard : 4 ≤ Fintype.card (Spider21V a b) := by
    rw [card_spider21V]; omega
  have hbnd := bipartite_leaf_card_add_endpoints_le (spider21Graph a b)
    (spider21A a b) (spider21B a b) (spider21_isBipartite a b) hcard hseq
  rw [spider21_leavesIn_B_card, spider21A_card] at hbnd
  by_cases hba : b ≤ a
  · omega
  · have hbeq : b = a + 1 := by omega
    have hhA : h ∉ spider21A a b := by
      intro hh
      rw [ite_eq_left hh] at hbnd
      omega
    have hfA : f ∉ spider21A a b := by
      intro hf
      rw [ite_eq_left hf] at hbnd
      omega
    have hwh : spider21Mod3Weight h = 1 := by
      unfold spider21Mod3Weight
      have hne : h ≠ .hub := by
        intro heq
        subst heq
        exact hhA (by simp [spider21A])
      exact ite_eq_right hne
    have hwf : spider21Mod3Weight f = 1 := by
      unfold spider21Mod3Weight
      have hne : f ≠ .hub := by
        intro heq
        subst heq
        exact hfA (by simp [spider21A])
      exact ite_eq_right hne
    have hmod := hseq.potential_mod_two_eq spider21Mod3Weight spider21Mod3Weight_jump_even
    have hstart : potential (@spider21Mod3Weight a b) (Finset.univ.erase h) =
        2 * (a : ℤ) + (b : ℤ) - 1 := by
      have huniv := spider21_potential_univ a b
      have hadd := Finset.add_sum_erase Finset.univ (@spider21Mod3Weight a b) (Finset.mem_univ h)
      unfold potential at huniv ⊢
      omega
    have hend : potential (@spider21Mod3Weight a b) {f} = 1 := by
      unfold potential
      rw [Finset.sum_singleton, hwf]
    rw [hstart, hend] at hmod
    omega

/-- **Sharp Characterization of Diameter-4 Spiders `S(2^a, 1^b)`**:
For `a ≥ 2` and `a + b ≥ 3`, `S(2^a, 1^b)` is peg-solvable if and only if `b ≤ a + a % 2`. -/
theorem spider21_isSolvable_iff (a b : ℕ) (ha : 2 ≤ a) (hab : 3 ≤ a + b) :
    IsSolvable (spider21Graph a b) ↔ b ≤ a + a % 2 :=
  ⟨spider21_necessary a b ha, spider21_sufficient a b ha hab⟩

end Spider21

/-! ### Family 2: Diameter-5 Spiders `S(3, 2^a, 1^b)` -/

section Spider321

/-- Vertex type of the diameter-5 spider `S(3, 2^a, 1^b)` with hub, one leg of length 3,
`a` legs of length 2, and `b` legs of length 1. -/
inductive Spider321V (a b : ℕ) where
  | hub
  | leg3_1
  | leg3_2
  | leg3_3
  | leg2Inner (i : Fin a)
  | leg2Leaf (i : Fin a)
  | leg1 (j : Fin b)
  deriving DecidableEq

/-- Canonical equivalence exhibiting `Fintype (Spider321V a b)`. -/
def spider321Equiv (a b : ℕ) : Spider321V a b ≃ Fin 4 ⊕ Fin a ⊕ Fin a ⊕ Fin b where
  toFun
    | .hub => Sum.inl 0
    | .leg3_1 => Sum.inl 1
    | .leg3_2 => Sum.inl 2
    | .leg3_3 => Sum.inl 3
    | .leg2Inner i => Sum.inr (Sum.inl i)
    | .leg2Leaf i => Sum.inr (Sum.inr (Sum.inl i))
    | .leg1 j => Sum.inr (Sum.inr (Sum.inr j))
  invFun
    | Sum.inl ⟨0, _⟩ => .hub
    | Sum.inl ⟨1, _⟩ => .leg3_1
    | Sum.inl ⟨2, _⟩ => .leg3_2
    | Sum.inl ⟨3, _⟩ => .leg3_3
    | Sum.inr (Sum.inl i) => .leg2Inner i
    | Sum.inr (Sum.inr (Sum.inl i)) => .leg2Leaf i
    | Sum.inr (Sum.inr (Sum.inr j)) => .leg1 j
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩ | i | i | j
    · match n, hn with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | _ + 4, hn => omega
    · rfl
    · rfl
    · rfl

instance instFintypeSpider321V (a b : ℕ) : Fintype (Spider321V a b) :=
  Fintype.ofEquiv _ (spider321Equiv a b).symm

lemma card_spider321V (a b : ℕ) : Fintype.card (Spider321V a b) = 4 + 2 * a + b := by
  rw [Fintype.card_congr (spider321Equiv a b)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Exhaustive computable list of all vertices in `Spider321V a b`. -/
def spider321AllV (a b : ℕ) : List (Spider321V a b) :=
  [.hub, .leg3_1, .leg3_2, .leg3_3] ++ ((List.finRange a).map .leg2Inner ++
    (List.finRange a).map .leg2Leaf ++ (List.finRange b).map .leg1)

lemma mem_spider321AllV {a b : ℕ} (v : Spider321V a b) : v ∈ spider321AllV a b := by
  cases v <;> simp [spider321AllV, List.mem_finRange]

/-- Adjacency relation of the spider `S(3, 2^a, 1^b)`. -/
def spider321Adj {a b : ℕ} : Spider321V a b → Spider321V a b → Prop
  | .hub, .leg3_1 => True
  | .leg3_1, .hub => True
  | .leg3_1, .leg3_2 => True
  | .leg3_2, .leg3_1 => True
  | .leg3_2, .leg3_3 => True
  | .leg3_3, .leg3_2 => True
  | .hub, .leg2Inner _ => True
  | .leg2Inner _, .hub => True
  | .leg2Inner i, .leg2Leaf j => i = j
  | .leg2Leaf i, .leg2Inner j => i = j
  | .hub, .leg1 _ => True
  | .leg1 _, .hub => True
  | _, _ => False

instance instDecidableRelSpider321Adj (a b : ℕ) : DecidableRel (@spider321Adj a b) := fun u v => by
  cases u <;> cases v <;> dsimp only [spider321Adj] <;> infer_instance

/-- The diameter-5 spider simple graph `S(3, 2^a, 1^b)`. -/
def spider321Graph (a b : ℕ) : SimpleGraph (Spider321V a b) where
  Adj := spider321Adj
  symm.symm u v h := by
    cases u <;> cases v <;> simp only [spider321Adj] at h ⊢
    · exact h.symm
    · exact h.symm
  loopless.irrefl u h := by
    cases u <;> exact h

instance instDecidableRelSpider321Graph (a b : ℕ) : DecidableRel (spider321Graph a b).Adj :=
  instDecidableRelSpider321Adj a b

/-! #### Embeddings and Inductive Steps for `spider321Graph` -/

/-- Canonical embedding `S(3, 2^a, 1^b) ↪g S(3, 2^(a+2), 1^b)`. -/
def spider321EmbAdd2A (a b : ℕ) : spider321Graph a b ↪g spider321Graph (a + 2) b where
  toFun
    | .hub => .hub
    | .leg3_1 => .leg3_1
    | .leg3_2 => .leg3_2
    | .leg3_3 => .leg3_3
    | .leg2Inner i => .leg2Inner (Fin.castAdd 2 i)
    | .leg2Leaf i => .leg2Leaf (Fin.castAdd 2 i)
    | .leg1 j => .leg1 j
  inj' u v h := by
    cases u <;> cases v <;> simp_all
  map_rel_iff' {u v} := by
    cases u <;> cases v <;>
      first
      | exact Iff.rfl
      | exact ⟨fun h => by
          have h' : Fin.castAdd 2 _ = Fin.castAdd 2 _ := h
          have hv := congrArg Fin.val h'
          exact Fin.ext hv,
          fun h => congrArg (Fin.castAdd 2) h⟩

/-- Canonical embedding `S(3, 2^a, 1^b) ↪g S(3, 2^(a+2), 1^(b+2))`. -/
def spider321EmbAdd2AB (a b : ℕ) : spider321Graph a b ↪g spider321Graph (a + 2) (b + 2) where
  toFun
    | .hub => .hub
    | .leg3_1 => .leg3_1
    | .leg3_2 => .leg3_2
    | .leg3_3 => .leg3_3
    | .leg2Inner i => .leg2Inner (Fin.castAdd 2 i)
    | .leg2Leaf i => .leg2Leaf (Fin.castAdd 2 i)
    | .leg1 j => .leg1 (Fin.castAdd 2 j)
  inj' u v h := by
    cases u <;> cases v <;> simp_all
  map_rel_iff' {u v} := by
    cases u <;> cases v <;>
      first
      | exact Iff.rfl
      | exact ⟨fun h => by
          have h' : Fin.castAdd 2 _ = Fin.castAdd 2 _ := h
          have hv := congrArg Fin.val h'
          exact Fin.ext hv,
          fun h => congrArg (Fin.castAdd 2) h⟩

/-- Inductive step `(a, b) → (a + 2, b)` for `spider321Graph` at hole `leg3_1`. -/
lemma spider321_solvesFrom_add2A {a b : ℕ}
    (hsol : SolvesFrom (spider321Graph a b) .leg3_1) :
    SolvesFrom (spider321Graph (a + 2) b) .leg3_1 := by
  let u₁ : Spider321V (a + 2) b := .leg2Inner ⟨a, by omega⟩
  let v₁ : Spider321V (a + 2) b := .leg2Leaf ⟨a, by omega⟩
  let u₂ : Spider321V (a + 2) b := .leg2Inner ⟨a + 1, by omega⟩
  let v₂ : Spider321V (a + 2) b := .leg2Leaf ⟨a + 1, by omega⟩
  have hnodup : ([.hub, .leg3_1, u₁, v₁, u₂, v₂] : List (Spider321V (a + 2) b)).Nodup := by
    simp [u₁, v₁, u₂, v₂, Fin.ext_iff]
  obtain ⟨js₀, hseq₀⟩ := validSeq_purge_two_leg2 (G := spider321Graph (a + 2) b)
    hnodup trivial trivial rfl trivial rfl
    (Finset.univ.erase Spider321V.leg3_1)
    (Finset.notMem_erase (Spider321V.leg3_1 : Spider321V (a + 2) b) Finset.univ)
    (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [u₁], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [v₁], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [u₂], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [v₂], Finset.mem_univ _⟩)
  have heq : (Finset.univ.erase .leg3_1) \ {u₁, v₁, u₂, v₂} =
      (Finset.univ.erase (Spider321V.leg3_1 : Spider321V a b)).map
        (spider321EmbAdd2A a b).toEmbedding := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    cases x with
    | hub =>
      constructor
      · intro _; exact ⟨.hub, by simp, rfl⟩
      · intro _; simp [u₁, v₁, u₂, v₂]
    | leg3_1 =>
      constructor
      · intro hx; exact (hx.1 rfl).elim
      · rintro ⟨y, hy, he⟩
        cases y with
        | leg3_1 => exact (hy rfl).elim
        | _ => cases he
    | leg3_2 =>
      constructor
      · intro _; exact ⟨.leg3_2, by simp, rfl⟩
      · intro _; simp [u₁, v₁, u₂, v₂]
    | leg3_3 =>
      constructor
      · intro _; exact ⟨.leg3_3, by simp, rfl⟩
      · intro _; simp [u₁, v₁, u₂, v₂]
    | leg2Inner i =>
      constructor
      · intro hx
        have hi1 : i ≠ ⟨a, by omega⟩ := fun h => hx.2 (by simp [u₁, h])
        have hi2 : i ≠ ⟨a + 1, by omega⟩ := fun h => hx.2 (by simp [u₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff i).mpr ⟨hi1, hi2⟩
        exact ⟨.leg2Inner k, by simp, rfl⟩
      · rintro ⟨y, _, he⟩
        cases y with
        | leg2Inner k =>
          have hik : Fin.castAdd 2 k = i := Spider321V.leg2Inner.inj he
          subst hik
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨by simp, ?_⟩
          dsimp only [u₁, v₁, u₂, v₂]
          rintro (h | h | h | h)
          · exact hpair.1 (Spider321V.leg2Inner.inj h)
          · cases h
          · exact hpair.2 (Spider321V.leg2Inner.inj h)
          · cases h
        | _ => cases he
    | leg2Leaf i =>
      constructor
      · intro hx
        have hi1 : i ≠ ⟨a, by omega⟩ := fun h => hx.2 (by simp [v₁, h])
        have hi2 : i ≠ ⟨a + 1, by omega⟩ := fun h => hx.2 (by simp [v₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff i).mpr ⟨hi1, hi2⟩
        exact ⟨.leg2Leaf k, by simp, rfl⟩
      · rintro ⟨y, _, he⟩
        cases y with
        | leg2Leaf k =>
          have hik : Fin.castAdd 2 k = i := Spider321V.leg2Leaf.inj he
          subst hik
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨by simp, ?_⟩
          dsimp only [u₁, v₁, u₂, v₂]
          rintro (h | h | h | h)
          · cases h
          · exact hpair.1 (Spider321V.leg2Leaf.inj h)
          · cases h
          · exact hpair.2 (Spider321V.leg2Leaf.inj h)
        | _ => cases he
    | leg1 j =>
      constructor
      · intro _; exact ⟨.leg1 j, by simp, rfl⟩
      · intro _; simp [u₁, v₁, u₂, v₂]
  rw [heq] at hseq₀
  exact SolvesFrom.of_prefix (spider321EmbAdd2A a b) hseq₀ hsol

/-- Inductive step `(a, b) → (a + 2, b + 2)` for `spider321Graph` at hole `leg3_1`. -/
lemma spider321_solvesFrom_add2AB {a b : ℕ}
    (hsol : SolvesFrom (spider321Graph a b) .leg3_1) :
    SolvesFrom (spider321Graph (a + 2) (b + 2)) .leg3_1 := by
  let u₁ : Spider321V (a + 2) (b + 2) := .leg2Inner ⟨a, by omega⟩
  let v₁ : Spider321V (a + 2) (b + 2) := .leg2Leaf ⟨a, by omega⟩
  let u₂ : Spider321V (a + 2) (b + 2) := .leg2Inner ⟨a + 1, by omega⟩
  let v₂ : Spider321V (a + 2) (b + 2) := .leg2Leaf ⟨a + 1, by omega⟩
  let w₁ : Spider321V (a + 2) (b + 2) := .leg1 ⟨b, by omega⟩
  let w₂ : Spider321V (a + 2) (b + 2) := .leg1 ⟨b + 1, by omega⟩
  have hnodup : ([.hub, .leg3_1, .leg3_2, u₁, v₁, u₂, v₂, w₁, w₂] :
      List (Spider321V (a + 2) (b + 2))).Nodup := by
    simp [u₁, v₁, u₂, v₂, w₁, w₂, Fin.ext_iff]
  obtain ⟨js₀, hseq₀⟩ := validSeq_purge_two_leg2_two_leg1 (G := spider321Graph (a + 2) (b + 2))
    hnodup trivial trivial trivial rfl trivial rfl trivial trivial
    (Finset.univ.erase Spider321V.leg3_1)
    (Finset.notMem_erase (Spider321V.leg3_1 : Spider321V (a + 2) (b + 2)) Finset.univ)
    (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [u₁], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [v₁], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [u₂], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [v₂], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [w₁], Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨by simp [w₂], Finset.mem_univ _⟩)
  have heq : (Finset.univ.erase .leg3_1) \ {u₁, v₁, u₂, v₂, w₁, w₂} =
      (Finset.univ.erase (Spider321V.leg3_1 : Spider321V a b)).map
        (spider321EmbAdd2AB a b).toEmbedding := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    cases x with
    | hub =>
      constructor
      · intro _; exact ⟨.hub, by simp, rfl⟩
      · intro _; simp [u₁, v₁, u₂, v₂, w₁, w₂]
    | leg3_1 =>
      constructor
      · intro hx; exact (hx.1 rfl).elim
      · rintro ⟨y, hy, he⟩
        cases y with
        | leg3_1 => exact (hy rfl).elim
        | _ => cases he
    | leg3_2 =>
      constructor
      · intro _; exact ⟨.leg3_2, by simp, rfl⟩
      · intro _; simp [u₁, v₁, u₂, v₂, w₁, w₂]
    | leg3_3 =>
      constructor
      · intro _; exact ⟨.leg3_3, by simp, rfl⟩
      · intro _; simp [u₁, v₁, u₂, v₂, w₁, w₂]
    | leg2Inner i =>
      constructor
      · intro hx
        have hi1 : i ≠ ⟨a, by omega⟩ := fun h => hx.2 (by simp [u₁, h])
        have hi2 : i ≠ ⟨a + 1, by omega⟩ := fun h => hx.2 (by simp [u₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff i).mpr ⟨hi1, hi2⟩
        exact ⟨.leg2Inner k, by simp, rfl⟩
      · rintro ⟨y, _, he⟩
        cases y with
        | leg2Inner k =>
          have hik : Fin.castAdd 2 k = i := Spider321V.leg2Inner.inj he
          subst hik
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨by simp, ?_⟩
          dsimp only [u₁, v₁, u₂, v₂, w₁, w₂]
          rintro (h | h | h | h | h | h)
          · exact hpair.1 (Spider321V.leg2Inner.inj h)
          · cases h
          · exact hpair.2 (Spider321V.leg2Inner.inj h)
          · cases h
          · cases h
          · cases h
        | _ => cases he
    | leg2Leaf i =>
      constructor
      · intro hx
        have hi1 : i ≠ ⟨a, by omega⟩ := fun h => hx.2 (by simp [v₁, h])
        have hi2 : i ≠ ⟨a + 1, by omega⟩ := fun h => hx.2 (by simp [v₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff i).mpr ⟨hi1, hi2⟩
        exact ⟨.leg2Leaf k, by simp, rfl⟩
      · rintro ⟨y, _, he⟩
        cases y with
        | leg2Leaf k =>
          have hik : Fin.castAdd 2 k = i := Spider321V.leg2Leaf.inj he
          subst hik
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨by simp, ?_⟩
          dsimp only [u₁, v₁, u₂, v₂, w₁, w₂]
          rintro (h | h | h | h | h | h)
          · cases h
          · exact hpair.1 (Spider321V.leg2Leaf.inj h)
          · cases h
          · exact hpair.2 (Spider321V.leg2Leaf.inj h)
          · cases h
          · cases h
        | _ => cases he
    | leg1 j =>
      constructor
      · intro hx
        have hj1 : j ≠ ⟨b, by omega⟩ := fun h => hx.2 (by simp [w₁, h])
        have hj2 : j ≠ ⟨b + 1, by omega⟩ := fun h => hx.2 (by simp [w₂, h])
        obtain ⟨k, rfl⟩ := (fin_castAdd2_mem_iff j).mpr ⟨hj1, hj2⟩
        exact ⟨.leg1 k, by simp, rfl⟩
      · rintro ⟨y, _, he⟩
        cases y with
        | leg1 k =>
          have hjk : Fin.castAdd 2 k = j := Spider321V.leg1.inj he
          subst hjk
          have hpair := (fin_castAdd2_mem_iff (Fin.castAdd 2 k)).mp ⟨k, rfl⟩
          refine ⟨by simp, ?_⟩
          dsimp only [u₁, v₁, u₂, v₂, w₁, w₂]
          rintro (h | h | h | h | h | h)
          · cases h
          · cases h
          · cases h
          · cases h
          · exact hpair.1 (Spider321V.leg1.inj h)
          · exact hpair.2 (Spider321V.leg1.inj h)
        | _ => cases he
  rw [heq] at hseq₀
  exact SolvesFrom.of_prefix (spider321EmbAdd2AB a b) hseq₀ hsol

/-! #### Base Cases and Sufficiency for `spider321Graph` -/

private lemma spider321_base_1_1 : SolvesFrom (spider321Graph 1 1) .leg3_1 := by
  let js : List (Jump (spider321Graph 1 1)) := [
    ⟨.leg3_3, .leg3_2, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.hub, .leg3_1, .leg3_2, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 0, .leg2Inner 0, .hub, rfl, trivial, by decide⟩,
    ⟨.leg1 0, .hub, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.leg3_2, .leg3_1, .hub, trivial, trivial, by decide⟩
  ]
  let s₀ : Spider321V 1 1 → Bool := fun v => decide (v ≠ .leg3_1)
  have hseq := validSeq_of_checkSeqBool (spider321AllV 1 1) mem_spider321AllV .hub js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) = Finset.univ.erase .leg3_1 := by
    ext v; simp [s₀]
  rw [heq] at hseq
  exact ⟨.hub, js, hseq⟩

private lemma spider321_base_1_2 : SolvesFrom (spider321Graph 1 2) .leg3_1 := by
  let js : List (Jump (spider321Graph 1 2)) := [
    ⟨.leg1 0, .hub, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.leg3_2, .leg3_1, .hub, trivial, trivial, by decide⟩,
    ⟨.leg1 1, .hub, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 0, .leg2Inner 0, .hub, rfl, trivial, by decide⟩,
    ⟨.hub, .leg3_1, .leg3_2, trivial, trivial, by decide⟩,
    ⟨.leg3_3, .leg3_2, .leg3_1, trivial, trivial, by decide⟩
  ]
  let s₀ : Spider321V 1 2 → Bool := fun v => decide (v ≠ .leg3_1)
  have hseq := validSeq_of_checkSeqBool (spider321AllV 1 2) mem_spider321AllV .leg3_1 js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) = Finset.univ.erase .leg3_1 := by
    ext v; simp [s₀]
  rw [heq] at hseq
  exact ⟨.leg3_1, js, hseq⟩

private lemma spider321_base_2_0 : SolvesFrom (spider321Graph 2 0) .leg3_1 := by
  let js : List (Jump (spider321Graph 2 0)) := [
    ⟨.leg2Inner 0, .hub, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 1, .leg2Inner 1, .hub, rfl, trivial, by decide⟩,
    ⟨.leg3_1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩,
    ⟨.leg3_3, .leg3_2, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 0, .leg2Inner 0, .hub, rfl, trivial, by decide⟩,
    ⟨.leg3_1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩
  ]
  let s₀ : Spider321V 2 0 → Bool := fun v => decide (v ≠ .leg3_1)
  have hseq := validSeq_of_checkSeqBool (spider321AllV 2 0) mem_spider321AllV (.leg2Inner 0) js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) = Finset.univ.erase .leg3_1 := by
    ext v; simp [s₀]
  rw [heq] at hseq
  exact ⟨.leg2Inner 0, js, hseq⟩

private lemma spider321_base_2_1 : SolvesFrom (spider321Graph 2 1) .leg3_1 := by
  let js : List (Jump (spider321Graph 2 1)) := [
    ⟨.leg3_3, .leg3_2, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.hub, .leg3_1, .leg3_2, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 0, .leg2Inner 0, .hub, rfl, trivial, by decide⟩,
    ⟨.leg2Inner 1, .hub, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.leg3_2, .leg3_1, .hub, trivial, trivial, by decide⟩,
    ⟨.leg1 0, .hub, .leg2Inner 1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 1, .leg2Inner 1, .hub, rfl, trivial, by decide⟩
  ]
  let s₀ : Spider321V 2 1 → Bool := fun v => decide (v ≠ .leg3_1)
  have hseq := validSeq_of_checkSeqBool (spider321AllV 2 1) mem_spider321AllV .hub js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) = Finset.univ.erase .leg3_1 := by
    ext v; simp [s₀]
  rw [heq] at hseq
  exact ⟨.hub, js, hseq⟩

private lemma spider321_base_2_2 : SolvesFrom (spider321Graph 2 2) .leg3_1 := by
  let js : List (Jump (spider321Graph 2 2)) := [
    ⟨.leg2Inner 0, .hub, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.leg3_2, .leg3_1, .hub, trivial, trivial, by decide⟩,
    ⟨.leg1 0, .hub, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 1, .leg2Inner 1, .hub, rfl, trivial, by decide⟩,
    ⟨.leg1 1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 0, .leg2Inner 0, .hub, rfl, trivial, by decide⟩,
    ⟨.hub, .leg3_1, .leg3_2, trivial, trivial, by decide⟩,
    ⟨.leg3_3, .leg3_2, .leg3_1, trivial, trivial, by decide⟩
  ]
  let s₀ : Spider321V 2 2 → Bool := fun v => decide (v ≠ .leg3_1)
  have hseq := validSeq_of_checkSeqBool (spider321AllV 2 2) mem_spider321AllV .leg3_1 js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) = Finset.univ.erase .leg3_1 := by
    ext v; simp [s₀]
  rw [heq] at hseq
  exact ⟨.leg3_1, js, hseq⟩

private lemma spider321_base_3_0 : SolvesFrom (spider321Graph 3 0) .leg3_1 := by
  let js : List (Jump (spider321Graph 3 0)) := [
    ⟨.leg2Inner 0, .hub, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 1, .leg2Inner 1, .hub, rfl, trivial, by decide⟩,
    ⟨.leg3_1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩,
    ⟨.leg3_3, .leg3_2, .leg3_1, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 0, .leg2Inner 0, .hub, rfl, trivial, by decide⟩,
    ⟨.leg3_1, .hub, .leg2Inner 0, trivial, trivial, by decide⟩,
    ⟨.leg2Leaf 2, .leg2Inner 2, .hub, rfl, trivial, by decide⟩,
    ⟨.leg2Inner 0, .hub, .leg3_1, trivial, trivial, by decide⟩
  ]
  let s₀ : Spider321V 3 0 → Bool := fun v => decide (v ≠ .leg3_1)
  have hseq := validSeq_of_checkSeqBool (spider321AllV 3 0) mem_spider321AllV .leg3_1 js s₀ rfl
  have heq : Finset.univ.filter (fun v => s₀ v = true) = Finset.univ.erase .leg3_1 := by
    ext v; simp [s₀]
  rw [heq] at hseq
  exact ⟨.leg3_1, js, hseq⟩

private lemma spider321_solvesFrom (a b : ℕ) (ha : 1 ≤ a) (hab : 2 ≤ a + b)
    (hle : b ≤ a + a % 2) : SolvesFrom (spider321Graph a b) .leg3_1 := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    match a with
    | 0 => omega
    | 1 =>
      match b with
      | 0 => omega
      | 1 => exact spider321_base_1_1
      | 2 => exact spider321_base_1_2
      | _ + 3 => omega
    | 2 =>
      match b with
      | 0 => exact spider321_base_2_0
      | 1 => exact spider321_base_2_1
      | 2 => exact spider321_base_2_2
      | _ + 3 => omega
    | 3 =>
      match b with
      | 0 => exact spider321_base_3_0
      | 1 => exact spider321_solvesFrom_add2A spider321_base_1_1
      | 2 => exact spider321_solvesFrom_add2A spider321_base_1_2
      | 3 => exact spider321_solvesFrom_add2AB spider321_base_1_1
      | 4 => exact spider321_solvesFrom_add2AB spider321_base_1_2
      | _ + 5 => omega
    | a' + 4 =>
      by_cases hb3 : 3 ≤ b
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        exact spider321_solvesFrom_add2AB (a := a' + 2) (b := b')
          (ih (a' + 2) (by omega) b' (by omega) (by omega) (by omega))
      · exact spider321_solvesFrom_add2A (a := a' + 2) (b := b)
          (ih (a' + 2) (by omega) b (by omega) (by omega) (by omega))

private lemma spider321_sufficient (a b : ℕ) (ha : 1 ≤ a) (hab : 2 ≤ a + b)
    (hle : b ≤ a + a % 2) : IsSolvable (spider321Graph a b) :=
  (spider321_solvesFrom a b ha hab hle).isSolvable

/-! #### Necessity for `spider321Graph` -/

private def spider321A (a b : ℕ) : Finset (Spider321V a b) :=
  insert .hub (insert .leg3_2 (Finset.univ.image Spider321V.leg2Leaf))

private def spider321B (a b : ℕ) : Finset (Spider321V a b) :=
  insert .leg3_1 (insert .leg3_3
    (Finset.univ.image Spider321V.leg2Inner ∪ Finset.univ.image Spider321V.leg1))

private lemma spider321_isBipartite (a b : ℕ) :
    (spider321Graph a b).IsBipartiteWith (spider321A a b : Set (Spider321V a b))
      (spider321B a b : Set (Spider321V a b)) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v hvA hvB
    simp only [Finset.mem_coe, spider321A, spider321B, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at hvA hvB
    rcases hvA with rfl | rfl | ⟨_, rfl⟩ <;>
      rcases hvB with h | h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  · intro u v hadj
    cases u <;> cases v <;> simp only [spider321Graph, spider321Adj] at hadj
    · exact Or.inl ⟨by simp [spider321A], by simp [spider321B]⟩
    · exact Or.inl ⟨by simp [spider321A], by simp [spider321B]⟩
    · exact Or.inl ⟨by simp [spider321A], by simp [spider321B]⟩
    · exact Or.inr ⟨by simp [spider321B], by simp [spider321A]⟩
    · exact Or.inr ⟨by simp [spider321B], by simp [spider321A]⟩
    · exact Or.inl ⟨by simp [spider321A], by simp [spider321B]⟩
    · exact Or.inl ⟨by simp [spider321A], by simp [spider321B]⟩
    · exact Or.inr ⟨by simp [spider321B], by simp [spider321A]⟩
    · exact Or.inr ⟨by simp [spider321B], by simp [spider321A]⟩
    · exact Or.inr ⟨by simp [spider321B], by simp [spider321A]⟩
    · exact Or.inl ⟨by simp [spider321A], by simp [spider321B]⟩
    · exact Or.inr ⟨by simp [spider321B], by simp [spider321A]⟩

private lemma spider321A_card (a b : ℕ) : (spider321A a b).card = a + 2 := by
  unfold spider321A
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h => Spider321V.leg2Leaf.inj h),
    Finset.card_univ, Fintype.card_fin]

private lemma spider321_degree_leg3_1 (a b : ℕ) :
    (spider321Graph a b).degree .leg3_1 = 2 := by
  rw [← (spider321Graph a b).card_neighborFinset_eq_degree]
  have hnb : (spider321Graph a b).neighborFinset .leg3_1 = {.hub, .leg3_2} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases u <;> simp [spider321Graph, spider321Adj]
  rw [hnb, Finset.card_pair (by simp)]

private lemma spider321_degree_leg3_3 (a b : ℕ) :
    (spider321Graph a b).degree .leg3_3 = 1 := by
  rw [← (spider321Graph a b).card_neighborFinset_eq_degree]
  have hnb : (spider321Graph a b).neighborFinset .leg3_3 = {.leg3_2} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases u <;> simp [spider321Graph, spider321Adj]
  rw [hnb, Finset.card_singleton]

private lemma spider321_degree_leg2Inner (a b : ℕ) (i : Fin a) :
    (spider321Graph a b).degree (.leg2Inner i) = 2 := by
  rw [← (spider321Graph a b).card_neighborFinset_eq_degree]
  have hnb : (spider321Graph a b).neighborFinset (.leg2Inner i) = {.hub, .leg2Leaf i} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases u <;> simp [spider321Graph, spider321Adj, eq_comm]
  rw [hnb, Finset.card_pair (by simp)]

private lemma spider321_degree_leg1 (a b : ℕ) (j : Fin b) :
    (spider321Graph a b).degree (.leg1 j) = 1 := by
  rw [← (spider321Graph a b).card_neighborFinset_eq_degree]
  have hnb : (spider321Graph a b).neighborFinset (.leg1 j) = {.hub} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases u <;> simp [spider321Graph, spider321Adj]
  rw [hnb, Finset.card_singleton]

private lemma spider321_leavesIn_B_eq (a b : ℕ) :
    leavesIn (spider321Graph a b) (spider321B a b) =
      insert .leg3_3 (Finset.univ.image Spider321V.leg1) := by
  ext v
  simp only [leavesIn, spider321B, Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and]
  cases v with
  | hub => simp
  | leg3_1 => simp [spider321_degree_leg3_1]
  | leg3_2 => simp
  | leg3_3 => simp [spider321_degree_leg3_3]
  | leg2Inner _ => simp [spider321_degree_leg2Inner]
  | leg2Leaf _ => simp
  | leg1 _ => simp [spider321_degree_leg1]

private lemma spider321_leavesIn_B_card (a b : ℕ) :
    (leavesIn (spider321Graph a b) (spider321B a b)).card = b + 1 := by
  rw [spider321_leavesIn_B_eq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h => Spider321V.leg1.inj h),
    Finset.card_univ, Fintype.card_fin]

private lemma spider321_leg3_3_nonleaf_src (a b : ℕ) :
    ∀ j : Jump (spider321Graph a b), j.z = .leg3_3 →
      j.x ∉ leavesIn (spider321Graph a b) (spider321B a b) := by
  rintro ⟨x, y, z, hxy, hyz, hxz⟩ rfl
  cases y <;> simp [spider321Graph, spider321Adj] at hyz
  cases x <;> simp [spider321Graph, spider321Adj] at hxy
  · rw [spider321_leavesIn_B_eq]; simp
  · exact (hxz rfl).elim

private def spider321Mod3Weight {a b : ℕ} (v : Spider321V a b) : ℤ :=
  if v = .hub ∨ v = .leg3_3 then 0 else 1

private lemma spider321Mod3Weight_jump_even {a b : ℕ} (j : Jump (spider321Graph a b)) :
    (spider321Mod3Weight j.x + spider321Mod3Weight j.y + spider321Mod3Weight j.z) % 2 = 0 := by
  rcases j with ⟨x, y, z, hxy, hyz, hxz⟩
  cases y with
  | hub =>
    cases x <;> cases z <;> simp [spider321Graph, spider321Adj] at hxy hyz <;>
      simp [spider321Mod3Weight]
  | leg3_1 =>
    cases x <;> cases z <;> simp [spider321Graph, spider321Adj] at hxy hyz
    · exact (hxz rfl).elim
    · simp [spider321Mod3Weight]
    · simp [spider321Mod3Weight]
    · exact (hxz rfl).elim
  | leg3_2 =>
    cases x <;> cases z <;> simp [spider321Graph, spider321Adj] at hxy hyz
    · exact (hxz rfl).elim
    · simp [spider321Mod3Weight]
    · simp [spider321Mod3Weight]
    · exact (hxz rfl).elim
  | leg3_3 =>
    cases x <;> cases z <;> simp [spider321Graph, spider321Adj] at hxy hyz
    exact (hxz rfl).elim
  | leg2Inner _ =>
    cases x <;> cases z <;> simp [spider321Graph, spider321Adj] at hxy hyz
    · exact (hxz rfl).elim
    · simp [spider321Mod3Weight]
    · simp [spider321Mod3Weight]
    · subst hxy hyz; exact (hxz rfl).elim
  | leg2Leaf _ =>
    cases x <;> cases z <;> simp [spider321Graph, spider321Adj] at hxy hyz
    subst hxy hyz; exact (hxz rfl).elim
  | leg1 _ =>
    cases x <;> cases z <;> simp [spider321Graph, spider321Adj] at hxy hyz
    exact (hxz rfl).elim

private lemma spider321_potential_univ (a b : ℕ) :
    potential (@spider321Mod3Weight a b) Finset.univ = 2 + 2 * (a : ℤ) + (b : ℤ) := by
  have hfun : ∀ v : Spider321V a b,
      spider321Mod3Weight v =
        (1 : ℤ) - (if v = .hub then (1 : ℤ) else 0) - (if v = .leg3_3 then (1 : ℤ) else 0) := by
    intro v; cases v <;> simp [spider321Mod3Weight]
  unfold potential
  simp_rw [hfun]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_spider321V,
    Fintype.sum_ite_eq' (Spider321V.hub : Spider321V a b) (fun _ => (1 : ℤ)),
    Fintype.sum_ite_eq' (Spider321V.leg3_3 : Spider321V a b) (fun _ => (1 : ℤ))]
  simp only [nsmul_eq_mul, mul_one]
  push_cast
  omega

private lemma spider321_necessary (a b : ℕ)
    (hsolv : IsSolvable (spider321Graph a b)) : b ≤ a + a % 2 := by
  rcases hsolv with ⟨h, f, js, hseq⟩
  have hcard : 4 ≤ Fintype.card (Spider321V a b) := by
    rw [card_spider321V]; omega
  have hv_mem : (.leg3_3 : Spider321V a b) ∈ leavesIn (spider321Graph a b) (spider321B a b) := by
    rw [spider321_leavesIn_B_eq]; simp
  have hbnd := bipartite_leaf_card_add_endpoints_and_nonleaf_src_le (spider321Graph a b)
    (spider321A a b) (spider321B a b) (spider321_isBipartite a b) hcard
    .leg3_3 hv_mem (spider321_leg3_3_nonleaf_src a b) hseq
  rw [spider321_leavesIn_B_card, spider321A_card] at hbnd
  by_cases hba : b ≤ a
  · omega
  · have hbeq : b = a + 1 := by omega
    have hhA : h ∉ spider321A a b := by
      intro hh
      rw [ite_eq_left hh] at hbnd
      omega
    have hfA : f ∉ spider321A a b := by
      intro hf
      rw [ite_eq_left hf] at hbnd
      omega
    have hh3 : h ≠ .leg3_3 := by
      intro hh
      rw [ite_eq_left hh] at hbnd
      omega
    have hf3 : f ≠ .leg3_3 := by
      intro hf
      rw [ite_eq_left hf] at hbnd
      omega
    have hwh : spider321Mod3Weight h = 1 := by
      unfold spider321Mod3Weight
      have hne : ¬ (h = .hub ∨ h = .leg3_3) := by
        rintro (rfl | rfl)
        · exact hhA (by simp [spider321A])
        · exact hh3 rfl
      exact ite_eq_right hne
    have hwf : spider321Mod3Weight f = 1 := by
      unfold spider321Mod3Weight
      have hne : ¬ (f = .hub ∨ f = .leg3_3) := by
        rintro (rfl | rfl)
        · exact hfA (by simp [spider321A])
        · exact hf3 rfl
      exact ite_eq_right hne
    have hmod := hseq.potential_mod_two_eq spider321Mod3Weight spider321Mod3Weight_jump_even
    have hstart : potential (@spider321Mod3Weight a b) (Finset.univ.erase h) =
        2 + 2 * (a : ℤ) + (b : ℤ) - 1 := by
      have huniv := spider321_potential_univ a b
      have hadd := Finset.add_sum_erase Finset.univ (@spider321Mod3Weight a b) (Finset.mem_univ h)
      unfold potential at huniv ⊢
      omega
    have hend : potential (@spider321Mod3Weight a b) {f} = 1 := by
      unfold potential
      rw [Finset.sum_singleton, hwf]
    rw [hstart, hend] at hmod
    omega

/-- **Sharp Characterization of Diameter-5 Spiders `S(3, 2^a, 1^b)`**:
For `a ≥ 1` and `a + b ≥ 2`, `S(3, 2^a, 1^b)` is peg-solvable if and only if `b ≤ a + a % 2`. -/
theorem spider321_isSolvable_iff (a b : ℕ) (ha : 1 ≤ a) (hab : 2 ≤ a + b) :
    IsSolvable (spider321Graph a b) ↔ b ≤ a + a % 2 :=
  ⟨spider321_necessary a b, spider321_sufficient a b ha hab⟩

end Spider321

end Frontier.PegSolitaire

end
