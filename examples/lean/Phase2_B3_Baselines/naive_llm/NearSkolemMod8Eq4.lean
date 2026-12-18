module

public import Frontier.Runs.Run_phase2_b3_naive_llm_2r.NearSkolemMod8
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-- Explicit order-7 triple-hooked 4-near Skolem sequence on `{1, ..., 15}` with hooks at
`{4, 8, 12}`: `[5, 3, 7, 0, 3, 5, 6, 0, 2, 7, 2, 0, 6, 1, 1]`. -/
def nearSkolem4 (p : ℕ) : ℕ :=
  match p with
  | 1 => 5
  | 2 => 3
  | 3 => 7
  | 4 => 0
  | 5 => 3
  | 6 => 5
  | 7 => 6
  | 8 => 0
  | 9 => 2
  | 10 => 7
  | 11 => 2
  | 12 => 0
  | 13 => 6
  | 14 => 1
  | 15 => 1
  | _ => 0

theorem nearSkolem4_spec : IsTripleHookedNearSkolem 4 nearSkolem4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp1 hp2
    interval_cases p <;> simp [nearSkolem4]
  · intro p hp1 hp2
    interval_cases p <;> simp [nearSkolem4]
  · intro d hd1 hd2 hdm
    interval_cases d
    · refine ⟨14, by omega, by omega, ?_⟩
      intro p hp1 hp2; interval_cases p <;> simp [nearSkolem4]
    · refine ⟨9, by omega, by omega, ?_⟩
      intro p hp1 hp2; interval_cases p <;> simp [nearSkolem4]
    · refine ⟨2, by omega, by omega, ?_⟩
      intro p hp1 hp2; interval_cases p <;> simp [nearSkolem4]
    · contradiction
    · refine ⟨1, by omega, by omega, ?_⟩
      intro p hp1 hp2; interval_cases p <;> simp [nearSkolem4]
    · refine ⟨7, by omega, by omega, ?_⟩
      intro p hp1 hp2; interval_cases p <;> simp [nearSkolem4]
    · refine ⟨3, by omega, by omega, ?_⟩
      intro p hp1 hp2; interval_cases p <;> simp [nearSkolem4]

/-- Mod-3 split parameter `s` for the double-rainbow decomposition of Block 1 in `liftEven`. -/
def rainbowParam (k : ℕ) : ℕ :=
  if k % 3 = 0 then (2 * k - 9) / 3
  else if k % 3 = 1 then (2 * k - 11) / 3
  else (2 * k - 10) / 3

theorem rainbowParam_spec (k : ℕ) (hk : 6 ≤ k) :
    1 ≤ rainbowParam k ∧ rainbowParam k + 5 ≤ k ∧
    ((k % 3 = 0 ∧ 3 * rainbowParam k + 9 = 2 * k) ∨
     (k % 3 = 1 ∧ 3 * rainbowParam k + 11 = 2 * k) ∨
     (k % 3 = 2 ∧ 3 * rainbowParam k + 10 = 2 * k)) := by
  unfold rainbowParam
  split_ifs with h0 h1
  · refine ⟨by omega, by omega, Or.inl ⟨h0, by omega⟩⟩
  · refine ⟨by omega, by omega, Or.inr (Or.inl ⟨h1, by omega⟩)⟩
  · refine ⟨by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

/-- Values of `liftEven` on the 6-position core `{1, 2, s + 4, s + 5, s + 6, s + 7}` of Block 1,
covering differences `{1, 2k - 7 - 2s, 2k - 5 - 2s}`. -/
def midCore (k s p : ℕ) : ℕ :=
  let d1 := 2 * k - 7 - 2 * s
  let d2 := 2 * k - 5 - 2 * s
  if k % 3 = 0 then
    if p = 1 then d2
    else if p = 2 then d1
    else if p = s + 4 then d1
    else if p = s + 5 then d2
    else 1
  else if k % 3 = 1 then
    if p = 1 then d2
    else if p = 2 then d1
    else if p = s + 6 then d1
    else if p = s + 7 then d2
    else 1
  else
    if p = 1 then d1
    else if p = 2 then d2
    else if p = s + 4 then d1
    else if p = s + 7 then d2
    else 1

theorem midCore_mem (k s p : ℕ) :
    midCore k s p = 1 ∨ midCore k s p = 2 * k - 7 - 2 * s ∨ midCore k s p = 2 * k - 5 - 2 * s := by
  unfold midCore
  split_ifs <;> simp

theorem midCore_pairs (k s : ℕ) (hk : 6 ≤ k)
    (hmod : (k % 3 = 0 ∧ 3 * s + 9 = 2 * k) ∨
      (k % 3 = 1 ∧ 3 * s + 11 = 2 * k) ∨
      (k % 3 = 2 ∧ 3 * s + 10 = 2 * k))
    (d : ℕ) (hd : d = 1 ∨ d = 2 * k - 7 - 2 * s ∨ d = 2 * k - 5 - 2 * s) :
    ∃ a, 1 ≤ a ∧ a + d ≤ 8 * k - 1 ∧
      (a = 1 ∨ a = 2 ∨ (s + 4 ≤ a ∧ a ≤ s + 7)) ∧
      (a + d = 1 ∨ a + d = 2 ∨ (s + 4 ≤ a + d ∧ a + d ≤ s + 7)) ∧
      ∀ p, (p = 1 ∨ p = 2 ∨ (s + 4 ≤ p ∧ p ≤ s + 7)) →
        (midCore k s p = d ↔ p = a ∨ p = a + d) := by
  rcases hmod with ⟨h0, heq⟩ | ⟨h1, heq⟩ | ⟨h2, heq⟩
  · rcases hd with rfl | rfl | rfl
    · refine ⟨s + 6, by omega, by omega, by omega, by omega, ?_⟩
      intro p hp; unfold midCore; simp only [h0, ↓reduceIte]; split_ifs <;> omega
    · refine ⟨2, by omega, by omega, by omega, by omega, ?_⟩
      intro p hp; unfold midCore; simp only [h0, ↓reduceIte]; split_ifs <;> omega
    · refine ⟨1, by omega, by omega, by omega, by omega, ?_⟩
      intro p hp; unfold midCore; simp only [h0, ↓reduceIte]; split_ifs <;> omega
  · have h0 : ¬(k % 3 = 0) := by omega
    rcases hd with rfl | rfl | rfl
    · refine ⟨s + 4, by omega, by omega, by omega, by omega, ?_⟩
      intro p hp; unfold midCore; simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]; split_ifs <;> omega
    · refine ⟨2, by omega, by omega, by omega, by omega, ?_⟩
      intro p hp; unfold midCore; simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]; split_ifs <;> omega
    · refine ⟨1, by omega, by omega, by omega, by omega, ?_⟩
      intro p hp; unfold midCore; simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]; split_ifs <;> omega
  · have h0 : ¬(k % 3 = 0) := by omega
    have h1 : ¬(k % 3 = 1) := by omega
    rcases hd with rfl | rfl | rfl
    · refine ⟨s + 5, by omega, by omega, by omega, by omega, ?_⟩
      intro p hp; unfold midCore; simp only [h0, h1, ↓reduceIte]; split_ifs <;> omega
    · refine ⟨1, by omega, by omega, by omega, by omega, ?_⟩
      intro p hp; unfold midCore; simp only [h0, h1, ↓reduceIte]; split_ifs <;> omega
    · refine ⟨2, by omega, by omega, by omega, by omega, ?_⟩
      intro p hp; unfold midCore; simp only [h0, h1, ↓reduceIte]; split_ifs <;> omega

/-- Explicit piecewise-linear lift parameterized by split parameter `s`. -/
def liftEvenWith (k s : ℕ) (e : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p ≤ 2 then midCore k s p
  else if p = 3 then 2 * k - 1
  else if p ≤ s + 3 then 2 * k + 3 - 2 * p
  else if p ≤ s + 7 then midCore k s p
  else if p ≤ k + 2 then 2 * k + 7 - 2 * p
  else if p = k + 3 then 2 * k - 3
  else if p = k + 4 then 3 * k - 1
  else if p ≤ 2 * k - 1 - s then 2 * p - (2 * k + 7)
  else if p ≤ 2 * k - 1 then 2 * p - (2 * k + 3)
  else if p = 2 * k then 0
  else if p = 2 * k + 1 then 2 * k + 1
  else if p = 2 * k + 2 then 2 * k - 1
  else if p ≤ 3 * k - 1 then p - 1
  else if p = 3 * k then 2 * k - 3
  else if p ≤ 4 * k - 2 then p - 1
  else if p = 4 * k - 1 then 4 * k - 1
  else if p = 4 * k then 0
  else if p = 4 * k + 1 then 4 * k - 2
  else if p = 4 * k + 2 then 2 * k + 1
  else if p = 4 * k + 3 then 3 * k - 1
  else if p ≤ 8 * k - 4 then
    if p % 2 = 0 then 2 * e ((p - (4 * k + 2)) / 2)
    else if p = 6 * k - 1 then 2 * k - 2
    else (p - 1) / 2
  else if p = 8 * k - 3 then 2 * k - 2
  else if p = 8 * k - 2 then 4 * k - 1
  else 4 * k - 2

/-- Explicit piecewise-linear lift of a midpoint-extended Skolem sequence `e` of order `k - 2`
to a triple-hooked near-Skolem sequence for `m = 2k` (`k ≥ 6`). -/
def liftEven (k : ℕ) (e : ℕ → ℕ) (p : ℕ) : ℕ :=
  liftEvenWith k (rainbowParam k) e p

theorem liftEvenWith_cases (k s : ℕ) (hk : 6 ≤ k) (hs1 : 1 ≤ s) (hs2 : s + 5 ≤ k)
    (e : ℕ → ℕ) (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 8 * k - 1) :
    ((p = 1 ∨ p = 2 ∨ (s + 4 ≤ p ∧ p ≤ s + 7)) ∧ liftEvenWith k s e p = midCore k s p) ∨
    (4 ≤ p ∧ p ≤ s + 3 ∧ liftEvenWith k s e p = 2 * k + 3 - 2 * p) ∨
    (s + 8 ≤ p ∧ p ≤ k + 2 ∧ liftEvenWith k s e p = 2 * k + 7 - 2 * p) ∨
    (k + 5 ≤ p ∧ p ≤ 2 * k - 1 - s ∧ liftEvenWith k s e p = 2 * p - (2 * k + 7)) ∨
    (2 * k - s ≤ p ∧ p ≤ 2 * k - 1 ∧ liftEvenWith k s e p = 2 * p - (2 * k + 3)) ∨
    ((p = 2 * k ∨ p = 4 * k) ∧ liftEvenWith k s e p = 0) ∨
    ((p = 3 ∨ p = 2 * k + 2) ∧ liftEvenWith k s e p = 2 * k - 1) ∨
    ((p = k + 3 ∨ p = 3 * k) ∧ liftEvenWith k s e p = 2 * k - 3) ∨
    ((p = k + 4 ∨ p = 4 * k + 3) ∧ liftEvenWith k s e p = 3 * k - 1) ∨
    ((p = 2 * k + 1 ∨ p = 4 * k + 2) ∧ liftEvenWith k s e p = 2 * k + 1) ∨
    ((p = 4 * k + 1 ∨ p = 8 * k - 1) ∧ liftEvenWith k s e p = 4 * k - 2) ∨
    ((p = 4 * k - 1 ∨ p = 8 * k - 2) ∧ liftEvenWith k s e p = 4 * k - 1) ∨
    ((p = 6 * k - 1 ∨ p = 8 * k - 3) ∧ liftEvenWith k s e p = 2 * k - 2) ∨
    (2 * k + 3 ≤ p ∧ p ≤ 4 * k - 2 ∧ p ≠ 3 * k ∧ liftEvenWith k s e p = p - 1) ∨
    (4 * k + 5 ≤ p ∧ p ≤ 8 * k - 5 ∧ p % 2 = 1 ∧ p ≠ 6 * k - 1 ∧
      liftEvenWith k s e p = (p - 1) / 2) ∨
    (4 * k + 4 ≤ p ∧ p ≤ 8 * k - 4 ∧ p % 2 = 0 ∧
      liftEvenWith k s e p = 2 * e ((p - (4 * k + 2)) / 2)) := by
  generalize hv : liftEvenWith k s e p = v
  unfold liftEvenWith at hv
  by_cases h1 : p ≤ 2
  · simp only [h1, ↓reduceIte] at hv
    exact Or.inl ⟨by omega, by omega⟩
  simp only [h1, ↓reduceIte] at hv
  by_cases h2 : p = 3
  · simp only [h2, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  simp only [h2, ↓reduceIte] at hv
  by_cases h3 : p ≤ s + 3
  · simp only [h3, ↓reduceIte] at hv
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  simp only [h3, ↓reduceIte] at hv
  by_cases h4 : p ≤ s + 7
  · simp only [h4, ↓reduceIte] at hv
    exact Or.inl ⟨by omega, by omega⟩
  simp only [h4, ↓reduceIte] at hv
  by_cases h5 : p ≤ k + 2
  · simp only [h5, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  simp only [h5, ↓reduceIte] at hv
  by_cases h6 : p = k + 3
  · simp only [h6, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
  simp only [h6, ↓reduceIte] at hv
  by_cases h7 : p = k + 4
  · simp only [h7, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))
  simp only [h7, ↓reduceIte] at hv
  by_cases h8 : p ≤ 2 * k - 1 - s
  · simp only [h8, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
  simp only [h8, ↓reduceIte] at hv
  by_cases h9 : p ≤ 2 * k - 1
  · simp only [h9, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
  simp only [h9, ↓reduceIte] at hv
  by_cases h10 : p = 2 * k
  · simp only [h10, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  simp only [h10, ↓reduceIte] at hv
  by_cases h11 : p = 2 * k + 1
  · simp only [h11, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))
  simp only [h11, ↓reduceIte] at hv
  by_cases h12 : p = 2 * k + 2
  · simp only [h12, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  simp only [h12, ↓reduceIte] at hv
  by_cases h13 : p ≤ 3 * k - 1
  · simp only [h13, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))
  simp only [h13, ↓reduceIte] at hv
  by_cases h14 : p = 3 * k
  · simp only [h14, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
  simp only [h14, ↓reduceIte] at hv
  by_cases h15 : p ≤ 4 * k - 2
  · simp only [h15, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))))))
  simp only [h15, ↓reduceIte] at hv
  by_cases h16 : p = 4 * k - 1
  · simp only [h16, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))))
  simp only [h16, ↓reduceIte] at hv
  by_cases h17 : p = 4 * k
  · simp only [h17, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  simp only [h17, ↓reduceIte] at hv
  by_cases h18 : p = 4 * k + 1
  · simp only [h18, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))
  simp only [h18, ↓reduceIte] at hv
  by_cases h19 : p = 4 * k + 2
  · simp only [h19, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))
  simp only [h19, ↓reduceIte] at hv
  by_cases h20 : p = 4 * k + 3
  · simp only [h20, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))
  simp only [h20, ↓reduceIte] at hv
  by_cases h21 : p ≤ 8 * k - 4
  · simp only [h21, ↓reduceIte] at hv
    by_cases h21e : p % 2 = 0
    · simp only [h21e, ↓reduceIte] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h21e, by omega⟩))))))))))))))
    · simp only [h21e, ↓reduceIte] at hv
      by_cases h21m : p = 6 * k - 1
      · simp only [h21m, ↓reduceIte] at hv
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))
      · simp only [h21m, ↓reduceIte] at hv
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h21m, by omega⟩))))))))))))))
  simp only [h21, ↓reduceIte] at hv
  by_cases h22 : p = 8 * k - 3
  · simp only [h22, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))
  simp only [h22, ↓reduceIte] at hv
  by_cases h23 : p = 8 * k - 2
  · simp only [h23, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))))
  simp only [h23, ↓reduceIte] at hv
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))

theorem liftEvenWith_cases_bd (k s : ℕ) (hk : 6 ≤ k) (hs1 : 1 ≤ s) (hs2 : s + 5 ≤ k)
    (e : ℕ → ℕ) (he_le : ∀ u, 1 ≤ u → u ≤ 2 * (k - 2) + 1 → e u ≤ k - 2)
    (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 8 * k - 1) :
    ((p = 1 ∨ p = 2 ∨ (s + 4 ≤ p ∧ p ≤ s + 7)) ∧
      (liftEvenWith k s e p = 1 ∨ liftEvenWith k s e p = 2 * k - 7 - 2 * s ∨
        liftEvenWith k s e p = 2 * k - 5 - 2 * s)) ∨
    (4 ≤ p ∧ p ≤ s + 3 ∧ liftEvenWith k s e p = 2 * k + 3 - 2 * p) ∨
    (s + 8 ≤ p ∧ p ≤ k + 2 ∧ liftEvenWith k s e p = 2 * k + 7 - 2 * p) ∨
    (k + 5 ≤ p ∧ p ≤ 2 * k - 1 - s ∧ liftEvenWith k s e p = 2 * p - (2 * k + 7)) ∨
    (2 * k - s ≤ p ∧ p ≤ 2 * k - 1 ∧ liftEvenWith k s e p = 2 * p - (2 * k + 3)) ∨
    ((p = 2 * k ∨ p = 4 * k) ∧ liftEvenWith k s e p = 0) ∨
    ((p = 3 ∨ p = 2 * k + 2) ∧ liftEvenWith k s e p = 2 * k - 1) ∨
    ((p = k + 3 ∨ p = 3 * k) ∧ liftEvenWith k s e p = 2 * k - 3) ∨
    ((p = k + 4 ∨ p = 4 * k + 3) ∧ liftEvenWith k s e p = 3 * k - 1) ∨
    ((p = 2 * k + 1 ∨ p = 4 * k + 2) ∧ liftEvenWith k s e p = 2 * k + 1) ∨
    ((p = 4 * k + 1 ∨ p = 8 * k - 1) ∧ liftEvenWith k s e p = 4 * k - 2) ∨
    ((p = 4 * k - 1 ∨ p = 8 * k - 2) ∧ liftEvenWith k s e p = 4 * k - 1) ∨
    ((p = 6 * k - 1 ∨ p = 8 * k - 3) ∧ liftEvenWith k s e p = 2 * k - 2) ∨
    (2 * k + 3 ≤ p ∧ p ≤ 4 * k - 2 ∧ p ≠ 3 * k ∧ liftEvenWith k s e p = p - 1) ∨
    (4 * k + 5 ≤ p ∧ p ≤ 8 * k - 5 ∧ p % 2 = 1 ∧ p ≠ 6 * k - 1 ∧
      liftEvenWith k s e p = (p - 1) / 2) ∨
    (4 * k + 4 ≤ p ∧ p ≤ 8 * k - 4 ∧ p % 2 = 0 ∧
      liftEvenWith k s e p % 2 = 0 ∧ liftEvenWith k s e p ≤ 2 * k - 4) := by
  rcases liftEvenWith_cases k s hk hs1 hs2 e p hp1 hp2 with
    ⟨hp, hv⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨hp_lo, hp_hi, hpe, hv⟩
  · have hm := midCore_mem k s p
    exact Or.inl ⟨hp, by omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · have hle := he_le ((p - (4 * k + 2)) / 2) (by omega) (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp_lo, hp_hi, hpe, by omega, by omega⟩))))))))))))))

theorem liftEvenWith_zeros (k s : ℕ) (hk : 6 ≤ k) (hs1 : 1 ≤ s) (hs2 : s + 5 ≤ k)
    (hs_lo : 3 * s + 9 ≤ 2 * k)
    (e : ℕ → ℕ) (he0 : ∀ u, 1 ≤ u → u ≤ 2 * (k - 2) + 1 → (e u = 0 ↔ u = (k - 2) + 1)) :
    ∀ p, 1 ≤ p → p ≤ 4 * (2 * k) - 1 →
      (liftEvenWith k s e p = 0 ↔ p = 2 * k ∨ p = 2 * (2 * k) ∨ p = 3 * (2 * k)) := by
  intro p hp1 hp2
  rcases liftEvenWith_cases k s hk hs1 hs2 e p hp1 (by omega) with
    ⟨_, hv⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
    ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
    ⟨_, _, _, hv⟩
  · have hm := midCore_mem k s p; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have h0 := he0 ((p - (4 * k + 2)) / 2) (by omega) (by omega); omega

theorem liftEvenWith_bounds (k s : ℕ) (hk : 6 ≤ k) (hs1 : 1 ≤ s) (hs2 : s + 5 ≤ k)
    (e : ℕ → ℕ) (he_le : ∀ u, 1 ≤ u → u ≤ 2 * (k - 2) + 1 → e u ≤ k - 2) :
    ∀ p, 1 ≤ p → p ≤ 4 * (2 * k) - 1 →
      liftEvenWith k s e p ≤ 2 * (2 * k) - 1 ∧ liftEvenWith k s e p ≠ 2 * k := by
  intro p hp1 hp2
  rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
    ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
    ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
    ⟨_, _, _, _, _⟩ <;> omega

theorem liftEvenWith_pairs_hi (k s : ℕ) (hk : 6 ≤ k) (hs1 : 1 ≤ s) (hs2 : s + 5 ≤ k)
    (e : ℕ → ℕ) (he_le : ∀ u, 1 ≤ u → u ≤ 2 * (k - 2) + 1 → e u ≤ k - 2)
    (d : ℕ) (hd_lo : 2 * k - 3 ≤ d) (hd2 : d ≤ 2 * (2 * k) - 1) (hdm : d ≠ 2 * k) :
    ∃ a, 1 ≤ a ∧ a + d ≤ 4 * (2 * k) - 1 ∧
      ∀ p, 1 ≤ p → p ≤ 4 * (2 * k) - 1 → (liftEvenWith k s e p = d ↔ p = a ∨ p = a + d) := by
  by_cases hd_max1 : d = 4 * k - 1
  · refine ⟨4 * k - 1, by omega, by omega, ?_⟩
    intro p hp1 hp2
    rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
      ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
      ⟨_, _, _, _, _⟩ <;> omega
  · by_cases hd_max2 : d = 4 * k - 2
    · refine ⟨4 * k + 1, by omega, by omega, ?_⟩
      intro p hp1 hp2
      rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
        ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
        ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
        ⟨_, _, _, _, _⟩ <;> omega
    · by_cases hd_mid3 : d = 3 * k - 1
      · refine ⟨k + 4, by omega, by omega, ?_⟩
        intro p hp1 hp2
        rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
          ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
          ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
          ⟨_, _, _, _, _⟩ <;> omega
      · by_cases hd_slope : 2 * k + 2 ≤ d
        · refine ⟨d + 1, by omega, by omega, ?_⟩
          intro p hp1 hp2
          rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
            ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
            ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
            ⟨_, _, _, _, _⟩ <;> omega
        · by_cases hd_b1 : d = 2 * k + 1
          · refine ⟨2 * k + 1, by omega, by omega, ?_⟩
            intro p hp1 hp2
            rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
              ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
              ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
              ⟨_, _, _, _, _⟩ <;> omega
          · by_cases hd_b7 : d = 2 * k - 1
            · refine ⟨3, by omega, by omega, ?_⟩
              intro p hp1 hp2
              rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
                ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
                ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                ⟨_, _, _, _, _⟩ <;> omega
            · by_cases hd_b4 : d = 2 * k - 2
              · refine ⟨6 * k - 1, by omega, by omega, ?_⟩
                intro p hp1 hp2
                rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
                  ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
                  ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ <;> omega
              · refine ⟨k + 3, by omega, by omega, ?_⟩
                intro p hp1 hp2
                rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
                  ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
                  ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ |
                  ⟨_, _, _, _, _⟩ <;> omega

theorem liftEvenWith_pairs_even (k s : ℕ) (hk : 6 ≤ k) (hs1 : 1 ≤ s) (hs2 : s + 5 ≤ k)
    (e : ℕ → ℕ)
    (he_pair : ∀ r, 1 ≤ r → r ≤ k - 2 →
      ∃ a, 1 ≤ a ∧ a + r ≤ 2 * (k - 2) + 1 ∧
        ∀ u, 1 ≤ u → u ≤ 2 * (k - 2) + 1 → (e u = r ↔ u = a ∨ u = a + r))
    (d : ℕ) (hd1 : 1 ≤ d) (hd_hi : d ≤ 2 * k - 4) (hd_even : d % 2 = 0) :
    ∃ a, 1 ≤ a ∧ a + d ≤ 4 * (2 * k) - 1 ∧
      ∀ p, 1 ≤ p → p ≤ 4 * (2 * k) - 1 → (liftEvenWith k s e p = d ↔ p = a ∨ p = a + d) := by
  obtain ⟨a, ha1, ha2, ha_iff⟩ := he_pair (d / 2) (by omega) (by omega)
  refine ⟨4 * k + 2 + 2 * a, by omega, by omega, ?_⟩
  intro p hp1 hp2
  rcases liftEvenWith_cases k s hk hs1 hs2 e p hp1 (by omega) with
    ⟨_, hv⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
    ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ |
    ⟨_, _, _, _, _⟩ | ⟨_, _, _, hv⟩
  · have hm := midCore_mem k s p; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hiff := ha_iff ((p - (4 * k + 2)) / 2) (by omega) (by omega); omega

theorem liftEvenWith_pairs_core (k s : ℕ) (hk : 6 ≤ k) (hs1 : 1 ≤ s) (hs2 : s + 5 ≤ k)
    (hmod : (k % 3 = 0 ∧ 3 * s + 9 = 2 * k) ∨
      (k % 3 = 1 ∧ 3 * s + 11 = 2 * k) ∨
      (k % 3 = 2 ∧ 3 * s + 10 = 2 * k))
    (e : ℕ → ℕ) (he_le : ∀ u, 1 ≤ u → u ≤ 2 * (k - 2) + 1 → e u ≤ k - 2)
    (d : ℕ) (hd_core : d = 1 ∨ d = 2 * k - 7 - 2 * s ∨ d = 2 * k - 5 - 2 * s) :
    ∃ a, 1 ≤ a ∧ a + d ≤ 4 * (2 * k) - 1 ∧
      ∀ p, 1 ≤ p → p ≤ 4 * (2 * k) - 1 → (liftEvenWith k s e p = d ↔ p = a ∨ p = a + d) := by
  have hs_lo : 3 * s + 9 ≤ 2 * k := by omega
  obtain ⟨a, ha1, ha2, ha_c, had_c, ha_iff⟩ := midCore_pairs k s hk hmod d hd_core
  clear hmod
  refine ⟨a, ha1, by omega, ?_⟩
  intro p hp1 hp2
  rcases liftEvenWith_cases k s hk hs1 hs2 e p hp1 (by omega) with
    ⟨hp_c, hv⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
    ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ |
    ⟨_, _, _, _, _⟩ | ⟨_, _, _, hv⟩
  · rw [hv]; exact ha_iff p hp_c
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hle := he_le ((p - (4 * k + 2)) / 2) (by omega) (by omega); omega

theorem liftEvenWith_pairs_rainbow (k s : ℕ) (hk : 6 ≤ k) (hs1 : 1 ≤ s) (hs2 : s + 5 ≤ k)
    (hs_lo : 3 * s + 9 ≤ 2 * k)
    (e : ℕ → ℕ) (he_le : ∀ u, 1 ≤ u → u ≤ 2 * (k - 2) + 1 → e u ≤ k - 2)
    (d : ℕ) (hd1 : 1 ≤ d) (hd_hi : d ≤ 2 * k - 4) (hd_odd : d % 2 = 1)
    (hd_ncore : ¬(d = 1 ∨ d = 2 * k - 7 - 2 * s ∨ d = 2 * k - 5 - 2 * s)) :
    ∃ a, 1 ≤ a ∧ a + d ≤ 4 * (2 * k) - 1 ∧
      ∀ p, 1 ≤ p → p ≤ 4 * (2 * k) - 1 → (liftEvenWith k s e p = d ↔ p = a ∨ p = a + d) := by
  by_cases hd_inner : d ≤ 2 * k - 9 - 2 * s
  · have hd_lo : 3 ≤ d := by omega
    clear hd_ncore
    refine ⟨(2 * k + 7 - d) / 2, by omega, by omega, ?_⟩
    intro p hp1 hp2
    rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
      ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ |
      ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
  · have hd_outer : 2 * k - 3 - 2 * s ≤ d := by omega
    clear hd_ncore hd_inner
    refine ⟨(2 * k + 3 - d) / 2, by omega, by omega, ?_⟩
    intro p hp1 hp2
    rcases liftEvenWith_cases_bd k s hk hs1 hs2 e he_le p hp1 (by omega) with
      ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ |
      ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega

theorem reduction_even (k : ℕ) (hk : 6 ≤ k) (e : ℕ → ℕ)
    (he : IsMidExtendedSkolem (k - 2) e) :
    IsTripleHookedNearSkolem (2 * k) (liftEven k e) := by
  obtain ⟨he0, he_le, he_pair⟩ := he
  obtain ⟨hs1, hs2, hmod⟩ := rainbowParam_spec k hk
  have hs_lo : 3 * rainbowParam k + 9 ≤ 2 * k := by omega
  refine ⟨liftEvenWith_zeros k (rainbowParam k) hk hs1 hs2 hs_lo e he0,
    liftEvenWith_bounds k (rainbowParam k) hk hs1 hs2 e he_le, ?_⟩
  intro d hd1 hd2 hdm
  by_cases hd_hi : 2 * k - 3 ≤ d
  · exact liftEvenWith_pairs_hi k (rainbowParam k) hk hs1 hs2 e he_le d hd_hi hd2 hdm
  · by_cases hd_even : d % 2 = 0
    · exact liftEvenWith_pairs_even k (rainbowParam k) hk hs1 hs2 e he_pair d hd1 (by omega) hd_even
    · by_cases hd_core : d = 1 ∨ d = 2 * k - 7 - 2 * rainbowParam k ∨
          d = 2 * k - 5 - 2 * rainbowParam k
      · exact liftEvenWith_pairs_core k (rainbowParam k) hk hs1 hs2 hmod e he_le d hd_core
      · exact liftEvenWith_pairs_rainbow k (rainbowParam k) hk hs1 hs2 hs_lo e he_le d hd1
          (by omega) (by omega) hd_core

theorem exists_triple_hooked_near_skolem_mod8_eq4 (m : ℕ) (hm : 4 ≤ m)
    (hmod : m % 8 = 4) :
    ∃ s : ℕ → ℕ, IsTripleHookedNearSkolem m s := by
  set t := m / 8
  have hm_eq : m = 8 * t + 4 := by omega
  by_cases ht0 : t = 0
  · have hm4 : m = 4 := by omega
    rw [hm4]
    exact ⟨nearSkolem4, nearSkolem4_spec⟩
  · by_cases ht1 : t = 1
    · have hm12 : m = 2 * 6 := by omega
      rw [hm12]
      exact ⟨liftEven 6 midExt4, reduction_even 6 (by omega) midExt4 midExt4_spec⟩
    · have ht2 : 2 ≤ t := by omega
      have hmk : m = 2 * (4 * t + 2) := by omega
      rw [hmk]
      have hspec : IsMidExtendedSkolem (4 * t + 2 - 2) (midExtMod0 t) := by
        have hsub : 4 * t + 2 - 2 = 4 * t := by omega
        rw [hsub]
        exact midExtMod0_spec t ht2
      exact ⟨liftEven (4 * t + 2) (midExtMod0 t),
        reduction_even (4 * t + 2) (by omega) (midExtMod0 t) hspec⟩

end
