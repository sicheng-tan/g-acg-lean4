module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.SplitIfs

@[expose] public section

def IsTripleHookedNearSkolem (m : ℕ) (s : ℕ → ℕ) : Prop :=
  (∀ p, 1 ≤ p → p ≤ 4 * m - 1 → (s p = 0 ↔ p = m ∨ p = 2 * m ∨ p = 3 * m)) ∧
  (∀ p, 1 ≤ p → p ≤ 4 * m - 1 → s p ≤ 2 * m - 1 ∧ s p ≠ m) ∧
  (∀ d, 1 ≤ d → d ≤ 2 * m - 1 → d ≠ m →
    ∃ a, 1 ≤ a ∧ a + d ≤ 4 * m - 1 ∧
      ∀ p, 1 ≤ p → p ≤ 4 * m - 1 → (s p = d ↔ p = a ∨ p = a + d))

/-- A `(k + 1)`-extended Skolem sequence of order `k` on `{1, ..., 2k + 1}` with hook at `k + 1`. -/
def IsMidExtendedSkolem (k : ℕ) (e : ℕ → ℕ) : Prop :=
  (∀ u, 1 ≤ u → u ≤ 2 * k + 1 → (e u = 0 ↔ u = k + 1)) ∧
  (∀ u, 1 ≤ u → u ≤ 2 * k + 1 → e u ≤ k) ∧
  (∀ d, 1 ≤ d → d ≤ k →
    ∃ a, 1 ≤ a ∧ a + d ≤ 2 * k + 1 ∧
      ∀ u, 1 ≤ u → u ≤ 2 * k + 1 → (e u = d ↔ u = a ∨ u = a + d))

/-- Lift a `(k + 1)`-extended Skolem sequence of order `k` to a triple-hooked near-Skolem
sequence for `m = 2k + 1`. -/
def liftMidExtended (k : ℕ) (e : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p ≤ k then 2 * k + 1 - 2 * p
  else if p ≤ 2 * k then 2 * p - (2 * k + 1)
  else if p = 2 * k + 1 then 0
  else if p ≤ 4 * k + 1 then p
  else if p = 4 * k + 2 then 0
  else if p % 2 = 0 then p / 2
  else 2 * e ((p - (4 * k + 1)) / 2)

theorem reduction_odd (k : ℕ) (hk : 1 ≤ k) (e : ℕ → ℕ) (he : IsMidExtendedSkolem k e) :
    IsTripleHookedNearSkolem (2 * k + 1) (liftMidExtended k e) := by
  obtain ⟨he0, he_le, he_pair⟩ := he
  refine ⟨?_, ?_, ?_⟩
  · intro p hp1 hp2
    unfold liftMidExtended
    split_ifs with h1 h2 h3 h4 h5 h6
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hu1 : 1 ≤ (p - (4 * k + 1)) / 2 := by omega
      have hu2 : (p - (4 * k + 1)) / 2 ≤ 2 * k + 1 := by omega
      have h0 := he0 ((p - (4 * k + 1)) / 2) hu1 hu2
      omega
  · intro p hp1 hp2
    unfold liftMidExtended
    split_ifs with h1 h2 h3 h4 h5 h6
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hu1 : 1 ≤ (p - (4 * k + 1)) / 2 := by omega
      have hu2 : (p - (4 * k + 1)) / 2 ≤ 2 * k + 1 := by omega
      have hle := he_le ((p - (4 * k + 1)) / 2) hu1 hu2
      omega
  · intro d hd1 hd2 hdm
    by_cases hd_hi : 2 * k + 2 ≤ d
    · refine ⟨d, by omega, by omega, ?_⟩
      intro p hp1 hp2
      unfold liftMidExtended
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hu1 : 1 ≤ (p - (4 * k + 1)) / 2 := by omega
        have hu2 : (p - (4 * k + 1)) / 2 ≤ 2 * k + 1 := by omega
        have hle := he_le ((p - (4 * k + 1)) / 2) hu1 hu2
        omega
    · by_cases hd_odd : d % 2 = 1
      · refine ⟨(2 * k + 1 - d) / 2, by omega, by omega, ?_⟩
        intro p hp1 hp2
        unfold liftMidExtended
        split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      · obtain ⟨a, ha1, ha2, ha_iff⟩ := he_pair (d / 2) (by omega) (by omega)
        refine ⟨4 * k + 1 + 2 * a, by omega, by omega, ?_⟩
        intro p hp1 hp2
        unfold liftMidExtended
        split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · have hu1 : 1 ≤ (p - (4 * k + 1)) / 2 := by omega
          have hu2 : (p - (4 * k + 1)) / 2 ≤ 2 * k + 1 := by omega
          have hiff := ha_iff ((p - (4 * k + 1)) / 2) hu1 hu2
          omega

/-- Explicit `(k + 1)`-extended Skolem sequence for `k = 3`: `[1, 1, 3, 0, 2, 3, 2]`. -/
def midExt3 (u : ℕ) : ℕ :=
  match u with
  | 1 => 1
  | 2 => 1
  | 3 => 3
  | 4 => 0
  | 5 => 2
  | 6 => 3
  | 7 => 2
  | _ => 0

theorem midExt3_spec : IsMidExtendedSkolem 3 midExt3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu1 hu2
    interval_cases u <;> simp [midExt3]
  · intro u hu1 hu2
    interval_cases u <;> simp [midExt3]
  · intro d hd1 hd2
    interval_cases d
    · refine ⟨1, by omega, by omega, ?_⟩
      intro u hu1 hu2; interval_cases u <;> simp [midExt3]
    · refine ⟨5, by omega, by omega, ?_⟩
      intro u hu1 hu2; interval_cases u <;> simp [midExt3]
    · refine ⟨3, by omega, by omega, ?_⟩
      intro u hu1 hu2; interval_cases u <;> simp [midExt3]

/-- Explicit `(k + 1)`-extended Skolem sequence for `k = 4`: `[2, 4, 2, 3, 0, 4, 3, 1, 1]`. -/
def midExt4 (u : ℕ) : ℕ :=
  match u with
  | 1 => 2
  | 2 => 4
  | 3 => 2
  | 4 => 3
  | 5 => 0
  | 6 => 4
  | 7 => 3
  | 8 => 1
  | 9 => 1
  | _ => 0

theorem midExt4_spec : IsMidExtendedSkolem 4 midExt4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu1 hu2
    interval_cases u <;> simp [midExt4]
  · intro u hu1 hu2
    interval_cases u <;> simp [midExt4]
  · intro d hd1 hd2
    interval_cases d
    · refine ⟨8, by omega, by omega, ?_⟩
      intro u hu1 hu2; interval_cases u <;> simp [midExt4]
    · refine ⟨1, by omega, by omega, ?_⟩
      intro u hu1 hu2; interval_cases u <;> simp [midExt4]
    · refine ⟨4, by omega, by omega, ?_⟩
      intro u hu1 hu2; interval_cases u <;> simp [midExt4]
    · refine ⟨2, by omega, by omega, ?_⟩
      intro u hu1 hu2; interval_cases u <;> simp [midExt4]

/-- Explicit piecewise-linear `(k + 1)`-extended Skolem sequence for `k = 4t + 3`, `t ≥ 1`. -/
def midExtMod3 (t u : ℕ) : ℕ :=
  if u ≤ t then 4 * t + 3 - 2 * u
  else if u ≤ t + 2 then 1
  else if u ≤ 2 * t + 1 then 4 * t + 5 - 2 * u
  else if u = 2 * t + 2 then 2 * t + 1
  else if u = 2 * t + 3 then 4 * t + 3
  else if u ≤ 3 * t + 2 then 2 * u - (4 * t + 5)
  else if u ≤ 4 * t + 2 then 2 * u - (4 * t + 3)
  else if u = 4 * t + 3 then 2 * t + 1
  else if u = 4 * t + 4 then 0
  else if u ≤ 6 * t + 5 then 12 * t + 12 - 2 * u
  else if u = 6 * t + 6 then 4 * t + 3
  else 2 * u - (12 * t + 12)

theorem midExtMod3_cases (t u : ℕ) (hu2 : u ≤ 8 * t + 7) :
    (u ≤ t ∧ midExtMod3 t u = 4 * t + 3 - 2 * u) ∨
    (t + 1 ≤ u ∧ u ≤ t + 2 ∧ midExtMod3 t u = 1) ∨
    (t + 3 ≤ u ∧ u ≤ 2 * t + 1 ∧ midExtMod3 t u = 4 * t + 5 - 2 * u) ∨
    (u = 2 * t + 2 ∧ midExtMod3 t u = 2 * t + 1) ∨
    (u = 2 * t + 3 ∧ midExtMod3 t u = 4 * t + 3) ∨
    (2 * t + 4 ≤ u ∧ u ≤ 3 * t + 2 ∧ midExtMod3 t u = 2 * u - (4 * t + 5)) ∨
    (3 * t + 3 ≤ u ∧ u ≤ 4 * t + 2 ∧ midExtMod3 t u = 2 * u - (4 * t + 3)) ∨
    (u = 4 * t + 3 ∧ midExtMod3 t u = 2 * t + 1) ∨
    (u = 4 * t + 4 ∧ midExtMod3 t u = 0) ∨
    (4 * t + 5 ≤ u ∧ u ≤ 6 * t + 5 ∧ midExtMod3 t u = 12 * t + 12 - 2 * u) ∨
    (u = 6 * t + 6 ∧ midExtMod3 t u = 4 * t + 3) ∨
    (6 * t + 7 ≤ u ∧ u ≤ 8 * t + 7 ∧ midExtMod3 t u = 2 * u - (12 * t + 12)) := by
  generalize hv : midExtMod3 t u = v
  unfold midExtMod3 at hv
  by_cases h1 : u ≤ t
  · simp only [h1, ↓reduceIte] at hv; exact Or.inl ⟨by omega, by omega⟩
  simp only [h1, ↓reduceIte] at hv
  by_cases h2 : u ≤ t + 2
  · simp only [h2, ↓reduceIte] at hv; exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  simp only [h2, ↓reduceIte] at hv
  by_cases h3 : u ≤ 2 * t + 1
  · simp only [h3, ↓reduceIte] at hv; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  simp only [h3, ↓reduceIte] at hv
  by_cases h4 : u = 2 * t + 2
  · simp only [h4, ↓reduceIte] at hv; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  simp only [h4, ↓reduceIte] at hv
  by_cases h5 : u = 2 * t + 3
  · simp only [h5, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  simp only [h5, ↓reduceIte] at hv
  by_cases h6 : u ≤ 3 * t + 2
  · simp only [h6, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))
  simp only [h6, ↓reduceIte] at hv
  by_cases h7 : u ≤ 4 * t + 2
  · simp only [h7, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))
  simp only [h7, ↓reduceIte] at hv
  by_cases h8 : u = 4 * t + 3
  · simp only [h8, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
  simp only [h8, ↓reduceIte] at hv
  by_cases h9 : u = 4 * t + 4
  · simp only [h9, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))
  simp only [h9, ↓reduceIte] at hv
  by_cases h10 : u ≤ 6 * t + 5
  · simp only [h10, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))))))
  simp only [h10, ↓reduceIte] at hv
  by_cases h11 : u = 6 * t + 6
  · simp only [h11, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))
  simp only [h11, ↓reduceIte] at hv
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))))))))

theorem midExtMod3_spec (t : ℕ) (ht : 1 ≤ t) :
    IsMidExtendedSkolem (4 * t + 3) (midExtMod3 t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu1 hu2
    rcases midExtMod3_cases t u (by omega) with
      ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  · intro u hu1 hu2
    rcases midExtMod3_cases t u (by omega) with
      ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  · intro d hd1 hd2
    by_cases h_even : d % 2 = 0
    · refine ⟨6 * t + 6 - d / 2, by omega, by omega, ?_⟩
      intro u hu1 hu2
      rcases midExtMod3_cases t u (by omega) with
        ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
        ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases h1 : d = 1
      · refine ⟨t + 1, by omega, by omega, ?_⟩
        intro u hu1 hu2
        rcases midExtMod3_cases t u (by omega) with
          ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
          ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      · by_cases h_lo : d ≤ 2 * t - 1
        · refine ⟨(4 * t + 5 - d) / 2, by omega, by omega, ?_⟩
          intro u hu1 hu2
          rcases midExtMod3_cases t u (by omega) with
            ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
            ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
        · by_cases h_mid : d = 2 * t + 1
          · refine ⟨2 * t + 2, by omega, by omega, ?_⟩
            intro u hu1 hu2
            rcases midExtMod3_cases t u (by omega) with
              ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
              ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
          · by_cases h_hi : d ≤ 4 * t + 1
            · refine ⟨(4 * t + 3 - d) / 2, by omega, by omega, ?_⟩
              intro u hu1 hu2
              rcases midExtMod3_cases t u (by omega) with
                ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
                ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
            · refine ⟨2 * t + 3, by omega, by omega, ?_⟩
              intro u hu1 hu2
              rcases midExtMod3_cases t u (by omega) with
                ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
                ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Explicit piecewise-linear `(k + 1)`-extended Skolem sequence for `k = 4t`, `t ≥ 2`. -/
def midExtMod0 (t u : ℕ) : ℕ :=
  if u = 1 then 2 * t + 1
  else if u = 2 then 4 * t
  else if u ≤ t then 4 * t + 3 - 2 * u
  else if u ≤ t + 2 then 1
  else if u ≤ 2 * t + 1 then 4 * t + 5 - 2 * u
  else if u = 2 * t + 2 then 2 * t + 1
  else if u = 2 * t + 3 then 4 * t - 1
  else if u ≤ 3 * t + 2 then 2 * u - (4 * t + 5)
  else if u ≤ 4 * t then 2 * u - (4 * t + 3)
  else if u = 4 * t + 1 then 0
  else if u = 4 * t + 2 then 4 * t
  else if u ≤ 6 * t + 1 then 12 * t + 4 - 2 * u
  else if u = 6 * t + 2 then 4 * t - 1
  else 2 * u - (12 * t + 4)

theorem midExtMod0_cases (t u : ℕ) (hu1 : 1 ≤ u) (hu2 : u ≤ 8 * t + 1) :
    (u = 1 ∧ midExtMod0 t u = 2 * t + 1) ∨
    (u = 2 ∧ midExtMod0 t u = 4 * t) ∨
    (3 ≤ u ∧ u ≤ t ∧ midExtMod0 t u = 4 * t + 3 - 2 * u) ∨
    (t + 1 ≤ u ∧ u ≤ t + 2 ∧ midExtMod0 t u = 1) ∨
    (t + 3 ≤ u ∧ u ≤ 2 * t + 1 ∧ midExtMod0 t u = 4 * t + 5 - 2 * u) ∨
    (u = 2 * t + 2 ∧ midExtMod0 t u = 2 * t + 1) ∨
    (u = 2 * t + 3 ∧ midExtMod0 t u = 4 * t - 1) ∨
    (2 * t + 4 ≤ u ∧ u ≤ 3 * t + 2 ∧ midExtMod0 t u = 2 * u - (4 * t + 5)) ∨
    (3 * t + 3 ≤ u ∧ u ≤ 4 * t ∧ midExtMod0 t u = 2 * u - (4 * t + 3)) ∨
    (u = 4 * t + 1 ∧ midExtMod0 t u = 0) ∨
    (u = 4 * t + 2 ∧ midExtMod0 t u = 4 * t) ∨
    (4 * t + 3 ≤ u ∧ u ≤ 6 * t + 1 ∧ midExtMod0 t u = 12 * t + 4 - 2 * u) ∨
    (u = 6 * t + 2 ∧ midExtMod0 t u = 4 * t - 1) ∨
    (6 * t + 3 ≤ u ∧ u ≤ 8 * t + 1 ∧ midExtMod0 t u = 2 * u - (12 * t + 4)) := by
  generalize hv : midExtMod0 t u = v
  unfold midExtMod0 at hv
  by_cases h1 : u = 1
  · simp only [h1, ↓reduceIte] at hv; exact Or.inl ⟨by omega, by omega⟩
  simp only [h1, ↓reduceIte] at hv
  by_cases h2 : u = 2
  · simp only [h2, ↓reduceIte] at hv; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  simp only [h2, ↓reduceIte] at hv
  by_cases h3 : u ≤ t
  · simp only [h3, ↓reduceIte] at hv; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  simp only [h3, ↓reduceIte] at hv
  by_cases h4 : u ≤ t + 2
  · simp only [h4, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
  simp only [h4, ↓reduceIte] at hv
  by_cases h5 : u ≤ 2 * t + 1
  · simp only [h5, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
  simp only [h5, ↓reduceIte] at hv
  by_cases h6 : u = 2 * t + 2
  · simp only [h6, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  simp only [h6, ↓reduceIte] at hv
  by_cases h7 : u = 2 * t + 3
  · simp only [h7, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  simp only [h7, ↓reduceIte] at hv
  by_cases h8 : u ≤ 3 * t + 2
  · simp only [h8, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))))
  simp only [h8, ↓reduceIte] at hv
  by_cases h9 : u ≤ 4 * t
  · simp only [h9, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))
  simp only [h9, ↓reduceIte] at hv
  by_cases h10 : u = 4 * t + 1
  · simp only [h10, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))
  simp only [h10, ↓reduceIte] at hv
  by_cases h11 : u = 4 * t + 2
  · simp only [h11, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))
  simp only [h11, ↓reduceIte] at hv
  by_cases h12 : u ≤ 6 * t + 1
  · simp only [h12, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))))))))
  simp only [h12, ↓reduceIte] at hv
  by_cases h13 : u = 6 * t + 2
  · simp only [h13, ↓reduceIte] at hv
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))
  simp only [h13, ↓reduceIte] at hv
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))))))))))

theorem midExtMod0_spec (t : ℕ) (ht : 2 ≤ t) :
    IsMidExtendedSkolem (4 * t) (midExtMod0 t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu1 hu2
    rcases midExtMod0_cases t u hu1 (by omega) with
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  · intro u hu1 hu2
    rcases midExtMod0_cases t u hu1 (by omega) with
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  · intro d hd1 hd2
    by_cases h_even : d % 2 = 0
    · by_cases h_max : d = 4 * t
      · refine ⟨2, by omega, by omega, ?_⟩
        intro u hu1 hu2
        rcases midExtMod0_cases t u hu1 (by omega) with
          ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
          ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      · refine ⟨6 * t + 2 - d / 2, by omega, by omega, ?_⟩
        intro u hu1 hu2
        rcases midExtMod0_cases t u hu1 (by omega) with
          ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
          ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases h1 : d = 1
      · refine ⟨t + 1, by omega, by omega, ?_⟩
        intro u hu1 hu2
        rcases midExtMod0_cases t u hu1 (by omega) with
          ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
          ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      · by_cases h_lo : d ≤ 2 * t - 1
        · refine ⟨(4 * t + 5 - d) / 2, by omega, by omega, ?_⟩
          intro u hu1 hu2
          rcases midExtMod0_cases t u hu1 (by omega) with
            ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
            ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
        · by_cases h_mid : d = 2 * t + 1
          · refine ⟨1, by omega, by omega, ?_⟩
            intro u hu1 hu2
            rcases midExtMod0_cases t u hu1 (by omega) with
              ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
              ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
          · by_cases h_hi : d ≤ 4 * t - 3
            · refine ⟨(4 * t + 3 - d) / 2, by omega, by omega, ?_⟩
              intro u hu1 hu2
              rcases midExtMod0_cases t u hu1 (by omega) with
                ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
                ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
            · refine ⟨2 * t + 3, by omega, by omega, ?_⟩
              intro u hu1 hu2
              rcases midExtMod0_cases t u hu1 (by omega) with
                ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
                ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

theorem exists_triple_hooked_near_skolem_mod8 (m : ℕ) (hm : 7 ≤ m)
    (hmod : m % 8 = 1 ∨ m % 8 = 7) :
    ∃ s : ℕ → ℕ, IsTripleHookedNearSkolem m s := by
  rcases hmod with h1 | h7
  · set t := m / 8
    have hm_eq : m = 2 * (4 * t) + 1 := by omega
    rw [hm_eq]
    by_cases ht : t = 1
    · rw [ht]
      exact ⟨liftMidExtended 4 midExt4, reduction_odd 4 (by omega) midExt4 midExt4_spec⟩
    · have ht2 : 2 ≤ t := by omega
      exact ⟨liftMidExtended (4 * t) (midExtMod0 t),
        reduction_odd (4 * t) (by omega) (midExtMod0 t) (midExtMod0_spec t ht2)⟩
  · set t := m / 8
    have hm_eq : m = 2 * (4 * t + 3) + 1 := by omega
    rw [hm_eq]
    by_cases ht : t = 0
    · rw [ht]
      exact ⟨liftMidExtended 3 midExt3, reduction_odd 3 (by omega) midExt3 midExt3_spec⟩
    · have ht1 : 1 ≤ t := by omega
      exact ⟨liftMidExtended (4 * t + 3) (midExtMod3 t),
        reduction_odd (4 * t + 3) (by omega) (midExtMod3 t) (midExtMod3_spec t ht1)⟩

end
