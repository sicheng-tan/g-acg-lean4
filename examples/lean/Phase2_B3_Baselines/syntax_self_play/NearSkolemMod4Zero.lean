module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

private def nearSkolemA (k d : ℕ) : ℕ :=
  if d % 2 = 0 then 4 * k - d / 2
  else if d = 1 then 14 * k
  else if d ≤ 4 * k - 3 then 12 * k - (d - 1) / 2
  else if d = 4 * k - 1 then 8 * k + 2
  else if d = 4 * k + 1 then 6 * k
  else if d = 8 * k - 1 then 2 * k
  else if d % 4 = 1 then 8 * k + 1 + (8 * k - 3 - d) / 2
  else 8 * k + 4 + (8 * k - 5 - d) / 2

private lemma nearSkolemA_even {k d : ℕ} (hd : d % 2 = 0) :
    nearSkolemA k d = 4 * k - d / 2 := by
  simp [nearSkolemA, hd]

private lemma nearSkolemA_one {k : ℕ} :
    nearSkolemA k 1 = 14 * k := by
  simp [nearSkolemA]

private lemma nearSkolemA_low_odd {k d : ℕ} (hodd : d % 2 = 1) (h1 : d ≠ 1)
    (hle : d ≤ 4 * k - 3) :
    nearSkolemA k d = 12 * k - (d - 1) / 2 := by
  unfold nearSkolemA
  split_ifs <;> omega

private lemma nearSkolemA_4k_sub_1 {k : ℕ} (hk : 1 ≤ k) :
    nearSkolemA k (4 * k - 1) = 8 * k + 2 := by
  unfold nearSkolemA
  split_ifs <;> omega

private lemma nearSkolemA_4k_add_1 {k : ℕ} (hk : 1 ≤ k) :
    nearSkolemA k (4 * k + 1) = 6 * k := by
  unfold nearSkolemA
  split_ifs <;> omega

private lemma nearSkolemA_8k_sub_1 {k : ℕ} (hk : 1 ≤ k) :
    nearSkolemA k (8 * k - 1) = 2 * k := by
  unfold nearSkolemA
  split_ifs <;> omega

private lemma nearSkolemA_high_mod1 {k d : ℕ} (hk : 1 ≤ k) (h1 : 4 * k + 3 ≤ d)
    (hm : d % 4 = 1) :
    nearSkolemA k d = 8 * k + 1 + (8 * k - 3 - d) / 2 := by
  unfold nearSkolemA
  split_ifs <;> omega

private lemma nearSkolemA_high_mod3 {k d : ℕ} (hk : 1 ≤ k) (h1 : 4 * k + 3 ≤ d)
    (h2 : d ≤ 8 * k - 5) (hm : d % 4 = 3) :
    nearSkolemA k d = 8 * k + 4 + (8 * k - 5 - d) / 2 := by
  unfold nearSkolemA
  split_ifs <;> omega

private lemma nearSkolemA_mem_P {k d : ℕ} (hk : 1 ≤ k)
    (hd : d ∈ (Finset.Icc 1 (8 * k - 1)).erase (4 * k)) :
    nearSkolemA k d ∈ Finset.Icc 1 (16 * k - 1) \ {4 * k, 8 * k, 12 * k} ∧
      nearSkolemA k d + d ∈ Finset.Icc 1 (16 * k - 1) \ {4 * k, 8 * k, 12 * k} := by
  simp only [Finset.mem_erase, Finset.mem_Icc] at hd
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  unfold nearSkolemA
  split_ifs <;> omega

private lemma mem_nearSkolem_union {k x : ℕ} (hk : 1 ≤ k)
    (hx : x ∈ Finset.Icc 1 (16 * k - 1) \ {4 * k, 8 * k, 12 * k}) :
    let D : Finset ℕ := (Finset.Icc 1 (8 * k - 1)).erase (4 * k)
    x ∈ D.image (nearSkolemA k) ∪ D.image (fun d => nearSkolemA k d + d) := by
  intro D
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx
  have hit_a : ∀ d, 1 ≤ d → d ≤ 8 * k - 1 → d ≠ 4 * k → nearSkolemA k d = x →
      x ∈ D.image (nearSkolemA k) ∪ D.image (fun d => nearSkolemA k d + d) := by
    intro d h1 h2 h3 ha
    exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨h3, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩, ha⟩)
  have hit_b : ∀ d, 1 ≤ d → d ≤ 8 * k - 1 → d ≠ 4 * k → nearSkolemA k d + d = x →
      x ∈ D.image (nearSkolemA k) ∪ D.image (fun d => nearSkolemA k d + d) := by
    intro d h1 h2 h3 hb
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨h3, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩, hb⟩)
  by_cases hr1 : x < 4 * k
  · by_cases h2k : x = 2 * k
    · exact hit_a (8 * k - 1) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_8k_sub_1 hk]; omega)
    · exact hit_a (2 * (4 * k - x)) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_even (by omega)]; omega)
  by_cases hr2 : x < 8 * k
  · by_cases h6k : x = 6 * k
    · exact hit_a (4 * k + 1) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_4k_add_1 hk]; omega)
    · exact hit_b (2 * (x - 4 * k)) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_even (by omega)]; omega)
  by_cases hr3 : x ≤ 10 * k + 1
  · by_cases h82 : x = 8 * k + 2
    · exact hit_a (4 * k - 1) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_4k_sub_1 hk]; omega)
    by_cases h10m : x = 10 * k - 1
    · exact hit_b (8 * k - 1) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_8k_sub_1 hk]; omega)
    by_cases h10p : x = 10 * k + 1
    · exact hit_b (4 * k + 1) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_4k_add_1 hk]; omega)
    by_cases hpar : x % 2 = 0
    · exact hit_a (24 * k - 2 * x + 3) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_high_mod3 hk (by omega) (by omega) (by omega)]; omega)
    · exact hit_a (24 * k - 2 * x - 1) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_high_mod1 hk (by omega) (by omega)]; omega)
  by_cases hr4 : x < 12 * k
  · exact hit_a (24 * k - 2 * x + 1) (by omega) (by omega) (by omega)
      (by rw [nearSkolemA_low_odd (by omega) (by omega) (by omega)]; omega)
  by_cases hr5 : x < 14 * k
  · by_cases h12p : x = 12 * k + 1
    · exact hit_b (4 * k - 1) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_4k_sub_1 hk]; omega)
    · exact hit_b (2 * x - 24 * k - 1) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_low_odd (by omega) (by omega) (by omega)]; omega)
  · by_cases h14 : x = 14 * k
    · exact hit_a 1 (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_one]; omega)
    by_cases h14p : x = 14 * k + 1
    · exact hit_b 1 (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_one]; omega)
    by_cases hpar : x % 2 = 0
    · exact hit_b (2 * x - 24 * k + 1) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_high_mod1 hk (by omega) (by omega)]; omega)
    · exact hit_b (2 * x - 24 * k - 3) (by omega) (by omega) (by omega)
        (by rw [nearSkolemA_high_mod3 hk (by omega) (by omega) (by omega)]; omega)

/-- For every integer `k ≥ 1`, the explicit piecewise-linear pairing map `a` on
`D = {1, ..., 8k - 1} \ {4k}` yields an order-`(8k - 1)` `4k`-near Skolem sequence with three
hooks at positions `(4k, 8k, 12k)`. -/
theorem near_skolem_three_hooks_mod_four_zero (k : ℕ) (hk : 1 ≤ k) :
    let D : Finset ℕ := (Finset.Icc 1 (8 * k - 1)).erase (4 * k);
    let P : Finset ℕ := Finset.Icc 1 (16 * k - 1) \ {4 * k, 8 * k, 12 * k};
    let a : ℕ → ℕ := fun d =>
      if d % 2 = 0 then 4 * k - d / 2
      else if d = 1 then 14 * k
      else if d ≤ 4 * k - 3 then 12 * k - (d - 1) / 2
      else if d = 4 * k - 1 then 8 * k + 2
      else if d = 4 * k + 1 then 6 * k
      else if d = 8 * k - 1 then 2 * k
      else if d % 4 = 1 then 8 * k + 1 + (8 * k - 3 - d) / 2
      else 8 * k + 4 + (8 * k - 5 - d) / 2;
    D.image a ∪ D.image (fun d => a d + d) = P ∧
      Disjoint (D.image a) (D.image (fun d => a d + d)) ∧
      Set.InjOn a (D : Set ℕ) ∧
      Set.InjOn (fun d => a d + d) (D : Set ℕ) := by
  intro D P a
  let b : ℕ → ℕ := fun d => a d + d
  have hD_card : D.card = 8 * k - 2 := by
    have h4k : 4 * k ∈ Finset.Icc 1 (8 * k - 1) := Finset.mem_Icc.mpr (by omega)
    rw [Finset.card_erase_of_mem h4k, Nat.card_Icc]
    omega
  have hP_card : P.card = 16 * k - 4 := by
    let H : Finset ℕ := {4 * k, 8 * k, 12 * k}
    have hH_sub : H ⊆ Finset.Icc 1 (16 * k - 1) := by
      intro x hx
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx
      exact Finset.mem_Icc.mpr (by omega)
    have hH_card : H.card = 3 := by
      have h1 : 4 * k ∉ ({8 * k, 12 * k} : Finset ℕ) := by simp; omega
      have h2 : 8 * k ∉ ({12 * k} : Finset ℕ) := by simp; omega
      simp only [H, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_singleton]
    have hsum : P.card + H.card = (Finset.Icc 1 (16 * k - 1)).card :=
      Finset.card_sdiff_add_card_eq_card hH_sub
    rw [Nat.card_Icc, hH_card] at hsum
    omega
  have hsub : D.image a ∪ D.image b ⊆ P := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact (nearSkolemA_mem_P hk hd).1
    · exact (nearSkolemA_mem_P hk hd).2
  have hsup : P ⊆ D.image a ∪ D.image b := by
    intro x hx
    exact mem_nearSkolem_union hk hx
  have hun : D.image a ∪ D.image b = P := Finset.Subset.antisymm hsub hsup
  have hle_a : (D.image a).card ≤ D.card := Finset.card_image_le
  have hle_b : (D.image b).card ≤ D.card := Finset.card_image_le
  have hcard_un : (D.image a ∪ D.image b).card + (D.image a ∩ D.image b).card =
      (D.image a).card + (D.image b).card := Finset.card_union_add_card_inter _ _
  rw [hun, hP_card] at hcard_un
  have hinter_zero : (D.image a ∩ D.image b).card = 0 := by omega
  have hcard_a : (D.image a).card = D.card := by omega
  have hcard_b : (D.image b).card = D.card := by omega
  refine ⟨hun, ?_, ?_, ?_⟩
  · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter_zero)
  · exact Finset.card_image_iff.mp hcard_a
  · exact Finset.card_image_iff.mp hcard_b

end
