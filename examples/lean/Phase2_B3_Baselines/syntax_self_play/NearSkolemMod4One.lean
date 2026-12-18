module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.SplitIfs

@[expose] public section

private def pairingA (k d : ℕ) : ℕ :=
  if d % 2 = 1 then
    if d = 1 then 2 * k
    else if d ≤ 4 * k - 1 then 4 * k + 1 - (d - 1) / 2
    else if d = 8 * k + 1 then 8 * k + 1
    else 4 * k - (d - 1) / 2
  else if d % 4 = 0 then 12 * k + 3 - d / 2
  else if d = 2 then 14 * k
  else if d = 8 * k - 2 then 4 * k + 2
  else if d ≤ 4 * k - 2 then 12 * k - 1 - d / 2
  else if d = 4 * k + 2 then 12 * k - 2
  else 12 * k + 1 - d / 2

private lemma pairingA_one (k : ℕ) : pairingA k 1 = 2 * k := by
  simp [pairingA]

private lemma pairingA_odd_low {k d : ℕ} (hodd : d % 2 = 1) (h1 : 1 < d) (h2 : d ≤ 4 * k - 1) :
    pairingA k d = 4 * k + 1 - (d - 1) / 2 := by
  unfold pairingA; split_ifs <;> omega

private lemma pairingA_top {k : ℕ} (hk : 1 ≤ k) : pairingA k (8 * k + 1) = 8 * k + 1 := by
  unfold pairingA; split_ifs <;> omega

private lemma pairingA_odd_high {k d : ℕ} (hk : 1 ≤ k) (hodd : d % 2 = 1) (h1 : 4 * k ≤ d)
    (h2 : d ≠ 8 * k + 1) : pairingA k d = 4 * k - (d - 1) / 2 := by
  unfold pairingA; split_ifs <;> omega

private lemma pairingA_mod4_zero {k d : ℕ} (h4 : d % 4 = 0) :
    pairingA k d = 12 * k + 3 - d / 2 := by
  unfold pairingA; split_ifs <;> omega

private lemma pairingA_two (k : ℕ) : pairingA k 2 = 14 * k := by
  simp [pairingA]

private lemma pairingA_eightk_sub_two {k : ℕ} (hk : 1 ≤ k) :
    pairingA k (8 * k - 2) = 4 * k + 2 := by
  unfold pairingA; split_ifs <;> omega

private lemma pairingA_mod4_two_low {k d : ℕ} (hk : 1 ≤ k) (h4 : d % 4 = 2) (h1 : 2 < d)
    (h2 : d ≤ 4 * k - 2) : pairingA k d = 12 * k - 1 - d / 2 := by
  unfold pairingA; split_ifs <;> omega

private lemma pairingA_fourk_add_two {k : ℕ} (hk : 2 ≤ k) :
    pairingA k (4 * k + 2) = 12 * k - 2 := by
  unfold pairingA; split_ifs <;> omega

private lemma pairingA_mod4_two_high {k d : ℕ} (hk : 1 ≤ k) (h4 : d % 4 = 2)
    (h1 : 4 * k + 2 < d) (h2 : d ≠ 8 * k - 2) : pairingA k d = 12 * k + 1 - d / 2 := by
  unfold pairingA; split_ifs <;> omega

private lemma pairingA_bounds {k d : ℕ} (hk : 1 ≤ k) (h1 : 1 ≤ d) (h2 : d ≤ 8 * k + 1) :
    let y := pairingA k d
    (1 ≤ y ∧ y ≤ 16 * k + 3 ∧ y ≠ 4 * k + 1 ∧ y ≠ 8 * k + 2 ∧ y ≠ 12 * k + 3) ∧
    (1 ≤ y + d ∧ y + d ≤ 16 * k + 3 ∧ y + d ≠ 4 * k + 1 ∧ y + d ≠ 8 * k + 2 ∧
      y + d ≠ 12 * k + 3) := by
  intro y
  have hy : y = pairingA k d := rfl
  unfold pairingA at hy
  split_ifs at hy <;> omega

private lemma pairingA_surj_low {k x : ℕ} (hk : 1 ≤ k) (hx1 : 1 ≤ x) (hx_le : x ≤ 8 * k + 1)
    (hx4 : x ≠ 4 * k + 1) :
    ∃ d, d ≠ 4 * k + 1 ∧ 1 ≤ d ∧ d ≤ 8 * k + 1 ∧
      (pairingA k d = x ∨ pairingA k d + d = x) := by
  by_cases h1 : x ≤ 2 * k - 1
  · refine ⟨8 * k + 1 - 2 * x, by omega, by omega, by omega, Or.inl ?_⟩
    rw [pairingA_odd_high hk (by omega) (by omega) (by omega)]; omega
  · by_cases h2 : x = 2 * k
    · refine ⟨1, by omega, by omega, by omega, Or.inl ?_⟩
      rw [pairingA_one]; omega
    · by_cases h3 : x = 2 * k + 1
      · refine ⟨1, by omega, by omega, by omega, Or.inr ?_⟩
        rw [pairingA_one]; omega
      · by_cases h4 : x ≤ 4 * k
        · refine ⟨8 * k + 3 - 2 * x, by omega, by omega, by omega, Or.inl ?_⟩
          rw [pairingA_odd_low (by omega) (by omega) (by omega)]; omega
        · by_cases h5 : x = 4 * k + 2
          · refine ⟨8 * k - 2, by omega, by omega, by omega, Or.inl ?_⟩
            rw [pairingA_eightk_sub_two hk]; omega
          · by_cases h6 : x ≤ 6 * k + 1
            · refine ⟨2 * x - 8 * k - 3, by omega, by omega, by omega, Or.inr ?_⟩
              rw [pairingA_odd_low (by omega) (by omega) (by omega)]; omega
            · by_cases h7 : x ≤ 8 * k
              · refine ⟨2 * x - 8 * k - 1, by omega, by omega, by omega, Or.inr ?_⟩
                rw [pairingA_odd_high hk (by omega) (by omega) (by omega)]; omega
              · refine ⟨8 * k + 1, by omega, by omega, by omega, Or.inl ?_⟩
                rw [pairingA_top hk]; omega

private lemma pairingA_surj_high_odd {k x : ℕ} (hx_ge : 8 * k + 3 ≤ x)
    (hx2 : x ≤ 16 * k + 3) (hx12 : x ≠ 12 * k + 3) (hodd : x % 2 = 1) :
    ∃ d, d ≠ 4 * k + 1 ∧ 1 ≤ d ∧ d ≤ 8 * k + 1 ∧
      (pairingA k d = x ∨ pairingA k d + d = x) := by
  by_cases h9 : x ≤ 12 * k + 1
  · refine ⟨24 * k + 6 - 2 * x, by omega, by omega, by omega, Or.inl ?_⟩
    rw [pairingA_mod4_zero (by omega)]; omega
  · refine ⟨2 * x - 24 * k - 6, by omega, by omega, by omega, Or.inr ?_⟩
    rw [pairingA_mod4_zero (by omega)]; omega

private lemma pairingA_surj_high_even {k x : ℕ} (hk : 1 ≤ k) (hx_ge : 8 * k + 3 ≤ x)
    (hx2 : x ≤ 16 * k + 3) (heven : x % 2 = 0) :
    ∃ d, d ≠ 4 * k + 1 ∧ 1 ≤ d ∧ d ≤ 8 * k + 1 ∧
      (pairingA k d = x ∨ pairingA k d + d = x) := by
  by_cases h10 : x ≤ 10 * k - 2
  · refine ⟨24 * k + 2 - 2 * x, by omega, by omega, by omega, Or.inl ?_⟩
    rw [pairingA_mod4_two_high hk (by omega) (by omega) (by omega)]; omega
  · by_cases h11 : x ≤ 12 * k - 4
    · refine ⟨24 * k - 2 - 2 * x, by omega, by omega, by omega, Or.inl ?_⟩
      rw [pairingA_mod4_two_low hk (by omega) (by omega) (by omega)]; omega
    · by_cases h12 : x = 12 * k - 2
      · refine ⟨4 * k + 2, by omega, by omega, by omega, Or.inl ?_⟩
        rw [pairingA_fourk_add_two (by omega)]; omega
      · by_cases h13 : x = 12 * k
        · refine ⟨8 * k - 2, by omega, by omega, by omega, Or.inr ?_⟩
          rw [pairingA_eightk_sub_two hk]; omega
        · by_cases h14 : x ≤ 14 * k - 2
          · refine ⟨2 * x - 24 * k + 2, by omega, by omega, by omega, Or.inr ?_⟩
            rw [pairingA_mod4_two_low hk (by omega) (by omega) (by omega)]; omega
          · by_cases h15 : x = 14 * k
            · refine ⟨2, by omega, by omega, by omega, Or.inl ?_⟩
              rw [pairingA_two]; omega
            · by_cases h16 : x = 14 * k + 2
              · refine ⟨2, by omega, by omega, by omega, Or.inr ?_⟩
                rw [pairingA_two]; omega
              · by_cases h17 : x ≤ 16 * k - 2
                · refine ⟨2 * x - 24 * k - 2, by omega, by omega, by omega, Or.inr ?_⟩
                  rw [pairingA_mod4_two_high hk (by omega) (by omega) (by omega)]; omega
                · by_cases h18 : x = 16 * k
                  · refine ⟨4 * k + 2, by omega, by omega, by omega, Or.inr ?_⟩
                    rw [pairingA_fourk_add_two (by omega)]; omega
                  · refine ⟨8 * k + 1, by omega, by omega, by omega, Or.inr ?_⟩
                    rw [pairingA_top hk]; omega

theorem near_skolem_three_hooks_mod_four_one (k : ℕ) (hk : 1 ≤ k) :
    let D : Finset ℕ := (Finset.Icc 1 (8 * k + 1)).erase (4 * k + 1);
    let P : Finset ℕ := Finset.Icc 1 (16 * k + 3) \ {4 * k + 1, 8 * k + 2, 12 * k + 3};
    let a : ℕ → ℕ := fun d =>
      if d % 2 = 1 then
        if d = 1 then 2 * k
        else if d ≤ 4 * k - 1 then 4 * k + 1 - (d - 1) / 2
        else if d = 8 * k + 1 then 8 * k + 1
        else 4 * k - (d - 1) / 2
      else if d % 4 = 0 then 12 * k + 3 - d / 2
      else if d = 2 then 14 * k
      else if d = 8 * k - 2 then 4 * k + 2
      else if d ≤ 4 * k - 2 then 12 * k - 1 - d / 2
      else if d = 4 * k + 2 then 12 * k - 2
      else 12 * k + 1 - d / 2;
    D.image a ∪ D.image (fun d => a d + d) = P ∧
      Disjoint (D.image a) (D.image (fun d => a d + d)) ∧
      Set.InjOn a (D : Set ℕ) ∧
      Set.InjOn (fun d => a d + d) (D : Set ℕ) := by
  intro D P a
  let b : ℕ → ℕ := fun d => a d + d
  have hDcard : D.card = 8 * k := by
    have hmem : 4 * k + 1 ∈ Finset.Icc 1 (8 * k + 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hIcc : (Finset.Icc 1 (8 * k + 1)).card = 8 * k + 1 := by
      rw [Nat.card_Icc]
      omega
    dsimp only [D]
    rw [Finset.card_erase_of_mem hmem, hIcc]
    omega
  have hPcard : P.card = 16 * k := by
    let H : Finset ℕ := {4 * k + 1, 8 * k + 2, 12 * k + 3}
    have hHsub : H ⊆ Finset.Icc 1 (16 * k + 3) := by
      intro x hx
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Icc]
      omega
    have hHcard : H.card = 3 := by
      have h1 : 4 * k + 1 ∉ ({8 * k + 2, 12 * k + 3} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h2 : 8 * k + 2 ∉ ({12 * k + 3} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        omega
      dsimp only [H]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hIcc : (Finset.Icc 1 (16 * k + 3)).card = 16 * k + 3 := by
      rw [Nat.card_Icc]
      omega
    have hadd : P.card + H.card = (Finset.Icc 1 (16 * k + 3)).card :=
      Finset.card_sdiff_add_card_eq_card hHsub
    omega
  have hmemP : ∀ d ∈ D, a d ∈ P ∧ b d ∈ P := by
    intro d hd
    simp only [D, Finset.mem_erase, Finset.mem_Icc] at hd
    have hb := pairingA_bounds hk hd.2.1 hd.2.2
    simp only [P, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    exact ⟨⟨⟨hb.1.1, hb.1.2.1⟩, hb.1.2.2.1, hb.1.2.2.2.1, hb.1.2.2.2.2⟩,
      ⟨⟨hb.2.1, hb.2.2.1⟩, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩⟩
  have hsub : D.image a ∪ D.image b ⊆ P := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact (hmemP d hd).1
    · exact (hmemP d hd).2
  have hsup : P ⊆ D.image a ∪ D.image b := by
    intro x hx
    simp only [P, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hx
    rcases hx with ⟨⟨hx1, hx2⟩, hx4, hx8, hx12⟩
    have hex : ∃ d, d ≠ 4 * k + 1 ∧ 1 ≤ d ∧ d ≤ 8 * k + 1 ∧
        (pairingA k d = x ∨ pairingA k d + d = x) := by
      by_cases hlow : x ≤ 8 * k + 1
      · exact pairingA_surj_low hk hx1 hlow hx4
      · by_cases hodd : x % 2 = 1
        · exact pairingA_surj_high_odd (by omega) hx2 hx12 hodd
        · exact pairingA_surj_high_even hk (by omega) hx2 (by omega)
    rcases hex with ⟨d, hne, hd1, hd2, hEq | hEq⟩
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨d, ?_, hEq⟩
      simp only [D, Finset.mem_erase, Finset.mem_Icc]
      exact ⟨hne, hd1, hd2⟩
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨d, ?_, hEq⟩
      simp only [D, Finset.mem_erase, Finset.mem_Icc]
      exact ⟨hne, hd1, hd2⟩
  have hunion : D.image a ∪ D.image b = P := Finset.Subset.antisymm hsub hsup
  have hle_a : (D.image a).card ≤ D.card := Finset.card_image_le
  have hle_b : (D.image b).card ≤ D.card := Finset.card_image_le
  have hui : (D.image a ∪ D.image b).card + (D.image a ∩ D.image b).card =
      (D.image a).card + (D.image b).card := Finset.card_union_add_card_inter _ _
  have hinter : (D.image a ∩ D.image b).card = 0 := by
    rw [hunion, hPcard] at hui
    omega
  have hcard_a : (D.image a).card = D.card := by
    rw [hunion, hPcard] at hui
    omega
  have hcard_b : (D.image b).card = D.card := by
    rw [hunion, hPcard] at hui
    omega
  refine ⟨hunion, ?_, ?_, ?_⟩
  · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
  · exact Finset.card_image_iff.mp hcard_a
  · exact Finset.card_image_iff.mp hcard_b

end
