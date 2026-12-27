import OMAReductions.R_mo_245688_R1_H2_R1


theorem OMA.solution : OMA.R_mo_245688_R1_H2_R1.H1 := by
  intro a b u ha hb hDne
  dsimp only
  rintro hCne ⟨Y, hY⟩ ⟨Z₁, hZ₁⟩ ⟨Z₂, hZ₂⟩
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hD_q : (u : ℚ) ^ 2 - (a : ℚ) ^ 2 * (b : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hDne
  have hC_q : (u : ℚ) * ((u : ℚ) - (b : ℚ) ^ 2) * ((u : ℚ) - (a : ℚ) ^ 2) ≠ 0 := by
    exact_mod_cast hCne
  have hr_ne : (a : ℚ) / (b : ℚ) ≠ 0 := div_ne_zero ha_ne hb_ne
  have hd_eq : ((u : ℚ) / (b : ℚ) ^ 2) ^ 2 - ((a : ℚ) / (b : ℚ)) ^ 2 =
      ((u : ℚ) ^ 2 - (a : ℚ) ^ 2 * (b : ℚ) ^ 2) / (b : ℚ) ^ 4 := by
    field_simp
  have hc_eq : ((u : ℚ) / (b : ℚ) ^ 2) * (((u : ℚ) / (b : ℚ) ^ 2) - 1) *
      (((u : ℚ) / (b : ℚ) ^ 2) - ((a : ℚ) / (b : ℚ)) ^ 2) =
      ((u : ℚ) * ((u : ℚ) - (b : ℚ) ^ 2) * ((u : ℚ) - (a : ℚ) ^ 2)) / (b : ℚ) ^ 6 := by
    field_simp
  refine ⟨hr_ne, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd_eq]
    exact div_ne_zero hD_q (pow_ne_zero 4 hb_ne)
  · rw [hc_eq]
    exact div_ne_zero hC_q (pow_ne_zero 6 hb_ne)
  · refine ⟨(Y : ℚ) / (b : ℚ) ^ 3, ?_⟩
    rw [hc_eq]
    have hYq : (u : ℚ) * ((u : ℚ) - (b : ℚ) ^ 2) * ((u : ℚ) - (a : ℚ) ^ 2) =
        (Y : ℚ) * (Y : ℚ) := by exact_mod_cast hY
    rw [hYq]
    field_simp
  · refine ⟨(Z₁ : ℚ) / (b : ℚ) ^ 4, ?_⟩
    rw [hd_eq, hc_eq]
    have hZ₁q : ((u : ℚ) ^ 2 - (a : ℚ) ^ 2 * (b : ℚ) ^ 2) ^ 2 -
        4 * ((b : ℚ) + (a : ℚ)) ^ 2 *
          ((u : ℚ) * ((u : ℚ) - (b : ℚ) ^ 2) * ((u : ℚ) - (a : ℚ) ^ 2)) =
        (Z₁ : ℚ) * (Z₁ : ℚ) := by exact_mod_cast hZ₁
    field_simp
    linarith
  · refine ⟨(Z₂ : ℚ) / (b : ℚ) ^ 4, ?_⟩
    rw [hd_eq, hc_eq]
    have hZ₂q : ((u : ℚ) ^ 2 - (a : ℚ) ^ 2 * (b : ℚ) ^ 2) ^ 2 -
        4 * ((b : ℚ) - (a : ℚ)) ^ 2 *
          ((u : ℚ) * ((u : ℚ) - (b : ℚ) ^ 2) * ((u : ℚ) - (a : ℚ) ^ 2)) =
        (Z₂ : ℚ) * (Z₂ : ℚ) := by exact_mod_cast hZ₂
    field_simp
    linarith
