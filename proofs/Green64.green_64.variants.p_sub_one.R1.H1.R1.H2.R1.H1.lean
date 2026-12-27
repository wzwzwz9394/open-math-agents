import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1_H2_R1.H1 := by
  intro N h
  exact Or.inl ⟨359, h.trans (by decide), by decide, by decide +kernel, by decide +kernel⟩
