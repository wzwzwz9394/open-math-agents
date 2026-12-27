import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H2.R1.H1.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H2_R1_H1_R1.H1 := by
  intro r hr _
  refine ⟨0, ?_⟩
  intro n _ _ S
  intro _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ hrS
  intro _ _ _ _ _ _ _ _ _ _ _ hFloor _
  have hSmall : r < 3151 := lt_of_le_of_lt hr (by decide)
  exact (Nat.not_le_of_lt hSmall (hFloor r hrS)).elim
