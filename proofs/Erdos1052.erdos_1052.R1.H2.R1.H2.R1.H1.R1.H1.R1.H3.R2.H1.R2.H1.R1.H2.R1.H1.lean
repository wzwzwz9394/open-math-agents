import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H1.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H2_R1.H1 := by
  intro r hr300 _
  refine ⟨0, ?_⟩
  intro _ _ _ S _ _ _
  intro _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ hr
  intro _ _ _ _ _ _ _ _ _ _ hmin
  -- Sの全要素の下限をrに適用する。
  exact False.elim ((by decide : ¬ 2626 ≤ 300) ((hmin r hr).trans hr300))
