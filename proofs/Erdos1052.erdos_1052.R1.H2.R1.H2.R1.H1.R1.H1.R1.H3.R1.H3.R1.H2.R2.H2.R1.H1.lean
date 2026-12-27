import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R2_H2_R1
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R2.H2.R1.H1: vacuous. Two hypotheses bound the same variable from both sides inconsistently.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R2_H2_R1.H1 := by
  intro _ _ a
  refine ⟨0, ?_⟩
  intro _ _ b
  exact absurd (b.trans a) (by decide)
