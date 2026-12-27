import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2_H2_R1
-- Step Erdos542.erdos_542.variants.only_two.R1.H3.R1.H2.R2.H2.R1.H1: vacuous. Two hypotheses bound the same variable from both sides inconsistently.
theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1_H2_R2_H2_R1.H1 := by
  intro _ a _ _ _ _ _ b
  exact absurd (b.trans a) (by decide)
