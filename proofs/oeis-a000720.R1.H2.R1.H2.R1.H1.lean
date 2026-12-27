import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1
-- Step oeis-a000720.R1.H2.R1.H2.R1.H1: vacuous. Two hypotheses bound the same variable from both sides inconsistently.
theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H2_R1.H1 := by
  intro _ _ a b
  exact absurd (b.trans_le a) (by decide)
