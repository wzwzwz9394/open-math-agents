import OMAReductions.R_oeis_a371916_R1_H1_R1_H1_R1

-- Step oeis-a371916.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a371916.R1.H1.R1.H1.R1
-- Credit: @shiahn112
-- The merged reduction already proves this hypothesis as `OMA.R_oeis_a371916_R1_H1_R1_H1_R1.suffix_bound`; this file closes the step with it.

theorem OMA.solution : OMA.R_oeis_a371916_R1_H1_R1_H1_R1.H1 :=
  OMA.R_oeis_a371916_R1_H1_R1_H1_R1.suffix_bound
