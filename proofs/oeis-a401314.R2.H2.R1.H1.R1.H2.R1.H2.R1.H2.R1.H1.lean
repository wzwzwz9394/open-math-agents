import OMAReductions.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1`.

This follows directly from `H1_holds` in the reduction module, which verifies
every case `451 ≤ i ≤ 600`.
-/

theorem OMA.solution : OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1_holds
