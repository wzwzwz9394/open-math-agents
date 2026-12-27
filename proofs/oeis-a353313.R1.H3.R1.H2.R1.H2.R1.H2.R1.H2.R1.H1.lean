import OMAReductions.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `oeis-a353313.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.

Directly applies `H1_holds` exported by the reduction module.
-/

theorem OMA.solution : OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1_holds
