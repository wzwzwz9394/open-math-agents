import OMAReductions.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `oeis-a353313.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
The reduction module already establishes `H1_holds : H1`.
-/

theorem OMA.solution : OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a353313_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1_holds
