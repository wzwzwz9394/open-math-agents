import OMAReductions.R_oeis_a353313_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `OMA.R_oeis_a353313_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1` using the
verified finite-range theorem `H1_holds` from the reduction module.
-/

theorem OMA.solution : OMA.R_oeis_a353313_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a353313_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1_holds
