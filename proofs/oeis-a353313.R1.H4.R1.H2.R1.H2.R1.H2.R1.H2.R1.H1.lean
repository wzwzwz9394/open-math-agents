import OMAReductions.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1`.

This follows directly from `H1_holds` in the reduction module, which verifies
all five residue cases `n ∈ {1906, 1933, 1960, 1987, 2014}` in `(1882, 2032]`.
-/

theorem OMA.solution : OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1_holds
