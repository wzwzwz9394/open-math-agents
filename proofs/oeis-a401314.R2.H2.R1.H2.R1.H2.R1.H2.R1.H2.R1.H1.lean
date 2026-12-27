import OMAReductions.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `oeis-a401314.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1`.

Directly applies `H1_holds` from the reduction module, which verifies all cases
`450 < i ≤ 600`.
-/

theorem OMA.solution : OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1_holds
