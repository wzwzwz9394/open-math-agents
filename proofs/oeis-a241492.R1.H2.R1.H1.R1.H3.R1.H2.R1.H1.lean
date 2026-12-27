import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
Proof of `oeis-a241492.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1`.
The hypotheses `p ≤ 300` and `23256 < p` are contradictory, so the statement holds vacuously.
-/

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro p _ hle hgt
  omega
