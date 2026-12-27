import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H1_R1

/-!
Proof of `Selfridge.selfridge_conjecture.R1.H2.R1.H1.R1.H1.R1.H1`.

The hypotheses `k ≤ 300` and `1024 < k` are directly contradictory.
-/

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro k p hle hgt
  omega
