import OMAReductions.R_OeisA185150_conjecture_R1_H2_R2_H3_R1_H2_R1
import Mathlib

/-! The hypotheses `n ≤ 325` and `10 ^ 9 + 100 < n` are incompatible, so the statement holds
vacuously. -/

theorem OMA.solution : OMA.R_OeisA185150_conjecture_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro n _ h1 h2
  norm_num at h2
  omega
