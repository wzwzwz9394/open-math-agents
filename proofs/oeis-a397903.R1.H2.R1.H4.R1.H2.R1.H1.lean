import OMAReductions.R_oeis_a397903_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-! The hypotheses `n ≤ 325` and `10 ^ 27 < n` are incompatible, so the statement holds
vacuously. -/

theorem OMA.solution : OMA.R_oeis_a397903_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n _ h1 _ h2
  norm_num at h2
  omega
