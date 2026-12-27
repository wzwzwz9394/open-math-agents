import OMAReductions.R_oeis_a063790_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The same twin prime pair works at the upper endpoint and hence below it. -/

theorem OMA.solution : OMA.R_oeis_a063790_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B _ hB
  refine ⟨2549, hB.trans_lt (by decide), ?_, ?_⟩ <;> norm_num
