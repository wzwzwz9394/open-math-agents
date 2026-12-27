import OMAReductions.R_Bloch_landauConstant_exact_value_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A ball of nonpositive radius is contained in every polynomial image. -/

theorem OMA.solution : OMA.R_Bloch_landauConstant_exact_value_R2_H2_R1.H1 := by
  intro B hB _ p _ _
  refine ⟨0, ?_⟩
  rw [Metric.ball_eq_empty.mpr hB]
  exact Set.empty_subset _
