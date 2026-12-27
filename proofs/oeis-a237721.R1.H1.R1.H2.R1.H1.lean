import OMAReductions.R_oeis_a237721_R1_H1_R1_H2_R1

-- Step oeis-a237721.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a237721.R1.H1.R1.H2.R1
-- Credit: @Stewasev
-- H1 := ∀ z : ℝ, z ≤ 0 → 73.2 ≤ z →     64 * Real.pi ^ 2 * (Chebyshev.psi z - z) ^ 2 < z * (Real.log z) ^ 4

theorem OMA.solution : OMA.R_oeis_a237721_R1_H1_R1_H2_R1.H1 := by
  intro z hz hbig
  linarith

