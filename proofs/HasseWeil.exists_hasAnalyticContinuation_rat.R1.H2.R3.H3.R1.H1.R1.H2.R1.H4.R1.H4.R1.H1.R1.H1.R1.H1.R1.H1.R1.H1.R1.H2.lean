import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-- A trace-zero unramified cocycle is a coboundary exactly when its
Frobenius trace variation vanishes. No choice of eigenvalues is needed. -/
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro k _ F C hreg hC
  constructor
  · intro ht
    let d := F.trace ^ 2 - 4 * F.det
    have hd : d ≠ 0 := sub_ne_zero.mpr hreg
    let Y := F * C - C * F
    have h : F * Y - Y * F = d • C := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hC ht
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Y, d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
          Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]
      · linear_combination (F 1 1 - F 0 0) * ht +
          (F 1 1 * (F 0 0 - F 1 1) - 2 * F 0 1 * F 1 0) * hC
      · linear_combination F 0 1 * (F 0 0 + F 1 1) * hC - 2 * F 0 1 * ht
      · linear_combination F 1 0 * (F 0 0 + F 1 1) * hC - 2 * F 1 0 * ht
      · linear_combination (F 0 0 - F 1 1) * ht +
          (F 0 0 * (F 1 1 - F 0 0) - 2 * F 0 1 * F 1 0) * hC
    refine ⟨d⁻¹ • (Y * F), ?_, ?_⟩
    · have hy : Y * F = F * (C * F) - (C * F) * F := by
        change (F * C - C * F) * F = _
        rw [sub_mul, mul_assoc F C F]
      rw [Matrix.trace_smul, hy, Matrix.trace_sub, Matrix.trace_mul_comm F (C * F),
        sub_self, smul_zero]
    · symm
      calc
        _ = d⁻¹ • ((F * Y - Y * F) * F) := by
          rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, sub_mul (F * Y) (Y * F) F, mul_assoc F Y F]
        _ = C * F := by rw [h, smul_mul_assoc, inv_smul_smul₀ hd]
  · rintro ⟨X, _, hx⟩
    rw [hx, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
