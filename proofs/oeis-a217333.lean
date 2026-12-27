import OMAStatements.S_oeis_a217333
import Mathlib
open PowerSeries OMA.S_oeis_a217333

-- Credit: @Genbox (first proof), @jacksundaynature (#39955), @czm111111 (shorter proof).
-- Source: https://oeis.org/A217333, recurrence by R. J. Mathar.

-- Use the root identity from #39955. Above degree one, only -S/2 contributes.
theorem OMA.solution : type_of% @OMA.S_oeis_a217333.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  have h : 2 * (R * d⁄dX ℚ S) = d⁄dX ℚ R * S := by
    rw [← s]
    simp
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have c := congrArg (coeff (k + 6)) h
  simp (disch := omega) [R, a, coeff_X, ← map_ofNat (C : ℚ →+* ℚ⟦X⟧), C_inv, add_mul, sub_mul, pow_succ,
    mul_assoc, coeff_succ_X_mul, coeff_derivative] at c ⊢
  linear_combination -1/4 * c
