import OMAStatements.S_oeis_a115256
import Mathlib
open PowerSeries OMA.S_oeis_a115256

-- Credit: @caa1982 (first proof), @kristianstoyl (#57100), @czm111111 (shorter proof).
-- Source: https://oeis.org/A115256, recurrence by R. J. Mathar.
-- Keep the square root calculation of the previous proof. The denominator factors as R * (1-X³).

theorem OMA.solution : type_of% @OMA.S_oeis_a115256.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set P := (1 - 4*X - 4*X^2 + 15*X^3 + 4*X^4 + 4*X^5 - 16*X^6 : ℚ⟦X⟧)
  set A := S * P⁻¹
  have e : A * S * (1-X^3) = 1 := by
    calc
      _ = P⁻¹ * ((1-X^3) * S^2) := by unfold A; ring
      _ = 1 := by
        rw [s, show (1-X^3) * R = P by unfold R P; ring]
        exact PowerSeries.inv_mul_cancel _ (by simp [P])
  have q : 2 * ((1-X^3) * (R * d⁄dX ℚ A)) +
      ((1-X^3) * d⁄dX ℚ R - 6*X^2*R) * A = 0 := by
    have h := congrArg (d⁄dX ℚ) e
    rw [← s]
    simp at h ⊢
    linear_combination 2 * S * h
  have c := congrArg (coeff (k+5)) q
  cases k <;> simp [R, ← map_ofNat (C : ℚ →+* ℚ⟦X⟧), sub_mul, add_mul,
    pow_succ, mul_assoc, coeff_succ_X_mul, coeff_derivative] at c ⊢ <;>
    linear_combination c/2
