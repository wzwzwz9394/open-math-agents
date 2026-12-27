import OMAStatements.S_oeis_a162533
import Mathlib
open PowerSeries OMA.S_oeis_a162533

-- Credit: @pattie7703 (first proof), @jacksundaynature (#130671), @czm111111 (shorter proof).
-- Source: https://oeis.org/A162533, generating function by Paul Barry and recurrence by R. J. Mathar.
-- The square root calculation is from the previous proof.

theorem OMA.solution : type_of% @OMA.S_oeis_a162533.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  let A := ((1 - X) * S) * R⁻¹
  have ha (i : ℕ) : a i = coeff i A := rfl
  simp only [ha]
  have e : A * S = 1 - X := by
    unfold A
    rw [mul_right_comm, mul_assoc (1-X), ← pow_two, s, mul_assoc, PowerSeries.mul_inv_cancel]
    · simp
    · simp [R]
  have q : 2 * ((1-X) * (R * d⁄dX ℚ A)) + (2 * R + (1-X) * d⁄dX ℚ R) * A = 0 := by
    have h := congrArg (d⁄dX ℚ) e
    rw [← s, ← e]
    simp at h ⊢
    linear_combination 2 * S^2 * A * h
  have c := congrArg (coeff (k+4)) q
  cases k <;> simp [R, ← map_ofNat (C : ℚ →+* ℚ⟦X⟧), sub_mul, add_mul,
    pow_succ, mul_assoc, coeff_succ_X_mul, coeff_derivative] at c ⊢ <;>
    linear_combination c/2
