import OMAStatements.S_oeis_a181933
open PowerSeries OMA.S_oeis_a181933

-- Credit: @pattie7703 (first proof, #19736), @czm111111 (shorter proof).
-- Source: https://oeis.org/A181933, recurrence by R. J. Mathar.
-- Keep the original binomial-series argument and factor R out of the denominator.

theorem OMA.solution : type_of% @OMA.S_oeis_a181933.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set P := (4 + 20 * X + 18 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧)
  set A := (1 + 5 * X + 4 * X ^ 2 + (-1 + X) * S) * P⁻¹
  let T := A * (4+4*X+2*X^2) - (1+X)
  have b : S * T = X-1 := by
    apply mul_left_cancel₀ (show S ≠ 0 by
      intro z
      have := congrArg constantCoeff s
      simp [R,z] at this)
    rw [← mul_assoc, ← sq, s]
    have h := PowerSeries.inv_mul_cancel P (by simp [P,map_ofNat])
    unfold T R A P
    unfold P at h
    linear_combination (1+5*X+4*X^2+(-1+X)*S)*h
  have q : 2*(X-1)*R*d⁄dX ℚ T + ((X-1)*d⁄dX ℚ R-2*R)*T = 0 := by
    have h := congrArg (d⁄dX ℚ) b
    rw [← s]
    simp at h ⊢
    linear_combination 2*(X-1)*S*h - 2*S*b
  have c := congrArg (coeff (k+3)) q
  cases k <;> simp [R,T, mul_left_comm A, coeff_X, mul_add, mul_sub, ← map_ofNat (C : ℚ →+* ℚ⟦X⟧), add_mul, sub_mul,
    pow_succ, mul_assoc, coeff_succ_X_mul, coeff_derivative] at c ⊢ <;>
    linear_combination -c/4
