import OMAStatements.S_oeis_a122648

-- Credit: @jared-jasinski (first proof), @dreadloop (#241121), @czm111111 (shorter proof).
-- Source: https://oeis.org/A122648, recurrence by R. J. Mathar.
-- Source: https://oeis.org/A122648/a122648.pdf (Sela Fried, Theorem 1).

open PowerSeries OMA.S_oeis_a122648

/-- Fried's differential equation, by direct differentiation of the two factors. -/
private lemma fried : d⁄dX ℚ (d⁄dX ℚ egf) - (4*X+2)*d⁄dX ℚ egf +
    (4*X^2+4*X-2)*egf = 0 := by
  have he : HasSubst (X^2 : ℚ⟦X⟧) := HasSubst.X_pow (by decide)
  have hh : HasSubst (C (2 : ℚ) * X) := HasSubst.X'.mul_right
  simp [egf, E, H, derivative_subst he, derivative_subst hh, derivative_exp,
    ← map_ofNat (C : ℚ →+* ℚ⟦X⟧)]
  simp only [map_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a122648.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (k+2)) fried
  simp [← map_ofNat (C : ℚ →+* ℚ⟦X⟧), add_mul, sub_mul, pow_succ, mul_assoc,
    coeff_succ_X_mul, coeff_derivative] at h
  simp [a, Nat.factorial_succ]
  linear_combination ((k+2 : ℚ)*(k+1)*k.factorial) * h
