import OMAStatements.S_oeis_a102879

-- Credit: @ivillar (first Lean proof, #33572), @czm111111 (shorter proof).
-- Source: https://oeis.org/A102879, recurrence by R. J. Mathar and ODE by Robert Israel.

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a102879.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) h2
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  -- Differentiate both defining equations and eliminate S and its derivative together.
  have h : d⁄dX ℚ G * (-2+8*X-2*X^2+2*X^4-8*X^5+2*X^6) +
      G * (4-8*X+24*X^2-8*X^3+4*X^4) = 0 := by
    linear_combination (1-X^2)*(G*e1 - 2*S*e2 + 2*(d⁄dX ℚ G)*h1) + 4*X*(G*h1-S*h2)
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have ode : d⁄dX ℚ (d⁄dX ℚ G) * (X-4*X^2+2*X^3-4*X^4+X^5) +
      d⁄dX ℚ G * (-2+2*X+2*X^2-10*X^3+4*X^4) + G * (4-4*X+4*X^2) = 0 := by
    apply mul_left_cancel₀ (show (-2+2*X^2 : ℚ⟦X⟧) ≠ 0 from fun e => by
      simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff e)
    linear_combination X*d1 - 2*h
  have h := congrArg (coeff (m+3)) ode
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
    ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
