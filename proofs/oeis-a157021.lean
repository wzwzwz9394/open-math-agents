import OMAStatements.S_oeis_a157021

-- Credit: @ivillar (first proof, #31870), @czm111111 (shorter proof).
-- Source: https://oeis.org/A157021, first recurrence by R. J. Mathar.

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a157021.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at h1 h2
  have h : d⁄dX ℚ G * (X - 7*X^2 + 22*X^3 - 40*X^4 + 41*X^5 - 19*X^6 - 4*X^7 + 6*X^8) +
      G * (4 - 25*X + 68*X^2 - 104*X^3 + 88*X^4 - 33*X^5 + 6*X^7) =
      4 - 20*X + 48*X^2 - 64*X^3 + 48*X^4 - 16*X^5 := by
    have four : (4 : ℚ⟦X⟧) ≠ 0 := fun e => by
      simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff e
    apply mul_left_cancel₀ (mul_ne_zero four (pow_ne_zero 3 X_ne_zero))
    -- With P = S² and V = 1-2X+2X², the multipliers are 2PV and -(2PV' + P'V).
    linear_combination (2-12*X+32*X^2-48*X^3+34*X^4-4*X^5-12*X^6)*h2 +
      (8-44*X+100*X^2-100*X^3+20*X^4+48*X^5)*hG -
      (1-2*X+2*X^2)^2 * (S*h1 - 2*(d⁄dX ℚ S)*hS)
  have h := congrArg (coeff (m+7)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
    ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
