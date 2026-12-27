import OMAStatements.S_oeis_a247471

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a247471.main := by
  intro T G hT hg
  rintro (_|_|_|_|_|_|_|_|m) hn <;> try omega
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  set S := 2*X^3*T - (1-X-X^2) with hd
  have hS : S^2 = 1 - 2*X - X^2 - 2*X^3 + X^4 := by
    rw [hd]
    linear_combination -4*X^3*hT
  have hG : 2*X^3*G = 1 - 3*X + 3*X^3 + 2*X^4 - X^5 - X^6 + (1-X-X^2)^2*S := by
    rw [hd]
    linear_combination 2*X^3*hg - 2*X^3*(1-X-X^2)*hT
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  let H := X*d⁄dX ℚ G
  have key : 4*H - 12*(X*H) + 4*(X^3*H) + 16*(X^4*H) + 4*(X^5*H) - 4*(X^6*H) + 12*G - 24*(X*G) - 24*(X^3*G) - 8*(X^4*G) - 16*(X^5*G) + 12*(X^6*G) = 24*X^3 - 32*X^4 - 8*X^5 - 8*X^7 := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (1 - X - X^2 : ℚ⟦X⟧) ≠ 0)) (by
    linear_combination ((2*(1-X-X^2)^2*(1-2*X-X^2-2*X^3+X^4))*h2 - (2*(1-X-X^2)*(-3+9*X^2+14*X^3+7*X^4-6*X^5))*hG + (1-X-X^2)^4*(-2*d⁄dX ℚ S*hS+S*h1)))
  have h := congrArg (coeff (m+8)) key
  simp [H, ← map_ofNat C, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/4
