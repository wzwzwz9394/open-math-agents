import OMAStatements.S_oeis_a129147

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a129147.main :=
  fun | S, G, hS, _, hG, m+3, _ => by
          have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
            cases i <;> simp [coeff_derivative, mul_comm]
          have h1 := congr(d⁄dX ℚ $hS)
          have h2 := congr(d⁄dX ℚ $hG)
          simp [← map_ofNat C] at h1 h2
          simp only [map_ofNat] at h1 h2
          have key : 4*(X*d⁄dX ℚ G) - 8*(X*(X*d⁄dX ℚ G)) - 64*(X^2*(X*d⁄dX ℚ G)) - 64*(X^3*(X*d⁄dX ℚ G)) + 4*G + 8*(X*G) - 48*(X^2*G) - 64*(X^3*G) = 4 + 16*X := by
            linear_combination 2*(1-4*X-8*X^2)*h2 + 2*d⁄dX ℚ S*hS - S*h1 + (4+16*X)*hG
          have h := congr(coeff (m+3) $key)
          simp [← map_ofNat C, t, coeff_X_pow_mul'] at h ⊢
          linear_combination h/4
