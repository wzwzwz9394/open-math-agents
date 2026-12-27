import OMAStatements.S_oeis_a116409
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a116409.main :=
  fun | S, G, hS, _, hG, m+4, _ => by
          have h1 := congr(d⁄dX ℚ $hS)
          have h2 := congr(d⁄dX ℚ $hG)
          simp [← map_ofNat C] at h1 h2
          simp only [map_ofNat] at h1 h2
          have key : 4*(X*d⁄dX ℚ G) - 24*(X*(X*d⁄dX ℚ G)) + 32*(X^2*(X*d⁄dX ℚ G)) + 24*(X^3*(X*d⁄dX ℚ G)) - 36*(X^4*(X*d⁄dX ℚ G)) - 8*(X*G) + 24*(X^2*G) + 24*(X^3*G) - 72*(X^4*G) = 12*X^3 := mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (1 + X : ℚ⟦X⟧) ≠ 0) (by
            linear_combination X*((2 - 4*X - 6*X^2)*h2 - (-2 - 6*X)*hG + (1)^2*(-((2)*d⁄dX ℚ S + (0)*S)*hS + (1)*S*h1)))
          have h := congr(coeff (m+4) $key)
          rcases m with _ | m <;> simp [← map_ofNat C, coeff_X_pow_mul', coeff_derivative] at h ⊢ <;>
            linear_combination h/4
