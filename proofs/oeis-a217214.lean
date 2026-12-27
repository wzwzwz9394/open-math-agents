import OMAStatements.S_oeis_a217214
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a217214.main :=
  fun | S, G, hS, _, hG, m+5, _ => by
          have h1 := congr(d⁄dX ℚ $hS)
          have h2 := congr(d⁄dX ℚ $hG)
          simp [← map_ofNat C] at h1 h2
          simp only [map_ofNat] at h1 h2
          have root_ode : 2*(1-4*X)*(d⁄dX ℚ S) + 4*S = 0 := by
            linear_combination S*h1 - (2*d⁄dX ℚ S)*hS
          have nonzero : (2*(1-4*X)^3 : ℚ⟦X⟧) ≠ 0 :=
            fun e => by simpa [← map_ofNat C] using congrArg constantCoeff e
          have h : d⁄dX ℚ G * (X - 15*X^2 + 83*X^3 - 196*X^4 + 138*X^5 + 88*X^6) +
              G * (1 - 14*X + 71*X^2 - 154*X^3 + 146*X^4 - 44*X^5) =
              8*X^3 + 72*X^4 - 240*X^5 - 44*X^6 := by
            apply mul_left_cancel₀ nonzero
            linear_combination
              (2*(1-4*X)*(1-11*X+39*X^2-40*X^3-22*X^4))*h2 -
              (2*((1-4*X)*(-11+78*X-120*X^2-88*X^3)-2*(1-11*X+39*X^2-40*X^3-22*X^4)))*hG -
              (1-11*X+39*X^2-40*X^3-22*X^4)^2*root_ode
          have d1 := congr(d⁄dX ℚ $h)
          simp [← map_ofNat C] at d1
          simp only [map_ofNat] at d1
          have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (-423*X^2 - 423*X^3 + 17801*X^4 - 37364*X^5) + d⁄dX ℚ G * (872*X + 3510*X^2 + 4478*X^3 - 47462*X^4) + G * (1718 + 6074*X - 22460*X^2 + 14390*X^3) = 3592*X^3 + 33072*X^4 :=
            mul_left_cancel₀ (show (-1 + 11*X - 39*X^2 + 40*X^3 + 22*X^4 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h) (by linear_combination (-1718 - 5306*X + 39510*X^2)*h + (423*X + 2115*X^2 - 9341*X^3)*d1)
          have h := congr(coeff (m+5) $h)
          simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢
          linarith
