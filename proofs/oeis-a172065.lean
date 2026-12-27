import OMAStatements.S_oeis_a172065
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172065.main :=
  fun | S, c, G, h1, _, h2, h3, m+2, _ => by
          -- Clear the power of c at once before eliminating the square root.
          have aux : (2*X)^8 * (G * (3*S-1+4*X)) = 2*(1-S)^8 := by
            rw [h3,mul_left_comm,← mul_pow,h2]
          have hD : (-524288*X^16 + 1835008*X^17 + 1048576*X^18)*G = 131072*X^8 - 1179648*X^9 + 3276800*X^10 - 2359296*X^11 - 1179648*X^12 + 524288*X^13 + (-131072*X^8 + 917504*X^9 - 1703936*X^10 + 262144*X^11 + 655360*X^12)*S := by
            linear_combination (2*X)^8 * (-1 + 4*X - 3*S) * aux +
              (131584*X^8 - 655360*X^9 + 655360*X^10 + 262144*X^11 - 131072*X^12 + 589824*X^16*G + (-133632*X^8 + 399360*X^9 - 106496*X^10 - 163840*X^11)*S + (133632*X^8 - 178176*X^9 - 57344*X^10 + 32768*X^11)*S^2 + (-119296*X^8 + 36864*X^9 + 40960*X^10)*S^3 + (83456*X^8 + 12288*X^9 - 8192*X^10)*S^4 + (-40448*X^8 - 10240*X^9)*S^5 + (11776*X^8 + 2048*X^9)*S^6 - 1536*X^8*S^7)*h1
          have e1 := congr(d⁄dX ℚ $h1)
          have e2 := congr(d⁄dX ℚ $hD)
          simp [← map_ofNat C] at e1 e2
          simp only [map_ofNat] at e1 e2
          have h : d⁄dX ℚ G * (-2*X + 21*X^2 - 71*X^3 + 67*X^4 + 48*X^5 - 43*X^6 - 20*X^7) + G * (-16 + 157*X - 482*X^2 + 367*X^3 + 354*X^4 - 207*X^5 - 110*X^6) = -16 - 5*X :=
            mul_left_cancel₀ (show (X^23*(-68719476736 + 274877906944*X) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h)) (by linear_combination (-262144*X^8 + 2883584*X^9 - 10747904*X^10 + 14155776*X^11 - 786432*X^12 - 5242880*X^13)*e2 - (-2097152*X^7 + 25427968*X^8 - 103809024*X^9 + 148897792*X^10 - 8388608*X^11 - 65536000*X^12)*hD + (17179869184*X^16 - 240518168576*X^17 + 1288490188800*X^18 - 3195455668224*X^19 + 3212635537408*X^20 + 309237645312*X^21 - 2164663517184*X^22 + 343597383680*X^23 + 429496729600*X^24)*(S*e1 - 2*d⁄dX ℚ S*h1))
          have d1 := congr(d⁄dX ℚ $h)
          have d2 := congr(d⁄dX ℚ $d1)
          simp [← map_ofNat C] at d1 d2
          simp only [map_ofNat] at d1 d2
          have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (6*X^3 - 21*X^4 - 12*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (92*X^2 - 373*X^3 - 250*X^4) + d⁄dX ℚ G * (288*X - 1868*X^2 - 1480*X^3) + G * (-2592*X - 2420*X^2) = 0 :=
            mul_left_cancel₀ (show (1 - 14*X + 75*X^2 - 186*X^3 + 187*X^4 + 18*X^5 - 126*X^6 + 20*X^7 + 25*X^8 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h) (by linear_combination (5*X - 30*X^2 + 50*X^3 - 20*X^4)*h + (-16*X + 91*X^2 - 130*X^3 + 14*X^4 + 20*X^5)*d1 + (-3*X^2 + 21*X^3 - 39*X^4 + 6*X^5 + 15*X^6)*d2)
          have h := congr(coeff (m+2) $h)
          rcases m with _|_|_|m <;>
          simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
          linarith
