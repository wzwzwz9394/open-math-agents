import OMAStatements.S_oeis_a172067
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172067.main :=
  fun | S, c, G, h1, _, h2, h3, m+2, _ => by
          -- Clear the power of c at once before eliminating the square root.
          have aux : (2*X)^10 * (G * (3*S-1+4*X)) = 2*(1-S)^10 := by
            rw [h3,mul_left_comm,← mul_pow,h2]
          have hD : (-8388608*X^20 + 29360128*X^21 + 16777216*X^22)*G = 2097152*X^10 - 23068672*X^11 + 88080384*X^12 - 127926272*X^13 + 31457280*X^14 + 44040192*X^15 - 8388608*X^16 + (-2097152*X^10 + 18874368*X^11 - 54525952*X^12 + 48234496*X^13 + 10485760*X^14 - 14680064*X^15)*S := by
            linear_combination (2*X)^10 * (-1 + 4*X - 3*S) * aux +
              (2099200*X^10 - 14680064*X^11 + 29360128*X^12 - 10485760*X^13 - 10485760*X^14 + 2097152*X^15 + 9437184*X^20*G + (-2111488*X^10 + 10510336*X^11 - 12484608*X^12 - 1703936*X^13 + 3670016*X^14)*S + (2129920*X^10 - 6529024*X^11 + 3244032*X^12 + 2490368*X^13 - 524288*X^14)*S^2 + (-2080768*X^10 + 3170304*X^11 + 196608*X^12 - 917504*X^13)*S^3 + (1822720*X^10 - 958464*X^11 - 589824*X^12 + 131072*X^13)*S^4 + (-1306624*X^10 + 8192*X^11 + 229376*X^12)*S^5 + (704512*X^10 + 139264*X^11 - 32768*X^12)*S^6 + (-262144*X^10 - 57344*X^11)*S^7 + (59392*X^10 + 8192*X^11)*S^8 - 6144*X^10*S^9)*h1
          have e1 := congr(d⁄dX ℚ $h1)
          have e2 := congr(d⁄dX ℚ $hD)
          simp [← map_ofNat C] at e1 e2
          simp only [map_ofNat] at e1 e2
          have h : d⁄dX ℚ G * (2*X - 25*X^2 + 111*X^3 - 192*X^4 + 47*X^5 + 141*X^6 - 29*X^7 - 28*X^8) + G * (20 - 235*X + 964*X^2 - 1478*X^3 + 148*X^4 + 1077*X^5 - 116*X^6 - 182*X^7) = 20 + 7*X :=
            mul_left_cancel₀ (show (X^29*(17592186044416 - 70368744177664*X) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h)) (by linear_combination (-4194304*X^10 + 54525952*X^11 - 260046848*X^12 + 532676608*X^13 - 364904448*X^14 - 113246208*X^15 + 117440512*X^16)*e2 - (-41943040*X^9 + 591396864*X^10 - 3045064704*X^11 + 6706692096*X^12 - 4915724288*X^13 - 1656750080*X^14 + 1820327936*X^15)*hD + (4398046511104*X^20 - 79164837199872*X^21 + 584940185976832*X^22 - 2260595906707456*X^23 + 4749890231992320*X^24 - 4802666790125568*X^25 + 628920651087872*X^26 + 2612439627595776*X^27 - 1306219813797888*X^28 - 307863255777280*X^29 + 215504279044096*X^30)*(S*e1 - 2*d⁄dX ℚ S*h1))
          have d1 := congr(d⁄dX ℚ $h)
          have d2 := congr(d⁄dX ℚ $d1)
          simp [← map_ofNat C] at d1 d2
          simp only [map_ofNat] at d1 d2
          have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (6*X^3 - 21*X^4 - 12*X^5) + (d⁄dX ℚ) (d⁄dX ℚ G) * (112*X^2 - 443*X^3 - 290*X^4) + d⁄dX ℚ G * (440*X - 2720*X^2 - 2034*X^3) + G * (-4840*X - 4056*X^2) = 0 :=
            mul_left_cancel₀ (show (1 - 18*X + 133*X^2 - 514*X^3 + 1080*X^4 - 1092*X^5 + 143*X^6 + 594*X^7 - 297*X^8 - 70*X^9 + 49*X^10 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h) (by linear_combination (-7*X + 56*X^2 - 147*X^3 + 140*X^4 - 35*X^5)*h + (20*X - 153*X^2 + 364*X^3 - 253*X^4 - 40*X^5 + 35*X^6)*d1 + (3*X^2 - 27*X^3 + 78*X^4 - 69*X^5 - 15*X^6 + 21*X^7)*d2)
          have h := congr(coeff (m+2) $h)
          rcases m with _|_|_|m <;>
          simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
          linarith
