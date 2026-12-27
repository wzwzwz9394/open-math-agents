import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1

-- Step EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2.R1.H4.R1
-- Credit: @benfavre

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro H hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  set a : ℝ := ((H : ℝ) / 4) ^ (1 / 3 : ℝ) with ha_def
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hneg :
      (∫ A in (-a)..(0 : ℝ), 2 * ((-4 * A ^ 3) / 27) ^ (1 / 2 : ℝ)) =
      ∫ u in (0 : ℝ)..a, 2 * ((4 * u ^ 3) / 27) ^ (1 / 2 : ℝ) := by
    have h1 := intervalIntegral.integral_comp_neg (a := -a) (b := (0 : ℝ))
      (f := fun u : ℝ => 2 * ((4 * u ^ 3) / 27) ^ (1 / 2 : ℝ))
    simp only [neg_zero, neg_neg] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 2
    ring
  have hfactor :
      (∫ u in (0 : ℝ)..a, 2 * ((4 * u ^ 3) / 27) ^ (1 / 2 : ℝ)) =
      (2 * (4 / 27 : ℝ) ^ (1 / 2 : ℝ)) * ∫ u in (0 : ℝ)..a, u ^ (3 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ha_pos.le] at hu
    have hu0 : 0 ≤ u := hu.1
    have hrew : (4 * u ^ 3) / 27 = (4 / 27 : ℝ) * u ^ 3 := by ring
    rw [hrew, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4 / 27) (pow_nonneg hu0 3)]
    have hpow : (u ^ 3) ^ (1 / 2 : ℝ) = u ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu0]
      norm_num
    rw [hpow]
    ring
  have hint :
      (∫ u in (0 : ℝ)..a, u ^ (3 / 2 : ℝ)) = a ^ (5 / 2 : ℝ) / (5 / 2 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 3 / 2))]
    have h0 : (0 : ℝ) ^ ((3 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
    norm_num [h0]
  rw [hneg, hfactor, hint]
  have ha_pow : a ^ (5 / 2 : ℝ) = (H : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (-5 / 3 : ℝ) := by
    rw [ha_def, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (H : ℝ) / 4)]
    have hexp : (1 / 3 : ℝ) * (5 / 2 : ℝ) = 5 / 6 := by norm_num
    rw [hexp, Real.div_rpow hHpos.le (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : (4 : ℝ) ^ (5 / 6 : ℝ) = (2 : ℝ) ^ (5 / 3 : ℝ) := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h4, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hconst : (4 / 27 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 27)]
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h27 : (27 : ℝ) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (3 / 2 : ℝ) := by
      have h27eq : (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h27eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [h4, h27, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have h2pow : (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (-5 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  rw [ha_pow, hconst]
  calc 2 * (2 * (3 : ℝ) ^ (-3 / 2 : ℝ)) *
        ((H : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (-5 / 3 : ℝ) / (5 / 2 : ℝ))
      = (1 / 5 : ℝ) * ((8 * (2 : ℝ) ^ (-5 / 3 : ℝ)) * (3 : ℝ) ^ (-3 / 2 : ℝ)) *
          (H : ℝ) ^ (5 / 6 : ℝ) := by ring
    _ = (1 / 5 : ℝ) * (((2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (-5 / 3 : ℝ)) * (3 : ℝ) ^ (-3 / 2 : ℝ)) *
          (H : ℝ) ^ (5 / 6 : ℝ) := by rw [h23]
    _ = (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) *
          (H : ℝ) ^ (5 / 6 : ℝ) := by rw [h2pow]
