import OMAStatements.S_oeis_a332102

-- Credit: @artnoage (original refutation, witness and analytic bounds)
-- Credit: @MattGaiser (majorant for A072633)
-- Credit: @StarrySky123123 (single-witness interval certificate)
-- Source: https://oeis.org/A332102
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/44114
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/43063

-- A convergent to the reciprocal of the logarithm supplies the exponent.
-- The polynomial majorant for the individual terms adapts MattGaiser's proof
-- for A072633. The ratio 2/3, its moments, the explicit witness, and the
-- fixed-point certificate for the logarithm are calculated for this problem.

open Finset

namespace DoublePowerSum

theorem exp_quadratic_cubic (x : ℝ) (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + |x| ^ 3 := by
  by_cases h : x ≤ 0
  · let y : ℝ := -x
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have he := Real.quadratic_le_exp_of_nonneg hy
    have hp : 0 < Real.exp y := Real.exp_pos y
    have hb : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    have hmul : 0 ≤ (Real.exp y - (1 + y + y ^ 2 / 2)) * (1 - y + y ^ 2 / 2) :=
      mul_nonneg (sub_nonneg.mpr he) hb
    have hinv : (Real.exp y)⁻¹ ≤ 1 - y + y ^ 2 / 2 := by
      rw [← one_div, div_le_iff₀ hp]
      nlinarith [sq_nonneg (y ^ 2)]
    have habs : 0 ≤ |x| ^ 3 := by positivity
    have hexp : Real.exp x = (Real.exp y)⁻¹ := by
      rw [show x = -y by dsimp [y]; ring, Real.exp_neg]
    rw [hexp]
    dsimp [y] at hinv
    nlinarith
  · have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ 1 := by linarith
    have hbound := Real.exp_bound' hx0 hx1 (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound
    rw [abs_of_nonneg hx0]
    nlinarith [mul_nonneg (sq_nonneg x) hx0]

theorem log_one_sub_cubic (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
  have habs : |x| < 1 := by simpa [abs_of_nonneg hx0] using hx1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hl := hs.summable.sum_le_tsum (Finset.range 3) (fun i hi => by positivity)
  rw [hs.tsum_eq] at hl
  norm_num [Finset.sum_range_succ] at hl
  linarith

theorem exp_quadratic_remainder {x v U V E R : ℝ} (hx : x ≤ 1 / 2)
    (hU : |x| ≤ U) (hV : |v| ≤ V) (hE : |x - v| ≤ E)
    (hR : U ^ 3 + V * E + E ^ 2 / 2 ≤ R) :
    Real.exp x ≤ 1 + x + v ^ 2 / 2 + R := by
  have hU0 : 0 ≤ U := (abs_nonneg x).trans hU
  have hV0 : 0 ≤ V := (abs_nonneg v).trans hV
  have hE0 : 0 ≤ E := (abs_nonneg (x - v)).trans hE
  have hcub : |x| ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hU 3
  have hcross : v * (x - v) ≤ V * E := by
    calc
      v * (x - v) ≤ |v * (x - v)| := le_abs_self _
      _ = |v| * |x - v| := abs_mul _ _
      _ ≤ V * E := mul_le_mul hV hE (abs_nonneg _) hV0
  have hsq : (x - v) ^ 2 ≤ E ^ 2 := by
    rw [← sq_abs (x - v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hexp := exp_quadratic_cubic x hx
  nlinarith

theorem remainder_polynomial {t j : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hj : 1 ≤ j) :
    (3*t*j^3)^3 + (3*t*j^2) * ((13/3)*t^2*j^3) +
      ((13/3)*t^2*j^3)^2 / 2 ≤ 1000*t^3*j^9 := by
  have hj0 : 0 ≤ j := by linarith
  have ht3 : 0 ≤ t^3 := by positivity
  have hj59 : j^5 ≤ j^9 := pow_le_pow_right₀ hj (by norm_num)
  have hj69 : j^6 ≤ j^9 := pow_le_pow_right₀ hj (by norm_num)
  have ht4 : t^4 ≤ t^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ht3]
  have hp5 : t^3*j^5 ≤ t^3*j^9 := mul_le_mul_of_nonneg_left hj59 ht3
  have hp6 : t^4*j^6 ≤ t^3*j^9 := by
    calc
      t^4*j^6 ≤ t^3*j^6 := mul_le_mul_of_nonneg_right ht4 (by positivity)
      _ ≤ t^3*j^9 := mul_le_mul_of_nonneg_left hj69 ht3
  nlinarith

theorem exp_polynomial_majorant {t a b d j : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (hj : 1 ≤ j)
    (ha0 : 0 < a) (ha : a ≤ t / 2) (hb0 : 0 ≤ b) (hb : b ≤ t^2 / 3)
    (hd0 : 0 ≤ d) (hd : d ≤ 2*t) (hclose : |d - 5*a| ≤ 4*t^2)
    (hd2 : d^2 ≤ 2*a) :
    Real.exp (j*d - a*j^2 - b*j^3) ≤
      1 + (j*d - a*j^2 - b*j^3) + (a*(5*j-j^2))^2/2 + 1000*t^3*j^9 := by
  let x := j*d - a*j^2 - b*j^3
  let v := a*(5*j-j^2)
  have hj0 : 0 ≤ j := by linarith
  have hj12 : j ≤ j^2 := by simpa using (pow_le_pow_right₀ hj (by norm_num : 1 ≤ 2))
  have hj13 : j ≤ j^3 := by simpa using (pow_le_pow_right₀ hj (by norm_num : 1 ≤ 3))
  have hj23 : j^2 ≤ j^3 := pow_le_pow_right₀ hj (by norm_num)
  have hj2 : 0 ≤ j^2 := by positivity
  have hj3 : 0 ≤ j^3 := by positivity
  have ht2 : 0 ≤ t^2 := sq_nonneg t
  have hb12 : b ≤ t/12 := by
    have hh := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    nlinarith
  have hx : x ≤ 1/2 := by
    have hs := sq_nonneg (2*a*j-d)
    have hp : 0 ≤ 4*a*(b*j^3) := by positivity
    have hm : 4*a*x ≤ 2*a := by dsimp [x]; nlinarith
    nlinarith
  have hv : |v| ≤ 3*t*j^2 := by
    have htri : |5*j-j^2| ≤ 6*j^2 := by
      apply abs_le.mpr
      constructor <;> nlinarith
    calc
      |v| = a * |5*j-j^2| := by simp [v, abs_mul, abs_of_pos ha0]
      _ ≤ a * (6*j^2) := mul_le_mul_of_nonneg_left htri ha0.le
      _ ≤ (t/2) * (6*j^2) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 3*t*j^2 := by ring
  have he : |x-v| ≤ (13/3)*t^2*j^3 := by
    have hlo : -(4*t^2) ≤ d-5*a := (abs_le.mp hclose).1
    have hhi : d-5*a ≤ 4*t^2 := (abs_le.mp hclose).2
    have hlo' := mul_le_mul_of_nonneg_left hlo hj0
    have hhi' := mul_le_mul_of_nonneg_left hhi hj0
    have hbj : 0 ≤ b*j^3 := by positivity
    have htri : |x-v| ≤ 4*t^2*j + b*j^3 := by
      apply abs_le.mpr
      dsimp [x, v]
      constructor <;> nlinarith
    have h1 : 4*t^2*j ≤ 4*t^2*j^3 := by gcongr
    have h2 : b*j^3 ≤ (t^2/3)*j^3 := mul_le_mul_of_nonneg_right hb hj3
    nlinarith
  have hxb : |x| ≤ 3*t*j^3 := by
    have h1 : 0 ≤ j*d := by positivity
    have h2 : 0 ≤ a*j^2 := by positivity
    have h3 : 0 ≤ b*j^3 := by positivity
    have htri : |x| ≤ j*d + a*j^2 + b*j^3 := by
      apply abs_le.mpr
      dsimp [x]
      constructor <;> nlinarith
    have h4 : j*d ≤ 2*t*j^3 := by
      calc
        j*d ≤ j*(2*t) := mul_le_mul_of_nonneg_left hd hj0
        _ ≤ j^3*(2*t) := mul_le_mul_of_nonneg_right hj13 (by positivity)
        _ = 2*t*j^3 := by ring
    have h5 : a*j^2 ≤ (t/2)*j^3 := by
      calc
        a*j^2 ≤ (t/2)*j^2 := mul_le_mul_of_nonneg_right ha hj2
        _ ≤ (t/2)*j^3 := mul_le_mul_of_nonneg_left hj23 (by positivity)
    have h6 : b*j^3 ≤ (t/12)*j^3 := mul_le_mul_of_nonneg_right hb12 hj3
    nlinarith
  have hr := remainder_polynomial ht0 (by linarith) hj
  have hm := exp_quadratic_remainder hx hxb hv he hr
  exact hm

end DoublePowerSum

open Finset

namespace DoubleSumMoments

noncomputable def moment (k : ℕ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) ^ k * (2 / 3 : ℝ) ^ j

theorem summable_moment (k : ℕ) :
    Summable (fun j : ℕ => (j : ℝ) ^ k * (2 / 3 : ℝ) ^ j) := by
  apply summable_pow_mul_geometric_of_norm_lt_one k
  norm_num

theorem moment_zero : moment 0 = 3 := by
  unfold moment
  simp only [pow_zero, one_mul]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(2 / 3 : ℝ)‖ < 1)]
  norm_num

theorem moment_one : moment 1 = 6 := by
  unfold moment
  simp only [pow_one]
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(2 / 3 : ℝ)‖ < 1)]
  norm_num

theorem choose_two_polynomial (j : ℕ) :
    2 * ((j + 2).choose 2 : ℝ) = (j : ℝ)^2 + 3 * j + 2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (j + 2) 2
  simp [Nat.descFactorial, Nat.factorial] at h
  have hc : (((j + 1) * (j + 2) : ℕ) : ℝ) = 2 * ((j + 2).choose 2 : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  nlinarith

theorem moment_two : moment 2 = 30 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(2 / 3 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 (r := (2 / 3 : ℝ)) (by norm_num)
  have h := ((h2.mul_left 2).sub (h1.mul_left 3)).sub (h0.mul_left 2)
  have hsum : HasSum (fun j : ℕ => (j : ℝ)^2 * (2 / 3 : ℝ)^j) 30 := by
    have hval : 2 * (1 / (1 - (2 / 3 : ℝ)) ^ (2 + 1)) -
        3 * (2 / 3 / (1 - (2 / 3 : ℝ)) ^ 2) - 2 * (1 - (2 / 3 : ℝ))⁻¹ = 30 := by
      norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ)^2 * (2 / 3 : ℝ)^j) =
        (fun j : ℕ => 2 * (((j + 2).choose 2 : ℝ) * (2 / 3 : ℝ)^j) -
          3 * ((j : ℝ) * (2 / 3 : ℝ)^j) - 2 * (2 / 3 : ℝ)^j) := by
      funext j
      have hc := congrArg (fun t : ℝ => t * (2 / 3 : ℝ)^j) (choose_two_polynomial j)
      nlinarith
    rw [hfun]
    exact h
  exact hsum.tsum_eq

theorem choose_three_polynomial (j : ℕ) :
    6 * ((j + 3).choose 3 : ℝ) =
      (j : ℝ)^3 + 6 * (j : ℝ)^2 + 11 * j + 6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (j + 3) 3
  simp [Nat.descFactorial, Nat.factorial] at h
  have hc : (((j + 1) * ((j + 2) * (j + 3)) : ℕ) : ℝ) =
      6 * ((j + 3).choose 3 : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  nlinarith

theorem moment_three : moment 3 = 222 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(2 / 3 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
  have h2 := (summable_moment 2).hasSum
  change HasSum _ (moment 2) at h2
  rw [moment_two] at h2
  have h3 := hasSum_choose_mul_geometric_of_norm_lt_one 3 (r := (2 / 3 : ℝ)) (by norm_num)
  have h := (((h3.mul_left 6).sub (h2.mul_left 6)).sub (h1.mul_left 11)).sub (h0.mul_left 6)
  have hsum : HasSum (fun j : ℕ => (j : ℝ)^3 * (2 / 3 : ℝ)^j) 222 := by
    have hval : 6 * (1 / (1 - (2 / 3 : ℝ)) ^ (3 + 1)) - 6 * 30 -
        11 * (2 / 3 / (1 - (2 / 3 : ℝ)) ^ 2) - 6 * (1 - (2 / 3 : ℝ))⁻¹ = 222 := by
      norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ)^3 * (2 / 3 : ℝ)^j) =
        (fun j : ℕ => 6 * (((j + 3).choose 3 : ℝ) * (2 / 3 : ℝ)^j) -
          6 * ((j : ℝ)^2 * (2 / 3 : ℝ)^j) -
          11 * ((j : ℝ) * (2 / 3 : ℝ)^j) - 6 * (2 / 3 : ℝ)^j) := by
      funext j
      have hc := congrArg (fun t : ℝ => t * (2 / 3 : ℝ)^j) (choose_three_polynomial j)
      nlinarith
    rw [hfun]
    exact h
  exact hsum.tsum_eq

theorem choose_four_polynomial (j : ℕ) :
    24 * ((j + 4).choose 4 : ℝ) =
      (j : ℝ)^4 + 10 * (j : ℝ)^3 + 35 * (j : ℝ)^2 + 50 * j + 24 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (j + 4) 4
  simp [Nat.descFactorial, Nat.factorial] at h
  have hc : (((j + 1) * ((j + 2) * ((j + 3) * (j + 4))) : ℕ) : ℝ) =
      24 * ((j + 4).choose 4 : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  nlinarith

theorem moment_four : moment 4 = 2190 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(2 / 3 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
  have h2 := (summable_moment 2).hasSum
  change HasSum _ (moment 2) at h2
  rw [moment_two] at h2
  have h3 := (summable_moment 3).hasSum
  change HasSum _ (moment 3) at h3
  rw [moment_three] at h3
  have h4 := hasSum_choose_mul_geometric_of_norm_lt_one 4 (r := (2 / 3 : ℝ)) (by norm_num)
  have h := ((((h4.mul_left 24).sub (h3.mul_left 10)).sub (h2.mul_left 35)).sub
    (h1.mul_left 50)).sub (h0.mul_left 24)
  have hsum : HasSum (fun j : ℕ => (j : ℝ)^4 * (2 / 3 : ℝ)^j) 2190 := by
    have hval : 24 * (1 / (1 - (2 / 3 : ℝ)) ^ (4 + 1)) - 10 * 222 - 35 * 30 -
        50 * (2 / 3 / (1 - (2 / 3 : ℝ)) ^ 2) - 24 * (1 - (2 / 3 : ℝ))⁻¹ = 2190 := by
      norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ)^4 * (2 / 3 : ℝ)^j) =
        (fun j : ℕ => 24 * (((j + 4).choose 4 : ℝ) * (2 / 3 : ℝ)^j) -
          10 * ((j : ℝ)^3 * (2 / 3 : ℝ)^j) - 35 * ((j : ℝ)^2 * (2 / 3 : ℝ)^j) -
          50 * ((j : ℝ) * (2 / 3 : ℝ)^j) - 24 * (2 / 3 : ℝ)^j) := by
      funext j
      have hc := congrArg (fun t : ℝ => t * (2 / 3 : ℝ)^j) (choose_four_polynomial j)
      nlinarith
    rw [hfun]
    exact h
  exact hsum.tsum_eq

theorem moment_nine_le : moment 9 ≤ 21427701120 := by
  have hp (j : ℕ) : (j : ℝ)^9 ≤ (Nat.factorial 9 : ℝ) * ((j + 9).choose 9 : ℝ) := by
    have hchoose := Nat.pow_le_choose (α := ℝ) 9 (j + 9)
    have heq : j + 9 + 1 - 9 = j + 1 := by omega
    rw [heq] at hchoose
    have hpow : (j : ℝ)^9 ≤ ((j + 1 : ℕ) : ℝ)^9 := by
      gcongr
      exact_mod_cast Nat.le_succ j
    have hfac : (0 : ℝ) < (Nat.factorial 9 : ℝ) := by norm_num
    have h := (div_le_iff₀ hfac).mp hchoose
    nlinarith
  have hg := summable_choose_mul_geometric_of_norm_lt_one 9
    (r := (2 / 3 : ℝ)) (by norm_num)
  have hle := (summable_moment 9).tsum_le_tsum
    (fun j => by
      have hj := hp j
      have hq : 0 ≤ (2 / 3 : ℝ)^j := by positivity
      have hprod := mul_nonneg (sub_nonneg.mpr hj) hq
      nlinarith) (hg.mul_left (Nat.factorial 9 : ℝ))
  have hsum : (∑' j : ℕ, ((j + 9).choose 9 : ℝ) * (2 / 3 : ℝ)^j) = 3^10 := by
    rw [tsum_choose_mul_geometric_of_norm_lt_one 9 (r := (2 / 3 : ℝ)) (by norm_num)]
    norm_num
  change (∑' j : ℕ, (j : ℝ)^9 * (2 / 3 : ℝ)^j) ≤ _ at hle
  rw [tsum_mul_left, hsum] at hle
  norm_num at hle
  exact hle

end DoubleSumMoments

namespace DoubleSumBounds

noncomputable def major (t a b d : ℝ) (j : ℕ) : ℝ :=
  (2 / 3 : ℝ)^j * (1 + ((j : ℝ)*d - a*(j : ℝ)^2 - b*(j : ℝ)^3) +
    (a*(5*(j : ℝ)-(j : ℝ)^2))^2/2 + 1000*t^3*(j : ℝ)^9)

theorem major_has_sum (t a b d : ℝ) :
    HasSum (major t a b d)
      (3 + 6*d - 30*a - 222*b + 360*a^2 + 1000*t^3*DoubleSumMoments.moment 9) := by
  have h0 := (DoubleSumMoments.summable_moment 0).hasSum
  change HasSum _ (DoubleSumMoments.moment 0) at h0
  rw [DoubleSumMoments.moment_zero] at h0
  have h1 := (DoubleSumMoments.summable_moment 1).hasSum
  change HasSum _ (DoubleSumMoments.moment 1) at h1
  rw [DoubleSumMoments.moment_one] at h1
  have h2 := (DoubleSumMoments.summable_moment 2).hasSum
  change HasSum _ (DoubleSumMoments.moment 2) at h2
  rw [DoubleSumMoments.moment_two] at h2
  have h3 := (DoubleSumMoments.summable_moment 3).hasSum
  change HasSum _ (DoubleSumMoments.moment 3) at h3
  rw [DoubleSumMoments.moment_three] at h3
  have h4 := (DoubleSumMoments.summable_moment 4).hasSum
  change HasSum _ (DoubleSumMoments.moment 4) at h4
  rw [DoubleSumMoments.moment_four] at h4
  have h9 := (DoubleSumMoments.summable_moment 9).hasSum
  change HasSum _ (DoubleSumMoments.moment 9) at h9
  have h := ((((h0.add (h1.mul_left d)).sub (h2.mul_left a)).sub (h3.mul_left b)).add
    (((h2.mul_left 25).sub (h3.mul_left 10)).add h4 |>.mul_left (a^2/2))).add
      (h9.mul_left (1000*t^3))
  have hval : 3 + d*6 - a*30 - b*222 + (a^2/2)*(25*30 - 10*222 + 2190) +
      (1000*t^3)*DoubleSumMoments.moment 9 =
      3 + 6*d - 30*a - 222*b + 360*a^2 + 1000*t^3*DoubleSumMoments.moment 9 := by ring
  rw [hval] at h
  have hfun : major t a b d = fun j : ℕ =>
      ((j : ℝ)^0 * (2/3 : ℝ)^j + d*((j : ℝ)^1 * (2/3 : ℝ)^j) -
        a*((j : ℝ)^2 * (2/3 : ℝ)^j) - b*((j : ℝ)^3 * (2/3 : ℝ)^j)) +
        (a^2/2)*(25*((j : ℝ)^2 * (2/3 : ℝ)^j) -
          10*((j : ℝ)^3 * (2/3 : ℝ)^j) + ((j : ℝ)^4 * (2/3 : ℝ)^j)) +
        (1000*t^3)*((j : ℝ)^9 * (2/3 : ℝ)^j) := by
    funext j
    simp only [major, pow_zero, pow_one]
    ring
  rw [hfun]
  exact h

theorem major_sum_lt_two {N : ℕ} {t a b d : ℝ}
    (ht0 : 0 ≤ t)
    (hnonneg : ∀ j : ℕ, 1 ≤ j → 0 ≤ major t a b d j)
    (hmargin : 6*d - 30*a - 222*b + 360*a^2 + 1000000000000000*t^3 < 0) :
    (∑ j ∈ Ico 1 N, major t a b d j) < 2 := by
  have hnonneg_all (j : ℕ) : 0 ≤ major t a b d j := by
    by_cases hj : j = 0
    · simp [major, hj]
    · exact hnonneg j (by omega)
  have hsum := (major_has_sum t a b d).summable.sum_le_tsum
    (insert 0 (Ico 1 N)) (fun j hj => hnonneg_all j)
  have hzero : 0 ∉ Ico 1 N := by simp
  rw [sum_insert hzero] at hsum
  have h0 : major t a b d 0 = 1 := by simp [major]
  rw [h0, (major_has_sum t a b d).tsum_eq] at hsum
  have ht3 : 0 ≤ t^3 := by positivity
  have h9 := mul_le_mul_of_nonneg_left DoubleSumMoments.moment_nine_le (show 0 ≤ 1000*t^3 by positivity)
  nlinarith

end DoubleSumBounds

namespace DoubleSumBounds

noncomputable def invN (N : ℕ) : ℝ := (N : ℝ)⁻¹
noncomputable def coefA (N n : ℕ) : ℝ := (n : ℝ) / (2 * (N : ℝ)^2)
noncomputable def coefB (N n : ℕ) : ℝ := (n : ℝ) / (3 * (N : ℝ)^3)
noncomputable def delta (N n : ℕ) : ℝ := Real.log (3/2) - (n : ℝ) / (N : ℝ)

theorem normalized_term_le {N n j : ℕ} (hN : 4 ≤ N) (hj1 : 1 ≤ j) (hjN : j < N)
    (ht1 : invN N ≤ 1/4)
    (ha0 : 0 < coefA N n) (ha : coefA N n ≤ invN N / 2)
    (hb : coefB N n ≤ (invN N)^2 / 3)
    (hd0 : 0 ≤ delta N n) (hd : delta N n ≤ 2*invN N)
    (hclose : |delta N n - 5*coefA N n| ≤ 4*(invN N)^2)
    (hd2 : (delta N n)^2 ≤ 2*coefA N n) :
    (1 - (j : ℝ)/(N : ℝ))^n ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hjr : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hjlt : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
  have hjone : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hratio0 : 0 ≤ (j : ℝ)/(N : ℝ) := div_nonneg hjr hNr.le
  have hratio1 : (j : ℝ)/(N : ℝ) < 1 := (div_lt_one hNr).2 hjlt
  have hpos : 0 < 1 - (j : ℝ)/(N : ℝ) := by linarith
  have hlog := DoublePowerSum.log_one_sub_cubic ((j : ℝ)/(N : ℝ)) hratio0 hratio1
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hlog' := mul_le_mul_of_nonneg_left hlog hn
  have heq : (n : ℝ) * (-((j : ℝ)/(N : ℝ)) - ((j : ℝ)/(N : ℝ))^2/2 -
      ((j : ℝ)/(N : ℝ))^3/3) =
      -(j : ℝ)*Real.log (3/2 : ℝ) + ((j : ℝ)*delta N n - coefA N n*(j : ℝ)^2 -
        coefB N n*(j : ℝ)^3) := by
    simp only [delta, coefA, coefB, div_eq_mul_inv, mul_inv_rev]
    ring
  have hexp := Real.exp_le_exp.mpr (hlog'.trans_eq heq)
  have hbase : Real.exp (-(j : ℝ)*Real.log (3/2 : ℝ)) = (2/3 : ℝ)^j := by
    rw [show -(j : ℝ)*Real.log (3/2 : ℝ) = -((j : ℝ)*Real.log (3/2 : ℝ)) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3/2)]
    rw [← inv_pow]
    congr 1
    norm_num
  have hnorm : (1 - (j : ℝ)/(N : ℝ))^n =
      Real.exp ((n : ℝ)*Real.log (1 - (j : ℝ)/(N : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  have ht0 : 0 ≤ invN N := by unfold invN; positivity
  have hb0 : 0 ≤ coefB N n := by unfold coefB; positivity
  have hmajor := DoublePowerSum.exp_polynomial_majorant ht0 ht1 hjone ha0 ha hb0 hb hd0 hd hclose hd2
  calc
    _ = Real.exp ((n : ℝ)*Real.log (1 - (j : ℝ)/(N : ℝ))) := hnorm
    _ ≤ Real.exp (-(j : ℝ)*Real.log (3/2 : ℝ) + ((j : ℝ)*delta N n -
          coefA N n*(j : ℝ)^2 - coefB N n*(j : ℝ)^3)) := hexp
    _ = (2/3 : ℝ)^j * Real.exp ((j : ℝ)*delta N n -
          coefA N n*(j : ℝ)^2 - coefB N n*(j : ℝ)^3) := by rw [Real.exp_add, hbase]
    _ ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
      unfold major
      exact mul_le_mul_of_nonneg_left hmajor (by positivity)

theorem normalized_sum_lt_two {N n : ℕ} (hN : 4 ≤ N)
    (ht1 : invN N ≤ 1/4)
    (ha0 : 0 < coefA N n) (ha : coefA N n ≤ invN N / 2)
    (hb : coefB N n ≤ (invN N)^2 / 3)
    (hd0 : 0 ≤ delta N n) (hd : delta N n ≤ 2*invN N)
    (hclose : |delta N n - 5*coefA N n| ≤ 4*(invN N)^2)
    (hd2 : (delta N n)^2 ≤ 2*coefA N n)
    (hmargin : 6*delta N n - 30*coefA N n - 222*coefB N n + 360*(coefA N n)^2 +
      1000000000000000*(invN N)^3 < 0) :
    (∑ j ∈ Ico 1 N, (1 - (j : ℝ)/(N : ℝ))^n) < 2 := by
  have ht0 : 0 ≤ invN N := by unfold invN; positivity
  have hb0 : 0 ≤ coefB N n := by unfold coefB; positivity
  have hnonneg (j : ℕ) (hj : 1 ≤ j) :
      0 ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have he := DoublePowerSum.exp_polynomial_majorant ht0 ht1 hj1 ha0 ha hb0 hb hd0 hd hclose hd2
    exact mul_nonneg (by positivity) (le_trans (Real.exp_pos _).le he)
  refine lt_of_le_of_lt ?_ (major_sum_lt_two (N := N) ht0 hnonneg hmargin)
  apply sum_le_sum
  intro j hj
  obtain ⟨hj1, hjN⟩ := Finset.mem_Ico.mp hj
  exact normalized_term_le hN hj1 hjN ht1 ha0 ha hb hd0 hd hclose hd2

theorem sum_fails_of_normalized {N n : ℕ} (hN : 4 ≤ N)
    (hsum : (∑ j ∈ Ico 1 N, (1 - (j : ℝ)/(N : ℝ))^n) < 2) :
    ¬ 2 * N^n ≤ ∑ k ∈ Ico 1 N, k^n := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpow : 0 < (N : ℝ)^n := pow_pos hNr n
  have hset : Icc 1 (N-1) = Ico 1 N := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  have hreflect := Finset.sum_Ico_reflect (fun k : ℕ => (k : ℝ)^n) 1
    (m := N) (n := N) (by omega)
  have hreflect' : (∑ j ∈ Ico 1 N, ((N-j : ℕ) : ℝ)^n) =
      ∑ j ∈ Ico 1 N, (j : ℝ)^n := by
    simpa using hreflect
  have hid : (N : ℝ)^n * (∑ j ∈ Ico 1 N, (1 - (j : ℝ)/(N : ℝ))^n) =
      ∑ j ∈ Ico 1 N, (j : ℝ)^n := by
    rw [Finset.mul_sum, ← hreflect']
    apply sum_congr rfl
    intro j hj
    have hjN : j ≤ N := (mem_Ico.mp hj).2.le
    rw [← mul_pow, Nat.cast_sub hjN]
    congr 1
    field_simp [ne_of_gt hNr]
  have hlt := mul_lt_mul_of_pos_left hsum hpow
  rw [hid] at hlt
  intro hbad
  have hcast : 2 * (N : ℝ)^n ≤ ∑ k ∈ Ico 1 N, (k : ℝ)^n := by
    exact_mod_cast hbad
  linarith


end DoubleSumBounds

namespace DoubleSumLog
open Classical
noncomputable section

def den (i : ℕ) : ℕ := (2*i+1)*5^(2*i+1)
def sumnat (C K : ℕ) : ℕ := ∑ i ∈ range K, C / den i

theorem div_floor_bounds (C d : ℕ) (hd : 0 < d) :
    ((C / d : ℕ) : ℝ) ≤ (C : ℝ) / d ∧ (C : ℝ) / d < ((C / d : ℕ) : ℝ) + 1 := by
  have h₁ : (C / d) * d ≤ C := Nat.div_mul_le_self C d
  have h₂ : C < (C / d + 1) * d := by
    have h := Nat.mod_lt C hd
    have h' := Nat.mod_add_div C d
    nlinarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hd').2
    exact_mod_cast h₁
  · apply (div_lt_iff₀ hd').2
    exact_mod_cast h₂

theorem term_floor_bounds (C i : ℕ) :
    ((C / den i : ℕ) : ℝ) ≤ (C : ℝ) * ((1/5 : ℝ)^(2*i+1)/(2*i+1)) ∧
    (C : ℝ) * ((1/5 : ℝ)^(2*i+1)/(2*i+1)) < ((C / den i : ℕ) : ℝ) + 1 := by
  have hd : 0 < den i := by unfold den; positivity
  have h := div_floor_bounds C (den i) hd
  have he : (C : ℝ) / (den i : ℝ) = (C : ℝ) * ((1/5 : ℝ)^(2*i+1)/(2*i+1)) := by
    simp only [den, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    field_simp
    ring
  rwa [he] at h

theorem sumnat_bounds (C K : ℕ) :
    (sumnat C K : ℝ) ≤ (C : ℝ) * ∑ i ∈ range K, ((1/5 : ℝ)^(2*i+1)/(2*i+1)) ∧
    (C : ℝ) * ∑ i ∈ range K, ((1/5 : ℝ)^(2*i+1)/(2*i+1)) ≤ (sumnat C K : ℝ) + K := by
  constructor
  · simp only [sumnat, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact (term_floor_bounds C i).1
  · calc
      (C : ℝ) * ∑ i ∈ range K, ((1/5 : ℝ)^(2*i+1)/(2*i+1)) =
          ∑ i ∈ range K, (C : ℝ) * ((1/5 : ℝ)^(2*i+1)/(2*i+1)) := Finset.mul_sum ..
      _ ≤ ∑ i ∈ range K, (((C / den i : ℕ) : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        exact (term_floor_bounds C i).2.le
      _ = (sumnat C K : ℝ) + K := by simp [sumnat, Finset.sum_add_distrib]

theorem log_bracket (C K : ℕ) (hC : 0 < C) :
    2*(sumnat C K : ℝ)/(C : ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ 2*((sumnat C K : ℝ)+K)/(C : ℝ) +
      2*(1/5 : ℝ)^(2*K+1)/(1-(1/5 : ℝ)^2) := by
  have hlo := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) K
  have hhi := Real.log_div_le_sum_range_add (x := (1/5 : ℝ)) (by norm_num) (by norm_num) K
  have hratio : (1 + (1/5 : ℝ)) / (1 - (1/5 : ℝ)) = (3/2 : ℝ) := by norm_num
  rw [hratio] at hlo hhi
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨hp1,hp2⟩ := sumnat_bounds C K
  have hp1' : (sumnat C K : ℝ)/(C:ℝ) ≤ ∑ i ∈ range K, ((1/5 : ℝ)^(2*i+1)/(2*i+1)) := (div_le_iff₀ hC').2 (by nlinarith [hp1])
  have hp2' : (∑ i ∈ range K, ((1/5 : ℝ)^(2*i+1)/(2*i+1))) ≤ ((sumnat C K : ℝ)+K)/(C:ℝ) := (le_div_iff₀ hC').2 (by nlinarith [hp2])
  simp only [div_eq_mul_inv] at *
  constructor <;> nlinarith

end
end DoubleSumLog

namespace DoubleSumCert

open DoubleSumLog

/-- The only large input. Its exponent is reconstructed below from the lower endpoint. -/
def threshold : ℕ := 666946741951050904905543240534736216987438472536395437528957135430100538890817088608693090406706959308902651193759377527752695158532222872203511340470475447353314887913794857693100562435999523000035703941204418840456894300119971871967180980853135034479439356614658198263337462459843857123609282377607787613587488840100000063072764982422723074999672477951741000438844164115010217229771717894503297350545603223939680280088819655655631559974805576332111135334549485796022699044729651819750023161748348946397626736499292258376381126322015903342564445896059102599057027841816855885757763207762101088060262844234296853944554623253321222419966635977867613921145505574932799725485127680232536165673088850489981345769487923930008815172986012919058919997179633719805715747752472380086602468484155219641991825639920848865738233508478782411154542744897581392371485992045014157570290160409947884519044898268190118433857129657991775833032540063309207593718238719060327026137535802446322236333241218493574599231719240202418908789659762996053109378723503928947501063552602313007318520928548180876404314465634322505844864642227029448071410163846935815376202622382843056641029209622393950507221610334348720273773478383546522603613101581083352536482050156536112758444603689799524639929317835346958980265963582310531390508387910361762232021917608712868586329474363025920964589973785682366738886658799178172597923919454341214373224955299388575940373288262832716507741421131274960566913083590264747067267807169147171210522714855493699961042775565396567967044911439645898950262233435357765904811728927235045244524865728314421999317241695

def terms : ℕ := 2320
def scale : ℕ := 5^(2*terms)
def mass : ℕ := sumnat scale terms
def exponent : ℕ := (2*threshold-5) * mass / scale

def lowerQ : ℚ := 2*(mass : ℚ)/scale
def upperQ : ℚ := 2*((mass : ℚ)+terms)/scale +
  2*(1/5 : ℚ)^(2*terms+1)/(1-(1/5 : ℚ)^2)

/-- Keep the endpoints symbolic until the kernel checks the inequalities.
The two floor sums and the rounding test use exactly the same integer mass. -/
theorem log_bounds : (lowerQ : ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (upperQ : ℝ) := by
  have h := log_bracket scale terms (by unfold scale; positivity)
  simpa only [lowerQ, upperQ, mass, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_one] using h

def tQ : ℚ := 1/(threshold:ℚ)
def aQ : ℚ := (exponent:ℚ)/(2*(threshold:ℚ)^2)
def bQ : ℚ := (exponent:ℚ)/(3*(threshold:ℚ)^3)
def dLowQ : ℚ := lowerQ - (exponent:ℚ)/(threshold:ℚ)
def dHighQ : ℚ := upperQ - (exponent:ℚ)/(threshold:ℚ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem numeric_bounds :
    0 < exponent ∧ 4 ≤ threshold ∧ 0 < lowerQ ∧ tQ ≤ 1/4 ∧
    0 < aQ ∧ aQ ≤ tQ/2 ∧ bQ ≤ tQ^2/3 ∧ 0 ≤ dLowQ ∧ dHighQ ≤ 2*tQ ∧
    -(4*tQ^2) ≤ dLowQ-5*aQ ∧ dHighQ-5*aQ ≤ 4*tQ^2 ∧ dHighQ^2 ≤ 2*aQ ∧
    6*dHighQ-30*aQ-222*bQ+360*aQ^2+1000000000000000*tQ^3 < 0 ∧
    (threshold:ℚ)-7/2 ≤ (exponent:ℚ)/upperQ ∧ (exponent:ℚ)/lowerQ < (threshold:ℚ)-5/2 := by
  decide +kernel

open Finset

noncomputable def t : ℝ := 1/(threshold:ℝ)
noncomputable def a : ℝ := (exponent:ℝ)/(2*(threshold:ℝ)^2)
noncomputable def b : ℝ := (exponent:ℝ)/(3*(threshold:ℝ)^3)
noncomputable def d : ℝ := Real.log (3/2) - (exponent:ℝ)/(threshold:ℝ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem witness_facts (hl : (lowerQ : ℝ) ≤ Real.log (3/2))
    (hu : Real.log (3/2) ≤ (upperQ : ℝ)) :
    4 ≤ threshold ∧ t ≤ 1/4 ∧ 0 < a ∧ a ≤ t/2 ∧ b ≤ t^2/3 ∧
    0 ≤ d ∧ d ≤ 2*t ∧ |d-5*a| ≤ 4*t^2 ∧ d^2 ≤ 2*a ∧
    6*d-30*a-222*b+360*a^2+1000000000000000*t^3 < 0 ∧
    round ((exponent:ℝ)/Real.log (3/2) + 3) = (threshold : ℤ) := by
  obtain ⟨hn, hm, hlpos, htmax, hapos, hamax, hbmax,
    hd0, hdup, hlow, hhigh, hsq, hmargin, hround1, hround2⟩ := numeric_bounds
  have dl : (dLowQ : ℝ) ≤ d := by simpa only [dLowQ,d,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast] using sub_le_sub_right hl ((exponent:ℝ)/threshold)
  have du : d ≤ (dHighQ : ℝ) := by simpa only [dHighQ,d,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast] using sub_le_sub_right hu ((exponent:ℝ)/threshold)
  have hlow' := (Rat.cast_le (K := ℝ)).mpr hlow
  have hhigh' := (Rat.cast_le (K := ℝ)).mpr hhigh
  have hsq' := (Rat.cast_le (K := ℝ)).mpr hsq
  have hmargin' := (Rat.cast_lt (K := ℝ)).mpr hmargin
  have hround1' := (Rat.cast_le (K := ℝ)).mpr hround1
  have hround2' := (Rat.cast_lt (K := ℝ)).mpr hround2
  have htc : (tQ : ℝ) = t := by unfold tQ t; push_cast; rfl
  have hac : (aQ : ℝ) = a := by unfold aQ a; push_cast; rfl
  have hbc : (bQ : ℝ) = b := by unfold bQ b; push_cast; rfl
  push_cast at hlow' hhigh' hsq' hmargin' hround1' hround2'
  simp only [htc, hac, hbc] at hlow' hhigh' hsq' hmargin'
  have hdl : (0:ℝ) ≤ (dLowQ:ℝ) := by exact_mod_cast hd0
  have hd : 0 ≤ d := hdl.trans dl
  refine ⟨hm, ?_, ?_, ?_, ?_, hd, ?_, abs_le.mpr ⟨by linarith, by linarith⟩,
     ((sq_le_sq₀ hd (hd.trans du)).mpr du).trans hsq', by linarith, ?_⟩
  · rw [← htc]
    simpa using (Rat.cast_le (K := ℝ)).mpr htmax
  · rw [← hac]
    exact_mod_cast hapos
  · rw [← hac, ← htc]
    exact_mod_cast hamax
  · rw [← hbc, ← htc]
    exact_mod_cast hbmax
  · refine du.trans ?_
    rw [← htc]
    exact_mod_cast hdup
  · apply round_eq_iff.mpr
    change ((threshold:ℕ):ℝ) - 1/2 ≤ (exponent:ℝ)/Real.log (3/2)+3 ∧
      (exponent:ℝ)/Real.log (3/2)+3 < ((threshold:ℕ):ℝ)+1/2
    have hlowpos : (0 : ℝ) < (lowerQ : ℝ) := by exact_mod_cast hlpos
    have hmono1 := div_le_div_of_nonneg_left (Nat.cast_nonneg exponent) (hlowpos.trans_le hl) hu
    have hmono2 := div_le_div_of_nonneg_left (Nat.cast_nonneg exponent) hlowpos hl
    constructor <;> linarith

end DoubleSumCert

open DoubleSumCert in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332102.main) := by
  obtain ⟨hl, hu⟩ := DoubleSumCert.log_bounds
  intro hmain
  obtain ⟨hN,ht,ha,ha',hb,hd,hd',hc,hs,hm,hr⟩ := witness_facts hl hu
  have hfailure := DoubleSumBounds.sum_fails_of_normalized hN
    (DoubleSumBounds.normalized_sum_lt_two (n := exponent) hN
      (by simpa only [t, one_div, DoubleSumBounds.invN] using ht)
      ha (by simpa only [t, one_div, DoubleSumBounds.invN, a, DoubleSumBounds.coefA] using ha')
      (by simpa only [t, one_div, DoubleSumBounds.invN, b, DoubleSumBounds.coefB] using hb)
      hd (by simpa only [t, one_div, DoubleSumBounds.invN, d, DoubleSumBounds.delta] using hd')
      (by simpa only [t, one_div, DoubleSumBounds.invN, d, DoubleSumBounds.delta, a, DoubleSumBounds.coefA] using hc)
      hs (by simpa only [t, one_div, DoubleSumBounds.invN, d, DoubleSumBounds.delta, a, DoubleSumBounds.coefA,
        b, DoubleSumBounds.coefB] using hm))
  obtain ⟨m, hm, hround⟩ := hmain exponent
  have heq : m = threshold := by exact_mod_cast hround.trans hr
  subst m
  exact hfailure hm.1.2
