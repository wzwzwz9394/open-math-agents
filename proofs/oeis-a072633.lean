import OMAStatements.S_oeis_a072633

-- Credit: @MattGaiser (analytic estimates and original Lean proof)
-- Credit: @hafidh561 (previous shortening)
-- Credit: @artnoage (fixed-point interval for A332102)
-- Credit: @StarrySky123123 (direct interval and reconstructed exponent)
-- Source: https://oeis.org/A072633
-- Source: https://arxiv.org/abs/2611.28637 (Remark 10, counterexample announced by A. Sanso)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/43063
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/142090
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/44114
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383492

/-!
The only large input is the same threshold N as in the earlier proof.
Bound log 2 directly at 1/3. Both endpoints and the exponent are
computed from the same integer sum. The strict comparison disproves
the formula at m = N-1.
-/

open Finset

namespace ProofA072633

lemma exp_quadratic_cubic (x : ℝ) (hx : x ≤ 1 / 2) :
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

lemma log_one_sub_cubic (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
  have habs : |x| < 1 := by simpa [abs_of_nonneg hx0] using hx1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hl := hs.summable.sum_le_tsum (Finset.range 3) (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hl
  norm_num [Finset.sum_range_succ] at hl
  linarith

lemma inf_ne_of_not_mem {S : Set ℕ} {m : ℕ} (hm : 0 < m) (hfail : m ∉ S) :
    sInf S ≠ m := by
  intro h
  have hs : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at h
    omega
  have hmem : sInf S ∈ S := Nat.sInf_mem hs
  rw [h] at hmem
  exact hfail hmem

lemma exp_quadratic_remainder {x v U V E R : ℝ} (hx : x ≤ 1 / 2)
    (hU : |x| ≤ U) (hV : |v| ≤ V) (hE : |x - v| ≤ E)
    (hR : U ^ 3 + V * E + E ^ 2 / 2 ≤ R) :
    Real.exp x ≤ 1 + x + v ^ 2 / 2 + R := by
  have hU0 : 0 ≤ U := (abs_nonneg x).trans hU
  have hV0 : 0 ≤ V := (abs_nonneg v).trans hV
  have hcub : |x| ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hU 3
  have hcross : v * (x - v) ≤ V * E := by
    calc v * (x - v) ≤ |v * (x - v)| := le_abs_self _
      _ = |v| * |x - v| := abs_mul _ _
      _ ≤ V * E := mul_le_mul hV hE (abs_nonneg _) hV0
  have hsq : (x - v) ^ 2 ≤ E ^ 2 := by
    rw [← sq_abs (x - v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hexp := exp_quadratic_cubic x hx
  nlinarith

lemma remainder_polynomial {t j : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hj : 1 ≤ j) :
    (3 * t * j ^ 3) ^ 3 + (2 * t * j ^ 2) * ((7 / 3) * t ^ 2 * j ^ 3) +
      ((7 / 3) * t ^ 2 * j ^ 3) ^ 2 / 2 ≤ 35 * t ^ 3 * j ^ 9 := by
  have hj0 : 0 ≤ j := by linarith
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have hj59 : j ^ 5 ≤ j ^ 9 := pow_le_pow_right₀ hj (by norm_num)
  have hj69 : j ^ 6 ≤ j ^ 9 := pow_le_pow_right₀ hj (by norm_num)
  have ht4 : t ^ 4 ≤ t ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ht3]
  have hp5 : t ^ 3 * j ^ 5 ≤ t ^ 3 * j ^ 9 := mul_le_mul_of_nonneg_left hj59 ht3
  have hp6 : t ^ 4 * j ^ 6 ≤ t ^ 3 * j ^ 9 :=
    (mul_le_mul_of_nonneg_right ht4 (by positivity)).trans (mul_le_mul_of_nonneg_left hj69 ht3)
  nlinarith

lemma exp_polynomial_majorant {t a b d j : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (hj : 1 ≤ j)
    (ha0 : 0 < a) (ha : a ≤ t / 2) (hb0 : 0 ≤ b) (hb : b ≤ t ^ 2 / 3)
    (hd0 : 0 ≤ d) (hd : d ≤ 2 * t) (hclose : |d - 3 * a| ≤ 2 * t ^ 2)
    (hd2 : d ^ 2 ≤ 2 * a) :
    Real.exp (j * d - a * j ^ 2 - b * j ^ 3) ≤
      1 + (j * d - a * j ^ 2 - b * j ^ 3) + (a * (3 * j - j ^ 2)) ^ 2 / 2 + 35 * t ^ 3 * j ^ 9 := by
  let x := j * d - a * j ^ 2 - b * j ^ 3
  let v := a * (3 * j - j ^ 2)
  have hj0 : 0 ≤ j := by linarith
  have hj13 : j ≤ j ^ 3 := by simpa using (pow_le_pow_right₀ hj (by norm_num : 1 ≤ 3))
  have hj23 : j ^ 2 ≤ j ^ 3 := pow_le_pow_right₀ hj (by norm_num)
  have hj2 : 0 ≤ j ^ 2 := by positivity
  have hj3 : 0 ≤ j ^ 3 := by positivity
  have hb12 : b ≤ t / 12 := by
    have hh := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    nlinarith
  have hx : x ≤ 1 / 2 := by
    have hs := sq_nonneg (2 * a * j - d)
    have hp : 0 ≤ 4 * a * (b * j ^ 3) := by positivity
    have hm : 4 * a * x ≤ 2 * a := by dsimp [x]; nlinarith
    nlinarith
  have hv : |v| ≤ 2 * t * j ^ 2 := by
    have htri : |3 * j - j ^ 2| ≤ 4 * j ^ 2 := by
      apply abs_le.mpr; constructor <;> nlinarith
    calc |v| = a * |3 * j - j ^ 2| := by simp [v, abs_mul, abs_of_pos ha0]
      _ ≤ a * (4 * j ^ 2) := mul_le_mul_of_nonneg_left htri ha0.le
      _ ≤ (t / 2) * (4 * j ^ 2) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 2 * t * j ^ 2 := by ring
  have he : |x - v| ≤ (7 / 3) * t ^ 2 * j ^ 3 := by
    have hlo : -(2 * t ^ 2) ≤ d - 3 * a := (abs_le.mp hclose).1
    have hhi : d - 3 * a ≤ 2 * t ^ 2 := (abs_le.mp hclose).2
    have hlo' := mul_le_mul_of_nonneg_left hlo hj0
    have hhi' := mul_le_mul_of_nonneg_left hhi hj0
    have hbj : 0 ≤ b * j ^ 3 := by positivity
    have htri : |x - v| ≤ 2 * t ^ 2 * j + b * j ^ 3 := by
      apply abs_le.mpr; dsimp [x, v]; constructor <;> nlinarith
    have h1 : 2 * t ^ 2 * j ≤ 2 * t ^ 2 * j ^ 3 := by gcongr
    have h2 : b * j ^ 3 ≤ (t ^ 2 / 3) * j ^ 3 := mul_le_mul_of_nonneg_right hb hj3
    nlinarith
  have hxb : |x| ≤ 3 * t * j ^ 3 := by
    have h1 : 0 ≤ j * d := by positivity
    have h2 : 0 ≤ a * j ^ 2 := by positivity
    have h3 : 0 ≤ b * j ^ 3 := by positivity
    have htri : |x| ≤ j * d + a * j ^ 2 + b * j ^ 3 := by
      apply abs_le.mpr; dsimp [x]; constructor <;> nlinarith
    have h4 : j * d ≤ 2 * t * j ^ 3 := by
      calc j * d ≤ j * (2 * t) := mul_le_mul_of_nonneg_left hd hj0
        _ ≤ j ^ 3 * (2 * t) := mul_le_mul_of_nonneg_right hj13 (by positivity)
        _ = 2 * t * j ^ 3 := by ring
    have h5 : a * j ^ 2 ≤ (t / 2) * j ^ 3 := by
      calc a * j ^ 2 ≤ (t / 2) * j ^ 2 := mul_le_mul_of_nonneg_right ha hj2
        _ ≤ (t / 2) * j ^ 3 := mul_le_mul_of_nonneg_left hj23 (by positivity)
    have h6 : b * j ^ 3 ≤ (t / 12) * j ^ 3 := mul_le_mul_of_nonneg_right hb12 hj3
    nlinarith
  exact exp_quadratic_remainder hx hxb hv he (remainder_polynomial ht0 (by linarith) hj)

noncomputable def moment (k : ℕ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) ^ k * (1 / 2 : ℝ) ^ j

lemma summable_moment (k : ℕ) :
    Summable (fun j : ℕ => (j : ℝ) ^ k * (1 / 2 : ℝ) ^ j) :=
  summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)

lemma moment_zero : moment 0 = 2 := by
  unfold moment; simp only [pow_zero, one_mul]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]; norm_num

lemma moment_one : moment 1 = 2 := by
  unfold moment; simp only [pow_one]
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]; norm_num

lemma moment_two : moment 2 = 6 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := ((h2.mul_left 2).sub (h1.mul_left 3)).sub (h0.mul_left 2)
  have hsum : HasSum (fun j : ℕ => (j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) 6 := by
    have hval : 2 * (1 / (1 - (1 / 2 : ℝ)) ^ (2 + 1)) -
        3 * (1 / 2 / (1 - (1 / 2 : ℝ)) ^ 2) - 2 * (1 - (1 / 2 : ℝ))⁻¹ = 6 := by norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) =
        (fun j : ℕ => 2 * (((j + 2).choose 2 : ℝ) * (1 / 2 : ℝ) ^ j) -
          3 * ((j : ℝ) * (1 / 2 : ℝ) ^ j) - 2 * (1 / 2 : ℝ) ^ j) := by
      funext j
      have hc : (((j + 1) * (j + 2) : ℕ) : ℝ) = 2 * ((j + 2).choose 2 : ℝ) := by
        exact_mod_cast by
          simpa [Nat.descFactorial, Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose (j + 2) 2
      push_cast at hc
      linarith [congrArg (fun t : ℝ => t * (1 / 2 : ℝ) ^ j) hc]
    rw [hfun]; exact h
  exact hsum.tsum_eq

lemma moment_three : moment 3 = 26 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := (summable_moment 2).hasSum; change HasSum _ (moment 2) at h2; rw [moment_two] at h2
  have h3 := hasSum_choose_mul_geometric_of_norm_lt_one 3 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := (((h3.mul_left 6).sub (h2.mul_left 6)).sub (h1.mul_left 11)).sub (h0.mul_left 6)
  have hsum : HasSum (fun j : ℕ => (j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j) 26 := by
    have hval : 6 * (1 / (1 - (1 / 2 : ℝ)) ^ (3 + 1)) - 6 * 6 -
        11 * (1 / 2 / (1 - (1 / 2 : ℝ)) ^ 2) - 6 * (1 - (1 / 2 : ℝ))⁻¹ = 26 := by norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j) =
        (fun j : ℕ => 6 * (((j + 3).choose 3 : ℝ) * (1 / 2 : ℝ) ^ j) -
          6 * ((j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) -
          11 * ((j : ℝ) * (1 / 2 : ℝ) ^ j) - 6 * (1 / 2 : ℝ) ^ j) := by
      funext j
      have hc : (((j + 1) * ((j + 2) * (j + 3)) : ℕ) : ℝ) = 6 * ((j + 3).choose 3 : ℝ) := by
        exact_mod_cast by
          simpa [Nat.descFactorial, Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose (j + 3) 3
      push_cast at hc
      linarith [congrArg (fun t : ℝ => t * (1 / 2 : ℝ) ^ j) hc]
    rw [hfun]; exact h
  exact hsum.tsum_eq

lemma moment_four : moment 4 = 150 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := (summable_moment 2).hasSum; change HasSum _ (moment 2) at h2; rw [moment_two] at h2
  have h3 := (summable_moment 3).hasSum; change HasSum _ (moment 3) at h3; rw [moment_three] at h3
  have h4 := hasSum_choose_mul_geometric_of_norm_lt_one 4 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := ((((h4.mul_left 24).sub (h3.mul_left 10)).sub (h2.mul_left 35)).sub
    (h1.mul_left 50)).sub (h0.mul_left 24)
  have hsum : HasSum (fun j : ℕ => (j : ℝ) ^ 4 * (1 / 2 : ℝ) ^ j) 150 := by
    have hval : 24 * (1 / (1 - (1 / 2 : ℝ)) ^ (4 + 1)) - 10 * 26 - 35 * 6 -
        50 * (1 / 2 / (1 - (1 / 2 : ℝ)) ^ 2) - 24 * (1 - (1 / 2 : ℝ))⁻¹ = 150 := by norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ) ^ 4 * (1 / 2 : ℝ) ^ j) =
        (fun j : ℕ => 24 * (((j + 4).choose 4 : ℝ) * (1 / 2 : ℝ) ^ j) -
          10 * ((j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j) - 35 * ((j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) -
          50 * ((j : ℝ) * (1 / 2 : ℝ) ^ j) - 24 * (1 / 2 : ℝ) ^ j) := by
      funext j
      have hc : (((j + 1) * ((j + 2) * ((j + 3) * (j + 4))) : ℕ) : ℝ) = 24 * ((j + 4).choose 4 : ℝ) := by
        exact_mod_cast by
          simpa [Nat.descFactorial, Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose (j + 4) 4
      push_cast at hc
      linarith [congrArg (fun t : ℝ => t * (1 / 2 : ℝ) ^ j) hc]
    rw [hfun]; exact h
  exact hsum.tsum_eq

lemma moment_nine_le : moment 9 ≤ 371589120 := by
  have hp (j : ℕ) : (j : ℝ) ^ 9 ≤ (Nat.factorial 9 : ℝ) * ((j + 9).choose 9 : ℝ) := by
    have hchoose := Nat.pow_le_choose (α := ℝ) 9 (j + 9)
    have heq : j + 9 + 1 - 9 = j + 1 := by omega
    rw [heq] at hchoose
    have hpow : (j : ℝ) ^ 9 ≤ ((j + 1 : ℕ) : ℝ) ^ 9 := by gcongr; exact_mod_cast Nat.le_succ j
    have hfac : (0 : ℝ) < (Nat.factorial 9 : ℝ) := by norm_num
    have h := (div_le_iff₀ hfac).mp hchoose
    nlinarith
  have hg := summable_choose_mul_geometric_of_norm_lt_one 9 (r := (1 / 2 : ℝ)) (by norm_num)
  have hle := (summable_moment 9).tsum_le_tsum
    (fun j => by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hp j) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ j))
    (hg.mul_left (Nat.factorial 9 : ℝ))
  have hsum : (∑' j : ℕ, ((j + 9).choose 9 : ℝ) * (1 / 2 : ℝ) ^ j) = 2 ^ 10 := by
    rw [tsum_choose_mul_geometric_of_norm_lt_one 9 (r := (1 / 2 : ℝ)) (by norm_num)]
    norm_num
  change (∑' j : ℕ, (j : ℝ) ^ 9 * (1 / 2 : ℝ) ^ j) ≤ _ at hle
  rw [tsum_mul_left, hsum] at hle
  norm_num at hle
  exact hle

noncomputable def major (t a b d : ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ j * (1 + ((j : ℝ) * d - a * (j : ℝ) ^ 2 - b * (j : ℝ) ^ 3) +
    (a * (3 * (j : ℝ) - (j : ℝ) ^ 2)) ^ 2 / 2 + 35 * t ^ 3 * (j : ℝ) ^ 9)

lemma major_has_sum (t a b d : ℝ) :
    HasSum (major t a b d) (2 + 2 * d - 6 * a - 26 * b + 24 * a ^ 2 + 35 * t ^ 3 * moment 9) := by
  have h0 := (summable_moment 0).hasSum; change HasSum _ (moment 0) at h0; rw [moment_zero] at h0
  have h1 := (summable_moment 1).hasSum; change HasSum _ (moment 1) at h1; rw [moment_one] at h1
  have h2 := (summable_moment 2).hasSum; change HasSum _ (moment 2) at h2; rw [moment_two] at h2
  have h3 := (summable_moment 3).hasSum; change HasSum _ (moment 3) at h3; rw [moment_three] at h3
  have h4 := (summable_moment 4).hasSum; change HasSum _ (moment 4) at h4; rw [moment_four] at h4
  have h9 := (summable_moment 9).hasSum; change HasSum _ (moment 9) at h9
  have h := ((((h0.add (h1.mul_left d)).sub (h2.mul_left a)).sub (h3.mul_left b)).add
    (((h2.mul_left 9).sub (h3.mul_left 6)).add h4 |>.mul_left (a ^ 2 / 2))).add (h9.mul_left (35 * t ^ 3))
  have hval : 2 + d * 2 - a * 6 - b * 26 + (a ^ 2 / 2) * (9 * 6 - 6 * 26 + 150) +
      (35 * t ^ 3) * moment 9 = 2 + 2 * d - 6 * a - 26 * b + 24 * a ^ 2 + 35 * t ^ 3 * moment 9 := by ring
  rw [hval] at h
  have hfun : major t a b d = fun j : ℕ =>
      ((j : ℝ) ^ 0 * (1 / 2 : ℝ) ^ j + d * ((j : ℝ) ^ 1 * (1 / 2 : ℝ) ^ j) -
        a * ((j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) - b * ((j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j)) +
        (a ^ 2 / 2) * (9 * ((j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) -
          6 * ((j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j) + ((j : ℝ) ^ 4 * (1 / 2 : ℝ) ^ j)) +
        (35 * t ^ 3) * ((j : ℝ) ^ 9 * (1 / 2 : ℝ) ^ j) := by
    funext j; simp only [major, pow_zero, pow_one]; ring
  rwa [hfun]

lemma major_sum_lt_one (N : ℕ) {t a b d : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (ha0 : 0 < a) (ha : a ≤ t / 2) (hb0 : 0 ≤ b) (hb : b ≤ t ^ 2 / 3)
    (hd0 : 0 ≤ d) (hd : d ≤ 2 * t) (hclose : |d - 3 * a| ≤ 2 * t ^ 2) (hd2 : d ^ 2 ≤ 2 * a)
    (hmargin : 1 + 2 * d - 6 * a - 26 * b + 24 * a ^ 2 + 14000000000 * t ^ 3 < 1) :
    (∑ j ∈ Ico 1 N, major t a b d j) < 1 := by
  have hnonneg (j : ℕ) : 0 ≤ major t a b d j := by
    by_cases hj : j = 0
    · simp [major, hj]
    · have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      have h := exp_polynomial_majorant ht0 ht1 hj' ha0 ha hb0 hb hd0 hd hclose hd2
      have hp : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
      have he : 0 ≤ Real.exp ((j : ℝ) * d - a * (j : ℝ) ^ 2 - b * (j : ℝ) ^ 3) := (Real.exp_pos _).le
      unfold major
      exact mul_nonneg hp (le_trans he h)
  have hsum := (major_has_sum t a b d).summable.sum_le_tsum (insert 0 (Ico 1 N)) (fun j _ => hnonneg j)
  rw [sum_insert (by simp), show major t a b d 0 = 1 by simp [major], (major_has_sum t a b d).tsum_eq] at hsum
  have h9 := mul_le_mul_of_nonneg_left moment_nine_le (show 0 ≤ 35 * t ^ 3 by positivity)
  nlinarith

noncomputable def invN (N : ℕ) : ℝ := (N : ℝ)⁻¹
noncomputable def coefA (N n : ℕ) : ℝ := (n : ℝ) / (2 * (N : ℝ) ^ 2)
noncomputable def coefB (N n : ℕ) : ℝ := (n : ℝ) / (3 * (N : ℝ) ^ 3)
noncomputable def delta (N n : ℕ) : ℝ := Real.log 2 - (n : ℝ) / (N : ℝ)

lemma normalized_term_le {N n j : ℕ} (hN : 4 ≤ N) (hj1 : 1 ≤ j) (hjN : j < N)
    (ht1 : invN N ≤ 1 / 4) (ha0 : 0 < coefA N n) (ha : coefA N n ≤ invN N / 2)
    (hb : coefB N n ≤ (invN N) ^ 2 / 3) (hd0 : 0 ≤ delta N n) (hd : delta N n ≤ 2 * invN N)
    (hclose : |delta N n - 3 * coefA N n| ≤ 2 * (invN N) ^ 2) (hd2 : (delta N n) ^ 2 ≤ 2 * coefA N n) :
    (1 - (j : ℝ) / (N : ℝ)) ^ n ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hjr : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hjlt : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
  have hjone : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hratio0 : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg hjr hNr.le
  have hratio1 : (j : ℝ) / (N : ℝ) < 1 := (div_lt_one hNr).2 hjlt
  have hpos : 0 < 1 - (j : ℝ) / (N : ℝ) := by linarith
  have hlog := log_one_sub_cubic ((j : ℝ) / (N : ℝ)) hratio0 hratio1
  have hlog' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
  have heq : (n : ℝ) * (-((j : ℝ) / (N : ℝ)) - ((j : ℝ) / (N : ℝ)) ^ 2 / 2 -
      ((j : ℝ) / (N : ℝ)) ^ 3 / 3) =
      -(j : ℝ) * Real.log 2 + ((j : ℝ) * delta N n - coefA N n * (j : ℝ) ^ 2 - coefB N n * (j : ℝ) ^ 3) := by
    simp only [delta, coefA, coefB, div_eq_mul_inv, mul_inv_rev]; ring
  have hexp := Real.exp_le_exp.mpr (hlog'.trans_eq heq)
  have hbase : Real.exp (-(j : ℝ) * Real.log 2) = (1 / 2 : ℝ) ^ j := by
    rw [show -(j : ℝ) * Real.log 2 = -((j : ℝ) * Real.log 2) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp [one_div, inv_pow]
  have hnorm : (1 - (j : ℝ) / (N : ℝ)) ^ n = Real.exp ((n : ℝ) * Real.log (1 - (j : ℝ) / (N : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  have hmajor := exp_polynomial_majorant (by unfold invN; positivity) ht1 hjone ha0 ha
    (by unfold coefB; positivity) hb hd0 hd hclose hd2
  calc _ = Real.exp ((n : ℝ) * Real.log (1 - (j : ℝ) / (N : ℝ))) := hnorm
    _ ≤ Real.exp (-(j : ℝ) * Real.log 2 + ((j : ℝ) * delta N n -
          coefA N n * (j : ℝ) ^ 2 - coefB N n * (j : ℝ) ^ 3)) := hexp
    _ = (1 / 2 : ℝ) ^ j * Real.exp ((j : ℝ) * delta N n -
          coefA N n * (j : ℝ) ^ 2 - coefB N n * (j : ℝ) ^ 3) := by rw [Real.exp_add, hbase]
    _ ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
      unfold major; exact mul_le_mul_of_nonneg_left hmajor (by positivity)

lemma normalized_sum_lt_one {N n : ℕ} (hN : 4 ≤ N)
    (ht1 : invN N ≤ 1 / 4) (ha0 : 0 < coefA N n) (ha : coefA N n ≤ invN N / 2)
    (hb : coefB N n ≤ (invN N) ^ 2 / 3) (hd0 : 0 ≤ delta N n) (hd : delta N n ≤ 2 * invN N)
    (hclose : |delta N n - 3 * coefA N n| ≤ 2 * (invN N) ^ 2) (hd2 : (delta N n) ^ 2 ≤ 2 * coefA N n)
    (hmargin : 1 + 2 * delta N n - 6 * coefA N n - 26 * coefB N n + 24 * (coefA N n) ^ 2 +
      14000000000 * (invN N) ^ 3 < 1) :
    (∑ j ∈ Ico 1 N, (1 - (j : ℝ) / (N : ℝ)) ^ n) < 1 := by
  refine lt_of_le_of_lt ?_ (major_sum_lt_one N (by unfold invN; positivity) ht1 ha0 ha
    (by unfold coefB; positivity) hb hd0 hd hclose hd2 hmargin)
  apply sum_le_sum
  intro j hj
  obtain ⟨hj1, hjN⟩ := Finset.mem_Ico.mp hj
  exact normalized_term_le hN hj1 hjN ht1 ha0 ha hb hd0 hd hclose hd2

lemma sum_fails_of_normalized {N n : ℕ} (hN : 4 ≤ N)
    (hsum : (∑ j ∈ Ico 1 N, (1 - (j : ℝ) / (N : ℝ)) ^ n) < 1) :
    ¬ N ^ n ≤ ∑ k ∈ Icc 1 (N - 1), k ^ n := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpow : 0 < (N : ℝ) ^ n := pow_pos hNr n
  have hset : Icc 1 (N - 1) = Ico 1 N := by ext k; simp only [mem_Icc, mem_Ico]; omega
  have hreflect' : (∑ j ∈ Ico 1 N, ((N - j : ℕ) : ℝ) ^ n) = ∑ j ∈ Ico 1 N, (j : ℝ) ^ n := by
    simpa using Finset.sum_Ico_reflect (fun k : ℕ => (k : ℝ) ^ n) 1 (m := N) (n := N) (by omega)
  have hid : (N : ℝ) ^ n * (∑ j ∈ Ico 1 N, (1 - (j : ℝ) / (N : ℝ)) ^ n) =
      ∑ j ∈ Ico 1 N, (j : ℝ) ^ n := by
    rw [Finset.mul_sum, ← hreflect']
    apply sum_congr rfl
    intro j hj
    have hjN : j ≤ N := (mem_Ico.mp hj).2.le
    rw [← mul_pow, Nat.cast_sub hjN]
    congr 1; field_simp [ne_of_gt hNr]
  have hlt := mul_lt_mul_of_pos_left hsum hpow
  rw [mul_one, hid] at hlt
  intro hbad
  have hcast : (N : ℝ) ^ n ≤ ∑ k ∈ Icc 1 (N - 1), (k : ℝ) ^ n := by exact_mod_cast hbad
  rw [hset] at hcast
  linarith

end ProofA072633

namespace DoubleSumLog
open Classical
noncomputable section

def den (i : ℕ) : ℕ := (2*i+1)*3^(2*i+1)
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
    ((C / den i : ℕ) : ℝ) ≤ (C : ℝ) * ((1/3 : ℝ)^(2*i+1)/(2*i+1)) ∧
    (C : ℝ) * ((1/3 : ℝ)^(2*i+1)/(2*i+1)) < ((C / den i : ℕ) : ℝ) + 1 := by
  have hd : 0 < den i := by unfold den; positivity
  have h := div_floor_bounds C (den i) hd
  have he : (C : ℝ) / (den i : ℝ) = (C : ℝ) * ((1/3 : ℝ)^(2*i+1)/(2*i+1)) := by
    simp only [den, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    field_simp
    ring
  rwa [he] at h

theorem sumnat_bounds (C K : ℕ) :
    (sumnat C K : ℝ) ≤ (C : ℝ) * ∑ i ∈ range K, ((1/3 : ℝ)^(2*i+1)/(2*i+1)) ∧
    (C : ℝ) * ∑ i ∈ range K, ((1/3 : ℝ)^(2*i+1)/(2*i+1)) ≤ (sumnat C K : ℝ) + K := by
  constructor
  · simp only [sumnat, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact (term_floor_bounds C i).1
  · calc
      (C : ℝ) * ∑ i ∈ range K, ((1/3 : ℝ)^(2*i+1)/(2*i+1)) =
          ∑ i ∈ range K, (C : ℝ) * ((1/3 : ℝ)^(2*i+1)/(2*i+1)) := Finset.mul_sum ..
      _ ≤ ∑ i ∈ range K, (((C / den i : ℕ) : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        exact (term_floor_bounds C i).2.le
      _ = (sumnat C K : ℝ) + K := by simp [sumnat, Finset.sum_add_distrib]

theorem log_bracket (C K : ℕ) (hC : 0 < C) :
    2*(sumnat C K : ℝ)/(C : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ 2*((sumnat C K : ℝ)+K)/(C : ℝ) +
      2*(1/3 : ℝ)^(2*K+1)/(1-(1/3 : ℝ)^2) := by
  have hlo := Real.sum_range_le_log_div (x := (1/3 : ℝ)) (by norm_num) (by norm_num) K
  have hhi := Real.log_div_le_sum_range_add (x := (1/3 : ℝ)) (by norm_num) (by norm_num) K
  have hratio : (1 + (1/3 : ℝ)) / (1 - (1/3 : ℝ)) = (2 : ℝ) := by norm_num
  rw [hratio] at hlo hhi
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨hp1,hp2⟩ := sumnat_bounds C K
  have hp1' : (sumnat C K : ℝ)/(C:ℝ) ≤ ∑ i ∈ range K, ((1/3 : ℝ)^(2*i+1)/(2*i+1)) := (div_le_iff₀ hC').2 (by nlinarith [hp1])
  have hp2' : (∑ i ∈ range K, ((1/3 : ℝ)^(2*i+1)/(2*i+1))) ≤ ((sumnat C K : ℝ)+K)/(C:ℝ) := (le_div_iff₀ hC').2 (by nlinarith [hp2])
  simp only [div_eq_mul_inv] at *
  constructor <;> nlinarith

end
end DoubleSumLog

namespace DoubleSumCert

open DoubleSumLog

/-- The only large input. Its exponent is reconstructed below from the lower endpoint. -/
def threshold : ℕ := 1191576914528664123784717060775273647852688449892112206924116188751831644154968091644105541878983504848545393296472853196562675470764337425401251579941463303658693921795482359739680582494394366592674438878489002372667200075104530144638322769295400338204017807902419934810556189845880825836086804741254485133524842556911686853669587

def terms : ℕ := 704
def scale : ℕ := 3^(2*terms)
def mass : ℕ := sumnat scale terms
def exponent : ℕ := (2*threshold-3) * mass / scale

def lowerQ : ℚ := 2*(mass : ℚ)/scale
def upperQ : ℚ := 2*((mass : ℚ)+terms)/scale +
  2*(1/3 : ℚ)^(2*terms+1)/(1-(1/3 : ℚ)^2)

/-- Keep the endpoints symbolic until the kernel checks the inequalities.
The two floor sums and the rounding test use exactly the same integer mass. -/
theorem log_bounds : (lowerQ : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (upperQ : ℝ) := by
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
    -(2*tQ^2) ≤ dLowQ-3*aQ ∧ dHighQ-3*aQ ≤ 2*tQ^2 ∧ dHighQ^2 ≤ 2*aQ ∧
    2*dHighQ-6*aQ-26*bQ+24*aQ^2+14000000000*tQ^3 < 0 ∧
    (threshold:ℚ)-5/2 ≤ (exponent:ℚ)/upperQ ∧ (exponent:ℚ)/lowerQ < (threshold:ℚ)-3/2 := by
  decide +kernel

open Finset

noncomputable def t : ℝ := 1/(threshold:ℝ)
noncomputable def a : ℝ := (exponent:ℝ)/(2*(threshold:ℝ)^2)
noncomputable def b : ℝ := (exponent:ℝ)/(3*(threshold:ℝ)^3)
noncomputable def d : ℝ := Real.log 2 - (exponent:ℝ)/(threshold:ℝ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem witness_facts (hl : (lowerQ : ℝ) ≤ Real.log 2)
    (hu : Real.log 2 ≤ (upperQ : ℝ)) :
    0 < exponent ∧ 4 ≤ threshold ∧ t ≤ 1/4 ∧ 0 < a ∧ a ≤ t/2 ∧ b ≤ t^2/3 ∧
    0 ≤ d ∧ d ≤ 2*t ∧ |d-3*a| ≤ 2*t^2 ∧ d^2 ≤ 2*a ∧
    2*d-6*a-26*b+24*a^2+14000000000*t^3 < 0 ∧
    round ((exponent:ℝ)/Real.log 2) = (threshold : ℤ) - 2 := by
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
  refine ⟨hn, hm, ?_, ?_, ?_, ?_, hd, ?_, abs_le.mpr ⟨by linarith, by linarith⟩,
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
    push_cast
    have hlowpos : (0 : ℝ) < (lowerQ : ℝ) := by exact_mod_cast hlpos
    have hmono1 := div_le_div_of_nonneg_left (Nat.cast_nonneg exponent) (hlowpos.trans_le hl) hu
    have hmono2 := div_le_div_of_nonneg_left (Nat.cast_nonneg exponent) hlowpos hl
    constructor <;> linarith

end DoubleSumCert

open DoubleSumCert ProofA072633 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072633.main) := by
  intro h
  obtain ⟨hl,hu⟩ := DoubleSumCert.log_bounds
  obtain ⟨hn,hN,ht,ha,ha',hb,hd,hd',hc,hs,hm,hr⟩ := witness_facts hl hu
  have ht' : ProofA072633.invN threshold ≤ 1/4 := by simpa only [t,one_div,invN] using ht
  have fail := sum_fails_of_normalized hN
    (normalized_sum_lt_one (n := exponent) hN ht' ha
      (by simpa only [t,one_div,invN,DoubleSumCert.a,coefA] using ha')
      (by simpa only [t,one_div,invN,b,coefB] using hb)
      hd (by simpa only [t,one_div,invN,d,delta] using hd')
      (by simpa only [t,one_div,invN,d,delta,DoubleSumCert.a,coefA] using hc)
      hs (by
        simp only [invN,coefA,coefB,delta]
        simp only [t,one_div,d,DoubleSumCert.a,b] at hm
        linarith))
  have eq := h exponent hn
  rw [hr] at eq
  have he : OMA.S_oeis_a072633.a exponent = threshold - 1 := by omega
  refine inf_ne_of_not_mem (by omega : 0 < threshold - 1) ?_ he
  intro hh
  exact fail (by simpa only [Nat.sub_add_cancel (show 1 ≤ threshold by omega)] using hh.2)
