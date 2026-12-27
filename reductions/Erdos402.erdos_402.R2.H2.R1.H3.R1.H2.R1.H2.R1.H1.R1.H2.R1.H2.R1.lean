import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
## A local explicit formula and the Logan transform

We separate the prime-counting input from the special-function
identity. Compare Büthe, https://arxiv.org/abs/1410.7015, equations
(2.1) and (2.2). Here the shifts are symmetric in log x and the
kernel is normalized at frequency zero.

The proof supplies the Gaussian majorant by a polynomial differential
inequality and a geometric tail estimate. It handles the transition
at height 3 × 10¹² directly in the complex plane. Neither numerical
multiplier nor any estimate on a weighted sum over zeros is assumed.
-/

open Real Finset Chebyshev MeasureTheory
open scoped Classical

/-- Local L¹ approximation by the ordinary explicit formula. Use both
shifts of x with a common finite set of zeros. The constant 4 allows
rounding 2 log(2π) and absorbing the trivial zeros. -/
def H1 : Prop := ∀ x : ℝ, 900000000000000000 ≤ x →
    ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) ∧
      (∫ t in (0:ℝ)..1, |x * (exp (0.0000000000154*t) + exp (-(0.0000000000154*t))) -
        (psi (x * exp (0.0000000000154*t)) + psi (x * exp (-(0.0000000000154*t)))) - 4 -
        ∑ z ∈ S, ((analyticOrderNatAt riemannZeta z * (x:ℂ)^z / z) *
          (Complex.exp (0.0000000000154*z*t) + Complex.exp (-(0.0000000000154*z*t)))).re|) ≤ 1

/-- The Logan transform identity with c = 46. The function f is the
entire series for I₀(46√s) on nonnegative arguments. This identity
involves neither the primes nor the Riemann zeta function. -/
def H2 : Prop := ∃ f : ℝ → ℝ, Continuous f ∧
    (∀ s : ℝ, HasSum (fun n : ℕ => ((529:ℝ)^n/(n.factorial:ℝ)^2) * s^n) (f s)) ∧
    ∀ y r : ℂ, r^2 = 2116 + y^2 → r ≠ 0 →
      (∫ t in (0:ℝ)..1, ((23 / sinh 46 * f (1-t^2) : ℝ):ℂ) *
        (Complex.exp (y*t) + Complex.exp (-(y*t)))) =
          ((46 / sinh 46 : ℝ):ℂ) * Complex.sinh r / r

lemma sh : 47300000000000000000 ≤ sinh 46 := by
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.71828 by norm_num)
    (show (2.71828:ℝ) ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 46
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  rw [Real.sinh_eq]
  linarith [Real.exp_le_one_iff.mpr (show (-46:ℝ) ≤ 0 by norm_num)]

-- Above the cutoff, the imaginary part of the square root is large
-- enough to control the denominator and to keep its real part small.
lemma re_small {r z : ℂ} (a : 0 < z.re) (b : z.re < 1)
    (v : 3000000000000 < |z.im|) (e : r^2 = 2116 + (0.0000000000154 * z)^2) :
    0.0000000000154 * |z.im| ≤ 11 * |r.im| ∧ |r.re| ≤ 1 := by
  have x := congrArg Complex.re e
  have y := congrArg Complex.im e
  rw [sq,sq] at x y
  norm_num [Complex.mul_re,Complex.mul_im] at x y
  have d : 0.0000000000154 * |z.im| ≤ 11 * |r.im| := by
    apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
    rw [mul_pow,mul_pow, sq_abs, sq_abs]
    have q := pow_le_pow_left₀ (by norm_num) v.le 2
    rw [sq_abs] at q
    nlinarith [sq_nonneg r.re]
  refine ⟨d,?_⟩
  have u : 0 < |r.im| := by linarith
  have w : |r.re| * |r.im| = 0.0000000000154^2 * z.re * |z.im| := by
    rw [← abs_mul,show r.re * r.im = 0.0000000000154^2 * z.re * z.im by linarith,
      abs_mul, abs_of_pos (show 0 < 0.0000000000154^2 * z.re by positivity)]
  apply le_of_mul_le_mul_right _ u
  rw [w]
  nlinarith [mul_lt_mul_of_pos_right b (by linarith : 0 < |z.im|)]

lemma high {r z : ℂ} (a : 0 < z.re) (b : z.re < 1)
    (v : 3000000000000 < |z.im|) (e : r^2 = 2116 + (0.0000000000154 * z)^2) :
    r ≠ 0 ∧ ‖((46/sinh 46:ℝ):ℂ) * Complex.sinh r / r‖ ≤
      0.000000000000000002 * 3000000000000 / |z.im| := by
  obtain ⟨i,j⟩ := re_small a b v e
  have t := (Complex.abs_im_le_norm r)
  have p : 0 < ‖r‖ := by linarith
  have h : ‖Complex.sinh r‖ ≤ 3 := by
    rw [Complex.sinh,norm_div,Complex.norm_ofNat]
    have c := norm_sub_le (Complex.exp r) (Complex.exp (-r))
    rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at c
    have z := abs_le.mp j
    linarith [Real.exp_le_exp.mpr z.2,Real.exp_le_exp.mpr
      (show -r.re ≤ 1 by linarith),Real.exp_one_lt_d9]
  have m : 0 < sinh 46 := by linarith [sh]
  have w : 0 < |z.im| := by linarith
  refine ⟨norm_pos_iff.mp p,?_⟩
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h w.le,mul_le_mul_of_nonneg_right sh p.le]

-- For each truncation F of degree at least 45, compare coefficients
-- to get 45 F ≤ (1+x) F′. The slack is the square (n-22)².
lemma polynomial (a : ℕ → ℝ) (pa : ∀ n, 0 ≤ a n)
    (ha : ∀ n : ℕ, (↑n+1:ℝ)^2 * a (n+1) = 529 * a n)
    (N : ℕ) (hn : 45 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ n ∈ range (N+1), a n * t^n) * exp (-22.5*t) ≤
      (∑ n ∈ range (N+1), a n * (1:ℝ)^n) * exp (-22.5*1) := by
  let F (x : ℝ) := ∑ n ∈ range (N+1), a n * x^n
  let D (x : ℝ) := ∑ n ∈ range (N+1), a n * (n*x^(n-1))
  have der (x : ℝ) : HasDerivAt F (D x) x := by
    exact HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n x).const_mul (a n)
  have h (x : ℝ) (p : 0 ≤ x) (u : x ≤ 1) : 22.5 * F x ≤ D x := by
    have e : D x = ∑ n ∈ range N, a (n+1)*((n:ℝ)+1)*x^n := by
      unfold D
      rw [sum_range_succ']
      simp [mul_assoc]
    have f : x * D x = ∑ n ∈ range (N+1), a n * n * x^n := by
      rw [e,mul_sum,sum_range_succ' (fun n : ℕ => a n * n * x^n)]
      simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
      refine sum_congr rfl fun n _ => ?_
      ring
    have d : 0 ≤ D x := by
      rw [e]
      exact sum_nonneg fun n _ => mul_nonneg
        (mul_nonneg (pa _) (by positivity)) (by positivity)
    have y : 45*F x ≤ D x + x * D x := by
      rw [f,e,sum_range_succ (fun n : ℕ => a n * n * x^n),← add_assoc,← sum_add_distrib]
      unfold F
      rw [sum_range_succ,mul_add,mul_sum]
      apply add_le_add
      · refine sum_le_sum fun n _ => ?_
        have r : 45*a n ≤ a (n+1)*((n:ℝ)+1) + a n*n := by
          apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)+1 by positivity)
          nlinarith only [ha n,mul_nonneg (pa n) (sq_nonneg ((n:ℝ)-22))]
        linarith [mul_le_mul_of_nonneg_right r (show 0 ≤ x^n by positivity)]
      · have z : (45:ℝ) ≤ N := by exact_mod_cast hn
        linarith [mul_le_mul_of_nonneg_right z (mul_nonneg (pa N) (show 0 ≤ x^N by positivity))]
    nlinarith
  have r (x : ℝ) : HasDerivAt (fun y => F y * exp (-22.5*y))
      ((D x - 22.5 * F x) * exp (-22.5*x)) x := by
    have w := (der x).mul (((hasDerivAt_id' x).const_mul (-22.5)).exp)
    rw [show (D x - 22.5 * F x) * exp (-22.5*x) =
      D x * exp (-22.5*x) + F x * (exp (-22.5*x)*(-22.5*1)) by ring]
    exact w
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
    (f:=fun y => F y * exp (-22.5*y))
    (f':=fun y => (D y - 22.5 * F y) * exp (-22.5*y))
    (fun y _ => (r y).continuousAt.continuousWithinAt)
    (fun y _ => (r y).hasDerivWithinAt) (fun y hy => mul_nonneg
      (sub_nonneg.mpr (h y (interior_subset hy).1 (interior_subset hy).2)) (exp_pos _).le)
  exact m ht ⟨zero_le_one,le_rfl⟩ ht.2

lemma gaussian (a : ℕ → ℝ) (pa : ∀ n, 0 ≤ a n)
    (ha : ∀ n : ℕ, (↑n+1:ℝ)^2 * a (n+1) = 529 * a n)
    {f : ℝ → ℝ} (hf : ∀ t : ℝ, HasSum (fun n => a n * t^n) (f t))
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (1-t^2) ≤ f 1 * exp (-(22.5*t^2)) := by
  have h : 1-t^2 ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> nlinarith [ht.1,ht.2]
  have e : f (1-t^2) * exp (-22.5*(1-t^2)) ≤ f 1 * exp (-22.5*1) := by
    apply le_of_tendsto_of_tendsto
      ((hf (1-t^2)).tendsto_sum_nat.mul_const _) ((hf 1).tendsto_sum_nat.mul_const _)
    filter_upwards [Filter.eventually_ge_atTop 46] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact polynomial a pa ha k (by omega) h
  apply le_of_mul_le_mul_right _ (exp_pos (-22.5*(1-t^2)))
  rw [mul_assoc,← Real.exp_add]
  rw [show -(22.5*t^2) + -22.5*(1-t^2) = -22.5*1 by ring]
  exact e

set_option maxHeartbeats 1100000 in
lemma small :
    (∑ k ∈ range 32, (529:ℝ)^k/(k.factorial:ℝ)^2) +
      2 * (529:ℝ)^32/(Nat.factorial 32:ℝ)^2 ≤ 5630000000000000000 := by
  norm_num [Finset.sum_range_succ,Nat.factorial]

-- From index 32 onwards the ratio of consecutive terms is at most 1/2.
lemma at_one (a : ℕ → ℝ) (pa : ∀ n, 0 ≤ a n)
    (ha : ∀ n : ℕ, (↑n+1:ℝ)^2 * a (n+1) = 529 * a n)
    {v : ℝ} (h : HasSum a v) :
    v ≤ (∑ i ∈ range 32, a i) + 2*a 32 := by
  have r (i : ℕ) : a (i+32) ≤ a 32 * (1/2)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add,pow_succ,← mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/2))
      have g : (1058:ℝ) ≤ (((i+32:ℕ):ℝ)+1)^2 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) i]
      nlinarith [ha (i+32),mul_le_mul_of_nonneg_right g (pa (i+32+1))]
  have t := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (a 32)
  rw [← h.tsum_eq,← h.summable.sum_add_tsum_nat_add 32]
  apply add_le_add le_rfl
  apply le_trans (Summable.tsum_le_tsum r ((summable_nat_add_iff 32).mpr h.summable) t.summable)
  rw [t.tsum_eq];exact le_of_eq (by ring)

lemma shape {f : ℝ → ℝ} (hf : ∀ s : ℝ,
    HasSum (fun n : ℕ => ((529:ℝ)^n/(n.factorial:ℝ)^2) * s^n) (f s))
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ 23/sinh 46 * f (1-t^2) ∧
    23/sinh 46 * f (1-t^2) ≤ 2.75 * exp (-(22.5*t^2)) := by
  let a (n : ℕ) := (529:ℝ)^n/(n.factorial:ℝ)^2
  have pa : ∀ n, 0 ≤ a n := by intro n; unfold a; positivity
  have ha (n : ℕ) : ((n:ℝ)+1)^2 * a (n+1) = 529*a n := by
    unfold a
    rw [Nat.factorial_succ]
    push_cast
    have := Nat.factorial_pos n
    field_simp
    ring
  have h : 0 < sinh 46 := by linarith [sh]
  constructor
  · have y : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
    exact mul_nonneg (by positivity) ((hf _).nonneg (fun n => by positivity))
  have r := at_one a pa ha (v:=f 1) (by simpa [a] using hf 1)
  have b : f 1 ≤ 5630000000000000000 := by
    apply r.trans
    unfold a
    rw [← mul_div_assoc]
    exact small
  apply (mul_le_mul_of_nonneg_left (gaussian a pa ha hf ht)
      (by positivity : 0 ≤ 23/sinh 46)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [div_mul_eq_mul_div,div_le_iff₀ h]
  linarith [sh]

lemma low {w : ℝ → ℝ} (c : Continuous w) (p : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ w t)
    (m : (∫ t in (0:ℝ)..1, w t) = 1/2) {z : ℂ} (a : 0 < z.re) (b : z.re < 1) :
    ‖(∫ t in (0:ℝ)..1, (w t:ℂ) *
        (Complex.exp (0.0000000000154*z*t) + Complex.exp (-(0.0000000000154*z*t))))‖ ≤ 1.01 := by
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  apply le_trans (b:=∫ t in (0:ℝ)..1, (2.02:ℝ)*w t)
  · apply intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    rw [norm_mul,Complex.norm_of_nonneg (p t ht),mul_comm (2.02:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (p t ht)
    apply (norm_add_le _ _).trans
    rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
    have g : (0.0000000000154*z*t).re = 0.0000000000154*z.re*t := by norm_num
    have l : 0 ≤ 0.0000000000154*z.re*t :=
      mul_nonneg (by positivity) ht.1
    have u : 0.0000000000154*z.re*t ≤ 0.001 := by
      nlinarith [mul_le_mul_of_nonneg_right b.le ht.1,ht.2]
    have h := (Real.exp_le_exp.mpr u).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    rw [g]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr l)]
  · rw [intervalIntegral.integral_const_mul,m]; norm_num

-- The transform at zero gives mass 1/2. Use positivity in the low
-- range and the explicit hyperbolic sine quotient in the high range.
lemma kernel (h : H2) : ∃ w : ℝ → ℝ, (Continuous w ∧ (∀ t ∈ Set.Icc (0:ℝ) 1,
    0 ≤ w t ∧ w t ≤ 2.75 * exp (-(22.5*t^2))) ∧ (∫ t in (0:ℝ)..1, w t) = 1/2) ∧
    ∀ z : ℂ, 0 < z.re → z.re < 1 →
    ‖(∫ t in (0:ℝ)..1, (w t:ℂ) *
        (Complex.exp (0.0000000000154*z*t) + Complex.exp (-(0.0000000000154*z*t))))‖ ≤
      if |z.im| ≤ 3000000000000 then 1.01 else 0.000000000000000002 * 3000000000000 / |z.im| := by
  obtain ⟨f,cf,hf,r⟩ := h
  let w := fun t : ℝ => 23 / sinh 46 * f (1-t^2)
  have cw : Continuous w := by unfold w; fun_prop
  have m : (∫ t in (0:ℝ)..1, w t) = 1/2 := by
    have y := r 0 46 (by norm_num) (by norm_num)
    change (∫ t in (0:ℝ)..1, (w t:ℂ) * _) = _ at y
    simp only [zero_mul,neg_zero,Complex.exp_zero,one_add_one_eq_two,
      intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal] at y
    have g : 0 < sinh 46 := by linarith [sh]
    have p : ((46 / sinh 46:ℝ):ℂ) * Complex.sinh 46 / 46 = 1 := by
      push_cast
      have n : Complex.sinh 46 ≠ 0 := by
        have r0 := Complex.ofReal_ne_zero.mpr g.ne'
        push_cast at r0
        exact r0
      field_simp
    rw [p] at y
    have e := congrArg Complex.re y
    norm_num at e
    linarith
  refine ⟨w,⟨cw,fun _ ht => shape hf ht,m⟩,?_⟩
  intro z a b
  split_ifs with t
  · exact low cw (fun _ ht => (shape hf ht).1) m a b
  obtain ⟨s,e⟩ := IsAlgClosed.exists_pow_nat_eq (2116 + (0.0000000000154*z)^2) (by decide : 0 < 2)
  obtain ⟨g,l⟩ := high a b (lt_of_not_ge t) e
  unfold w
  rw [r _ _ e g]
  exact l

-- The two shifted linear terms dominate 2x by convexity. Only an
-- L¹ error is needed since the density is bounded by 2.75.
lemma average {x : ℝ} (hx : 0 < x) {w p u : ℝ → ℝ}
    (c : Continuous w) (b : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ w t ∧ w t ≤ 2.75)
    (m : (∫ t in (0:ℝ)..1, w t) = 1/2)
    (ip : IntervalIntegrable p volume 0 1) (cu : Continuous u)
    (e : (∫ t in (0:ℝ)..1, |x * (exp (0.0000000000154*t) + exp (-(0.0000000000154*t))) -
      p t - 4 - u t|) ≤ 1) :
    x - (∫ t in (0:ℝ)..1, w t * p t) ≤ 10 + ∫ t in (0:ℝ)..1, w t * u t := by
  let R (t : ℝ) := x * (exp (0.0000000000154*t) + exp (-(0.0000000000154*t))) -
    p t - 4 - u t
  have iR : IntervalIntegrable R volume 0 1 := by
    unfold R
    exact (((Continuous.intervalIntegrable (by fun_prop) _ _).sub ip).sub
      intervalIntegrable_const).sub (cu.intervalIntegrable _ _)
  have h := ip.continuousOn_mul c.continuousOn
  have k := (cu.intervalIntegrable (μ:=volume) 0 1).continuousOn_mul c.continuousOn
  have l := (c.intervalIntegrable (μ:=volume) 0 1).const_mul (2*x)
  have o := (c.intervalIntegrable (μ:=volume) 0 1).const_mul 4
  have y : (∫ t in (0:ℝ)..1, 2*x*w t - w t*p t) ≤
      ∫ t in (0:ℝ)..1, (4*w t + w t*u t) + 2.75*|R t| := by
    apply intervalIntegral.integral_mono_on zero_le_one (l.sub h) ((o.add k).add (iR.abs.const_mul _))
    intro t ht
    have q : 2 ≤ exp (0.0000000000154*t) + exp (-(0.0000000000154*t)) := by
      linarith [Real.add_one_le_exp (0.0000000000154*t),Real.add_one_le_exp (-(0.0000000000154*t))]
    have g := mul_le_mul_of_nonneg_left q (mul_nonneg hx.le (b t ht).1)
    have v : w t * R t ≤ 2.75 * |R t| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (b t ht).1).trans
        (mul_le_mul_of_nonneg_right (b t ht).2 (abs_nonneg _))
    unfold R at *
    linarith
  rw [intervalIntegral.integral_sub l h,intervalIntegral.integral_add (o.add k) (iR.abs.const_mul _),
    intervalIntegral.integral_add o k,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,m] at y
  unfold R at y
  linarith

lemma weighted_re {w : ℝ → ℝ} (hw : Continuous w) (a : ℂ) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, w t * (a*f t).re) ≤ ‖a‖ * ‖∫ t in (0:ℝ)..1, (w t:ℂ)*f t‖ := by
  have h : Continuous (fun t : ℝ => a*((w t:ℂ)*f t)) := by fun_prop
  have e := Complex.reCLM.intervalIntegral_comp_comm (h.intervalIntegrable (μ:=volume) 0 1)
  rw [intervalIntegral.integral_const_mul] at e
  simp only [Complex.reCLM_apply] at e
  have q (t : ℝ) : (a * ((w t:ℂ)*f t)).re = w t * (a*f t).re := by
    rw [mul_left_comm,Complex.re_ofReal_mul]
  simp_rw [q] at e
  rw [e,← norm_mul]
  exact Complex.re_le_norm _

lemma psi_int {x : ℝ} (hx : 0 < x) : IntervalIntegrable
    (fun t : ℝ => psi (x * exp (0.0000000000154*t)) + psi (x * exp (-(0.0000000000154*t))))
    volume 0 1 := by
  have m : Monotone (fun t : ℝ => psi (x * exp (0.0000000000154*t))) := by
    intro s t h
    apply psi_mono
    gcongr
  have n : Antitone (fun t : ℝ => psi (x * exp (-(0.0000000000154*t)))) := by
    intro s t h
    apply psi_mono
    gcongr
  exact m.intervalIntegrable.add n.intervalIntegrable

lemma criterion (explicit : H1) (identity : H2) :
    ∃ w : ℝ → ℝ, (Continuous w ∧ (∀ t ∈ Set.Icc (0:ℝ) 1,
    0 ≤ w t ∧ w t ≤ 2.75 * exp (-(22.5*t^2))) ∧ (∫ t in (0:ℝ)..1, w t) = 1/2) ∧
    ∀ x : ℝ, 900000000000000000 ≤ x →
    ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) ∧
    x - (∫ t in (0:ℝ)..1, w t * (psi (x * exp (0.0000000000154*t)) +
        psi (x * exp (-(0.0000000000154*t))))) ≤
      10 + ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * x^z.re / |z.im| *
        (if |z.im| ≤ 3000000000000 then 1.01 else 0.000000000000000002 * 3000000000000 / |z.im|) := by
  obtain ⟨w,⟨cw,b,m⟩,k⟩ := kernel identity
  refine ⟨w,⟨cw,b,m⟩,?_⟩
  intro x hx
  have p : 0 < x := by linarith
  obtain ⟨S,hs,e⟩ := explicit x hx
  refine ⟨S,fun z hz => ⟨(hs z hz).1,(hs z hz).2.1,(hs z hz).2.2.1⟩,?_⟩
  let a (z : ℂ) := (analyticOrderNatAt riemannZeta z : ℂ) * (x:ℂ)^z / z
  let F (z : ℂ) (t : ℝ) := Complex.exp (0.0000000000154*z*t) + Complex.exp (-(0.0000000000154*z*t))
  have hf (z : ℂ) : Continuous (F z) := by unfold F; fun_prop
  have t : ∀ y ∈ Set.Icc (0:ℝ) 1, 0 ≤ w y ∧ w y ≤ 2.75 := by
    intro y hy
    obtain ⟨u,v⟩ := b y hy
    exact ⟨u,v.trans (mul_le_of_le_one_right (by norm_num)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])))⟩
  let U := fun t : ℝ => ∑ z ∈ S, (a z * F z t).re
  have cu : Continuous U := by unfold U; fun_prop
  apply le_trans (average p cw t m (psi_int p) cu e)
  apply add_le_add le_rfl
  unfold U
  simp_rw [mul_sum]
  have r (z : ℂ) (_ : z ∈ S) : IntervalIntegrable (fun t : ℝ => w t * (a z * F z t).re) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_finsetSum r]
  apply sum_le_sum
  intro z hz
  obtain ⟨_,l,u,n⟩ := hs z hz
  have pos := abs_pos.mpr n
  have i : ‖a z‖ ≤ (analyticOrderNatAt riemannZeta z : ℝ) * x^z.re / |z.im| := by
    unfold a
    rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos p,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) pos (Complex.abs_im_le_norm z)
  apply (weighted_re cw (a z) (hf z)).trans
  exact mul_le_mul i (k z l u) (norm_nonneg _) (by positivity)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact criterion

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
