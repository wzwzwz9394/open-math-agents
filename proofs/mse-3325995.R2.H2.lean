import OMAReductions.R_mse_3325995_R2

-- Step mse-3325995.R2.H2: hypothesis H2 of reduction mse-3325995.R2
-- Credit: @ebastos
-- Elementary 42-digit integer-certified interval bound for exp (pi * sqrt 163)
-- via Machin's formula, derivative alternating bounds for arctan, Taylor
-- derivative bounds for exp(x / 2^16), and 16 rounded squarings.

namespace OMA.Proof_mse_3325995_R2_H2

private noncomputable def arctanR (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => arctanR t n + (-1 : ℝ) ^ n * t ^ (2 * n + 1) / (2 * n + 1 : ℝ)

private lemma arctanR_zero : ∀ n : ℕ, arctanR 0 n = 0
  | 0 => rfl
  | n + 1 => by rw [arctanR, arctanR_zero n]; simp

private lemma hasDerivAt_arctanR (t : ℝ) :
    ∀ n : ℕ, HasDerivAt (fun x => arctanR x n) (∑ k ∈ Finset.range n, (-t ^ 2) ^ k) t
  | 0 => by
    simpa [arctanR] using hasDerivAt_const t (0 : ℝ)
  | n + 1 => by
    have ih := hasDerivAt_arctanR t n
    have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * n + 1)) (((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n)) t := by
      simpa using hasDerivAt_pow (2 * n + 1) t
    have h1 := (hpow.const_mul ((-1 : ℝ) ^ n)).div_const ((2 * n + 1 : ℝ))
    have hterm :
        HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (2 * n + 1 : ℝ))
          ((-t ^ 2) ^ n) t := by
      refine h1.congr_deriv ?_
      have hne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
      have hsq : (-t ^ 2 : ℝ) ^ n = (-1 : ℝ) ^ n * t ^ (2 * n) := by
        rw [show (-t ^ 2 : ℝ) = (-1 : ℝ) * t ^ 2 by ring, mul_pow, ← pow_mul]
      rw [hsq]
      push_cast
      field_simp [hne]
    rw [Finset.sum_range_succ]
    exact ih.add hterm

private lemma arctan_deriv_diff (t : ℝ) (n : ℕ) :
    HasDerivAt (fun x => Real.arctan x - arctanR x n) ((-t ^ 2) ^ n / (1 + t ^ 2)) t := by
  refine ((Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanR t n)).congr_deriv ?_
  have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hgeom := geom_sum_mul (-t ^ 2) n
  have hmul : (∑ k ∈ Finset.range n, (-t ^ 2) ^ k) * (1 + t ^ 2) = 1 - (-t ^ 2) ^ n := by
    linarith [hgeom]
  have hstep : (1 / (1 + t ^ 2) - ∑ k ∈ Finset.range n, (-t ^ 2) ^ k) * (1 + t ^ 2) = (-t ^ 2) ^ n := by
    rw [sub_mul, one_div_mul_cancel hpos]
    linarith [hmul]
  exact (eq_div_iff hpos).mpr hstep

private lemma arctanR_even_le_arctan (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    arctanR t (2 * m) ≤ Real.arctan t := by
  let f : ℝ → ℝ := fun x => Real.arctan x - arctanR x (2 * m)
  have hderiv : ∀ x : ℝ, HasDerivAt f ((-x ^ 2) ^ (2 * m) / (1 + x ^ 2)) x :=
    fun x => arctan_deriv_diff x (2 * m)
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hderiv x).differentiableAt
    · intro x
      rw [(hderiv x).deriv]
      have h1 : (-x ^ 2 : ℝ) ^ (2 * m) = (x ^ 2) ^ (2 * m) := by
        rw [show (-x ^ 2 : ℝ) = (-1 : ℝ) * x ^ 2 by ring, mul_pow]
        simp [pow_mul]
      rw [h1]
      positivity
  have h0 : f 0 ≤ f t := hmono ht
  have hf0 : f 0 = 0 := by simp [f, arctanR_zero]
  linarith

private lemma arctan_le_arctanR_odd (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ arctanR t (2 * m + 1) := by
  let f : ℝ → ℝ := fun x => arctanR x (2 * m + 1) - Real.arctan x
  have hderiv : ∀ x : ℝ, HasDerivAt f (-((-x ^ 2) ^ (2 * m + 1) / (1 + x ^ 2))) x := by
    intro x
    have h := (arctan_deriv_diff x (2 * m + 1)).neg
    have hfun : (-(fun z => Real.arctan z - arctanR z (2 * m + 1))) = f := by
      funext z; simp [f]
    simpa only [hfun] using h
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hderiv x).differentiableAt
    · intro x
      rw [(hderiv x).deriv]
      have h1 : -((-x ^ 2 : ℝ) ^ (2 * m + 1)) = (x ^ 2) ^ (2 * m + 1) := by
        rw [show (-x ^ 2 : ℝ) = (-1 : ℝ) * x ^ 2 by ring, mul_pow]
        simp [pow_succ, pow_mul]
      rw [← neg_div, h1]
      positivity
  have h0 : f 0 ≤ f t := hmono ht
  have hf0 : f 0 = 0 := by simp [f, arctanR_zero]
  linarith

private lemma machin_pi : Real.pi = 16 * Real.arctan (1 / 5 : ℝ) - 4 * Real.arctan (1 / 239 : ℝ) := by
  have h1 : Real.arctan (1 / 5 : ℝ) + Real.arctan (1 / 5 : ℝ) = Real.arctan (5 / 12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h2 : Real.arctan (5 / 12 : ℝ) + Real.arctan (5 / 12 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h3 : Real.arctan (1 : ℝ) + Real.arctan (1 / 239 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h4 : Real.arctan (1 : ℝ) = Real.pi / 4 := Real.arctan_one
  linarith

private def arctanZ (L d P : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    arctanZ L d P n +
      (if n % 2 = 0 then (1 : ℤ) else -1) * ((L / (2 * n + 1) : ℕ) : ℤ) * ((d ^ (P - (2 * n + 1)) : ℕ) : ℤ)

private lemma arctanZ_eq_arctanR (L d P : ℕ) (hd : 0 < d) (hL : 0 < L) :
    ∀ n : ℕ, (∀ k < n, 2 * k + 1 ∣ L ∧ 2 * k + 1 ≤ P) →
      ((arctanZ L d P n : ℤ) : ℝ) / ((L * d ^ P : ℕ) : ℝ) = arctanR (1 / (d : ℝ)) n
  | 0, _ => by simp [arctanZ, arctanR]
  | n + 1, hcond => by
    have ih := arctanZ_eq_arctanR L d P hd hL n (fun k hk => hcond k (Nat.lt_succ_of_lt hk))
    obtain ⟨hdvd, hle⟩ := hcond n (Nat.lt_succ_self n)
    rw [arctanZ, arctanR, Int.cast_add, add_div, ih]
    congr 1
    have hdiv : ((L / (2 * n + 1) : ℕ) : ℝ) * (2 * n + 1 : ℝ) = (L : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hpow : (d : ℝ) ^ (P - (2 * n + 1)) * (d : ℝ) ^ (2 * n + 1) = (d : ℝ) ^ P := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hsgn : ((if n % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ℝ) = (-1 : ℝ) ^ n := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · simp [pow_mul]
      · simp [Nat.add_mod, pow_succ, pow_mul]
    have hdne : (d : ℝ) ≠ 0 := by positivity
    have hLne : (L : ℝ) ≠ 0 := by positivity
    have h2ne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    rw [Int.cast_mul, Int.cast_mul, hsgn]
    push_cast
    rw [one_div_pow]
    have hmul :
        ((-1 : ℝ) ^ n * ((L / (2 * n + 1) : ℕ) : ℝ) * (d : ℝ) ^ (P - (2 * n + 1))) *
          ((d : ℝ) ^ (2 * n + 1) * (2 * n + 1 : ℝ)) =
        (-1 : ℝ) ^ n * ((L : ℝ) * (d : ℝ) ^ P) := by
      calc
        ((-1 : ℝ) ^ n * ((L / (2 * n + 1) : ℕ) : ℝ) * (d : ℝ) ^ (P - (2 * n + 1))) *
            ((d : ℝ) ^ (2 * n + 1) * (2 * n + 1 : ℝ))
          = (-1 : ℝ) ^ n * (((L / (2 * n + 1) : ℕ) : ℝ) * (2 * n + 1 : ℝ)) *
              ((d : ℝ) ^ (P - (2 * n + 1)) * (d : ℝ) ^ (2 * n + 1)) := by ring
        _ = (-1 : ℝ) ^ n * (L : ℝ) * (d : ℝ) ^ P := by rw [hdiv, hpow]
        _ = (-1 : ℝ) ^ n * ((L : ℝ) * (d : ℝ) ^ P) := by ring
    have hden1 : (L : ℝ) * (d : ℝ) ^ P ≠ 0 := mul_ne_zero hLne (pow_ne_zero P hdne)
    have hden2 : (d : ℝ) ^ (2 * n + 1) * (2 * n + 1 : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero _ hdne) h2ne
    have hR : (-1 : ℝ) ^ n * (1 / (d : ℝ) ^ (2 * n + 1)) / (2 * n + 1 : ℝ) =
        (-1 : ℝ) ^ n / ((d : ℝ) ^ (2 * n + 1) * (2 * n + 1 : ℝ)) := by field_simp [hdne, h2ne]
    rw [hR, div_eq_div_iff hden1 hden2]
    exact hmul

private noncomputable def expR (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => expR t n + t ^ n / (n.factorial : ℝ)

private lemma expR_zero : ∀ n : ℕ, expR 0 (n + 1) = 1
  | 0 => by simp [expR]
  | n + 1 => by
    rw [expR, expR_zero n, zero_pow (Nat.succ_ne_zero n)]
    simp

private lemma hasDerivAt_expR (t : ℝ) : ∀ n : ℕ, HasDerivAt (fun x => expR x (n + 1)) (expR t n) t
  | 0 => by
    simpa [expR] using hasDerivAt_const t (1 : ℝ)
  | n + 1 => by
    have ih := hasDerivAt_expR t n
    have hpow : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
      simpa using hasDerivAt_pow (n + 1) t
    have h1 := hpow.div_const (((n + 1).factorial : ℝ))
    have hterm : HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n + 1).factorial : ℝ)) (t ^ n / (n.factorial : ℝ)) t := by
      refine h1.congr_deriv ?_
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ n
      have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (n.factorial : ℝ) ≠ 0 := by positivity
      rw [hfac]
      field_simp [hne1, hne2]
    exact ih.add hterm

private lemma expR_le_exp : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → expR t n ≤ Real.exp t
  | 0, t, _ => by simp [expR]; exact le_of_lt (Real.exp_pos t)
  | n + 1, t, ht => by
    let f : ℝ → ℝ := fun x => Real.exp x - expR x (n + 1)
    have hderiv : ∀ x : ℝ, HasDerivAt f (Real.exp x - expR x n) x :=
      fun x => (Real.hasDerivAt_exp x).sub (hasDerivAt_expR x n)
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hderiv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        linarith [expR_le_exp n hx0]
    have h0 : f 0 ≤ f t := hmono (le_rfl : (0 : ℝ) ≤ 0) ht ht
    have hf0 : f 0 = 0 := by simp [f, expR_zero]
    linarith

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_le_expR_add : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t ≤ 1 / 2 →
    Real.exp t ≤ expR t n + 2 * t ^ n / (n.factorial : ℝ)
  | 0, t, _, htU => by
    simp only [expR, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, zero_add]
    exact le_trans (Real.exp_le_exp.mpr htU) exp_half_le_two
  | n + 1, t, htL, htU => by
    let f : ℝ → ℝ := fun x => expR x (n + 1) + 2 * x ^ (n + 1) / ((n + 1).factorial : ℝ) - Real.exp x
    have hderiv : ∀ x : ℝ, HasDerivAt f (expR x n + 2 * x ^ n / (n.factorial : ℝ) - Real.exp x) x := by
      intro x
      have h1 := hasDerivAt_expR x n
      have hpow : HasDerivAt (fun z : ℝ => z ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
        simpa using hasDerivAt_pow (n + 1) x
      have h2' := (hpow.const_mul 2).div_const (((n + 1).factorial : ℝ))
      have h2 : HasDerivAt (fun z : ℝ => 2 * z ^ (n + 1) / ((n + 1).factorial : ℝ))
          (2 * x ^ n / (n.factorial : ℝ)) x := by
        refine h2'.congr_deriv ?_
        have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ n
        have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : (n.factorial : ℝ) ≠ 0 := by positivity
        rw [hfac]
        field_simp [hne1, hne2]
      exact (h1.add h2).sub (Real.hasDerivAt_exp x)
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hderiv x).deriv]
        have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hx
        linarith [exp_le_expR_add n (le_of_lt hx'.1) (le_of_lt hx'.2)]
    have h0 : f 0 ≤ f t := hmono ⟨le_rfl, by norm_num⟩ ⟨htL, htU⟩ htL
    have hf0 : f 0 = 0 := by
      simp [f, expR_zero, zero_pow (Nat.succ_ne_zero n)]
    linarith

private lemma term_step_L {k : ℕ} {t y a b c : ℝ} (hD : (0 : ℝ) < c)
    (ht : a / c ≤ t) (hy : b / c ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {a' : ℝ} (hstep : a' * ((k + 1 : ℕ) : ℝ) * c ≤ a * b) :
    a' / c ≤ t * y / ((k + 1 : ℕ) : ℝ) := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : (a / c) * (b / c) ≤ t * y :=
    mul_le_mul ht hy (div_nonneg hb (le_of_lt hD)) (le_trans (div_nonneg ha (le_of_lt hD)) ht)
  have h2 : a' / c ≤ (a / c) * (b / c) / ((k + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hD hk]
    rw [← mul_div_mul_comm, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hD hD)]
    nlinarith
  exact le_trans h2 (div_le_div_of_nonneg_right h1 (le_of_lt hk))

private lemma term_step_U {k : ℕ} {t y a b c : ℝ} (hD : (0 : ℝ) < c)
    (ht : t ≤ a / c) (hy : y ≤ b / c) (ht0 : 0 ≤ t) (hy0 : 0 ≤ y)
    {a' : ℝ} (hstep : a * b ≤ a' * ((k + 1 : ℕ) : ℝ) * c) :
    t * y / ((k + 1 : ℕ) : ℝ) ≤ a' / c := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : t * y ≤ (a / c) * (b / c) :=
    mul_le_mul ht hy hy0 (le_trans ht0 ht)
  have h2 : (a / c) * (b / c) / ((k + 1 : ℕ) : ℝ) ≤ a' / c := by
    rw [div_le_div_iff₀ hk hD, ← mul_div_mul_comm, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hD hD)]
    nlinarith
  exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hk)) h2

private lemma sq_step_D {x a b a' b' D : ℝ} (hD : 0 < D) (ha : 0 ≤ a)
    (hxL : a / D ≤ x) (hxU : x ≤ b / D)
    (ha' : a' * D ≤ a * a) (hb' : b * b ≤ b' * D) :
    a' / D ≤ x ^ 2 ∧ x ^ 2 ≤ b' / D := by
  have hx0 : 0 ≤ x := le_trans (div_nonneg ha (le_of_lt hD)) hxL
  have hb0 : 0 ≤ b / D := le_trans hx0 hxU
  rw [sq]
  constructor
  · have h1 : a' / D ≤ (a / D) * (a / D) := by
      rw [← mul_div_mul_comm, div_le_div_iff₀ hD (mul_pos hD hD)]
      nlinarith
    exact le_trans h1 (mul_le_mul hxL hxL (div_nonneg ha (le_of_lt hD)) hx0)
  · have h2 : (b / D) * (b / D) ≤ b' / D := by
      rw [← mul_div_mul_comm, div_le_div_iff₀ (mul_pos hD hD) hD]
      nlinarith
    exact le_trans (mul_le_mul hxU hxU hx0 hb0) h2

private lemma pow_div_fac_succ (y : ℝ) (k : ℕ) :
    y ^ (k + 1) / ((k + 1).factorial : ℝ) = (y ^ k / (k.factorial : ℝ)) * y / ((k + 1 : ℕ) : ℝ) := by
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  rw [pow_succ, hfac]
  ring

private def D_nat : ℕ := 1000000000000000000000000000000000000000000
private def L5_nat : ℕ := 18472920064106597929865025
private def Q5_nat : ℕ := 50070950164138593288198390775407820019182736359653063118457794189453125
private def L239_nat : ℕ := 14549535
private def Q239_nat : ℕ := 1285893596124722462694181243076498362315227289119886946865
private def S5_L_int : ℤ := 9883783239865616473404644882159363841642130688626529521009322372780000
private def S5_U_int : ℤ := 9883783239865616473404644882159363841642130688910728291226346956316385
private def S239_L_int : ℤ := 5380276536767018393956445862018702431609726528204208818
private def S239_U_int : ℤ := 5380276536767018393956445862018702431609726528204901653
private def PI_L_nat : ℕ := 3141592653589793238462643383279502884197169
private def PI_U_nat : ℕ := 3141592653589793238462643383279502884197170
private def S_L_nat : ℕ := 12767145334803704661710952009780892347382363
private def S_U_nat : ℕ := 12767145334803704661710952009780892347382364
private def Y_L_nat : ℕ := 612017364366646114431001031843630066740
private def Y_U_nat : ℕ := 612017364366646114431001031843630066741

private def TL0 : ℕ := 1000000000000000000000000000000000000000000
private def TU0 : ℕ := 1000000000000000000000000000000000000000000
private def TL1 : ℕ := 612017364366646114431001031843630066740
private def TU1 : ℕ := 612017364366646114431001031843630066741
private def TL2 : ℕ := 187282627143148036542118298003893885
private def TU2 : ℕ := 187282627143148036542118298003893886
private def TL3 : ℕ := 38206739951936919842916023530163
private def TU3 : ℕ := 38206739951936919842916023530164
private def TL4 : ℕ := 5845797071606568281248530392
private def TU4 : ℕ := 5845797071606568281248530393
private def TL5 : ℕ := 715545863277381989326481
private def TU5 : ℕ := 715545863277381989326482
private def TL6 : ℕ := 72987748887746639399
private def TU6 : ℕ := 72987748887746639400
private def TL7 : ℕ := 6381395672190472
private def TU7 : ℕ := 6381395672190473
private def TL8 : ℕ := 488190620034
private def TU8 : ℕ := 488190620035
private def TL9 : ℕ := 33197904
private def TU9 : ℕ := 33197905
private def TL10 : ℕ := 2031
private def TU10 : ℕ := 2032
private def TL11 : ℕ := 0
private def TU11 : ℕ := 1
private def TL12 : ℕ := 0
private def TU12 : ℕ := 1
private def TL13 : ℕ := 0
private def TU13 : ℕ := 1
private def AN0 : ℕ := 1000612204685206375727094926969492537997501
private def BN0 : ℕ := 1000612204685206375727094926969492537997515
private def AN1 : ℕ := 1001224784164989340091788892121386722322444
private def BN1 : ℕ := 1001224784164989340091788892121386722322473
private def AN2 : ℕ := 1002451068426229488818629229719593423144816
private def BN2 : ℕ := 1002451068426229488818629229719593423144875
private def AN3 : ℕ := 1004908144588889036740329436395437514675180
private def BN3 : ℕ := 1004908144588889036740329436395437514675299
private def AN4 : ℕ := 1009840379061083514212134825346363398671168
private def BN4 : ℕ := 1009840379061083514212134825346363398671408
private def AN5 : ℕ := 1019777591182232839288999432562244918764506
private def BN5 : ℕ := 1019777591182232839288999432562244918764991
private def AN6 : ℕ := 1039946335477437212735660795992716456833251
private def BN6 : ℕ := 1039946335477437212735660795992716456834241
private def AN7 : ℕ := 1081488380672950384382077829296412955329973
private def BN7 : ℕ := 1081488380672950384382077829296412955332033
private def AN8 : ℕ := 1169617117530600442504363525119374673773448
private def BN8 : ℕ := 1169617117530600442504363525119374673777905
private def AN9 : ℕ := 1368004201620590408963292681925986556531850
private def BN9 : ℕ := 1368004201620590408963292681925986556542277
private def AN10 : ℕ := 1871435495651588974509317343031839622737846
private def BN10 : ℕ := 1871435495651588974509317343031839622766376
private def AN11 : ℕ := 3502270814384708495519341559639854976510477
private def BN11 : ℕ := 3502270814384708495519341559639854976617262
private def AN12 : ℕ := 12265900857290929267658480060172564115720316
private def BN12 : ℕ := 12265900857290929267658480060172564116468297
private def AN13 : ℕ := 150452323840890353556081705745556431041716378
private def BN13 : ℕ := 150452323840890353556081705745556431060065700
private def AN14 : ℕ := 22635901749124143868704193518114916947304092379
private def BN14 : ℕ := 22635901749124143868704193518114916952825488652
private def AN15 : ℕ := 512384047996001475830473172540800667459755407260956
private def BN15 : ℕ := 512384047996001475830473172540800667709718974368174
private def AN16 : ℕ := 262537412640768743999999999999250072513480985656787894022645
private def BN16 : ℕ := 262537412640768743999999999999250072769635674388620941010415

private lemma pi_bounds : (PI_L_nat : ℝ) / (D_nat : ℝ) ≤ Real.pi ∧ Real.pi ≤ (PI_U_nat : ℝ) / (D_nat : ℝ) := by
  have hQ5eq : L5_nat * 5 ^ 65 = Q5_nat := by decide
  have hQ239eq : L239_nat * 239 ^ 21 = Q239_nat := by decide
  have hS5L : arctanZ L5_nat 5 65 32 = S5_L_int := by decide
  have hS5U : arctanZ L5_nat 5 65 33 = S5_U_int := by decide
  have hS239L : arctanZ L239_nat 239 21 10 = S239_L_int := by decide
  have hS239U : arctanZ L239_nat 239 21 11 = S239_U_int := by decide
  have hc5U : ∀ k < 33, 2 * k + 1 ∣ L5_nat ∧ 2 * k + 1 ≤ 65 := by decide
  have hc5L : ∀ k < 32, 2 * k + 1 ∣ L5_nat ∧ 2 * k + 1 ≤ 65 := fun k hk => hc5U k (by omega)
  have hc239U : ∀ k < 11, 2 * k + 1 ∣ L239_nat ∧ 2 * k + 1 ≤ 21 := by decide
  have hc239L : ∀ k < 10, 2 * k + 1 ∣ L239_nat ∧ 2 * k + 1 ≤ 21 := fun k hk => hc239U k (by omega)
  have hL5pos : 0 < L5_nat := by decide
  have hL239pos : 0 < L239_nat := by decide
  have h5L : (S5_L_int : ℝ) / (Q5_nat : ℝ) ≤ Real.arctan (1 / 5 : ℝ) := by
    have heq := arctanZ_eq_arctanR L5_nat 5 65 (by decide) hL5pos 32 hc5L
    rw [hS5L, hQ5eq] at heq
    have hle := arctanR_even_le_arctan 16 (t := (1 / 5 : ℝ)) (by norm_num)
    simpa [heq, show 2 * 16 = 32 by rfl] using hle
  have h5U : Real.arctan (1 / 5 : ℝ) ≤ (S5_U_int : ℝ) / (Q5_nat : ℝ) := by
    have heq := arctanZ_eq_arctanR L5_nat 5 65 (by decide) hL5pos 33 hc5U
    rw [hS5U, hQ5eq] at heq
    have hle := arctan_le_arctanR_odd 16 (t := (1 / 5 : ℝ)) (by norm_num)
    simpa [heq, show 2 * 16 + 1 = 33 by rfl] using hle
  have h239L : (S239_L_int : ℝ) / (Q239_nat : ℝ) ≤ Real.arctan (1 / 239 : ℝ) := by
    have heq := arctanZ_eq_arctanR L239_nat 239 21 (by decide) hL239pos 10 hc239L
    rw [hS239L, hQ239eq] at heq
    have hle := arctanR_even_le_arctan 5 (t := (1 / 239 : ℝ)) (by norm_num)
    simpa [heq, show 2 * 5 = 10 by rfl] using hle
  have h239U : Real.arctan (1 / 239 : ℝ) ≤ (S239_U_int : ℝ) / (Q239_nat : ℝ) := by
    have heq := arctanZ_eq_arctanR L239_nat 239 21 (by decide) hL239pos 11 hc239U
    rw [hS239U, hQ239eq] at heq
    have hle := arctan_le_arctanR_odd 5 (t := (1 / 239 : ℝ)) (by norm_num)
    simpa [heq, show 2 * 5 + 1 = 11 by rfl] using hle
  have hDpos : (0 : ℝ) < (D_nat : ℝ) := by exact_mod_cast (show 0 < D_nat by decide)
  have hQ5pos : (0 : ℝ) < (Q5_nat : ℝ) := by exact_mod_cast (show 0 < Q5_nat by decide)
  have hQ239pos : (0 : ℝ) < (Q239_nat : ℝ) := by exact_mod_cast (show 0 < Q239_nat by decide)
  have hiL : ((PI_L_nat : ℤ) : ℝ) * (Q5_nat : ℝ) * (Q239_nat : ℝ) ≤
      (D_nat : ℝ) * (16 * (S5_L_int : ℝ) * (Q239_nat : ℝ) - 4 * (S239_U_int : ℝ) * (Q5_nat : ℝ)) := by
    exact_mod_cast (show (PI_L_nat : ℤ) * (Q5_nat : ℤ) * (Q239_nat : ℤ) ≤
      (D_nat : ℤ) * (16 * S5_L_int * (Q239_nat : ℤ) - 4 * S239_U_int * (Q5_nat : ℤ)) by decide)
  have hiU : (D_nat : ℝ) * (16 * (S5_U_int : ℝ) * (Q239_nat : ℝ) - 4 * (S239_L_int : ℝ) * (Q5_nat : ℝ)) ≤
      ((PI_U_nat : ℤ) : ℝ) * (Q5_nat : ℝ) * (Q239_nat : ℝ) := by
    exact_mod_cast (show (D_nat : ℤ) * (16 * S5_U_int * (Q239_nat : ℤ) - 4 * S239_L_int * (Q5_nat : ℤ)) ≤
      (PI_U_nat : ℤ) * (Q5_nat : ℤ) * (Q239_nat : ℤ) by decide)
  have hqL : (PI_L_nat : ℝ) / (D_nat : ℝ) ≤ 16 * ((S5_L_int : ℝ) / (Q5_nat : ℝ)) - 4 * ((S239_U_int : ℝ) / (Q239_nat : ℝ)) := by
    have hmul : (PI_L_nat : ℝ) * ((Q5_nat : ℝ) * (Q239_nat : ℝ)) ≤
        (D_nat : ℝ) * (16 * (S5_L_int : ℝ) * (Q239_nat : ℝ) - 4 * (S239_U_int : ℝ) * (Q5_nat : ℝ)) := by
      simpa [mul_assoc] using hiL
    have h1 : (PI_L_nat : ℝ) / (D_nat : ℝ) ≤
        (16 * (S5_L_int : ℝ) * (Q239_nat : ℝ) - 4 * (S239_U_int : ℝ) * (Q5_nat : ℝ)) / ((Q5_nat : ℝ) * (Q239_nat : ℝ)) :=
      (div_le_div_iff₀ hDpos (mul_pos hQ5pos hQ239pos)).mpr (by linarith)
    have h2 : (16 * (S5_L_int : ℝ) * (Q239_nat : ℝ) - 4 * (S239_U_int : ℝ) * (Q5_nat : ℝ)) / ((Q5_nat : ℝ) * (Q239_nat : ℝ)) =
        16 * ((S5_L_int : ℝ) / (Q5_nat : ℝ)) - 4 * ((S239_U_int : ℝ) / (Q239_nat : ℝ)) := by
      field_simp [ne_of_gt hQ5pos, ne_of_gt hQ239pos]
    linarith
  have hqU : 16 * ((S5_U_int : ℝ) / (Q5_nat : ℝ)) - 4 * ((S239_L_int : ℝ) / (Q239_nat : ℝ)) ≤ (PI_U_nat : ℝ) / (D_nat : ℝ) := by
    have hmul : (D_nat : ℝ) * (16 * (S5_U_int : ℝ) * (Q239_nat : ℝ) - 4 * (S239_L_int : ℝ) * (Q5_nat : ℝ)) ≤
        (PI_U_nat : ℝ) * ((Q5_nat : ℝ) * (Q239_nat : ℝ)) := by
      simpa [mul_assoc] using hiU
    have h1 : (16 * (S5_U_int : ℝ) * (Q239_nat : ℝ) - 4 * (S239_L_int : ℝ) * (Q5_nat : ℝ)) / ((Q5_nat : ℝ) * (Q239_nat : ℝ)) ≤
        (PI_U_nat : ℝ) / (D_nat : ℝ) :=
      (div_le_div_iff₀ (mul_pos hQ5pos hQ239pos) hDpos).mpr (by linarith)
    have h2 : (16 * (S5_U_int : ℝ) * (Q239_nat : ℝ) - 4 * (S239_L_int : ℝ) * (Q5_nat : ℝ)) / ((Q5_nat : ℝ) * (Q239_nat : ℝ)) =
        16 * ((S5_U_int : ℝ) / (Q5_nat : ℝ)) - 4 * ((S239_L_int : ℝ) / (Q239_nat : ℝ)) := by
      field_simp [ne_of_gt hQ5pos, ne_of_gt hQ239pos]
    linarith
  rw [machin_pi]
  constructor <;> linarith

private lemma sqrt163_bounds : (S_L_nat : ℝ) / (D_nat : ℝ) ≤ Real.sqrt 163 ∧ Real.sqrt 163 ≤ (S_U_nat : ℝ) / (D_nat : ℝ) := by
  have hDpos : (0 : ℝ) < (D_nat : ℝ) := by exact_mod_cast (show 0 < D_nat by decide)
  have hL2 : (S_L_nat : ℝ) * (S_L_nat : ℝ) ≤ 163 * ((D_nat : ℝ) * (D_nat : ℝ)) := by
    exact_mod_cast (show S_L_nat * S_L_nat ≤ 163 * (D_nat * D_nat) by decide)
  have hU2 : 163 * ((D_nat : ℝ) * (D_nat : ℝ)) ≤ (S_U_nat : ℝ) * (S_U_nat : ℝ) := by
    exact_mod_cast (show 163 * (D_nat * D_nat) ≤ S_U_nat * S_U_nat by decide)
  have hs0 : (0 : ℝ) ≤ Real.sqrt 163 := Real.sqrt_nonneg 163
  have hsq : Real.sqrt 163 ^ 2 = 163 := Real.sq_sqrt (by norm_num)
  have hLsq : ((S_L_nat : ℝ) / (D_nat : ℝ)) ^ 2 ≤ 163 := by
    rw [div_pow, div_le_iff₀ (pow_pos hDpos 2)]
    simpa [sq] using hL2
  have hUsq : 163 ≤ ((S_U_nat : ℝ) / (D_nat : ℝ)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos hDpos 2)]
    simpa [sq] using hU2
  have hSL0 : (0 : ℝ) ≤ (S_L_nat : ℝ) / (D_nat : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)
  have hSU0 : (0 : ℝ) ≤ (S_U_nat : ℝ) / (D_nat : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)
  constructor <;> nlinarith

private lemma y_bounds :
    (Y_L_nat : ℝ) / (D_nat : ℝ) ≤ Real.pi * Real.sqrt 163 / 65536 ∧
    Real.pi * Real.sqrt 163 / 65536 ≤ (Y_U_nat : ℝ) / (D_nat : ℝ) := by
  have hDpos : (0 : ℝ) < (D_nat : ℝ) := by exact_mod_cast (show 0 < D_nat by decide)
  obtain ⟨hpL, hpU⟩ := pi_bounds
  obtain ⟨hsL, hsU⟩ := sqrt163_bounds
  have hp0 : (0 : ℝ) ≤ (PI_L_nat : ℝ) / (D_nat : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)
  have hs0 : (0 : ℝ) ≤ (S_L_nat : ℝ) / (D_nat : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)
  have hprodL : ((PI_L_nat : ℝ) / (D_nat : ℝ)) * ((S_L_nat : ℝ) / (D_nat : ℝ)) ≤ Real.pi * Real.sqrt 163 :=
    mul_le_mul hpL hsL hs0 (le_trans hp0 hpL)
  have hprodU : Real.pi * Real.sqrt 163 ≤ ((PI_U_nat : ℝ) / (D_nat : ℝ)) * ((S_U_nat : ℝ) / (D_nat : ℝ)) :=
    mul_le_mul hpU hsU (Real.sqrt_nonneg 163) (le_trans (le_trans hp0 hpL) hpU)
  have hiL : (Y_L_nat : ℝ) * (65536 : ℝ) * (D_nat : ℝ) ≤ (PI_L_nat : ℝ) * (S_L_nat : ℝ) := by
    exact_mod_cast (show Y_L_nat * 65536 * D_nat ≤ PI_L_nat * S_L_nat by decide)
  have hiU : (PI_U_nat : ℝ) * (S_U_nat : ℝ) ≤ (Y_U_nat : ℝ) * (65536 : ℝ) * (D_nat : ℝ) := by
    exact_mod_cast (show PI_U_nat * S_U_nat ≤ Y_U_nat * 65536 * D_nat by decide)
  have hqL : (Y_L_nat : ℝ) / (D_nat : ℝ) ≤ ((PI_L_nat : ℝ) / (D_nat : ℝ)) * ((S_L_nat : ℝ) / (D_nat : ℝ)) / 65536 := by
    rw [← mul_div_mul_comm, div_div, div_le_div_iff₀ hDpos (mul_pos (mul_pos hDpos hDpos) (by norm_num))]
    nlinarith
  have hqU : ((PI_U_nat : ℝ) / (D_nat : ℝ)) * ((S_U_nat : ℝ) / (D_nat : ℝ)) / 65536 ≤ (Y_U_nat : ℝ) / (D_nat : ℝ) := by
    rw [← mul_div_mul_comm, div_div, div_le_div_iff₀ (mul_pos (mul_pos hDpos hDpos) (by norm_num)) hDpos]
    nlinarith
  constructor <;> linarith

private lemma exp_y_bounds :
    (AN0 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ∧
    Real.exp (Real.pi * Real.sqrt 163 / 65536) ≤ (BN0 : ℝ) / (D_nat : ℝ) := by
  have hDpos : (0 : ℝ) < (D_nat : ℝ) := by exact_mod_cast (show 0 < D_nat by decide)
  set y : ℝ := Real.pi * Real.sqrt 163 / 65536
  obtain ⟨hyL, hyU⟩ := y_bounds
  have hy0 : 0 ≤ y := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)) hyL
  have hyh : y ≤ 1 / 2 := by
    have h2 : (2 : ℝ) * (Y_U_nat : ℝ) ≤ (D_nat : ℝ) := by
      exact_mod_cast (show 2 * Y_U_nat ≤ D_nat by decide)
    have h3 : (Y_U_nat : ℝ) / (D_nat : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hDpos (by norm_num)]; linarith
    exact le_trans hyU h3
  have htL0 : (TL0 : ℝ) / (D_nat : ℝ) ≤ y ^ 0 / ((0 : ℕ).factorial : ℝ) := by
    have : TL0 = D_nat := rfl
    rw [this, div_self (ne_of_gt hDpos)]; simp
  have htU0 : y ^ 0 / ((0 : ℕ).factorial : ℝ) ≤ (TU0 : ℝ) / (D_nat : ℝ) := by
    have : TU0 = D_nat := rfl
    rw [this, div_self (ne_of_gt hDpos)]; simp

  have htL1 : (TL1 : ℝ) / (D_nat : ℝ) ≤ y ^ 1 / ((1 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 0]
    have hs : (TL1 : ℝ) * ((0 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL0 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL1 * (0 + 1) * D_nat ≤ TL0 * Y_L_nat by decide)
    exact term_step_L hDpos htL0 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU1 : y ^ 1 / ((1 : ℕ).factorial : ℝ) ≤ (TU1 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 0]
    have hs : (TU0 : ℝ) * (Y_U_nat : ℝ) ≤ (TU1 : ℝ) * ((0 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU0 * Y_U_nat ≤ TU1 * (0 + 1) * D_nat by decide)
    exact term_step_U hDpos htU0 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL2 : (TL2 : ℝ) / (D_nat : ℝ) ≤ y ^ 2 / ((2 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 1]
    have hs : (TL2 : ℝ) * ((1 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL1 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL2 * (1 + 1) * D_nat ≤ TL1 * Y_L_nat by decide)
    exact term_step_L hDpos htL1 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU2 : y ^ 2 / ((2 : ℕ).factorial : ℝ) ≤ (TU2 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 1]
    have hs : (TU1 : ℝ) * (Y_U_nat : ℝ) ≤ (TU2 : ℝ) * ((1 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU1 * Y_U_nat ≤ TU2 * (1 + 1) * D_nat by decide)
    exact term_step_U hDpos htU1 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL3 : (TL3 : ℝ) / (D_nat : ℝ) ≤ y ^ 3 / ((3 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 2]
    have hs : (TL3 : ℝ) * ((2 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL2 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL3 * (2 + 1) * D_nat ≤ TL2 * Y_L_nat by decide)
    exact term_step_L hDpos htL2 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU3 : y ^ 3 / ((3 : ℕ).factorial : ℝ) ≤ (TU3 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 2]
    have hs : (TU2 : ℝ) * (Y_U_nat : ℝ) ≤ (TU3 : ℝ) * ((2 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU2 * Y_U_nat ≤ TU3 * (2 + 1) * D_nat by decide)
    exact term_step_U hDpos htU2 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL4 : (TL4 : ℝ) / (D_nat : ℝ) ≤ y ^ 4 / ((4 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 3]
    have hs : (TL4 : ℝ) * ((3 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL3 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL4 * (3 + 1) * D_nat ≤ TL3 * Y_L_nat by decide)
    exact term_step_L hDpos htL3 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU4 : y ^ 4 / ((4 : ℕ).factorial : ℝ) ≤ (TU4 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 3]
    have hs : (TU3 : ℝ) * (Y_U_nat : ℝ) ≤ (TU4 : ℝ) * ((3 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU3 * Y_U_nat ≤ TU4 * (3 + 1) * D_nat by decide)
    exact term_step_U hDpos htU3 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL5 : (TL5 : ℝ) / (D_nat : ℝ) ≤ y ^ 5 / ((5 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 4]
    have hs : (TL5 : ℝ) * ((4 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL4 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL5 * (4 + 1) * D_nat ≤ TL4 * Y_L_nat by decide)
    exact term_step_L hDpos htL4 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU5 : y ^ 5 / ((5 : ℕ).factorial : ℝ) ≤ (TU5 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 4]
    have hs : (TU4 : ℝ) * (Y_U_nat : ℝ) ≤ (TU5 : ℝ) * ((4 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU4 * Y_U_nat ≤ TU5 * (4 + 1) * D_nat by decide)
    exact term_step_U hDpos htU4 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL6 : (TL6 : ℝ) / (D_nat : ℝ) ≤ y ^ 6 / ((6 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 5]
    have hs : (TL6 : ℝ) * ((5 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL5 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL6 * (5 + 1) * D_nat ≤ TL5 * Y_L_nat by decide)
    exact term_step_L hDpos htL5 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU6 : y ^ 6 / ((6 : ℕ).factorial : ℝ) ≤ (TU6 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 5]
    have hs : (TU5 : ℝ) * (Y_U_nat : ℝ) ≤ (TU6 : ℝ) * ((5 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU5 * Y_U_nat ≤ TU6 * (5 + 1) * D_nat by decide)
    exact term_step_U hDpos htU5 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL7 : (TL7 : ℝ) / (D_nat : ℝ) ≤ y ^ 7 / ((7 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 6]
    have hs : (TL7 : ℝ) * ((6 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL6 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL7 * (6 + 1) * D_nat ≤ TL6 * Y_L_nat by decide)
    exact term_step_L hDpos htL6 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU7 : y ^ 7 / ((7 : ℕ).factorial : ℝ) ≤ (TU7 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 6]
    have hs : (TU6 : ℝ) * (Y_U_nat : ℝ) ≤ (TU7 : ℝ) * ((6 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU6 * Y_U_nat ≤ TU7 * (6 + 1) * D_nat by decide)
    exact term_step_U hDpos htU6 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL8 : (TL8 : ℝ) / (D_nat : ℝ) ≤ y ^ 8 / ((8 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 7]
    have hs : (TL8 : ℝ) * ((7 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL7 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL8 * (7 + 1) * D_nat ≤ TL7 * Y_L_nat by decide)
    exact term_step_L hDpos htL7 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU8 : y ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ (TU8 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 7]
    have hs : (TU7 : ℝ) * (Y_U_nat : ℝ) ≤ (TU8 : ℝ) * ((7 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU7 * Y_U_nat ≤ TU8 * (7 + 1) * D_nat by decide)
    exact term_step_U hDpos htU7 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL9 : (TL9 : ℝ) / (D_nat : ℝ) ≤ y ^ 9 / ((9 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 8]
    have hs : (TL9 : ℝ) * ((8 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL8 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL9 * (8 + 1) * D_nat ≤ TL8 * Y_L_nat by decide)
    exact term_step_L hDpos htL8 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU9 : y ^ 9 / ((9 : ℕ).factorial : ℝ) ≤ (TU9 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 8]
    have hs : (TU8 : ℝ) * (Y_U_nat : ℝ) ≤ (TU9 : ℝ) * ((8 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU8 * Y_U_nat ≤ TU9 * (8 + 1) * D_nat by decide)
    exact term_step_U hDpos htU8 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL10 : (TL10 : ℝ) / (D_nat : ℝ) ≤ y ^ 10 / ((10 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 9]
    have hs : (TL10 : ℝ) * ((9 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL9 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL10 * (9 + 1) * D_nat ≤ TL9 * Y_L_nat by decide)
    exact term_step_L hDpos htL9 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU10 : y ^ 10 / ((10 : ℕ).factorial : ℝ) ≤ (TU10 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 9]
    have hs : (TU9 : ℝ) * (Y_U_nat : ℝ) ≤ (TU10 : ℝ) * ((9 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU9 * Y_U_nat ≤ TU10 * (9 + 1) * D_nat by decide)
    exact term_step_U hDpos htU9 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL11 : (TL11 : ℝ) / (D_nat : ℝ) ≤ y ^ 11 / ((11 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 10]
    have hs : (TL11 : ℝ) * ((10 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL10 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL11 * (10 + 1) * D_nat ≤ TL10 * Y_L_nat by decide)
    exact term_step_L hDpos htL10 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU11 : y ^ 11 / ((11 : ℕ).factorial : ℝ) ≤ (TU11 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 10]
    have hs : (TU10 : ℝ) * (Y_U_nat : ℝ) ≤ (TU11 : ℝ) * ((10 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU10 * Y_U_nat ≤ TU11 * (10 + 1) * D_nat by decide)
    exact term_step_U hDpos htU10 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL12 : (TL12 : ℝ) / (D_nat : ℝ) ≤ y ^ 12 / ((12 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 11]
    have hs : (TL12 : ℝ) * ((11 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL11 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL12 * (11 + 1) * D_nat ≤ TL11 * Y_L_nat by decide)
    exact term_step_L hDpos htL11 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU12 : y ^ 12 / ((12 : ℕ).factorial : ℝ) ≤ (TU12 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 11]
    have hs : (TU11 : ℝ) * (Y_U_nat : ℝ) ≤ (TU12 : ℝ) * ((11 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU11 * Y_U_nat ≤ TU12 * (11 + 1) * D_nat by decide)
    exact term_step_U hDpos htU11 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have htL13 : (TL13 : ℝ) / (D_nat : ℝ) ≤ y ^ 13 / ((13 : ℕ).factorial : ℝ) := by
    rw [pow_div_fac_succ y 12]
    have hs : (TL13 : ℝ) * ((12 + 1 : ℕ) : ℝ) * (D_nat : ℝ) ≤ (TL12 : ℝ) * (Y_L_nat : ℝ) := by
      exact_mod_cast (show TL13 * (12 + 1) * D_nat ≤ TL12 * Y_L_nat by decide)
    exact term_step_L hDpos htL12 hyL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs
  have htU13 : y ^ 13 / ((13 : ℕ).factorial : ℝ) ≤ (TU13 : ℝ) / (D_nat : ℝ) := by
    rw [pow_div_fac_succ y 12]
    have hs : (TU12 : ℝ) * (Y_U_nat : ℝ) ≤ (TU13 : ℝ) * ((12 + 1 : ℕ) : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show TU12 * Y_U_nat ≤ TU13 * (12 + 1) * D_nat by decide)
    exact term_step_U hDpos htU12 hyU (div_nonneg (pow_nonneg hy0 _) (Nat.cast_nonneg _)) hy0 hs
  have hAN0 : AN0 = TL0 + TL1 + TL2 + TL3 + TL4 + TL5 + TL6 + TL7 + TL8 + TL9 + TL10 + TL11 + TL12 := by decide
  have hBN0 : BN0 = TU0 + TU1 + TU2 + TU3 + TU4 + TU5 + TU6 + TU7 + TU8 + TU9 + TU10 + TU11 + TU12 + 2 * TU13 := by decide
  have hsumL : (AN0 : ℝ) / (D_nat : ℝ) ≤ expR y 13 := by
    have hcast : (AN0 : ℝ) / (D_nat : ℝ) = (TL0 : ℝ) / (D_nat : ℝ) + (TL1 : ℝ) / (D_nat : ℝ) + (TL2 : ℝ) / (D_nat : ℝ) + (TL3 : ℝ) / (D_nat : ℝ) + (TL4 : ℝ) / (D_nat : ℝ) + (TL5 : ℝ) / (D_nat : ℝ) + (TL6 : ℝ) / (D_nat : ℝ) + (TL7 : ℝ) / (D_nat : ℝ) + (TL8 : ℝ) / (D_nat : ℝ) + (TL9 : ℝ) / (D_nat : ℝ) + (TL10 : ℝ) / (D_nat : ℝ) + (TL11 : ℝ) / (D_nat : ℝ) + (TL12 : ℝ) / (D_nat : ℝ) := by
      rw [hAN0]; push_cast; ring
    rw [hcast]
    simp only [expR, zero_add]
    linarith
  have hsumU : expR y 13 + 2 * y ^ 13 / ((13 : ℕ).factorial : ℝ) ≤ (BN0 : ℝ) / (D_nat : ℝ) := by
    have hcast : (BN0 : ℝ) / (D_nat : ℝ) = (TU0 : ℝ) / (D_nat : ℝ) + (TU1 : ℝ) / (D_nat : ℝ) + (TU2 : ℝ) / (D_nat : ℝ) + (TU3 : ℝ) / (D_nat : ℝ) + (TU4 : ℝ) / (D_nat : ℝ) + (TU5 : ℝ) / (D_nat : ℝ) + (TU6 : ℝ) / (D_nat : ℝ) + (TU7 : ℝ) / (D_nat : ℝ) + (TU8 : ℝ) / (D_nat : ℝ) + (TU9 : ℝ) / (D_nat : ℝ) + (TU10 : ℝ) / (D_nat : ℝ) + (TU11 : ℝ) / (D_nat : ℝ) + (TU12 : ℝ) / (D_nat : ℝ) + 2 * ((TU13 : ℝ) / (D_nat : ℝ)) := by
      rw [hBN0]; push_cast; ring
    rw [hcast]
    simp only [expR, zero_add]
    have hrem : 2 * y ^ 13 / ((13 : ℕ).factorial : ℝ) ≤ 2 * ((TU13 : ℝ) / (D_nat : ℝ)) := by
      rw [mul_div_assoc]; linarith
    linarith
  exact ⟨le_trans hsumL (expR_le_exp 13 hy0), le_trans (exp_le_expR_add 13 hy0 hyh) hsumU⟩

private lemma exp_full_bounds :
    (AN16 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163) ∧
    Real.exp (Real.pi * Real.sqrt 163) ≤ (BN16 : ℝ) / (D_nat : ℝ) := by
  have hDpos : (0 : ℝ) < (D_nat : ℝ) := by exact_mod_cast (show 0 < D_nat by decide)
  have h0 := exp_y_bounds

  have h1 : (AN1 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 2 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 2 ≤ (BN1 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN1 : ℝ) * (D_nat : ℝ) ≤ (AN0 : ℝ) * (AN0 : ℝ) := by
      exact_mod_cast (show AN1 * D_nat ≤ AN0 * AN0 by decide)
    have hb' : (BN0 : ℝ) * (BN0 : ℝ) ≤ (BN1 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN0 * BN0 ≤ BN1 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h0.1 h0.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536)) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 2 by ring] at hs
  have h2 : (AN2 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 4 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 4 ≤ (BN2 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN2 : ℝ) * (D_nat : ℝ) ≤ (AN1 : ℝ) * (AN1 : ℝ) := by
      exact_mod_cast (show AN2 * D_nat ≤ AN1 * AN1 by decide)
    have hb' : (BN1 : ℝ) * (BN1 : ℝ) ≤ (BN2 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN1 * BN1 ≤ BN2 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h1.1 h1.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 2) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 4 by ring] at hs
  have h3 : (AN3 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 8 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 8 ≤ (BN3 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN3 : ℝ) * (D_nat : ℝ) ≤ (AN2 : ℝ) * (AN2 : ℝ) := by
      exact_mod_cast (show AN3 * D_nat ≤ AN2 * AN2 by decide)
    have hb' : (BN2 : ℝ) * (BN2 : ℝ) ≤ (BN3 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN2 * BN2 ≤ BN3 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h2.1 h2.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 4) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 8 by ring] at hs
  have h4 : (AN4 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 16 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 16 ≤ (BN4 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN4 : ℝ) * (D_nat : ℝ) ≤ (AN3 : ℝ) * (AN3 : ℝ) := by
      exact_mod_cast (show AN4 * D_nat ≤ AN3 * AN3 by decide)
    have hb' : (BN3 : ℝ) * (BN3 : ℝ) ≤ (BN4 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN3 * BN3 ≤ BN4 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h3.1 h3.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 8) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 16 by ring] at hs
  have h5 : (AN5 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 32 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 32 ≤ (BN5 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN5 : ℝ) * (D_nat : ℝ) ≤ (AN4 : ℝ) * (AN4 : ℝ) := by
      exact_mod_cast (show AN5 * D_nat ≤ AN4 * AN4 by decide)
    have hb' : (BN4 : ℝ) * (BN4 : ℝ) ≤ (BN5 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN4 * BN4 ≤ BN5 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h4.1 h4.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 16) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 32 by ring] at hs
  have h6 : (AN6 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 64 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 64 ≤ (BN6 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN6 : ℝ) * (D_nat : ℝ) ≤ (AN5 : ℝ) * (AN5 : ℝ) := by
      exact_mod_cast (show AN6 * D_nat ≤ AN5 * AN5 by decide)
    have hb' : (BN5 : ℝ) * (BN5 : ℝ) ≤ (BN6 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN5 * BN5 ≤ BN6 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h5.1 h5.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 32) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 64 by ring] at hs
  have h7 : (AN7 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 128 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 128 ≤ (BN7 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN7 : ℝ) * (D_nat : ℝ) ≤ (AN6 : ℝ) * (AN6 : ℝ) := by
      exact_mod_cast (show AN7 * D_nat ≤ AN6 * AN6 by decide)
    have hb' : (BN6 : ℝ) * (BN6 : ℝ) ≤ (BN7 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN6 * BN6 ≤ BN7 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h6.1 h6.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 64) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 128 by ring] at hs
  have h8 : (AN8 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 256 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 256 ≤ (BN8 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN8 : ℝ) * (D_nat : ℝ) ≤ (AN7 : ℝ) * (AN7 : ℝ) := by
      exact_mod_cast (show AN8 * D_nat ≤ AN7 * AN7 by decide)
    have hb' : (BN7 : ℝ) * (BN7 : ℝ) ≤ (BN8 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN7 * BN7 ≤ BN8 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h7.1 h7.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 128) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 256 by ring] at hs
  have h9 : (AN9 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 512 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 512 ≤ (BN9 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN9 : ℝ) * (D_nat : ℝ) ≤ (AN8 : ℝ) * (AN8 : ℝ) := by
      exact_mod_cast (show AN9 * D_nat ≤ AN8 * AN8 by decide)
    have hb' : (BN8 : ℝ) * (BN8 : ℝ) ≤ (BN9 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN8 * BN8 ≤ BN9 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h8.1 h8.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 256) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 512 by ring] at hs
  have h10 : (AN10 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 1024 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 1024 ≤ (BN10 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN10 : ℝ) * (D_nat : ℝ) ≤ (AN9 : ℝ) * (AN9 : ℝ) := by
      exact_mod_cast (show AN10 * D_nat ≤ AN9 * AN9 by decide)
    have hb' : (BN9 : ℝ) * (BN9 : ℝ) ≤ (BN10 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN9 * BN9 ≤ BN10 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h9.1 h9.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 512) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 1024 by ring] at hs
  have h11 : (AN11 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 2048 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 2048 ≤ (BN11 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN11 : ℝ) * (D_nat : ℝ) ≤ (AN10 : ℝ) * (AN10 : ℝ) := by
      exact_mod_cast (show AN11 * D_nat ≤ AN10 * AN10 by decide)
    have hb' : (BN10 : ℝ) * (BN10 : ℝ) ≤ (BN11 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN10 * BN10 ≤ BN11 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h10.1 h10.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 1024) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 2048 by ring] at hs
  have h12 : (AN12 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 4096 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 4096 ≤ (BN12 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN12 : ℝ) * (D_nat : ℝ) ≤ (AN11 : ℝ) * (AN11 : ℝ) := by
      exact_mod_cast (show AN12 * D_nat ≤ AN11 * AN11 by decide)
    have hb' : (BN11 : ℝ) * (BN11 : ℝ) ≤ (BN12 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN11 * BN11 ≤ BN12 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h11.1 h11.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 2048) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 4096 by ring] at hs
  have h13 : (AN13 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 8192 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 8192 ≤ (BN13 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN13 : ℝ) * (D_nat : ℝ) ≤ (AN12 : ℝ) * (AN12 : ℝ) := by
      exact_mod_cast (show AN13 * D_nat ≤ AN12 * AN12 by decide)
    have hb' : (BN12 : ℝ) * (BN12 : ℝ) ≤ (BN13 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN12 * BN12 ≤ BN13 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h12.1 h12.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 4096) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 8192 by ring] at hs
  have h14 : (AN14 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 16384 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 16384 ≤ (BN14 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN14 : ℝ) * (D_nat : ℝ) ≤ (AN13 : ℝ) * (AN13 : ℝ) := by
      exact_mod_cast (show AN14 * D_nat ≤ AN13 * AN13 by decide)
    have hb' : (BN13 : ℝ) * (BN13 : ℝ) ≤ (BN14 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN13 * BN13 ≤ BN14 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h13.1 h13.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 8192) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 16384 by ring] at hs
  have h15 : (AN15 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 32768 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 32768 ≤ (BN15 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN15 : ℝ) * (D_nat : ℝ) ≤ (AN14 : ℝ) * (AN14 : ℝ) := by
      exact_mod_cast (show AN15 * D_nat ≤ AN14 * AN14 by decide)
    have hb' : (BN14 : ℝ) * (BN14 : ℝ) ≤ (BN15 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN14 * BN14 ≤ BN15 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h14.1 h14.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 16384) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 32768 by ring] at hs
  have h16 : (AN16 : ℝ) / (D_nat : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 65536 ∧ Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 65536 ≤ (BN16 : ℝ) / (D_nat : ℝ) := by
    have ha' : (AN16 : ℝ) * (D_nat : ℝ) ≤ (AN15 : ℝ) * (AN15 : ℝ) := by
      exact_mod_cast (show AN16 * D_nat ≤ AN15 * AN15 by decide)
    have hb' : (BN15 : ℝ) * (BN15 : ℝ) ≤ (BN16 : ℝ) * (D_nat : ℝ) := by
      exact_mod_cast (show BN15 * BN15 ≤ BN16 * D_nat by decide)
    have hs := sq_step_D hDpos (Nat.cast_nonneg _) h15.1 h15.2 ha' hb'
    rwa [show (Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 32768) ^ 2 = Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 65536 by ring] at hs
  have hexp : Real.exp (Real.pi * Real.sqrt 163 / 65536) ^ 65536 = Real.exp (Real.pi * Real.sqrt 163) := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rwa [hexp] at h16

end OMA.Proof_mse_3325995_R2_H2

theorem OMA.solution : OMA.R_mse_3325995_R2.H2 := by
  unfold OMA.R_mse_3325995_R2.H2 OMA.S_mse_3325995.distToInt
  obtain ⟨hL, hU⟩ := OMA.Proof_mse_3325995_R2_H2.exp_full_bounds
  have hDpos : (0 : ℝ) < (OMA.Proof_mse_3325995_R2_H2.D_nat : ℝ) := by
    exact_mod_cast (show 0 < OMA.Proof_mse_3325995_R2_H2.D_nat by decide)
  have ha_nat : (4 * 262537412640768744 - 1) * OMA.Proof_mse_3325995_R2_H2.D_nat < 4 * OMA.Proof_mse_3325995_R2_H2.AN16 := by decide
  have hb_nat : OMA.Proof_mse_3325995_R2_H2.BN16 * 10 ^ 16 < (262537412640768744 * 10 ^ 16 - 7499) * OMA.Proof_mse_3325995_R2_H2.D_nat := by decide
  have ha_R : ((4 * 262537412640768744 - 1 : ℕ) : ℝ) * (OMA.Proof_mse_3325995_R2_H2.D_nat : ℝ) < 4 * (OMA.Proof_mse_3325995_R2_H2.AN16 : ℝ) := by
    exact_mod_cast ha_nat
  have hb_R : (OMA.Proof_mse_3325995_R2_H2.BN16 : ℝ) * (10 ^ 16 : ℝ) < ((262537412640768744 * 10 ^ 16 - 7499 : ℕ) : ℝ) * (OMA.Proof_mse_3325995_R2_H2.D_nat : ℝ) := by
    exact_mod_cast hb_nat
  have ha' : (262537412640768744 : ℝ) - 1 / 4 < (OMA.Proof_mse_3325995_R2_H2.AN16 : ℝ) / (OMA.Proof_mse_3325995_R2_H2.D_nat : ℝ) := by
    rw [lt_div_iff₀ hDpos]
    have hsub : ((4 * 262537412640768744 - 1 : ℕ) : ℝ) = 4 * (262537412640768744 : ℝ) - 1 := by norm_num
    rw [hsub] at ha_R
    linarith
  have hb' : (OMA.Proof_mse_3325995_R2_H2.BN16 : ℝ) / (OMA.Proof_mse_3325995_R2_H2.D_nat : ℝ) < (262537412640768744 : ℝ) - (7499 : ℝ) / 10 ^ 16 := by
    rw [div_lt_iff₀ hDpos]
    have hsub : ((262537412640768744 * 10 ^ 16 - 7499 : ℕ) : ℝ) = (262537412640768744 : ℝ) * 10 ^ 16 - 7499 := by norm_num
    rw [hsub] at hb_R
    linarith
  have hround : round (Real.exp (Real.pi * Real.sqrt 163)) = (262537412640768744 : ℤ) := by
    rw [round_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hround]
  push_cast
  rw [abs_of_neg (by linarith)]
  linarith
