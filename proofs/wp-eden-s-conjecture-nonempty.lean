import OMAStatements.S_wp_eden_s_conjecture_nonempty

-- Problem: Eden's conjecture for nonempty global attractors
-- Upstream: statements/wp-eden-s-conjecture-nonempty.lean (declaration OMA.S_wp_eden_s_conjecture_nonempty.main)
-- Credit: @heitorefernandes

/-! A counterexample on `ℝ⁴ = ℂ²`, with a polynomial vector field. Each of the two blocks is
`w' = i θ w - (s - 1)(s - 2) w / 2`, `s = |w|²`, with `θ = 1` and `θ = √2`. Then `v = s - 1` solves
`v' = v - v³`, so the flow is explicit, and the global attractor is `{|w₁|² ≤ 2, |w₂|² ≤ 2}`.

* `√2` is irrational, so a stationary or periodic point has `w₁ = 0` or `w₂ = 0`, and its nonzero block
  lies on `s = 1` or `s = 2`. The zero block contracts area by `e^(-2t)` and the other one expands it by
  at most `e^t`. So the flow contracts volume there and the local Lyapunov dimension is at most `15/4`.
* On the torus `|w₁| = |w₂| = 1`, where the motion is quasi-periodic, no direction is contracted and the
  local Lyapunov dimension is `4`.

So no periodic orbit attains the supremum, stable or not. M. Colbrook (Zenodo 22883032, 2026) gave an
earlier counterexample, a dissipative one on `ℝ⁵`; the one here is different and was found separately. -/

open Filter Topology
open scoped ContDiff

namespace Eden
open Real

noncomputable def R (t s : ℝ) : ℝ := 1 + (s - 1) ^ 2 * (exp t ^ 2 - 1)
noncomputable def G (t s : ℝ) : ℝ := 1 + (s - 1) * exp t / √(R t s)

lemma one_le_exp2 {t : ℝ} (ht : 0 ≤ t) : 1 ≤ exp t ^ 2 := one_le_pow₀ (one_le_exp ht)

lemma R_ge {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : 1 ≤ R t s := by
  have := one_le_exp2 ht
  unfold R; nlinarith [sq_nonneg (s - 1)]

lemma R_pos {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : 0 < R t s := by linarith [R_ge ht s]

/-- For `0 ≤ s ≤ 2` the radicand is positive at all times, negative ones included. -/
lemma R_pos' {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) (t : ℝ) : 0 < R t s := by
  have h : (s - 1) ^ 2 ≤ 1 := by nlinarith
  have h' : 0 < exp t ^ 2 := by positivity
  have e : R t s = (1 - (s - 1) ^ 2) + (s - 1) ^ 2 * exp t ^ 2 := by unfold R; ring
  rw [e]
  rcases h.lt_or_eq with h | h
  · have := mul_nonneg (sq_nonneg (s - 1)) h'.le; linarith
  · rw [h]; linarith

lemma G_zero (t : ℝ) : G t 0 = 0 := by
  have : R t 0 = exp t ^ 2 := by unfold R; ring
  rw [G, this, sqrt_sq (exp_pos t).le]
  field_simp; ring

lemma G_one (t : ℝ) : G t 1 = 1 := by simp [G]

lemma G_two (t : ℝ) : G t 2 = 2 := by
  have : R t 2 = exp t ^ 2 := by unfold R; ring
  rw [G, this, sqrt_sq (exp_pos t).le]
  field_simp; ring

/-- Square of the centred value. -/
lemma G_sq {t s : ℝ} (h : 0 < R t s) : (G t s - 1) ^ 2 * R t s = (s - 1) ^ 2 * exp t ^ 2 := by
  have h1 : √(R t s) ^ 2 = R t s := sq_sqrt h.le
  have h2 : √(R t s) ≠ 0 := (sqrt_pos.2 h).ne'
  rw [G, add_sub_cancel_left, div_pow, h1]
  field_simp

lemma G_mem {t s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) : 0 ≤ G t s ∧ G t s ≤ 2 := by
  have h := R_pos' h0 h2 t
  have e := G_sq h
  have h1 : (s - 1) ^ 2 ≤ 1 := by nlinarith
  have : (G t s - 1) ^ 2 ≤ 1 := by
    by_contra hc
    push Not at hc
    have : R t s < (G t s - 1) ^ 2 * R t s := by nlinarith
    unfold R at *
    nlinarith
  constructor <;> nlinarith

lemma G_pos {t s : ℝ} (ht : 0 ≤ t) (h0 : 0 < s) : 0 < G t s := by
  have h := R_pos ht s
  have hq := sqrt_pos.2 h
  rcases le_or_gt 1 s with h1 | h1
  · have : 0 ≤ (s - 1) * exp t / √(R t s) := by have := sub_nonneg.2 h1; positivity
    unfold G; linarith
  · have : (1 - s) * exp t < √(R t s) := by
      apply lt_sqrt_of_sq_lt
      unfold R; nlinarith [exp_pos t]
    unfold G
    rw [← sub_pos] at this
    have e : 1 + (s - 1) * exp t / √(R t s) = (√(R t s) - (1 - s) * exp t) / √(R t s) := by
      field_simp; ring
    rw [e]; positivity

lemma G_fix {t s : ℝ} (ht : 0 < t) (h : G t s = s) : s = 0 ∨ s = 1 ∨ s = 2 := by
  have e := G_sq (R_pos ht.le s)
  have : 1 < exp t ^ 2 := one_lt_pow₀ (one_lt_exp_iff.2 ht) two_ne_zero
  rw [h] at e
  unfold R at e
  have : (s - 1) ^ 2 * ((s - 1) ^ 2 - 1) * (exp t ^ 2 - 1) = 0 := by linarith
  have h3 : exp t ^ 2 - 1 ≠ 0 := by linarith
  have : (s - 1) ^ 2 * (s * (s - 2)) = 0 := by
    have := (mul_eq_zero.1 this).resolve_right h3
    linarith [this]
  rcases mul_eq_zero.1 this with h | h
  · right; left; have := pow_eq_zero_iff two_ne_zero |>.1 h; linarith
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · right; right; linarith

lemma G_dt {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    HasDerivAt (fun t => G t s) (-(G t s * (G t s - 1) * (G t s - 2))) t := by
  have h := R_pos ht s
  have hq := (sqrt_pos.2 h).ne'
  have h1 : √(R t s) ^ 2 = R t s := sq_sqrt h.le
  have dR : HasDerivAt (fun t => R t s) ((s - 1) ^ 2 * (2 * exp t * exp t)) t := by
    have := (((Real.hasDerivAt_exp t).pow 2).sub_const 1).const_mul ((s - 1) ^ 2) |>.const_add 1
    convert! this using 1; ring
  have := (((Real.hasDerivAt_exp t).const_mul (s - 1)).div (dR.sqrt h.ne') hq).const_add 1
  convert! this using 1
  unfold G
  field_simp
  ring

lemma G_ds {t : ℝ} {s : ℝ} (h : 0 < R t s) : HasDerivAt (G t) (exp t / √(R t s) ^ 3) s := by
  have hq := (sqrt_pos.2 h).ne'
  have h2 : √(R t s) ^ 2 = 1 + (s - 1) ^ 2 * (exp t ^ 2 - 1) := sq_sqrt h.le
  have dR : HasDerivAt (R t) (2 * (s - 1) * (exp t ^ 2 - 1)) s := by
    have := ((((hasDerivAt_id s).sub_const 1).pow 2).mul_const (exp t ^ 2 - 1)).const_add 1
    convert! this using 1; simp
  have := ((((hasDerivAt_id s).sub_const 1).mul_const (exp t)).div (dR.sqrt h.ne') hq).const_add 1
  convert! this using 1
  simp only [id]
  field_simp
  linear_combination -h2

noncomputable def mu (t s : ℝ) : ℝ := √(G t s / s)

noncomputable def g (θ t : ℝ) (z : ℂ) : ℂ :=
  (mu t (Complex.normSq z) : ℂ) * (Complex.exp ((θ * t : ℝ) * Complex.I) * z)

noncomputable def f (θ : ℝ) (z : ℂ) : ℂ :=
  (-((Complex.normSq z - 1) * (Complex.normSq z - 2) / 2 : ℝ) + θ * Complex.I) * z

lemma normSq_cis (x : ℝ) : Complex.normSq (Complex.exp (x * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num

lemma g_zero_right (θ t : ℝ) : g θ t 0 = 0 := by simp [g]

lemma normSq_g {θ t : ℝ} {z : ℂ} (h : 0 ≤ G t (Complex.normSq z)) :
    Complex.normSq (g θ t z) = G t (Complex.normSq z) := by
  by_cases hz : z = 0
  · subst hz; simp [g_zero_right, G_zero]
  have hs : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  rw [g, Complex.normSq_mul, Complex.normSq_mul, normSq_cis, Complex.normSq_ofReal, mu,
    mul_self_sqrt (by positivity)]
  field_simp

lemma g_time_zero (θ : ℝ) (z : ℂ) : g θ 0 z = z := by
  by_cases hz : z = 0
  · subst hz; simp [g_zero_right]
  have hs : Complex.normSq z ≠ 0 := (Complex.normSq_pos.2 hz).ne'
  have : G 0 (Complex.normSq z) = Complex.normSq z := by simp [G, R]
  simp [g, mu, this, hs]

lemma mu_dt {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    HasDerivAt (fun t => mu t s) (-((G t s - 1) * (G t s - 2) / 2) * mu t s) t := by
  have hG := G_pos ht hs
  have hm : 0 < G t s / s := by positivity
  have h1 : √(G t s / s) ^ 2 = G t s / s := sq_sqrt hm.le
  have hq : √(G t s / s) ≠ 0 := (sqrt_pos.2 hm).ne'
  have := ((G_dt ht s).div_const s).sqrt hm.ne'
  convert! this using 1
  unfold mu
  field_simp
  rw [h1]; field_simp

lemma g_dt {θ t : ℝ} (ht : 0 ≤ t) (z : ℂ) : HasDerivAt (fun t => g θ t z) (f θ (g θ t z)) t := by
  by_cases hz : z = 0
  · subst hz; simpa [g_zero_right, f] using hasDerivAt_const t (0 : ℂ)
  have hs : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  have hG := G_pos ht hs
  have h1 := (mu_dt ht hs).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((θ * t : ℝ) * Complex.I) * z)
      (Complex.exp ((θ * t : ℝ) * Complex.I) * (θ * Complex.I) * z) t := by
    have := (((hasDerivAt_id t).const_mul θ).ofReal_comp.mul_const Complex.I).cexp.mul_const z
    simpa using this
  have := h1.mul h2
  convert! this using 1
  rw [f, normSq_g hG.le, g]
  push_cast
  ring

/-- The shape of the space derivative of one block. -/
noncomputable def L (m k : ℝ) (c w : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ c).comp
    (m • ContinuousLinearMap.id ℝ ℂ +
      (k • (w.re • Complex.reCLM + w.im • Complex.imCLM)).smulRight w)

lemma L_apply (m k : ℝ) (c w h : ℂ) :
    L m k c w h = c * (m * h + (k * (w.re * h.re + w.im * h.im) : ℝ) * w) := by
  simp [L]; ring

lemma normSq_L {m k : ℝ} {c w : ℂ} (hc : Complex.normSq c = 1) (h : ℂ) :
    Complex.normSq (L m k c w h) = m ^ 2 * Complex.normSq h +
      (2 * m * k + k ^ 2 * Complex.normSq w) * (w.re * h.re + w.im * h.im) ^ 2 := by
  rw [L_apply, Complex.normSq_mul, hc]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

lemma det_L {m k : ℝ} {c w : ℂ} (hc : Complex.normSq c = 1) :
    (L m k c w : ℂ →ₗ[ℝ] ℂ).det = m * (m + k * Complex.normSq w) := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, ContinuousLinearMap.coe_coe, L_apply,
    Complex.coe_basisOneI_repr]
  rw [Complex.normSq_apply] at hc ⊢
  simp
  linear_combination (m * (m + k * (w.re * w.re + w.im * w.im))) * hc

lemma cs (w h : ℂ) : (w.re * h.re + w.im * h.im) ^ 2 ≤ Complex.normSq w * Complex.normSq h := by
  simp only [Complex.normSq_apply]
  nlinarith [sq_nonneg (w.re * h.im - w.im * h.re)]

lemma g_ds {θ t : ℝ} {w : ℂ} (hw : w ≠ 0) (hR : 0 < R t (Complex.normSq w))
    (hG : G t (Complex.normSq w) = Complex.normSq w) :
    HasFDerivAt (g θ t)
      (L 1 ((exp t / √(R t (Complex.normSq w)) ^ 3 - 1) / Complex.normSq w)
        (Complex.exp ((θ * t : ℝ) * Complex.I)) w) w := by
  have hs : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
  set s := Complex.normSq w with hsd
  have hm1 : mu t s = 1 := by simp [mu, hG, hs.ne']
  have hmu : HasDerivAt (mu t) ((exp t / √(R t s) ^ 3 - 1) / (2 * s)) s := by
    have h0 : G t s / s ≠ 0 := by rw [hG, div_self hs.ne']; exact one_ne_zero
    have := ((G_ds hR).div (hasDerivAt_id s) hs.ne').sqrt h0
    convert! this using 1
    simp only [Pi.div_apply, id, hG, div_self hs.ne', sqrt_one]
    field_simp
  have hn : HasFDerivAt (fun z : ℂ => Complex.normSq z)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
    have h1 := (Complex.reCLM.hasFDerivAt (x := w)).mul (Complex.reCLM.hasFDerivAt (x := w))
    have h2 := (Complex.imCLM.hasFDerivAt (x := w)).mul (Complex.imCLM.hasFDerivAt (x := w))
    have := h1.add h2
    convert! this using 1
    ext <;> simp <;> ring
  have hc : HasFDerivAt (fun z : ℂ => Complex.exp ((θ * t : ℝ) * Complex.I) * z)
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((θ * t : ℝ) * Complex.I))) w :=
    (ContinuousLinearMap.mul ℝ ℂ _).hasFDerivAt
  have := (hmu.comp_hasFDerivAt w hn).smul hc
  have e : g θ t = fun z => (mu t ∘ fun z : ℂ => Complex.normSq z) z •
      (Complex.exp ((θ * t : ℝ) * Complex.I) * z) := by
    ext z; simp [g]
  rw [e]
  convert! this using 1
  ext h
  have hm2 : mu t (Complex.normSq w) = 1 := hm1
  simp [L_apply, hm2]
  field_simp

/-- At the origin the block contracts by `e^(-t)`. -/
lemma g_ds_zero (θ t : ℝ) :
    HasFDerivAt (g θ t) (L (exp (-t)) 0 (Complex.exp ((θ * t : ℝ) * Complex.I)) 0) 0 := by
  have hR : R t 0 = exp t ^ 2 := by unfold R; ring
  have hq : √(R t 0) = exp t := by rw [hR, sqrt_sq (exp_pos t).le]
  have h1 := G_ds (t := t) (s := 0) (by rw [hR]; positivity)
  rw [hasDerivAt_iff_tendsto_slope] at h1
  have h2 : Tendsto (mu t) (𝓝[≠] 0) (𝓝 (exp (-t))) := by
    have h3 := h1.sqrt
    have e : √(exp t / √(R t 0) ^ 3) = exp (-t) := by
      rw [hq, exp_neg, show exp t / exp t ^ 3 = (exp t)⁻¹ ^ 2 by field_simp]
      exact sqrt_sq (by positivity)
    rw [e] at h3
    refine h3.congr fun s => ?_
    simp [slope, G_zero, mu, div_eq_inv_mul]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hn : Tendsto (fun h : ℂ => Complex.normSq h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := Complex.continuous_normSq.tendsto (0 : ℂ)
      rw [Complex.normSq_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (Complex.normSq_pos.2 hh).ne'
  have h4 : (fun h : ℂ => mu t (Complex.normSq h) - exp (-t)) =o[𝓝[≠] 0] (fun _ => (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using (h2.comp hn).sub_const (exp (-t))
  have h5 : (fun h : ℂ => Complex.exp ((θ * t : ℝ) * Complex.I) * h) =O[𝓝[≠] 0] (fun h => h) := by
    apply Asymptotics.isBigO_of_le
    intro h; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h6 := h4.smul_isBigO h5
  have h7 : (𝓝 (0 : ℂ)) = 𝓝[≠] 0 ⊔ pure 0 := by rw [sup_comm, pure_sup_nhdsNE]
  rw [h7, Asymptotics.isLittleO_sup]
  constructor
  · refine h6.congr (fun h => ?_) (fun h => by simp)
    simp [g, L_apply]; ring
  · rw [Asymptotics.isLittleO_pure]; simp [g]

lemma G_inv {t s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) : G t (G (-t) s) = s := by
  have h := R_pos' h0 h2 (-t)
  have e := G_sq h
  have hq := sqrt_pos.2 h
  have he : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have h1 : R t (G (-t) s) = (R (-t) s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have : R t (G (-t) s) * R (-t) s
        = R (-t) s + (G (-t) s - 1) ^ 2 * R (-t) s * (exp t ^ 2 - 1) := by
      conv_lhs => rw [R]
      ring
    rw [this, e]
    unfold R
    linear_combination (s - 1) ^ 2 * (exp (-t) * exp t + 1) * he
  rw [G, h1, sqrt_inv, G]
  have : √(R (-t) s) ≠ 0 := hq.ne'
  field_simp
  linear_combination (s - 1) * he

lemma g_inv {θ t : ℝ} {z : ℂ} (h2 : Complex.normSq z ≤ 2) : g θ t (g θ (-t) z) = z := by
  by_cases hz : z = 0
  · subst hz; simp [g_zero_right]
  have hs : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  have hm := G_mem (t := -t) hs.le h2
  have hi := G_inv (t := t) hs.le h2
  have hn := normSq_g (θ := θ) hm.1
  have h1 : 0 < G (-t) (Complex.normSq z) := by
    refine lt_of_le_of_ne hm.1 fun h => ?_
    rw [← h, G_zero] at hi; exact hs.ne hi
  have hmm : mu t (G (-t) (Complex.normSq z)) * mu (-t) (Complex.normSq z) = 1 := by
    rw [mu, mu, hi, ← sqrt_mul (by positivity)]
    rw [show Complex.normSq z / G (-t) (Complex.normSq z) * (G (-t) (Complex.normSq z) /
      Complex.normSq z) = 1 by field_simp, sqrt_one]
  have hee : Complex.exp ((θ * t : ℝ) * Complex.I) * Complex.exp ((θ * -t : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; push_cast; ring_nf; simp
  rw [g, hn, g]
  calc _ = ((mu t (G (-t) (Complex.normSq z)) * mu (-t) (Complex.normSq z) : ℝ) : ℂ) *
        (Complex.exp ((θ * t : ℝ) * Complex.I) * Complex.exp ((θ * -t : ℝ) * Complex.I)) * z := by
        push_cast; ring
    _ = z := by rw [hmm, hee]; simp

lemma g_per {θ T : ℝ} {z : ℂ} (hT : 0 < T) (hz : z ≠ 0) (h : g θ T z = z) :
    (Complex.normSq z = 1 ∨ Complex.normSq z = 2) ∧ ∃ n : ℤ, θ * T = n * (2 * π) := by
  have hs : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  have h1 : G T (Complex.normSq z) = Complex.normSq z := by
    rw [← normSq_g (θ := θ) (G_pos hT.le hs).le, h]
  refine ⟨(G_fix hT h1).resolve_left hs.ne', ?_⟩
  have hm : mu T (Complex.normSq z) = 1 := by rw [mu, h1, div_self hs.ne', sqrt_one]
  rw [g, hm, Complex.ofReal_one, one_mul] at h
  have := mul_right_cancel₀ hz (h.trans (one_mul z).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 this
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

/-- Upper bound for the centred value, uniform in the starting point. -/
lemma G_le {t : ℝ} (ht : 0 < t) (s : ℝ) : G t s ≤ 1 + exp t / √(exp t ^ 2 - 1) := by
  have h1 : 0 < exp t ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ (one_lt_exp_iff.2 ht) two_ne_zero)
  have hq := sqrt_pos.2 (R_pos ht.le s)
  have : (s - 1) * √(exp t ^ 2 - 1) ≤ √(R t s) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt h1.le, R]; linarith
  unfold G
  have h2 := sqrt_pos.2 h1
  gcongr 1 + ?_
  rw [div_le_div_iff₀ hq h2]
  nlinarith [exp_pos t]

/-- What is needed about one block at a point of a periodic orbit. -/
lemma block {θ t : ℝ} (ht : 0 < t) {z : ℂ}
    (h : z = 0 ∨ Complex.normSq z = 1 ∨ Complex.normSq z = 2) :
    ∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt (g θ t) B z ∧ |(B : ℂ →ₗ[ℝ] ℂ).det| ≤ exp t ∧
      (z = 0 → |(B : ℂ →ₗ[ℝ] ℂ).det| ≤ (exp t ^ 2)⁻¹) ∧
      (Complex.normSq z = 1 → ∀ h, Complex.normSq h ≤ Complex.normSq (B h)) ∧
      ∀ h, ((exp t ^ 2)⁻¹) ^ 2 * Complex.normSq h ≤ Complex.normSq (B h) := by
  have hE : 1 < exp t := one_lt_exp_iff.2 ht
  have hE0 := exp_pos t
  have hc := normSq_cis (θ * t)
  have hi : (exp t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_lt_pow₀ hE two_ne_zero).le
  have hi0 : 0 < (exp t ^ 2)⁻¹ := by positivity
  rcases h with rfl | h | h
  · refine ⟨_, g_ds_zero θ t, ?_, fun _ => ?_, by simp, fun h => ?_⟩
    · rw [det_L hc, zero_mul, add_zero, abs_mul_self]
      have : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
      nlinarith [exp_pos (-t)]
    · rw [det_L hc, zero_mul, add_zero, abs_mul_self, exp_neg]
      apply le_of_eq; ring
    · rw [normSq_L hc, exp_neg]
      have := Complex.normSq_nonneg h
      simp
      rw [← inv_pow]
      nlinarith [mul_nonneg this hi0.le]
  · have hz : z ≠ 0 := by rintro rfl; simp at h
    have hR : R t (Complex.normSq z) = 1 := by rw [h]; simp [R]
    refine ⟨_, g_ds hz (by rw [hR]; norm_num) (by rw [h, G_one]), ?_, fun h0 => absurd h0 hz, ?_⟩
    · rw [det_L hc, hR, h]; simp [abs_of_pos hE0]
    · have key : ∀ x, Complex.normSq x ≤ Complex.normSq (L 1 ((exp t / √(R t (Complex.normSq z)) ^ 3 - 1)
          / Complex.normSq z) (Complex.exp ((θ * t : ℝ) * Complex.I)) z x) := by
        intro x
        rw [normSq_L hc, hR, h]
        have : 0 ≤ exp t - 1 := by linarith
        simp only [sqrt_one, one_pow, div_one, one_mul, mul_one]
        have : 0 ≤ (2 * (exp t - 1) + (exp t - 1) ^ 2) * (z.re * x.re + z.im * x.im) ^ 2 := by
          positivity
        linarith
      refine ⟨fun _ => key, fun x => le_trans ?_ (key x)⟩
      have := Complex.normSq_nonneg x
      have : ((exp t ^ 2)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hi0.le hi
      nlinarith
  · have hz : z ≠ 0 := by rintro rfl; simp at h
    have hR : R t (Complex.normSq z) = exp t ^ 2 := by rw [h]; unfold R; ring
    have hq : √(R t (Complex.normSq z)) = exp t := by rw [hR, sqrt_sq hE0.le]
    have hk : exp t / exp t ^ 3 = (exp t ^ 2)⁻¹ := by field_simp
    refine ⟨_, g_ds hz (by rw [hR]; positivity) (by rw [h, G_two]), ?_, fun h0 => absurd h0 hz,
      fun h1 => by rw [h] at h1; norm_num at h1, fun x => ?_⟩
    · rw [det_L hc, hq, h, hk]
      rw [show 1 * (1 + ((exp t ^ 2)⁻¹ - 1) / 2 * 2) = (exp t ^ 2)⁻¹ by ring, abs_of_pos hi0]
      linarith
    · rw [normSq_L hc, hq, h, hk]
      have h1 := cs z x
      rw [h] at h1
      set y := (exp t ^ 2)⁻¹
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (pow_le_one₀ hi0.le hi : y ^ 2 ≤ 1))]

end Eden

namespace Eden
open Real

abbrev V := EuclideanSpace ℝ (Fin 4)

lemma sv_ge {A : V →ₗ[ℝ] V} {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, c * ‖v‖ ≤ ‖A v‖) {i : ℕ} (hi : i < 4) :
    c ≤ A.singularValues i := by
  obtain ⟨v, hv⟩ := (A.hasEigenvalue_adjoint_comp_self_sq_singularValues
    (n := i) (by simpa using hi)).exists_hasEigenvector
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv.2
  have h1 : ‖A v‖ ^ 2 = A.singularValues i ^ 2 * ‖v‖ ^ 2 := by
    have e := hv.apply_eq_smul
    have : inner ℝ (LinearMap.adjoint A (A v)) v = ‖A v‖ ^ 2 := by
      rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [← this, show LinearMap.adjoint A (A v) = A.singularValues i ^ 2 • v from e,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h2 : ‖A v‖ = A.singularValues i * ‖v‖ := by
    rw [← mul_pow] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (A.singularValues_nonneg i) h0.le)).1 h1
  have := h v
  rw [h2] at this
  exact le_of_mul_le_mul_right this h0

lemma mapDim_full {A : V →ₗ[ℝ] V} (h : ∀ v, ‖v‖ ≤ ‖A v‖) :
    OMA.S_wp_eden_s_conjecture_nonempty.mapDim A = 4 := by
  have hs : ∀ i < 4, 1 ≤ A.singularValues i := fun i hi => sv_ge zero_le_one (by simpa using h) hi
  have : {d : ℝ | 0 ≤ d ∧ d ≤ (4 : ℕ) ∧ OMA.S_wp_eden_s_conjecture_nonempty.omega A d < 1} = ∅ := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro h0 h4
    unfold OMA.S_wp_eden_s_conjecture_nonempty.omega
    have hf : ⌊d⌋₊ ≤ 4 := Nat.floor_le_of_le h4
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
        fun i hi => hs i (by have := Finset.mem_range.1 hi; omega)
    · rcases hf.lt_or_eq with hf | hf
      · exact one_le_rpow (hs _ hf) (sub_nonneg.2 (Nat.floor_le h0))
      · have : d = 4 := le_antisymm (by exact_mod_cast h4) (by
          have := Nat.floor_le h0; rw [hf] at this; exact_mod_cast this)
        rw [hf, this]; simp
  rw [OMA.S_wp_eden_s_conjecture_nonempty.mapDim, this]; simp

lemma mapDim_nonneg (A : V →ₗ[ℝ] V) : 0 ≤ OMA.S_wp_eden_s_conjecture_nonempty.mapDim A := by
  apply Real.sInf_nonneg
  rintro d (h | h)
  · exact h.1
  · rw [Set.mem_singleton_iff.1 h]; positivity

lemma mapDim_le {A : V →ₗ[ℝ] V} {E : ℝ} (hE : 1 < E) (hd : |A.det| ≤ E⁻¹)
    (h : ∀ v, (E ^ 2)⁻¹ * ‖v‖ ≤ ‖A v‖) :
    OMA.S_wp_eden_s_conjecture_nonempty.mapDim A ≤ 15 / 4 := by
  have hE0 : 0 < E := by linarith
  refine csInf_le ⟨0, ?_⟩ (Or.inl ⟨by norm_num, by norm_num, ?_⟩)
  · rintro d (h | h)
    · exact h.1
    · rw [Set.mem_singleton_iff.1 h]; positivity
  have hs : (E ^ 2)⁻¹ ≤ A.singularValues 3 := sv_ge (by positivity) h (by norm_num)
  have hp : 0 < A.singularValues 3 := lt_of_lt_of_le (by positivity) hs
  have hN : (∏ i ∈ Finset.range 3, A.singularValues i) * A.singularValues 3 = |A.det| := by
    rw [← LinearMap.normDet_eq_abs_det, LinearMap.normDet_eq_prod_singularValues,
      ← Finset.prod_range_succ]
    simp
  have hf : ⌊(15 / 4 : ℝ)⌋₊ = 3 := by norm_num [Nat.floor_eq_iff]
  unfold OMA.S_wp_eden_s_conjecture_nonempty.omega
  rw [hf]
  set P := ∏ i ∈ Finset.range 3, A.singularValues i
  set x := A.singularValues 3
  have e1 : x ^ ((15 / 4 : ℝ) - (3 : ℕ)) = x * x ^ (-(1 / 4) : ℝ) := by
    nth_rw 2 [← rpow_one x]; rw [← rpow_add hp]; norm_num
  have e2 : x ^ (-(1 / 4) : ℝ) ≤ E ^ (1 / 2 : ℝ) := by
    calc x ^ (-(1 / 4) : ℝ) ≤ ((E ^ 2)⁻¹) ^ (-(1 / 4) : ℝ) :=
          rpow_le_rpow_of_nonpos (by positivity) hs (by norm_num)
      _ = E ^ (1 / 2 : ℝ) := by
          rw [← rpow_natCast, ← rpow_neg hE0.le, ← rpow_mul hE0.le]; norm_num
  rw [e1, ← mul_assoc, hN]
  calc |A.det| * x ^ (-(1 / 4) : ℝ) ≤ E⁻¹ * E ^ (1 / 2 : ℝ) := by gcongr
    _ = E ^ (-(1 / 2) : ℝ) := by rw [← rpow_neg_one, ← rpow_add hE0]; norm_num
    _ < 1 := rpow_lt_one_of_one_lt_of_neg hE (by norm_num)

end Eden

namespace Eden
open Real OMA.S_wp_eden_s_conjecture_nonempty


noncomputable def J : V ≃L[ℝ] ℂ × ℂ := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)
    invFun := fun z => !₂[z.1.re, z.1.im, z.2.re, z.2.im]
    map_add' := fun x y => by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
    map_smul' := fun c x => by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
    left_inv := fun x => by ext i; fin_cases i <;> simp
    right_inv := fun z => by ext <;> simp }

lemma norm_J_symm (z : ℂ × ℂ) : ‖J.symm z‖ ^ 2 = Complex.normSq z.1 + Complex.normSq z.2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [J, Complex.normSq_apply]
  ring

noncomputable def Φ (t : ℝ) (x : V) : V := J.symm (g 1 t (J x).1, g (√2) t (J x).2)
noncomputable def F (x : V) : V := J.symm (f 1 (J x).1, f (√2) (J x).2)
def K : Set V := {x | Complex.normSq (J x).1 ≤ 2 ∧ Complex.normSq (J x).2 ≤ 2}

lemma contDiff_f (θ : ℝ) : ContDiff ℝ ∞ (f θ) := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have h2 : ContDiff ℝ ∞ (fun z : ℂ =>
      (((Complex.normSq z - 1) * (Complex.normSq z - 2) / 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (((h.sub contDiff_const).mul (h.sub contDiff_const)).div_const 2)
  exact (h2.neg.add contDiff_const).mul contDiff_id

lemma semiflow : IsSemiflow F Φ where
  smooth := J.symm.contDiff.comp (((contDiff_f 1).comp (contDiff_fst.comp J.contDiff)).prodMk
    ((contDiff_f (√2)).comp (contDiff_snd.comp J.contDiff)))
  zero x := by simp [Φ, g_time_zero]
  deriv x t ht := by
    have := J.symm.hasFDerivAt.comp_hasDerivAt t
      ((g_dt (θ := 1) ht (J x).1).prodMk (g_dt (θ := √2) ht (J x).2))
    simpa [Φ, F, Function.comp_def] using this.hasDerivWithinAt

lemma attractor : IsGlobalAttractor Φ K where
  nonempty := ⟨0, by simp [K]⟩
  compact := by
    have c1 : Continuous fun x : V => Complex.normSq (J x).1 :=
      Complex.continuous_normSq.comp (continuous_fst.comp J.continuous)
    have c2 : Continuous fun x : V => Complex.normSq (J x).2 :=
      Complex.continuous_normSq.comp (continuous_snd.comp J.continuous)
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le c1 continuous_const).inter (isClosed_le c2 continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 2)).subset fun x hx => ?_
    have := norm_J_symm (J x)
    rw [J.symm_apply_apply] at this
    rw [mem_closedBall_zero_iff]
    nlinarith [hx.1, hx.2, norm_nonneg x]
  invariant t ht := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := G_mem (t := t) (Complex.normSq_nonneg _) hx.1
      have h2 := G_mem (t := t) (Complex.normSq_nonneg _) hx.2
      simp only [K, Φ, Set.mem_setOf_eq, J.apply_symm_apply, normSq_g h1.1, normSq_g h2.1]
      exact ⟨h1.2, h2.2⟩
    · intro hy
      have h1 := G_mem (t := -t) (Complex.normSq_nonneg _) hy.1
      have h2 := G_mem (t := -t) (Complex.normSq_nonneg _) hy.2
      refine ⟨Φ (-t) y, ?_, ?_⟩
      · simp only [K, Φ, Set.mem_setOf_eq, J.apply_symm_apply, normSq_g h1.1, normSq_g h2.1]
        exact ⟨h1.2, h2.2⟩
      · simp only [Φ, J.apply_symm_apply, g_inv hy.1, g_inv hy.2, Prod.mk.eta, J.symm_apply_apply]
  attracts B _ ε hε := by
    set β : ℝ → ℝ := fun t => 1 + exp t / √(exp t ^ 2 - 1) with hβ
    have hlim : Tendsto (fun t => (1 - √(2 / β t)) * √(2 * β t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 1 + 1 / √(1 - (x⁻¹) ^ 2)) atTop (𝓝 2) := by
        have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
        have c : ContinuousAt (fun y : ℝ => 1 + 1 / √(1 - y ^ 2)) 0 := by
          have : √(1 - (0 : ℝ) ^ 2) ≠ 0 := by simp
          fun_prop (disch := assumption)
        have := c.tendsto.comp h
        simpa [Function.comp_def, one_add_one_eq_two] using this
      have h2 : Tendsto β atTop (𝓝 2) := by
        refine (h1.comp tendsto_exp_atTop).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        have he := exp_pos t
        have h3 : 0 < exp t ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ (one_lt_exp_iff.2 ht) two_ne_zero)
        have : 1 - ((exp t)⁻¹) ^ 2 = (exp t ^ 2 - 1) / exp t ^ 2 := by field_simp
        simp only [Function.comp, hβ, this, sqrt_div h3.le, sqrt_sq he.le, one_div_div]
      have c : ContinuousAt (fun b : ℝ => (1 - √(2 / b)) * √(2 * b)) 2 := by
        have : (2 : ℝ) ≠ 0 := two_ne_zero
        fun_prop (disch := assumption)
      have := c.tendsto.comp h2
      simpa [Function.comp_def] using this
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max T 1, fun t ht x _ => ?_⟩
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
    have hE : 0 < exp t ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ (one_lt_exp_iff.2 ht0) two_ne_zero)
    have hb : 2 ≤ β t := by
      have : 1 ≤ exp t / √(exp t ^ 2 - 1) := by
        rw [one_le_div (sqrt_pos.2 hE)]
        exact (sqrt_le_sqrt (by linarith)).trans_eq (sqrt_sq (exp_pos t).le)
      simp only [hβ]; linarith
    have hb0 : 0 < β t := by linarith
    have hpos : ∀ z : ℂ, 0 ≤ G t (Complex.normSq z) := fun z => by
      rcases (Complex.normSq_nonneg z).eq_or_lt with h | h
      · rw [← h, G_zero]
      · exact (G_pos ht0.le h).le
    have hle : ∀ (θ : ℝ) (z : ℂ), Complex.normSq (g θ t z) ≤ β t := fun θ z => by
      rw [normSq_g (hpos z)]; exact G_le ht0 _
    set y := Φ t x with hy
    set l := √(2 / β t) with hl
    have hl2 : l ^ 2 = 2 / β t := sq_sqrt (by positivity)
    have hl1 : l ≤ 1 := sqrt_le_one.2 ((div_le_one hb0).2 hb)
    have hyK : l • y ∈ K := by
      have : ∀ z : ℂ, Complex.normSq z ≤ β t → Complex.normSq (l • z) ≤ 2 := fun z hz => by
        rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hl2]
        calc 2 / β t * Complex.normSq z ≤ 2 / β t * β t := by gcongr
          _ = 2 := by field_simp
      simp only [K, Set.mem_setOf_eq, map_smul, Prod.smul_fst, Prod.smul_snd, hy, Φ,
        J.apply_symm_apply]
      exact ⟨this _ (hle _ _), this _ (hle _ _)⟩
    have hyn : ‖y‖ ≤ √(2 * β t) := by
      apply le_sqrt_of_sq_le
      rw [hy, Φ, norm_J_symm]
      linarith [hle 1 (J x).1, hle (√2) (J x).2]
    calc Metric.infDist y K ≤ dist y (l • y) := Metric.infDist_le_dist_of_mem hyK
      _ = (1 - l) * ‖y‖ := by
          rw [dist_eq_norm, show y - l • y = (1 - l) • y by rw [sub_smul, one_smul], norm_smul,
            norm_of_nonneg (by linarith)]
      _ ≤ (1 - l) * √(2 * β t) := by gcongr
      _ < ε := hT t ((le_max_left _ _).trans ht)

/-- The space derivative of the flow, from those of the two blocks. -/
lemma fderiv_Φ {t : ℝ} {x : V} {B C : ℂ →L[ℝ] ℂ} (h1 : HasFDerivAt (g 1 t) B (J x).1)
    (h2 : HasFDerivAt (g (√2) t) C (J x).2) :
    fderiv ℝ (Φ t) x = (J.symm : ℂ × ℂ →L[ℝ] V).comp ((B.prodMap C).comp (J : V →L[ℝ] ℂ × ℂ)) := by
  have h3 : HasFDerivAt (fun z : ℂ × ℂ => (g 1 t z.1, g (√2) t z.2)) (B.prodMap C) (J x) :=
    HasFDerivAt.prodMap (J x) h1 h2
  exact (J.symm.hasFDerivAt.comp x (h3.comp x J.hasFDerivAt)).fderiv

lemma norm_fderiv {B C : ℂ →L[ℝ] ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ h, c ^ 2 * Complex.normSq h ≤ Complex.normSq (B h))
    (h2 : ∀ h, c ^ 2 * Complex.normSq h ≤ Complex.normSq (C h)) (v : V) :
    c * ‖v‖ ≤ ‖(J.symm : ℂ × ℂ →L[ℝ] V).comp ((B.prodMap C).comp (J : V →L[ℝ] ℂ × ℂ)) v‖ := by
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow]
  have := norm_J_symm (J v)
  rw [J.symm_apply_apply] at this
  rw [this]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [norm_J_symm]
  have e1 := h1 (J v).1
  have e2 := h2 (J v).2
  change _ ≤ Complex.normSq (B (J v).1) + Complex.normSq (C (J v).2)
  linarith

lemma det_fderiv (B C : ℂ →L[ℝ] ℂ) :
    (((J.symm : ℂ × ℂ →L[ℝ] V).comp ((B.prodMap C).comp (J : V →L[ℝ] ℂ × ℂ)) : V →L[ℝ] V) :
      V →ₗ[ℝ] V).det = (B : ℂ →ₗ[ℝ] ℂ).det * (C : ℂ →ₗ[ℝ] ℂ).det := by
  rw [← LinearMap.det_prodMap]
  exact LinearMap.det_conj ((B : ℂ →ₗ[ℝ] ℂ).prodMap (C : ℂ →ₗ[ℝ] ℂ)) J.symm.toLinearEquiv

/-- Every periodic point, stationary ones included, has local dimension at most `15/4`. -/
lemma dim_periodic {p : V} {T : ℝ} (hT : 0 < T) (h : Φ T p = p) : localDim Φ p ≤ 15 / 4 := by
  have h' : (g 1 T (J p).1, g (√2) T (J p).2) = J p := by
    have := congrArg J h
    simpa [Φ] using this
  have h1 : g 1 T (J p).1 = (J p).1 := congrArg Prod.fst h'
  have h2 : g (√2) T (J p).2 = (J p).2 := congrArg Prod.snd h'
  have hz : (J p).1 = 0 ∨ (J p).2 = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨_, n, hn⟩ := g_per hT hne.1 h1
    obtain ⟨_, m, hm⟩ := g_per hT hne.2 h2
    have hpi := pi_pos
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h0; rw [h0] at hn; linarith
    apply irrational_sqrt_two
    refine ⟨m / n, ?_⟩
    push_cast
    rw [div_eq_iff hn0]
    have : √2 * (n * (2 * π)) = m * (2 * π) := by rw [← hm, ← hn, one_mul]
    have h3 : (2 * π) ≠ 0 := by positivity
    apply mul_right_cancel₀ h3
    linarith
  have c1 : (J p).1 = 0 ∨ Complex.normSq (J p).1 = 1 ∨ Complex.normSq (J p).1 = 2 := by
    by_cases h0 : (J p).1 = 0
    · exact Or.inl h0
    · exact Or.inr (g_per hT h0 h1).1
  have c2 : (J p).2 = 0 ∨ Complex.normSq (J p).2 = 1 ∨ Complex.normSq (J p).2 = 2 := by
    by_cases h0 : (J p).2 = 0
    · exact Or.inl h0
    · exact Or.inr (g_per hT h0 h2).1
  have key : ∀ t : ℝ, 0 < t → mapDim (fderiv ℝ (Φ t) p : V →ₗ[ℝ] V) ≤ 15 / 4 := by
    intro t ht
    obtain ⟨B, b1, b2, b3, -, b5⟩ := block (θ := 1) ht c1
    obtain ⟨C, d1, d2, d3, -, d5⟩ := block (θ := √2) ht c2
    have hE0 := exp_pos t
    rw [fderiv_Φ b1 d1]
    refine mapDim_le (one_lt_exp_iff.2 ht) ?_ (norm_fderiv (by positivity) b5 d5)
    rw [det_fderiv, abs_mul]
    have e : (exp t)⁻¹ = (exp t ^ 2)⁻¹ * exp t := by field_simp
    rw [e]
    rcases hz with hz | hz
    · exact mul_le_mul (b3 hz) d2 (abs_nonneg _) (by positivity)
    · rw [mul_comm]
      exact mul_le_mul (d3 hz) b2 (abs_nonneg _) (by positivity)
  refine liminf_le_of_frequently_le
    ((eventually_gt_atTop 0).mono fun t ht => key t ht).frequently ?_
  exact isBoundedUnder_of ⟨0, fun t => mapDim_nonneg _⟩

/-- On the quasi-periodic torus the local dimension is the full one. -/
lemma dim_torus : localDim Φ (J.symm (1, 1)) = 4 := by
  have : ∀ᶠ t in (atTop : Filter ℝ),
      mapDim (fderiv ℝ (Φ t) (J.symm (1, 1)) : V →ₗ[ℝ] V) = 4 := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    obtain ⟨B, b1, -, -, b4, -⟩ := block (θ := 1) (z := 1) ht (by simp)
    obtain ⟨C, d1, -, -, d4, -⟩ := block (θ := √2) (z := 1) ht (by simp)
    rw [fderiv_Φ (x := J.symm (1, 1)) (by simpa using b1) (by simpa using d1)]
    apply mapDim_full
    intro v
    have := norm_fderiv (c := 1) zero_le_one (by simpa using b4 (by simp))
      (by simpa using d4 (by simp)) v
    rwa [one_mul] at this
  rw [localDim, liminf_congr this, liminf_const]

end Eden

open Eden OMA.S_wp_eden_s_conjecture_nonempty in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_eden_s_conjecture_nonempty.main) := by
  intro h
  obtain ⟨p, -, hp, hmax⟩ := h 4 F Φ K semiflow attractor
  have h1 := hmax (J.symm (1, 1)) (by simp [K])
  rw [dim_torus] at h1
  have h2 : localDim Φ p ≤ 15 / 4 := by
    rcases hp with hp | ⟨⟨T, hT, hp⟩, -⟩
    · exact dim_periodic one_pos (hp 1 zero_le_one)
    · exact dim_periodic hT hp
  linarith
