import OMAStatements.S_arxiv_2208_08633
open OMA.S_arxiv_2208_08633 Polynomial
open scoped Interval

namespace TB

/-- variation norm of a C¹ function on [a,b] -/
noncomputable def vN (a b : ℝ) (f : ℝ → ℂ) : ℝ := ‖f a‖ + ∫ t in a..b, ‖deriv f t‖

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Φ is a C¹ functional calculus for T on [a,b] with constant C -/
structure Calc (a b : ℝ) (T : X →L[ℂ] X) (C : ℝ) (Φ : (ℝ → ℂ) → (X →L[ℂ] X)) : Prop where
  poly : ∀ q : Polynomial ℂ, Φ (fun t => q.eval (t : ℂ)) = aeval T q
  add : ∀ f g, ContDiff ℝ 1 f → ContDiff ℝ 1 g → Φ (f + g) = Φ f + Φ g
  smul : ∀ (c : ℂ) f, ContDiff ℝ 1 f → Φ (c • f) = c • Φ f
  mul : ∀ f g, ContDiff ℝ 1 f → ContDiff ℝ 1 g → Φ (f * g) = Φ f * Φ g
  bound : ∀ f, ContDiff ℝ 1 f → ‖Φ f‖ ≤ C * vN a b f

/-- one-sided local smallness of the calculus at every point -/
def LocSmall (a b : ℝ) (Φ : (ℝ → ℂ) → (X →L[ℂ] X)) : Prop :=
  ∀ (x : X) (s ε : ℝ), 0 < ε → ∃ δ > 0, ∀ f : ℝ → ℂ, ContDiff ℝ 1 f →
    (tsupport f ⊆ Set.Ioo (s - δ) s ∨ tsupport f ⊆ Set.Ioo s (s + δ)) →
    vN a b f ≤ 1 → ‖Φ f x‖ ≤ ε

/-- hereditarily indecomposable, in the form: idempotents on closed subspaces are trivial up to finite dimension -/
def HI (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∀ H : Submodule ℂ X, IsClosed (H : Set X) → ∀ P : H →L[ℂ] H, P ∘L P = P →
    FiniteDimensional ℂ (LinearMap.range (P : H →ₗ[ℂ] H)) ∨ FiniteDimensional ℂ (LinearMap.ker (P : H →ₗ[ℂ] H))

/-- approximation property -/
def AP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ F : X →L[ℂ] X,
    FiniteDimensional ℂ (LinearMap.range (F : X →ₗ[ℂ] X)) ∧ ∀ x ∈ K, ‖F x - x‖ ≤ ε

/-- quasi-reflexive of finite order: the bidual is X plus a finite-dimensional space -/
def QR (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∃ G : Submodule ℂ (StrongDual ℂ (StrongDual ℂ X)), G.FG ∧
    ∀ ψ : StrongDual ℂ (StrongDual ℂ X), ∃ x : X, ∃ g ∈ G,
      ψ = NormedSpace.inclusionInDoubleDual ℂ X x + g

end
end TB

namespace TB
open Filter Topology

/-- a complex polynomial as a function on the real line -/
noncomputable def ecP (q : Polynomial ℂ) : ℝ → ℂ := fun t => q.eval (t : ℂ)

theorem ec_cd_add {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (f + g) := hf.add hg

theorem ec_cd_sub {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (f - g) := hf.sub hg

theorem ec_cd_mul {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (f * g) := hf.mul hg

theorem ec_cd_smul {f : ℝ → ℂ} (c : ℂ) (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (c • f) := hf.const_smul c

theorem ec_hasDerivAt (q : Polynomial ℂ) (t : ℝ) : HasDerivAt (ecP q) (q.derivative.eval (t : ℂ)) t :=
  (q.hasDerivAt (t : ℂ)).comp_ofReal

theorem ec_deriv (q : Polynomial ℂ) : deriv (ecP q) = fun t : ℝ => q.derivative.eval (t : ℂ) :=
  funext fun t => (ec_hasDerivAt q t).deriv

theorem ec_contDiff (q : Polynomial ℂ) : ContDiff ℝ 1 (ecP q) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (ec_hasDerivAt q t).differentiableAt, ?_⟩
  rw [ec_deriv]
  exact q.derivative.continuous.comp Complex.continuous_ofReal

theorem ec_vN_poly (a b : ℝ) (q : Polynomial ℂ) : vN a b (ecP q) = acNorm a b q := by
  unfold vN acNorm
  rw [ec_deriv]
  rfl

theorem ec_antideriv (r : Polynomial ℂ) : ∃ q : Polynomial ℂ, derivative q = r := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', by rw [derivative_add, hp, hq]⟩
  | monomial n c =>
    refine ⟨monomial (n + 1) (c / (n + 1)), ?_⟩
    have h : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [derivative_monomial]
    simp [div_mul_cancel₀ c h]

theorem ec_dense {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polynomial ℂ, vN a b (f - ecP q) ≤ ε := by
  have hc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hba : 0 < b - a := sub_pos.2 hab
  have hη : 0 < ε / (2 * (b - a)) := by positivity
  obtain ⟨u, hu⟩ := exists_polynomial_near_of_continuousOn a b (fun x => (deriv f x).re)
    (Complex.continuous_re.comp hc).continuousOn _ hη
  obtain ⟨v, hv⟩ := exists_polynomial_near_of_continuousOn a b (fun x => (deriv f x).im)
    (Complex.continuous_im.comp hc).continuousOn _ hη
  have hev : ∀ (p : Polynomial ℝ) (x : ℝ), (p.map Complex.ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
    intro p x
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply Complex.ofRealHom x
  obtain ⟨q, hq⟩ := ec_antideriv (u.map Complex.ofRealHom + C Complex.I * v.map Complex.ofRealHom)
  refine ⟨q + C (f a - q.eval (a : ℂ)), ?_⟩
  have hd : ∀ t, deriv (f - ecP (q + C (f a - q.eval (a : ℂ)))) t =
      deriv f t - (((u.eval t : ℝ) : ℂ) + Complex.I * ((v.eval t : ℝ) : ℂ)) := by
    intro t
    rw [deriv_sub (hf.contDiffAt.differentiableAt one_ne_zero)
      (ec_hasDerivAt _ t).differentiableAt, ec_deriv]
    simp only [derivative_add, derivative_C, add_zero, hq, eval_add, eval_mul, eval_C, hev]
  have h0 : (f - ecP (q + C (f a - q.eval (a : ℂ)))) a = 0 := by
    simp [ecP]
  have hle : ∀ t ∈ Set.Icc a b, ‖deriv (f - ecP (q + C (f a - q.eval (a : ℂ)))) t‖ ≤ ε / (b - a) := by
    intro t ht
    rw [hd]
    have h1 := (hu t ht).le
    have h2 := (hv t ht).le
    have h3 := Complex.norm_le_abs_re_add_abs_im
      (deriv f t - (((u.eval t : ℝ) : ℂ) + Complex.I * ((v.eval t : ℝ) : ℂ)))
    have h4 : (deriv f t - (((u.eval t : ℝ) : ℂ) + Complex.I * ((v.eval t : ℝ) : ℂ))).re =
        -(u.eval t - (deriv f t).re) := by simp
    have h5 : (deriv f t - (((u.eval t : ℝ) : ℂ) + Complex.I * ((v.eval t : ℝ) : ℂ))).im =
        -(v.eval t - (deriv f t).im) := by simp
    rw [h4, h5, abs_neg, abs_neg] at h3
    have h6 : ε / (b - a) = ε / (2 * (b - a)) + ε / (2 * (b - a)) := by field_simp; ring
    linarith
  have hci : IntervalIntegrable (fun t => ‖deriv (f - ecP (q + C (f a - q.eval (a : ℂ)))) t‖)
      MeasureTheory.volume a b :=
    ((hf.sub (ec_contDiff _)).continuous_deriv le_rfl).norm.intervalIntegrable a b
  have := intervalIntegral.integral_mono_on hab.le hci
    (intervalIntegrable_const (c := ε / (b - a))) hle
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel₀ _ hba.ne'] at this
  unfold vN
  rw [h0, norm_zero, zero_add]
  exact this

theorem ec_ii {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    IntervalIntegrable (fun t => ‖deriv f t‖) MeasureTheory.volume a b :=
  (hf.continuous_deriv le_rfl).norm.intervalIntegrable a b

theorem ec_diff {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (t : ℝ) : DifferentiableAt ℝ f t :=
  hf.contDiffAt.differentiableAt one_ne_zero

theorem ec_int_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℂ) : 0 ≤ ∫ t in a..b, ‖deriv f t‖ :=
  intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)

theorem ec_vN_nonneg {a b : ℝ} (hab : a < b) (f : ℝ → ℂ) : 0 ≤ vN a b f :=
  add_nonneg (norm_nonneg _) (ec_int_nonneg hab.le f)

theorem ec_vN_add {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    vN a b (f + g) ≤ vN a b f + vN a b g := by
  have h1 : ∫ t in a..b, ‖deriv (f + g) t‖ ≤ ∫ t in a..b, (‖deriv f t‖ + ‖deriv g t‖) :=
    intervalIntegral.integral_mono_on hab.le (ec_ii (hf.add hg) a b)
      ((ec_ii hf a b).add (ec_ii hg a b))
      (fun t _ => by rw [deriv_add (ec_diff hf t) (ec_diff hg t)]; exact norm_add_le _ _)
  rw [intervalIntegral.integral_add (ec_ii hf a b) (ec_ii hg a b)] at h1
  have h2 := norm_add_le (f a) (g a)
  unfold vN
  rw [Pi.add_apply]
  linarith

theorem ec_vN_smul (a b : ℝ) (c : ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    vN a b (c • f) = ‖c‖ * vN a b f := by
  have h : ∀ t, ‖deriv (c • f) t‖ = ‖c‖ * ‖deriv f t‖ := fun t => by
    rw [deriv_const_smul c (ec_diff hf t), norm_smul]
  unfold vN
  simp only [h, intervalIntegral.integral_const_mul, Pi.smul_apply, norm_smul]
  ring

theorem ec_vN_sub_comm (a b : ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    vN a b (f - g) = vN a b (g - f) := by
  have h := ec_vN_smul a b (-1) (ec_cd_sub hg hf)
  rw [norm_neg, norm_one, one_mul, neg_one_smul, neg_sub] at h
  exact h

theorem ec_sup {a b : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t‖ ≤ vN a b f := by
  have h1 : ∫ s in a..t, deriv f s = f t - f a :=
    intervalIntegral.integral_deriv_eq_sub (fun s _ => ec_diff hf s)
      ((hf.continuous_deriv le_rfl).intervalIntegrable a t)
  have h2 : ‖∫ s in a..t, deriv f s‖ ≤ ∫ s in a..t, ‖deriv f s‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht.1
  have h3 := intervalIntegral.integral_add_adjacent_intervals (ec_ii hf a t) (ec_ii hf t b)
  have h4 := ec_int_nonneg ht.2 f
  have h5 : ‖f t‖ ≤ ‖f a‖ + ‖f t - f a‖ := by
    have := norm_add_le (f a) (f t - f a)
    rwa [add_sub_cancel] at this
  rw [h1] at h2
  unfold vN
  linarith

theorem ec_vN_mul {a b : ℝ} (hab : a < b) {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    vN a b (f * g) ≤ 2 * (vN a b f * vN a b g) := by
  have h1 : ∫ t in a..b, ‖deriv (f * g) t‖ ≤
      ∫ t in a..b, (vN a b g * ‖deriv f t‖ + vN a b f * ‖deriv g t‖) := by
    refine intervalIntegral.integral_mono_on hab.le (ec_ii (hf.mul hg) a b)
      (((ec_ii hf a b).const_mul _).add ((ec_ii hg a b).const_mul _)) (fun t ht => ?_)
    rw [deriv_mul (ec_diff hf t) (ec_diff hg t)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖deriv f t‖]
    exact add_le_add (mul_le_mul_of_nonneg_right (ec_sup hg ht) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (ec_sup hf ht) (norm_nonneg _))
  rw [intervalIntegral.integral_add ((ec_ii hf a b).const_mul _) ((ec_ii hg a b).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  have hI := ec_int_nonneg hab.le f
  have hJ := ec_int_nonneg hab.le g
  have ha := norm_nonneg (f a)
  have hb := norm_nonneg (g a)
  have e1 : vN a b (f * g) = ‖f a‖ * ‖g a‖ + ∫ t in a..b, ‖deriv (f * g) t‖ := by
    unfold vN
    rw [Pi.mul_apply, norm_mul]
  have e2 : vN a b f = ‖f a‖ + ∫ t in a..b, ‖deriv f t‖ := rfl
  have e3 : vN a b g = ‖g a‖ + ∫ t in a..b, ‖deriv g t‖ := rfl
  rw [e1]
  rw [e2, e3] at h1 ⊢
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hJ, mul_nonneg hI hb, mul_nonneg hI hJ]

theorem ecP_add (p q : Polynomial ℂ) : ecP (p + q) = ecP p + ecP q := by
  funext t; simp [ecP]

theorem ecP_sub (p q : Polynomial ℂ) : ecP (p - q) = ecP p - ecP q := by
  funext t; simp [ecP]

theorem ecP_mul (p q : Polynomial ℂ) : ecP (p * q) = ecP p * ecP q := by
  funext t; simp [ecP]

theorem ecP_smul (c : ℂ) (q : Polynomial ℂ) : ecP (c • q) = c • ecP q := by
  funext t; simp [ecP]

theorem ec_vN_zero (a b : ℝ) : vN a b 0 = 0 := by
  have h : deriv (0 : ℝ → ℂ) = 0 := deriv_zero
  simp [vN, h]

theorem ec_tri {a b : ℝ} (hab : a < b) {f g h : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hh : ContDiff ℝ 1 h) : vN a b (g - h) ≤ vN a b (f - g) + vN a b (f - h) := by
  have h1 := ec_vN_add hab (ec_cd_sub hg hf) (ec_cd_sub hf hh)
  rw [sub_add_sub_cancel, ec_vN_sub_comm a b hg hf] at h1
  exact h1

theorem ec_seq {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    ∃ p : ℕ → Polynomial ℂ, Tendsto (fun n => vN a b (f - ecP (p n))) atTop (𝓝 0) := by
  choose p hp using fun n : ℕ => ec_dense hab hf (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  exact ⟨p, squeeze_zero (fun n => ec_vN_nonneg hab _) hp tendsto_one_div_add_atTop_nhds_zero_nat⟩

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem ec_key [CompleteSpace X] {a b : ℝ} (hab : a < b) {T : X →L[ℂ] X} {K : ℝ} (hK : 0 < K)
    (hT : ∀ q : Polynomial ℂ, ‖aeval T q‖ ≤ K * acNorm a b q) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    ∃ F : X →L[ℂ] X, ∀ q : Polynomial ℂ, ‖F - aeval T q‖ ≤ K * vN a b (f - ecP q) := by
  obtain ⟨p, hp⟩ := ec_seq hab hf
  have hd : ∀ q r : Polynomial ℂ, ‖aeval T q - aeval T r‖ ≤
      K * (vN a b (f - ecP q) + vN a b (f - ecP r)) := by
    intro q r
    have h1 := hT (q - r)
    rw [map_sub, ← ec_vN_poly, ecP_sub] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (ec_tri hab hf (ec_contDiff q) (ec_contDiff r)) hK.le)
  have hcau : CauchySeq (fun n => aeval T (p n)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hη : 0 < ε / (2 * K) := by positivity
    obtain ⟨N, hN⟩ := (hp.eventually (gt_mem_nhds hη)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (hd _ _).trans_lt ?_
    have h1 := hN n hn
    have h2 := hN N le_rfl
    calc K * (vN a b (f - ecP (p n)) + vN a b (f - ecP (p N)))
        < K * (ε / (2 * K) + ε / (2 * K)) := mul_lt_mul_of_pos_left (add_lt_add h1 h2) hK
      _ = ε := by field_simp; ring
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨F, fun q => ?_⟩
  have h1 : Tendsto (fun n => ‖aeval T (p n) - aeval T q‖) atTop (𝓝 ‖F - aeval T q‖) :=
    (hF.sub_const _).norm
  have h2 : Tendsto (fun n => K * (vN a b (f - ecP (p n)) + vN a b (f - ecP q))) atTop
      (𝓝 (K * (0 + vN a b (f - ecP q)))) := (hp.add_const _).const_mul K
  rw [zero_add] at h2
  exact le_of_tendsto_of_tendsto' h1 h2 (fun n => hd _ _)

theorem exists_calc [CompleteSpace X] {a b : ℝ} (hab : a < b) {T : X →L[ℂ] X} (hT : boundedOn a b T) :
    ∃ C > 0, ∃ Φ : (ℝ → ℂ) → (X →L[ℂ] X), Calc a b T C Φ := by
  obtain ⟨K, hK, hT⟩ := hT
  have hex : ∀ f : ℝ → ℂ, ∃ F : X →L[ℂ] X, ContDiff ℝ 1 f →
      ∀ q : Polynomial ℂ, ‖F - aeval T q‖ ≤ K * vN a b (f - ecP q) := by
    intro f
    by_cases hf : ContDiff ℝ 1 f
    · obtain ⟨F, hF⟩ := ec_key hab hK hT hf
      exact ⟨F, fun _ => hF⟩
    · exact ⟨0, fun h => absurd h hf⟩
  choose Φ hΦ using hex
  have hlim : ∀ f : ℝ → ℂ, ContDiff ℝ 1 f → ∀ p : ℕ → Polynomial ℂ,
      Tendsto (fun n => vN a b (f - ecP (p n))) atTop (𝓝 0) →
      Tendsto (fun n => aeval T (p n)) atTop (𝓝 (Φ f)) := by
    intro f hf p hp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hp.const_mul K)
    rw [norm_sub_rev]
    exact hΦ f hf (p n)
  refine ⟨K, hK, Φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    have h := hΦ (ecP q) (ec_contDiff q) q
    rw [sub_self, ec_vN_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  · intro f g hf hg
    obtain ⟨p, hp⟩ := ec_seq hab hf
    obtain ⟨q, hq⟩ := ec_seq hab hg
    have h1 : Tendsto (fun n => vN a b (f + g - ecP (p n + q n))) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => ec_vN_nonneg hab _) (fun n => ?_) (by simpa using hp.add hq)
      rw [ecP_add, add_sub_add_comm]
      exact ec_vN_add hab (ec_cd_sub hf (ec_contDiff _)) (ec_cd_sub hg (ec_contDiff _))
    have h2 := hlim _ (ec_cd_add hf hg) _ h1
    simp only [map_add] at h2
    exact tendsto_nhds_unique h2 ((hlim f hf p hp).add (hlim g hg q hq))
  · intro c f hf
    obtain ⟨p, hp⟩ := ec_seq hab hf
    have h1 : Tendsto (fun n => vN a b (c • f - ecP (c • p n))) atTop (𝓝 0) := by
      have h := hp.const_mul ‖c‖
      rw [mul_zero] at h
      refine h.congr (fun n => ?_)
      rw [ecP_smul, ← smul_sub, ec_vN_smul a b c (ec_cd_sub hf (ec_contDiff _))]
    have h2 := hlim _ (ec_cd_smul c hf) _ h1
    simp only [map_smul] at h2
    exact tendsto_nhds_unique h2 ((hlim f hf p hp).const_smul c)
  · intro f g hf hg
    obtain ⟨p, hp⟩ := ec_seq hab hf
    obtain ⟨q, hq⟩ := ec_seq hab hg
    have h1 : Tendsto (fun n => vN a b (f * g - ecP (p n * q n))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => 2 * (vN a b (f - ecP (p n)) * vN a b g) +
          2 * (vN a b f * vN a b (g - ecP (q n))) +
          2 * (vN a b (f - ecP (p n)) * vN a b (g - ecP (q n)))) atTop (𝓝 0) := by
        simpa using (((hp.mul_const (vN a b g)).const_mul 2).add
          ((hq.const_mul (vN a b f)).const_mul 2)).add ((hp.mul hq).const_mul 2)
      refine squeeze_zero (fun n => ec_vN_nonneg hab _) (fun n => ?_) h3
      have hu := ec_cd_sub hf (ec_contDiff (p n))
      have hv := ec_cd_sub hg (ec_contDiff (q n))
      have e : f * g - ecP (p n * q n) = ((f - ecP (p n)) * g + f * (g - ecP (q n))) +
          (-1 : ℂ) • ((f - ecP (p n)) * (g - ecP (q n))) := by
        rw [ecP_mul, neg_one_smul]
        ring
      rw [e]
      have t1 := ec_vN_add hab (ec_cd_add (ec_cd_mul hu hg) (ec_cd_mul hf hv)) (ec_cd_smul (-1 : ℂ) (ec_cd_mul hu hv))
      have t2 := ec_vN_add hab (ec_cd_mul hu hg) (ec_cd_mul hf hv)
      have t3 := ec_vN_smul a b (-1 : ℂ) (ec_cd_mul hu hv)
      rw [norm_neg, norm_one, one_mul] at t3
      have t4 := ec_vN_mul hab hu hg
      have t5 := ec_vN_mul hab hf hv
      have t6 := ec_vN_mul hab hu hv
      linarith
    have h2 := hlim _ (ec_cd_mul hf hg) _ h1
    simp only [map_mul] at h2
    exact tendsto_nhds_unique h2 ((hlim f hf p hp).mul (hlim g hg q hq))
  · intro f hf
    have h := hΦ f hf 0
    have h0 : ecP 0 = 0 := by funext t; simp [ecP]
    rw [map_zero, sub_zero, h0, sub_zero] at h
    exact h

end
end TB

namespace TB
open MeasureTheory Filter Topology

/-- primitive of h from a -/
noncomputable def II (a : ℝ) (h : ℝ → ℂ) : ℝ → ℂ := fun t => ∫ s in a..t, h s

/-- up to ε, the values J h with h supported in U lie in a finite-dimensional space -/
def PP {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (a b : ℝ) (J : (ℝ → ℂ) → X) (ε : ℝ) (U : Set ℝ) : Prop :=
  ∃ F : Submodule ℂ X, F.FG ∧ ∀ h : ℝ → ℂ, Continuous h → tsupport h ⊆ U → ∀ η > 0,
    ∃ k ∈ F, ‖J h - k‖ ≤ ε * (∫ t in a..b, ‖h t‖) + η

theorem II_hasDerivAt {a : ℝ} {h : ℝ → ℂ} (hh : Continuous h) (t : ℝ) : HasDerivAt (II a h) (h t) t :=
  (hh.integral_hasStrictDerivAt a t).hasDerivAt

theorem II_deriv {a : ℝ} {h : ℝ → ℂ} (hh : Continuous h) : deriv (II a h) = h :=
  funext fun t => (II_hasDerivAt hh t).deriv

theorem II_contDiff {a : ℝ} {h : ℝ → ℂ} (hh : Continuous h) : ContDiff ℝ 1 (II a h) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (II_hasDerivAt hh t).differentiableAt, by rw [II_deriv hh]; exact hh⟩

theorem II_vN {a b : ℝ} {h : ℝ → ℂ} (hh : Continuous h) : vN a b (II a h) = ∫ t in a..b, ‖h t‖ := by
  rw [vN, II_deriv hh]
  simp [II]

theorem II_add {a : ℝ} {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    II a (f + g) = II a f + II a g := by
  funext t
  simp only [II, Pi.add_apply]
  exact intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem II_smul {a : ℝ} (z : ℂ) (f : ℝ → ℂ) : II a (z • f) = z • II a f := by
  funext t
  simp only [II, Pi.smul_apply]
  exact intervalIntegral.integral_smul z f

theorem II_tsupport {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) {g : ℝ → ℂ} (hg : Continuous g)
    (hs : tsupport g ⊆ Set.Ioo c d) (h0 : ∫ t in a..b, g t = 0) : tsupport (II a g) ⊆ Set.Ioo c d := by
  rcases (tsupport g).eq_empty_or_nonempty with he | hne
  · have : g = 0 := tsupport_eq_empty_iff.1 he
    subst this
    have : II a (0 : ℝ → ℂ) = 0 := by funext t; simp [II]
    rw [this, tsupport_eq_empty_iff.2 rfl]
    exact Set.empty_subset _
  · have hK : IsCompact (tsupport g) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) (hs.trans Set.Ioo_subset_Icc_self)
    have h1 := hs (hK.sInf_mem hne)
    have h2 := hs (hK.sSup_mem hne)
    have h3 : ∀ u, u < sInf (tsupport g) → g u = 0 := fun u hu => by
      by_contra hc
      exact absurd (csInf_le hK.bddBelow (subset_tsupport g hc)) (not_le.2 hu)
    have h4 : ∀ u, sSup (tsupport g) < u → g u = 0 := fun u hu => by
      by_contra hc
      exact absurd (le_csSup hK.bddAbove (subset_tsupport g hc)) (not_le.2 hu)
    have h5 : tsupport (II a g) ⊆ Set.Icc (sInf (tsupport g)) (sSup (tsupport g)) := by
      refine closure_minimal ?_ isClosed_Icc
      intro t ht
      by_contra hc
      apply ht
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
      rcases hc with hc | hc
      · have : ∫ s in a..t, g s = ∫ s in a..t, (0 : ℂ) := by
          refine intervalIntegral.integral_congr fun u hu => h3 u ?_
          rcases Set.mem_uIcc.1 hu with hu | hu
          · exact hu.2.trans_lt hc
          · exact hu.2.trans_lt (hac.trans_lt h1.1)
        simpa [II] using this
      · have : ∫ s in b..t, g s = ∫ s in b..t, (0 : ℂ) := by
          refine intervalIntegral.integral_congr fun u hu => h4 u ?_
          rcases Set.mem_uIcc.1 hu with hu | hu
          · exact (h2.2.trans_le hdb).trans_le hu.1
          · exact hc.trans_le hu.1
        have h6 := intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable (μ := volume) a b) (hg.intervalIntegrable b t)
        rw [h0, this] at h6
        simpa [II] using h6.symm
    exact h5.trans fun t ht => ⟨h1.1.trans_le ht.1, ht.2.trans_lt h2.2⟩

theorem exists_bump {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t, 0 ≤ w t) ∧ tsupport w ⊆ Set.Ioo c d ∧ ∫ t in a..b, w t = 1 := by
  let φ : ContDiffBump ((c + d) / 2 : ℝ) := ⟨(d - c) / 8, (d - c) / 4, by linarith, by linarith⟩
  have hs : tsupport (φ.normed volume) ⊆ Set.Ioo c d := by
    rw [φ.tsupport_normed_eq]
    intro t ht
    rw [Real.closedBall_eq_Icc] at ht
    have h1 : t ≥ (c + d) / 2 - (d - c) / 4 := ht.1
    have h2 : t ≤ (c + d) / 2 + (d - c) / 4 := ht.2
    constructor <;> linarith
  refine ⟨φ.normed volume, φ.continuous_normed, fun t => φ.nonneg_normed t, hs, ?_⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset, φ.integral_normed]
  intro t ht
  have := hs (subset_tsupport _ ht)
  exact ⟨hac.trans_lt this.1, this.2.le.trans hdb⟩

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem PP.base {a b c d ε : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hε : 0 < ε) {J : (ℝ → ℂ) → X}
    (hadd : ∀ f g, Continuous f → Continuous g → J (f + g) = J f + J g)
    (hsmul : ∀ (z : ℂ) f, Continuous f → J (z • f) = z • J f)
    (H : ∀ g, Continuous g → tsupport (II a g) ⊆ Set.Ioo c d → ‖J g‖ ≤ ε / 2 * ∫ t in a..b, ‖g t‖) :
    PP a b J ε (Set.Ioo c d) := by
  obtain ⟨w, hw, hw0, hws, hw1⟩ := exists_bump hac hcd hdb
  have hab : a ≤ b := hac.trans (hcd.le.trans hdb)
  have hW : Continuous (fun t => (w t : ℂ)) := by fun_prop
  refine ⟨Submodule.span ℂ {J (fun t => (w t : ℂ))}, Submodule.fg_span_singleton _, fun h hh hs η hη => ?_⟩
  set z : ℂ := ∫ t in a..b, h t with hz
  have hg : Continuous (h + (-z) • (fun t => (w t : ℂ))) := hh.add (hW.const_smul _)
  have hgs : tsupport (h + (-z) • (fun t => (w t : ℂ))) ⊆ Set.Ioo c d := by
    have : tsupport (h + (-z) • (fun t => (w t : ℂ))) ⊆ tsupport h ∪ tsupport w := by
      refine closure_minimal ?_ ((isClosed_tsupport h).union (isClosed_tsupport w))
      intro t ht
      by_contra hc
      rw [Set.mem_union, not_or] at hc
      apply ht
      simp [image_eq_zero_of_notMem_tsupport hc.1, image_eq_zero_of_notMem_tsupport hc.2]
    exact this.trans (Set.union_subset hs hws)
  have hg0 : ∫ t in a..b, (h + (-z) • (fun t => (w t : ℂ))) t = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_add (hh.intervalIntegrable _ _)
      ((hW.const_mul (-z)).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, hw1, ← hz]
    simp
  have hgn : ∫ t in a..b, ‖(h + (-z) • (fun t => (w t : ℂ))) t‖ ≤ 2 * ∫ t in a..b, ‖h t‖ := by
    calc ∫ t in a..b, ‖(h + (-z) • (fun t => (w t : ℂ))) t‖
        ≤ ∫ t in a..b, (‖h t‖ + ‖z‖ * w t) := by
          refine intervalIntegral.integral_mono hab (hg.norm.intervalIntegrable _ _)
            ((hh.norm.add (hw.const_mul _)).intervalIntegrable _ _) fun t => ?_
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp [abs_of_nonneg (hw0 t)]
      _ = (∫ t in a..b, ‖h t‖) + ‖z‖ := by
          rw [intervalIntegral.integral_add (hh.norm.intervalIntegrable _ _)
            ((hw.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hw1, mul_one]
      _ ≤ 2 * ∫ t in a..b, ‖h t‖ := by
          have := intervalIntegral.norm_integral_le_integral_norm (f := h) (μ := volume) hab
          rw [← hz] at this
          linarith
  have key := H _ hg (II_tsupport hac hdb hg hgs hg0)
  rw [hadd _ _ hh (hW.const_smul _), hsmul _ _ hW] at key
  refine ⟨z • J (fun t => (w t : ℂ)), Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  have e : J h - z • J (fun t => (w t : ℂ)) = J h + (-z) • J (fun t => (w t : ℂ)) := by
    rw [neg_smul, sub_eq_add_neg]
  rw [e]
  have := mul_le_mul_of_nonneg_left hgn (half_pos hε).le
  linarith

end

theorem split_norm {a b : ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ) (h01 : ∀ t, χ t ∈ Set.Icc (0 : ℝ) 1)
    {h : ℝ → ℂ} (hh : Continuous h) :
    (∫ t in a..b, ‖(χ t : ℂ) * h t‖) + (∫ t in a..b, ‖((1 - χ t : ℝ) : ℂ) * h t‖) = ∫ t in a..b, ‖h t‖ := by
  rw [← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 := (h01 t).1
    have h2 := (h01 t).2
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, Real.norm_of_nonneg (sub_nonneg.2 h2)]
    ring
  · exact (by fun_prop : Continuous fun t => ‖(χ t : ℂ) * h t‖).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t => ‖((1 - χ t : ℝ) : ℂ) * h t‖).intervalIntegrable _ _

theorem exists_cut {a b : ℝ} {h : ℝ → ℂ} (hh : Continuous h) (s : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ t, χ t ∈ Set.Icc (0 : ℝ) 1) ∧ s ∉ tsupport χ ∧
      ∫ t in a..b, ‖((1 - χ t : ℝ) : ℂ) * h t‖ ≤ η := by
  let χ : ℕ → ℝ → ℝ := fun n t => max 0 (min 1 (n * |t - s| - 1))
  have hχ : ∀ n, Continuous (χ n) := fun n => by fun_prop
  have h01 : ∀ n t, χ n t ∈ Set.Icc (0 : ℝ) 1 := fun n t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlim : Tendsto (fun n => ∫ t in a..b, ‖((1 - χ n t : ℝ) : ℂ) * h t‖) atTop
      (𝓝 (∫ t in a..b, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => ‖h t‖) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable ?_
      have := hχ n
      fun_prop
    · refine Eventually.of_forall fun n => Eventually.of_forall fun t _ => ?_
      have h1 := (h01 n t).1
      have h2 := (h01 n t).2
      rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 h2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · exact hh.norm.intervalIntegrable _ _
    · filter_upwards [(Set.countable_singleton s).ae_notMem volume] with t ht _
      have hpos : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 ht)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈2 / |t - s|⌉₊] with n hn
      have h1 : 2 / |t - s| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
      rw [div_le_iff₀ hpos] at h1
      have h2 : χ n t = 1 := by
        have : min 1 ((n : ℝ) * |t - s| - 1) = 1 := min_eq_left (by linarith)
        simp only [χ, this]
        exact max_eq_right zero_le_one
      simp [h2]
  rw [intervalIntegral.integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hη)).exists
  refine ⟨χ n, hχ n, h01 n, fun hs => ?_, le_of_lt hn⟩
  have : tsupport (χ n) ⊆ {t | 1 ≤ n * |t - s|} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    intro t ht
    by_contra hc
    rw [Set.mem_ofPred_eq, not_le] at hc
    exact ht (max_eq_left ((min_le_right _ _).trans (by linarith)))
  have h3 := this hs
  rw [Set.mem_ofPred_eq, sub_self, abs_zero, mul_zero] at h3
  linarith

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem PP.mono {a b ε : ℝ} {J : (ℝ → ℂ) → X} {U V : Set ℝ} (h : PP a b J ε V) (hUV : U ⊆ V) :
    PP a b J ε U := by
  obtain ⟨F, hF, H⟩ := h
  exact ⟨F, hF, fun h hh hs => H h hh (hs.trans hUV)⟩

omit [NormedSpace ℂ X] in
theorem split_J {J : (ℝ → ℂ) → X} (hadd : ∀ f g, Continuous f → Continuous g → J (f + g) = J f + J g)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {h : ℝ → ℂ} (hh : Continuous h) :
    J h = J (fun t => (χ t : ℂ) * h t) + J (fun t => ((1 - χ t : ℝ) : ℂ) * h t) := by
  rw [← hadd _ _ (by fun_prop) (by fun_prop)]
  congr 1
  funext t
  simp only [Pi.add_apply]
  push_cast
  ring

theorem PP.union {a b ε : ℝ} {J : (ℝ → ℂ) → X}
    (hadd : ∀ f g, Continuous f → Continuous g → J (f + g) = J f + J g)
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (h1 : PP a b J ε U) (h2 : PP a b J ε V) :
    PP a b J ε (U ∪ V) := by
  obtain ⟨F, hF, H⟩ := h1
  obtain ⟨G, hG, K⟩ := h2
  refine ⟨F ⊔ G, hF.sup hG, fun h hh hs η hη => ?_⟩
  have hdis : Disjoint (tsupport h ∩ Uᶜ) (tsupport h ∩ Vᶜ) := by
    rw [Set.disjoint_left]
    rintro t ⟨ht, h1⟩ ⟨_, h2⟩
    exact (hs ht).elim h1 h2
  obtain ⟨φ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed
    ((isClosed_tsupport h).inter hU.isClosed_compl) ((isClosed_tsupport h).inter hV.isClosed_compl) hdis
  let χ : ℝ → ℝ := fun t => max 0 (min 1 (3 * φ t - 1))
  have hχ : Continuous χ := by fun_prop
  have hχ01 : ∀ t, χ t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have s1 : tsupport (fun t => (χ t : ℂ) * h t) ⊆ U := by
    have : tsupport (fun t => (χ t : ℂ) * h t) ⊆ tsupport h ∩ {t | 1 ≤ 3 * φ t} := by
      refine closure_minimal ?_ ((isClosed_tsupport h).inter (isClosed_le continuous_const (by fun_prop)))
      intro t ht
      rw [Function.mem_support] at ht
      refine ⟨subset_tsupport _ (right_ne_zero_of_mul ht), ?_⟩
      by_contra hc
      rw [Set.mem_ofPred_eq, not_le] at hc
      apply left_ne_zero_of_mul ht
      have : χ t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp [this]
    intro t ht
    by_contra hc
    have h2 : 1 ≤ 3 * φ t := (this ht).2
    have h3 : φ t = 0 := h0 ⟨(this ht).1, hc⟩
    rw [h3] at h2
    norm_num at h2
  have s2 : tsupport (fun t => ((1 - χ t : ℝ) : ℂ) * h t) ⊆ V := by
    have : tsupport (fun t => ((1 - χ t : ℝ) : ℂ) * h t) ⊆ tsupport h ∩ {t | 3 * φ t ≤ 2} := by
      refine closure_minimal ?_ ((isClosed_tsupport h).inter (isClosed_le (by fun_prop) continuous_const))
      intro t ht
      rw [Function.mem_support] at ht
      refine ⟨subset_tsupport _ (right_ne_zero_of_mul ht), ?_⟩
      by_contra hc
      rw [Set.mem_ofPred_eq, not_le] at hc
      apply left_ne_zero_of_mul ht
      have : χ t = 1 := by
        have h4 : min 1 (3 * φ t - 1) = 1 := min_eq_left (by linarith)
        simp only [χ, h4]
        exact max_eq_right zero_le_one
      simp [this]
    intro t ht
    by_contra hc
    have h2 : 3 * φ t ≤ 2 := (this ht).2
    have h3 : φ t = 1 := h1 ⟨(this ht).1, hc⟩
    rw [h3] at h2
    norm_num at h2
  obtain ⟨k, hk, hk'⟩ := H _ (by fun_prop) s1 (η / 2) (by positivity)
  obtain ⟨l, hl, hl'⟩ := K _ (by fun_prop) s2 (η / 2) (by positivity)
  refine ⟨k + l, add_mem (Submodule.mem_sup_left hk) (Submodule.mem_sup_right hl), ?_⟩
  rw [split_J hadd hχ hh, add_sub_add_comm, ← split_norm hχ hχ01 hh (a := a) (b := b)]
  refine (norm_add_le _ _).trans ?_
  linarith

theorem PP.punct {a b ε D : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hD : 0 ≤ D) {J : (ℝ → ℂ) → X}
    (hadd : ∀ f g, Continuous f → Continuous g → J (f + g) = J f + J g)
    (hbd : ∀ f, Continuous f → ‖J f‖ ≤ D * ∫ t in a..b, ‖f t‖)
    {U : Set ℝ} (s : ℝ) (h1 : PP a b J ε (U \ {s})) : PP a b J ε U := by
  obtain ⟨F, hF, H⟩ := h1
  refine ⟨F, hF, fun h hh hs η hη => ?_⟩
  obtain ⟨χ, hχ, h01, hsχ, hint⟩ := exists_cut (a := a) (b := b) hh s (η := η / (2 * (D + 1))) (by positivity)
  have hsub : tsupport (fun t => (χ t : ℂ) * h t) ⊆ U \ {s} := by
    have : tsupport (fun t => (χ t : ℂ) * h t) ⊆ tsupport h ∩ tsupport χ := by
      refine closure_minimal ?_ ((isClosed_tsupport h).inter (isClosed_tsupport χ))
      intro t ht
      rw [Function.mem_support] at ht
      refine ⟨subset_tsupport _ (right_ne_zero_of_mul ht), subset_tsupport _ fun hc => ?_⟩
      apply left_ne_zero_of_mul ht
      simp [hc]
    intro t ht
    refine ⟨hs (this ht).1, fun hc => hsχ ?_⟩
    rw [← Set.mem_singleton_iff.1 hc]
    exact (this ht).2
  obtain ⟨k, hk, hk'⟩ := H _ (by fun_prop) hsub (η / 2) (by positivity)
  refine ⟨k, hk, ?_⟩
  have h2 := hbd (fun t => ((1 - χ t : ℝ) : ℂ) * h t) (by fun_prop)
  have h3 : D * (∫ t in a..b, ‖((1 - χ t : ℝ) : ℂ) * h t‖) ≤ η / 2 := by
    refine (mul_le_mul_of_nonneg_left hint hD).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 := split_norm hχ h01 hh (a := a) (b := b)
  have h5 : 0 ≤ ∫ t in a..b, ‖((1 - χ t : ℝ) : ℂ) * h t‖ :=
    intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
  have h6 := mul_nonneg hε.le h5
  rw [split_J hadd hχ hh, add_sub_right_comm, ← h4, mul_add]
  refine (norm_add_le _ _).trans ?_
  linarith

end

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem PP_univ {a b ε D : ℝ} (hab : a < b) (hε : 0 < ε) (hD : 0 ≤ D) {J : (ℝ → ℂ) → X}
    (hadd : ∀ f g, Continuous f → Continuous g → J (f + g) = J f + J g)
    (hsmul : ∀ (z : ℂ) f, Continuous f → J (z • f) = z • J f)
    (hbd : ∀ f, Continuous f → ‖J f‖ ≤ D * ∫ t in a..b, ‖f t‖)
    (hloc : ∀ s, ∃ δ > 0, ∀ g, Continuous g →
      (tsupport (II a g) ⊆ Set.Ioo (s - δ) s ∨ tsupport (II a g) ⊆ Set.Ioo s (s + δ)) →
      ‖J g‖ ≤ ε / 2 * ∫ t in a..b, ‖g t‖) :
    PP a b J ε Set.univ := by
  have triv : ∀ U : Set ℝ, (∀ t ∈ U, t ∉ Set.Icc a b) → PP a b J ε U := by
    intro U hU
    refine ⟨⊥, Submodule.fg_bot, fun h hh hs η hη => ⟨0, Submodule.zero_mem _, ?_⟩⟩
    have h0 : ∫ t in a..b, ‖h t‖ = ∫ t in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab.le] at ht
      have : h t = 0 := by
        by_contra hc
        exact hU t (hs (subset_tsupport _ hc)) ht
      simp [this]
    have := hbd h hh
    rw [h0, intervalIntegral.integral_zero, mul_zero] at this ⊢
    rw [sub_zero]
    linarith
  have loc : ∀ s ∈ Set.Icc a b, ∃ δ > 0, PP a b J ε (Set.Ioo (s - δ) (s + δ)) := by
    intro s hs
    obtain ⟨δ, hδ, H⟩ := hloc s
    have hl : ∃ δ' > 0, PP a b J ε (Set.Ioo (s - δ') s) := by
      rcases hs.1.eq_or_lt with h | h
      · exact ⟨1, one_pos, triv _ fun t ht hc => absurd (hc.1.trans_lt ht.2) (by rw [h]; exact lt_irrefl _)⟩
      · have h1 := min_le_left δ (s - a)
        have h2 := min_le_right δ (s - a)
        have h3 : 0 < min δ (s - a) := lt_min hδ (sub_pos.2 h)
        exact ⟨min δ (s - a), h3, PP.base (by linarith) (by linarith) hs.2 hε hadd hsmul
          fun g hg hgs => H g hg (Or.inl (hgs.trans (Set.Ioo_subset_Ioo_left (by linarith))))⟩
    have hr : ∃ δ' > 0, PP a b J ε (Set.Ioo s (s + δ')) := by
      rcases hs.2.eq_or_lt with h | h
      · exact ⟨1, one_pos, triv _ fun t ht hc => absurd (ht.1.trans_le hc.2) (by rw [h]; exact lt_irrefl _)⟩
      · have h1 := min_le_left δ (b - s)
        have h2 := min_le_right δ (b - s)
        have h3 : 0 < min δ (b - s) := lt_min hδ (sub_pos.2 h)
        exact ⟨min δ (b - s), h3, PP.base hs.1 (by linarith) (by linarith) hε hadd hsmul
          fun g hg hgs => H g hg (Or.inr (hgs.trans (Set.Ioo_subset_Ioo_right (by linarith))))⟩
    obtain ⟨δ₁, h1, P1⟩ := hl
    obtain ⟨δ₂, h2, P2⟩ := hr
    refine ⟨min δ₁ δ₂, lt_min h1 h2, PP.punct hab.le hε hD hadd hbd s
      ((PP.union hadd isOpen_Ioo isOpen_Ioo P1 P2).mono ?_)⟩
    rintro t ⟨ht, hts⟩
    have h3 := min_le_left δ₁ δ₂
    have h4 := min_le_right δ₁ δ₂
    rcases lt_or_gt_of_ne (show t ≠ s from hts) with h | h
    · exact Or.inl ⟨by linarith [ht.1], h⟩
    · exact Or.inr ⟨h, by linarith [ht.2]⟩
  obtain ⟨U, hU, hsub, hP⟩ : ∃ U, IsOpen U ∧ Set.Icc a b ⊆ U ∧ PP a b J ε U := by
    refine isCompact_Icc.induction_on (p := fun S => ∃ U, IsOpen U ∧ S ⊆ U ∧ PP a b J ε U) ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, subset_rfl, triv _ fun t ht => absurd ht (Set.notMem_empty t)⟩
    · rintro S S' hSS ⟨U, hU, h1, h2⟩
      exact ⟨U, hU, hSS.trans h1, h2⟩
    · rintro S S' ⟨U, hU, h1, h2⟩ ⟨V, hV, h3, h4⟩
      exact ⟨U ∪ V, hU.union hV, Set.union_subset_union h1 h3, PP.union hadd hU hV h2 h4⟩
    · intro s hs
      obtain ⟨δ, hδ, hP⟩ := loc s hs
      exact ⟨Set.Ioo (s - δ) (s + δ), mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (by linarith) (by linarith)), _, isOpen_Ioo, subset_rfl, hP⟩
  refine (PP.union hadd hU isClosed_Icc.isOpen_compl hP
    (triv (Set.Icc a b)ᶜ fun t ht => ht)).mono fun t _ => ?_
  by_cases h : t ∈ Set.Icc a b
  · exact Or.inl (hsub h)
  · exact Or.inr h

/-- total boundedness from finite-dimensional approximation -/
theorem totallyBounded_of_approx {S : Set X} {R : ℝ} (hR : ∀ y ∈ S, ‖y‖ ≤ R)
    (h : ∀ ε > 0, ∃ F : Submodule ℂ X, F.FG ∧ ∀ y ∈ S, ∃ k ∈ F, ‖y - k‖ ≤ ε) : TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨F, hF, H⟩ := h (ε / 2) (by positivity)
  have : FiniteDimensional ℂ F := Module.Finite.iff_fg.2 hF
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  have hc : IsCompact ((fun y : F => (y : X)) '' Metric.closedBall 0 (R + ε / 2)) :=
    (isCompact_closedBall _ _).image continuous_subtype_val
  obtain ⟨t, ht, hsub⟩ := Metric.totallyBounded_iff.1 hc.totallyBounded (ε / 2) (by positivity)
  refine ⟨t, ht, fun y hy => ?_⟩
  obtain ⟨k, hk, hyk⟩ := H y hy
  have hkn : ‖k‖ ≤ R + ε / 2 := by
    have h1 : ‖k‖ ≤ ‖y‖ + ‖y - k‖ := by
      calc ‖k‖ = ‖y - (y - k)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith [hR y hy]
  have hk' := hsub ⟨⟨k, hk⟩, by simpa using hkn, rfl⟩
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hk' ⊢
  obtain ⟨z, hz, hkz⟩ := hk'
  refine ⟨z, hz, ?_⟩
  calc dist y z ≤ dist y k + dist k z := dist_triangle _ _ _
    _ < ε := by rw [dist_eq_norm y k]; linarith

/-- the soft step: norm totally bounded sets have weakly compact weak closure -/
theorem isCompact_weak_closure [CompleteSpace X] {S : Set X} (hS : TotallyBounded S) :
    IsCompact (closure ((fun y => toWeakSpace ℂ X y) '' S)) := by
  have hc : IsCompact (closure S) := hS.closure.isCompact_of_isClosed isClosed_closure
  have h1 : IsCompact ((fun y => toWeakSpace ℂ X y) '' closure S) :=
    hc.image (toWeakSpaceCLM ℂ X).continuous
  exact h1.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono subset_closure) h1.isClosed)

theorem poly_eq (a : ℝ) (q : Polynomial ℂ) : (fun t : ℝ => q.eval (t : ℂ)) =
    (fun t : ℝ => (C (q.eval (a : ℂ))).eval (t : ℂ)) + II a (fun t : ℝ => q.derivative.eval (t : ℂ)) := by
  funext t
  have h1 : ∫ s in a..t, q.derivative.eval (s : ℂ) = q.eval (t : ℂ) - q.eval (a : ℂ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => q.eval (s : ℂ))
      (fun s _ => (q.hasDerivAt (s : ℂ)).comp_ofReal) ?_
    exact (q.derivative.continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _
  simp only [Pi.add_apply, II, eval_C, h1]
  ring

theorem compactOrbits_of_locSmall [CompleteSpace X] {a b : ℝ} (hab : a < b) {T : X →L[ℂ] X} {C : ℝ} (hC : 0 < C)
    {Φ : (ℝ → ℂ) → (X →L[ℂ] X)} (hΦ : Calc a b T C Φ) (hL : LocSmall a b Φ) : compactOrbitsOn a b T := by
  intro x
  let J : (ℝ → ℂ) → X := fun h => Φ (II a h) x
  have hadd : ∀ f g, Continuous f → Continuous g → J (f + g) = J f + J g := fun f g hf hg => by
    simp only [J, II_add hf hg, hΦ.add _ _ (II_contDiff hf) (II_contDiff hg), add_apply]
  have hsmul : ∀ (z : ℂ) f, Continuous f → J (z • f) = z • J f := fun z f hf => by
    simp only [J, II_smul, hΦ.smul _ _ (II_contDiff hf), smul_apply]
  have hD : 0 ≤ C * ‖x‖ := by positivity
  have hbd : ∀ f, Continuous f → ‖J f‖ ≤ (C * ‖x‖) * ∫ t in a..b, ‖f t‖ := fun f hf => by
    have h1 := hΦ.bound _ (II_contDiff (a := a) hf)
    rw [II_vN hf] at h1
    calc ‖J f‖ ≤ ‖Φ (II a f)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ∫ t in a..b, ‖f t‖) * ‖x‖ := by gcongr
      _ = _ := by ring
  have hloc : ∀ ε > 0, ∀ s, ∃ δ > 0, ∀ g, Continuous g →
      (tsupport (II a g) ⊆ Set.Ioo (s - δ) s ∨ tsupport (II a g) ⊆ Set.Ioo s (s + δ)) →
      ‖J g‖ ≤ ε / 2 * ∫ t in a..b, ‖g t‖ := by
    intro ε hε s
    obtain ⟨δ, hδ, H⟩ := hL x s (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun g hg hgs => ?_⟩
    have hV : 0 ≤ ∫ t in a..b, ‖g t‖ := intervalIntegral.integral_nonneg hab.le fun t _ => norm_nonneg _
    rcases hV.eq_or_lt with h0 | h0
    · have := hbd g hg
      rw [← h0, mul_zero] at this ⊢
      exact this
    · set V := ∫ t in a..b, ‖g t‖ with hVd
      have hcg : Continuous ((V⁻¹ : ℂ) • g) := hg.const_smul _
      have hsub : tsupport (II a ((V⁻¹ : ℂ) • g)) ⊆ tsupport (II a g) := by
        rw [II_smul]
        exact closure_mono (Function.support_const_smul_subset _ _)
      have hn : ‖(V⁻¹ : ℂ)‖ = V⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hV]
      have hv : vN a b (II a ((V⁻¹ : ℂ) • g)) ≤ 1 := by
        rw [II_vN hcg]
        simp only [Pi.smul_apply, norm_smul, hn]
        rw [intervalIntegral.integral_const_mul, ← hVd, inv_mul_cancel₀ h0.ne']
      have h2 : ‖J ((V⁻¹ : ℂ) • g)‖ ≤ ε / 2 :=
        H _ (II_contDiff hcg) (hgs.imp hsub.trans hsub.trans) hv
      rw [hsmul _ _ hg, norm_smul, hn, inv_mul_le_iff₀ h0] at h2
      linarith
  have hq : ∀ q : Polynomial ℂ, (aeval T q) x =
      q.eval (a : ℂ) • x + J (fun t : ℝ => q.derivative.eval (t : ℂ)) := by
    intro q
    have hc : Continuous (fun t : ℝ => q.derivative.eval (t : ℂ)) :=
      q.derivative.continuous.comp Complex.continuous_ofReal
    have hk : ContDiff ℝ 1 (fun t : ℝ => (Polynomial.C (q.eval (a : ℂ))).eval (t : ℂ)) := by
      simp only [eval_C]
      exact contDiff_const
    rw [← hΦ.poly q, poly_eq a q, hΦ.add _ _ hk (II_contDiff hc), hΦ.poly, aeval_C,
      add_apply, Algebra.algebraMap_eq_smul_one]
    rfl
  have hset : (fun q : Polynomial ℂ => toWeakSpace ℂ X ((aeval T q) x)) '' {q | acNorm a b q ≤ 1} =
      (fun y => toWeakSpace ℂ X y) '' ((fun q : Polynomial ℂ => (aeval T q) x) '' {q | acNorm a b q ≤ 1}) := by
    rw [Set.image_image]
  rw [hset]
  refine isCompact_weak_closure (totallyBounded_of_approx (R := ‖x‖ + C * ‖x‖) ?_ ?_)
  all_goals
    have hparts : ∀ q : Polynomial ℂ, acNorm a b q ≤ 1 → ‖q.eval (a : ℂ)‖ ≤ 1 ∧
        ∫ t in a..b, ‖q.derivative.eval (t : ℂ)‖ ≤ 1 := by
      intro q hq
      have h1 : 0 ≤ ∫ t in a..b, ‖q.derivative.eval (t : ℂ)‖ :=
        intervalIntegral.integral_nonneg hab.le fun t _ => norm_nonneg _
      have h2 := norm_nonneg (q.eval (a : ℂ))
      unfold acNorm at hq
      constructor <;> linarith
  · rintro y ⟨q, hq1, rfl⟩
    obtain ⟨h1, h2⟩ := hparts q hq1
    have hc : Continuous (fun t : ℝ => q.derivative.eval (t : ℂ)) :=
      q.derivative.continuous.comp Complex.continuous_ofReal
    simp only [hq q]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    · exact (hbd _ hc).trans (mul_le_of_le_one_right hD h2)
  · intro ε hε
    obtain ⟨F, hF, H⟩ := PP_univ hab (half_pos hε) hD hadd hsmul hbd (hloc (ε / 2) (half_pos hε))
    refine ⟨Submodule.span ℂ {x} ⊔ F, (Submodule.fg_span_singleton _).sup hF, ?_⟩
    rintro y ⟨q, hq1, rfl⟩
    obtain ⟨h1, h2⟩ := hparts q hq1
    have hc : Continuous (fun t : ℝ => q.derivative.eval (t : ℂ)) :=
      q.derivative.continuous.comp Complex.continuous_ofReal
    obtain ⟨k, hk, hk'⟩ := H _ hc (Set.subset_univ _) (ε / 2) (half_pos hε)
    refine ⟨q.eval (a : ℂ) • x + k, add_mem (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right hk), ?_⟩
    simp only [hq q, add_sub_add_left_eq_sub]
    have := mul_le_mul_of_nonneg_left h2 (half_pos hε).le
    linarith

end

end TB

namespace TB
section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]



theorem hi_alt (h1 : HI X) {A B S' : X →L[ℂ] X} (hA : S' * A = A) (hB : S' * (1 - B) = 0) :
    FiniteDimensional ℂ (LinearMap.range (A : X →ₗ[ℂ] X)) ∨
      FiniteDimensional ℂ (LinearMap.range ((1 - B : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  let H : Submodule ℂ X := LinearMap.ker ((S' * S' - S' : X →L[ℂ] X) : X →ₗ[ℂ] X)
  have hH : ∀ x, x ∈ H ↔ S' (S' x) = S' x := fun x => by
    simp [H, sub_eq_zero]
  have hcl : IsClosed (H : Set X) := (S' * S' - S').isClosed_ker
  have hmaps : ∀ x ∈ H, S' x ∈ H := fun x hx => by
    rw [hH] at hx ⊢; exact congrArg S' hx
  let P : H →L[ℂ] H := (S'.comp H.subtypeL).codRestrict H (fun x => hmaps x x.2)
  have hP : P ∘L P = P := ContinuousLinearMap.ext fun x => Subtype.ext ((hH x).1 x.2)
  rcases h1 H hcl P hP with h | h
  · left
    have := h
    have hle : LinearMap.range (A : X →ₗ[ℂ] X) ≤ (LinearMap.range (P : H →ₗ[ℂ] H)).map H.subtype := by
      rintro _ ⟨x, rfl⟩
      have hAx : S' (A x) = A x := DFunLike.congr_fun hA x
      have hm : A x ∈ H := (hH _).2 (congrArg S' hAx)
      exact ⟨P ⟨A x, hm⟩, ⟨_, rfl⟩, hAx⟩
    exact Submodule.finiteDimensional_of_le hle
  · right
    have := h
    have hle : LinearMap.range ((1 - B : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤
        (LinearMap.ker (P : H →ₗ[ℂ] H)).map H.subtype := by
      rintro _ ⟨x, rfl⟩
      have hAx : S' ((1 - B) x) = 0 := DFunLike.congr_fun hB x
      have hm : (1 - B) x ∈ H := (hH _).2 (by rw [hAx, map_zero])
      exact ⟨⟨(1 - B) x, hm⟩, LinearMap.mem_ker.2 (Subtype.ext hAx), rfl⟩
    exact Submodule.finiteDimensional_of_le hle

theorem exists_min_nat (f : ℕ → ℕ) : ∃ M, ∀ n, f M ≤ f n := by
  obtain ⟨M, hM⟩ := Nat.sInf_mem (Set.range_nonempty f)
  exact ⟨M, fun n => hM ▸ Nat.sInf_le ⟨n, rfl⟩⟩

theorem const_of_cofin (S : ℕ → X →L[ℂ] X)
    (hS : ∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) (N : ℕ)
    (hN : FiniteDimensional ℂ (LinearMap.range ((1 - S N : X →L[ℂ] X) : X →ₗ[ℂ] X))) :
    ∃ M, ∀ m, M ≤ m → S m = S M := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → X →L[ℂ] X, ∀ k, R k = 1 - S k := ⟨_, fun k => rfl⟩
  rw [← hRdef] at hN
  have hR : ∀ k m, k < m → R k * R m = R m ∧ R m * R k = R m := by
    intro k m h
    obtain ⟨h1, h2⟩ := hS k m h
    rw [hRdef, hRdef]
    constructor
    · calc (1 - S k) * (1 - S m) = 1 - S k - S m + S k * S m := by noncomm_ring
        _ = 1 - S m := by rw [h1]; abel
    · calc (1 - S m) * (1 - S k) = 1 - S k - S m + S m * S k := by noncomm_ring
        _ = 1 - S m := by rw [h2]; abel
  have hle : ∀ k m, k < m →
      LinearMap.range (R m : X →ₗ[ℂ] X) ≤ LinearMap.range (R k : X →ₗ[ℂ] X) := by
    rintro k m h _ ⟨x, rfl⟩
    exact ⟨R m x, DFunLike.congr_fun (hR k m h).1 x⟩
  have hfd : ∀ m, N ≤ m → FiniteDimensional ℂ (LinearMap.range (R m : X →ₗ[ℂ] X)) := by
    intro m hm
    rcases hm.eq_or_lt with rfl | h
    · exact hN
    · have := hN
      exact Submodule.finiteDimensional_of_le (hle _ _ h)
  obtain ⟨j, hj⟩ := exists_min_nat
    (fun j => Module.finrank ℂ (LinearMap.range (R (N + j) : X →ₗ[ℂ] X)))
  have heq : ∀ m, N + j ≤ m →
      LinearMap.range (R m : X →ₗ[ℂ] X) = LinearMap.range (R (N + j) : X →ₗ[ℂ] X) := by
    intro m hm
    rcases hm.eq_or_lt with h | h
    · rw [h]
    · have := hfd (N + j) (by omega)
      refine Submodule.eq_of_le_of_finrank_le (hle _ _ h) ?_
      have := hj (m - N)
      rwa [Nat.add_sub_cancel' (by omega : N ≤ m)] at this
  refine ⟨N + j + 1, fun m hm => ?_⟩
  rcases hm.eq_or_lt with h | h
  · rw [h]
  have hRR : R m = R (N + j + 1) := by
    ext x
    have hx : R (N + j + 1) x ∈ LinearMap.range (R (m + 1) : X →ₗ[ℂ] X) := by
      rw [heq (m + 1) (by omega), ← heq (N + j + 1) (by omega)]
      exact ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hx
    have hz' : R (m + 1) z = R (N + j + 1) x := hz
    have e1 : R m (R (m + 1) z) = R (m + 1) z := DFunLike.congr_fun (hR m (m + 1) (by omega)).1 z
    have e2 : R m (R (N + j + 1) x) = R m x := DFunLike.congr_fun (hR _ m h).2 x
    rw [← e2, ← hz', e1]
  rw [hRdef, hRdef] at hRR
  exact sub_right_injective hRR

theorem const_of_fin (S : ℕ → X →L[ℂ] X)
    (hS : ∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) (W : Submodule ℂ X)
    [FiniteDimensional ℂ W] (hW : ∀ n, LinearMap.range (S n : X →ₗ[ℂ] X) ≤ W) :
    ∃ M, ∀ m, M ≤ m → S m = S M := by
  have hle : ∀ k m, k < m →
      LinearMap.range (S k : X →ₗ[ℂ] X) ≤ LinearMap.range (S m : X →ₗ[ℂ] X) := by
    rintro k m h _ ⟨x, rfl⟩
    exact ⟨S k x, DFunLike.congr_fun (hS k m h).2 x⟩
  obtain ⟨M, hM⟩ := exists_min_nat
    (fun j => Module.finrank ℂ W - Module.finrank ℂ (LinearMap.range (S j : X →ₗ[ℂ] X)))
  have heq : ∀ m, M ≤ m →
      LinearMap.range (S M : X →ₗ[ℂ] X) = LinearMap.range (S m : X →ₗ[ℂ] X) := by
    intro m hm
    rcases hm.eq_or_lt with h | h
    · rw [h]
    · have := Submodule.finiteDimensional_of_le (hW m)
      refine Submodule.eq_of_le_of_finrank_le (hle _ _ h) ?_
      have h1 := hM m
      have h2 := Submodule.finrank_mono (hW m)
      have h3 := Submodule.finrank_mono (hW M)
      omega
  refine ⟨M + 1, fun m hm => ?_⟩
  rcases hm.eq_or_lt with h | h
  · rw [h]
  ext x
  have hx : S m x ∈ LinearMap.range (S M : X →ₗ[ℂ] X) := by
    rw [heq m (by omega)]
    exact ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := hx
  have hz' : S M z = S m x := hz
  have e1 : S (M + 1) (S M z) = S M z := DFunLike.congr_fun (hS M (M + 1) (by omega)).2 z
  have e2 : S (M + 1) (S m x) = S (M + 1) x := DFunLike.congr_fun (hS _ m h).1 x
  rw [← e2, ← hz', e1]

theorem cauchy_of_const (S : ℕ → X →L[ℂ] X) (h : ∃ M, ∀ m, M ≤ m → S m = S M) (x : X) :
    CauchySeq (fun n => S n x) := by
  obtain ⟨M, hM⟩ := h
  exact (tendsto_atTop_of_eventually_const (i₀ := M) (fun i hi => by rw [hM i hi])).cauchySeq

open Filter Topology in
theorem exists_HE [CompleteSpace X] (S : ℕ → X →L[ℂ] X) (C : ℝ) (hb : ∀ n, ‖S n‖ ≤ C)
    (hS : ∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) :
    ∃ H : Submodule ℂ X, IsClosed (H : Set X) ∧ (∀ x, x ∈ H ↔ CauchySeq (fun n => S n x)) ∧
      ∃ E : H →L[ℂ] H, E ∘L E = E ∧
        (∀ y : H, Tendsto (fun n => S n (y : X)) atTop (𝓝 ((E y : H) : X))) ∧
        ∀ m (y : H), S m ((E y : H) : X) = S m y := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  let H : Submodule ℂ X :=
    { carrier := {x | ∃ l, Tendsto (fun n => S n x) atTop (𝓝 l)}
      add_mem' := by
        rintro x y ⟨l, hl⟩ ⟨k, hk⟩
        exact ⟨l + k, by simpa using hl.add hk⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c x ⟨l, hl⟩
        exact ⟨c • l, by simpa using hl.const_smul c⟩ }
  have hH : ∀ x, x ∈ H ↔ CauchySeq (fun n => S n x) := fun x =>
    ⟨fun ⟨l, hl⟩ => hl.cauchySeq, fun h => cauchySeq_tendsto_of_complete h⟩
  have hcl : IsClosed (H : Set X) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    refine (hH x).2 (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    have hδ : 0 < ε / (3 * (C + 1)) := by positivity
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx _ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ((hH y).1 hy) (ε / 3) (by positivity)
    have hs : ∀ n, ‖S n (x - y)‖ ≤ ε / 3 := fun n => by
      calc ‖S n (x - y)‖ ≤ C * ‖x - y‖ := (S n).le_of_opNorm_le (hb n) _
        _ ≤ (C + 1) * (ε / (3 * (C + 1))) := by
            rw [← dist_eq_norm]; gcongr; linarith
        _ = ε / 3 := by field_simp
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_eq_norm] at h1 ⊢
    have e : S n x - S N x = S n (x - y) + (S n y - S N y) - S N (x - y) := by
      rw [map_sub, map_sub]; abel
    rw [e]
    have := norm_sub_le (S n (x - y) + (S n y - S N y)) (S N (x - y))
    have := norm_add_le (S n (x - y)) (S n y - S N y)
    have := hs n
    have := hs N
    linarith
  have hex : ∀ y : H, ∃ l, Tendsto (fun n => S n (y : X)) atTop (𝓝 l) := fun y => y.2
  choose l hl using hex
  have hm : ∀ m (y : H), S m (l y) = S m y := by
    intro m y
    have h1 : Tendsto (fun n => S m (S n (y : X))) atTop (𝓝 (S m (l y))) :=
      ((S m).continuous.tendsto _).comp (hl y)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop m] with n hn
    exact (DFunLike.congr_fun (hS m n hn).1 (y : X)).symm
  have hlH : ∀ y : H, l y ∈ H := fun y => ⟨l y, (hl y).congr fun n => (hm n y).symm⟩
  let E0 : H →ₗ[ℂ] H :=
    { toFun := fun y => ⟨l y, hlH y⟩
      map_add' := fun x y => Subtype.ext (tendsto_nhds_unique (hl (x + y))
        (by simpa using (hl x).add (hl y)))
      map_smul' := fun c x => Subtype.ext (tendsto_nhds_unique (hl (c • x))
        (by simpa using (hl x).const_smul c)) }
  let E : H →L[ℂ] H := E0.mkContinuous C (fun y => le_of_tendsto (hl y).norm
    (Eventually.of_forall fun n => (S n).le_of_opNorm_le (hb n) y))
  refine ⟨H, hcl, hH, E, ?_, hl, hm⟩
  refine ContinuousLinearMap.ext fun y => Subtype.ext ?_
  exact tendsto_nhds_unique (hl (E y)) ((hl y).congr fun n => (hm n y).symm)

theorem exists_dual_sep (H : Submodule ℂ X) (hcl : IsClosed (H : Set X)) (y : X) (hy : y ∉ H) :
    ∃ f : StrongDual ℂ X, (∀ x ∈ H, f x = 0) ∧ f y ≠ 0 := by
  have := hcl
  have h0 : H.mkQL y ≠ 0 := fun h => hy ((Submodule.Quotient.mk_eq_zero H).1 h)
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℂ) h0
  refine ⟨g ∘L H.mkQL, fun x hx => ?_, hg⟩
  have : H.mkQL x = 0 := (Submodule.Quotient.mk_eq_zero H).2 hx
  rw [ContinuousLinearMap.comp_apply, this, map_zero]

theorem fin_of_decomp {V : Type*} [AddCommGroup V] [Module ℂ V] (H : Submodule ℂ X)
    (B ι : X →ₗ[ℂ] V) (G : Submodule ℂ V) (hG : G.FG)
    (hGs : ∀ v, ∃ x : X, ∃ g ∈ G, v = ι x + g) (claim : ∀ x y, B x = ι y → x ∈ H) :
    FiniteDimensional ℂ (X ⧸ H) := by
  let J := LinearMap.range ι
  have : Module.Finite ℂ G := Module.Finite.iff_fg.2 hG
  have : FiniteDimensional ℂ (V ⧸ J) := by
    refine Module.Finite.of_surjective (J.mkQ ∘ₗ G.subtype) fun q => ?_
    obtain ⟨ψ, rfl⟩ := J.mkQ_surjective q
    obtain ⟨x, g, hg, rfl⟩ := hGs ψ
    refine ⟨⟨g, hg⟩, ?_⟩
    have : J.mkQ (ι x) = 0 := (Submodule.Quotient.mk_eq_zero J).2 ⟨x, rfl⟩
    rw [map_add, this, zero_add]
    rfl
  let φ : X →ₗ[ℂ] (V ⧸ J) := J.mkQ ∘ₗ B
  have hker : LinearMap.ker φ ≤ H := by
    intro x hx
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero J).1 (LinearMap.mem_ker.1 hx)
    exact claim x y hy.symm
  have : FiniteDimensional ℂ (X ⧸ LinearMap.ker φ) := φ.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)

open Filter Topology in
theorem fin_quot (h2 : QR X) (S : ℕ → X →L[ℂ] X) (C : ℝ) (hb : ∀ n, ‖S n‖ ≤ C)
    (hS : ∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n)
    (H : Submodule ℂ X) (hcl : IsClosed (H : Set X))
    (hH : ∀ x, x ∈ H ↔ CauchySeq (fun n => S n x)) : FiniteDimensional ℂ (X ⧸ H) := by
  have hSH : ∀ n x, S n x ∈ H := fun n x => (hH _).2
    (tendsto_atTop_of_eventually_const (i₀ := n + 1) (fun i hi =>
      DFunLike.congr_fun (hS n i (by omega)).2 x)).cauchySeq
  have key : ∀ (x : X) (f : StrongDual ℂ X), ∃ l : ℂ, ‖l‖ ≤ C * ‖x‖ * ‖f‖ ∧
      Tendsto (fun n => f (S n x)) (hyperfilter ℕ : Filter ℕ) (𝓝 l) := by
    intro x f
    have hb' : ∀ n, f (S n x) ∈ Metric.closedBall (0 : ℂ) (C * ‖x‖ * ‖f‖) := fun n => by
      rw [mem_closedBall_zero_iff]
      calc ‖f (S n x)‖ ≤ ‖f‖ * ‖S n x‖ := f.le_opNorm _
        _ ≤ ‖f‖ * (C * ‖x‖) := by gcongr; exact (S n).le_of_opNorm_le (hb n) _
        _ = _ := by ring
    obtain ⟨l, hl, hl'⟩ := (isCompact_closedBall (0 : ℂ) (C * ‖x‖ * ‖f‖)).ultrafilter_le_nhds
      ((hyperfilter ℕ).map (fun n => f (S n x)))
      (by
        rw [le_principal_iff]
        exact (Eventually.of_forall hb' :
          ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f (S n x) ∈ Metric.closedBall (0 : ℂ) (C * ‖x‖ * ‖f‖)))
    exact ⟨l, mem_closedBall_zero_iff.1 hl, hl'⟩
  choose L hLb hLt using key
  let B : X →L[ℂ] StrongDual ℂ X →L[ℂ] ℂ := LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ L
    (fun x y f => tendsto_nhds_unique (hLt _ _) (by simpa using (hLt x f).add (hLt y f)))
    (fun c x f => tendsto_nhds_unique (hLt _ _) (by simpa using (hLt x f).const_mul c))
    (fun x f g => tendsto_nhds_unique (hLt _ _) (by simpa using (hLt x f).add (hLt x g)))
    (fun c x f => tendsto_nhds_unique (hLt _ _) (by simpa using (hLt x f).const_mul c))) C hLb
  have hB : ∀ x f, Tendsto (fun n => f (S n x)) (hyperfilter ℕ : Filter ℕ) (𝓝 (B x f)) := hLt
  have claim : ∀ x y, B x = NormedSpace.inclusionInDoubleDual ℂ X y → x ∈ H := by
    intro x y hxy
    have hf : ∀ f : StrongDual ℂ X, Tendsto (fun n => f (S n x)) (hyperfilter ℕ : Filter ℕ)
        (𝓝 (f y)) := fun f => by
      have := hB x f
      rwa [hxy, NormedSpace.dual_def] at this
    have h1 : ∀ m, S m y = S m x := by
      intro m
      refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun f => ?_
      refine tendsto_nhds_unique (hf (f ∘L S m)) (tendsto_const_nhds.congr' ?_)
      filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop m)] with n hn
      exact congrArg f (DFunLike.congr_fun (hS m n hn).1 x).symm
    have h2 : y ∈ H := by
      by_contra hy
      obtain ⟨f, hf0, hfy⟩ := exists_dual_sep H hcl y hy
      refine hfy (tendsto_nhds_unique (hf f) (tendsto_const_nhds.congr fun n => ?_))
      exact (hf0 _ (hSH n x)).symm
    rw [hH] at h2 ⊢
    simpa only [h1] using h2
  obtain ⟨G, hG, hGs⟩ := h2
  refine fin_of_decomp (V := StrongDual ℂ (StrongDual ℂ X)) H B.toLinearMap
    (NormedSpace.inclusionInDoubleDual ℂ X).toLinearMap G hG ?_ ?_
  · exact hGs
  · exact claim

open Filter Topology in
theorem ap_of_fin (S : ℕ → X →L[ℂ] X) (C : ℝ) (hb : ∀ n, ‖S n‖ ≤ C)
    (hfr : ∀ n, FiniteDimensional ℂ (LinearMap.range (S n : X →ₗ[ℂ] X)))
    (H : Submodule ℂ X) (hcl : IsClosed (H : Set X)) (E : H →L[ℂ] H) (hEE : E ∘L E = E)
    (hE : ∀ y : H, Tendsto (fun n => S n (y : X)) atTop (𝓝 ((E y : H) : X)))
    (hker : FiniteDimensional ℂ (LinearMap.ker (E : H →ₗ[ℂ] H)))
    (hq : FiniteDimensional ℂ (X ⧸ H)) : AP X := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient hcl
  let D : ℕ → X →L[ℂ] X := fun n => S n ∘L (H.subtypeL ∘L P) - H.subtypeL ∘L (E ∘L P)
  let K : ℝ := C * ‖H.subtypeL ∘L P‖ + ‖H.subtypeL ∘L (E ∘L P)‖
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by positivity
  have hD : ∀ n, ‖D n‖ ≤ K := fun n => by
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ?_ le_rfl
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hb n)
  have hD0 : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 0) := fun x => by
    have := (hE (P x)).sub_const ((E (P x) : H) : X)
    rw [sub_self] at this
    exact this
  have hfin : ∀ n, FiniteDimensional ℂ (LinearMap.range ((1 + D n : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
    intro n
    have := hfr n
    let Q : X →ₗ[ℂ] X := LinearMap.id - H.subtype ∘ₗ (P : X →ₗ[ℂ] H)
    have hQ : H ≤ LinearMap.ker Q := by
      intro x hx
      rw [LinearMap.mem_ker]
      have h1 : P x = ⟨x, hx⟩ := hP ⟨x, hx⟩
      simp [Q, h1]
    have : FiniteDimensional ℂ (LinearMap.range Q) := by
      rw [← Submodule.range_liftQ H Q hQ]
      infer_instance
    have hle : LinearMap.range ((1 + D n : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤
        (LinearMap.range (S n : X →ₗ[ℂ] X) ⊔ (LinearMap.ker (E : H →ₗ[ℂ] H)).map H.subtype) ⊔
          LinearMap.range Q := by
      rintro _ ⟨x, rfl⟩
      have h1 : P x - E (P x) ∈ LinearMap.ker (E : H →ₗ[ℂ] H) := by
        rw [LinearMap.mem_ker]
        have : E (E (P x)) = E (P x) := DFunLike.congr_fun hEE (P x)
        simp [this]
      have e : ((1 + D n : X →L[ℂ] X) : X →ₗ[ℂ] X) x =
          (S n (P x : X) + ((P x - E (P x) : H) : X)) + Q x := by
        simp only [D, Q, ContinuousLinearMap.coe_coe, add_apply,
          one_apply_eq_self, sub_apply,
          ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_sub]
        abel
      rw [e]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, h1, rfl⟩) ⟨x, rfl⟩
    exact Submodule.finiteDimensional_of_le hle
  intro Z hZ ε hε
  have hδ : 0 < ε / (2 * (K + 1)) := by positivity
  obtain ⟨t, -, htf, hcov⟩ := hZ.finite_cover_balls hδ
  have hev : ∀ᶠ n in atTop, ∀ y ∈ t, ‖D n y‖ < ε / 2 :=
    (eventually_all_finite htf).2 fun y _ => by
      have := (hD0 y).norm
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨1 + D n, hfin n, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have e : (1 + D n) x - x = D n (x - y) + D n y := by
    rw [add_apply, one_apply_eq_self, map_sub]; abel
  rw [e]
  have h1 : ‖D n (x - y)‖ ≤ ε / 2 := by
    calc ‖D n (x - y)‖ ≤ K * ‖x - y‖ := (D n).le_of_opNorm_le (hD n) _
      _ ≤ (K + 1) * (ε / (2 * (K + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have h2 := hn y hy
  have h3 := norm_add_le (D n (x - y)) (D n y)
  linarith

theorem cauchy_of_HI [CompleteSpace X] (h1 : HI X) (h2 : QR X) (h3 : ¬ AP X) (S : ℕ → X →L[ℂ] X) (C : ℝ)
    (hb : ∀ n, ‖S n‖ ≤ C) (hS : ∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) (x : X) :
    CauchySeq (fun n => S n x) := by
  by_cases hN : ∃ N, FiniteDimensional ℂ (LinearMap.range ((1 - S N : X →L[ℂ] X) : X →ₗ[ℂ] X))
  · obtain ⟨N, hN⟩ := hN
    exact cauchy_of_const S (const_of_cofin S hS N hN) x
  have hfr : ∀ n, FiniteDimensional ℂ (LinearMap.range (S n : X →ₗ[ℂ] X)) := by
    intro n
    refine (hi_alt h1 (S' := S (n + 1)) (B := S (n + 2)) (hS n (n + 1) (by omega)).2 ?_).resolve_right
      (fun h => hN ⟨_, h⟩)
    rw [mul_sub, mul_one, (hS (n + 1) (n + 2) (by omega)).1, sub_self]
  obtain ⟨H, hcl, hH, E, hEE, hE, hSE⟩ := exists_HE S C hb hS
  rcases h1 H hcl E hEE with h | h
  · refine cauchy_of_const S (const_of_fin S hS ((LinearMap.range (E : H →ₗ[ℂ] H)).map H.subtype)
      fun n => ?_) x
    rintro _ ⟨y, rfl⟩
    have ht : Filter.Tendsto (fun m => S m (S n y)) Filter.atTop (nhds (S n y)) :=
      tendsto_atTop_of_eventually_const (i₀ := n + 1) (fun i hi =>
        DFunLike.congr_fun (hS n i (by omega)).2 y)
    have hm : S n y ∈ H := (hH _).2 ht.cauchySeq
    exact ⟨E ⟨S n y, hm⟩, ⟨_, rfl⟩, tendsto_nhds_unique (hE ⟨S n y, hm⟩) ht⟩
  · exact absurd (ap_of_fin S C hb hfr H hcl E hEE hE h (fin_quot h2 S C hb hS H hcl hH)) h3

theorem cutoff (a b σ s u v : ℝ) (hσ : σ = 1 ∨ σ = -1) (huv : u < v) :
    ∃ φ : ℝ → ℂ, ContDiff ℝ 1 φ ∧ vN a b φ ≤ 2 ∧ (∀ t, σ * (t - s) ≤ u → φ t = 0) ∧
      ∀ t, v ≤ σ * (t - s) → φ t = 1 := by
  have hvu : 0 < v - u := sub_pos.2 huv
  let g : ℝ → ℝ := fun t => Real.smoothTransition ((σ * (t - s) - u) / (v - u))
  have hg : ContDiff ℝ 1 g := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)
  have hg0 : ∀ t, 0 ≤ g t := fun t => Real.smoothTransition.nonneg _
  have hg1 : ∀ t, g t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hmono : Monotone (fun t => σ * g t) := by
    rcases hσ with rfl | rfl
    · intro t t' h
      simp only [g, one_mul]
      apply Real.smoothTransition.monotone
      gcongr
    · intro t t' h
      simp only [g, neg_mul, one_mul, neg_le_neg_iff]
      apply Real.smoothTransition.monotone
      gcongr
  have hd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    (hg.differentiable (by norm_num) t).hasDerivAt
  have hdφ : ∀ t, deriv (fun t => ((g t : ℝ) : ℂ)) t = ((deriv g t : ℝ) : ℂ) := fun t =>
    (hd t).ofReal_comp.deriv
  have hnn : ∀ t, 0 ≤ σ * deriv g t := fun t => by
    have h1 := hmono.deriv_nonneg (x := t)
    rwa [((hd t).const_mul σ).deriv] at h1
  have hn : ∀ t, ‖deriv (fun t => ((g t : ℝ) : ℂ)) t‖ = σ * deriv g t := fun t => by
    rw [hdφ, Complex.norm_real, Real.norm_eq_abs, ← abs_of_nonneg (hnn t), abs_mul]
    rcases hσ with rfl | rfl <;> simp
  have hint : ∫ t in a..b, ‖deriv (fun t => ((g t : ℝ) : ℂ)) t‖ = σ * g b - σ * g a := by
    simp_rw [hn]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hd t).const_mul σ) ?_
    exact ((hg.continuous_deriv le_rfl).const_mul σ).intervalIntegrable _ _
  refine ⟨fun t => ((g t : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp hg, ?_, ?_, ?_⟩
  · rw [vN, hint, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg0 a)]
    have := hg0 a
    have := hg0 b
    have := hg1 a
    have := hg1 b
    rcases hσ with rfl | rfl <;> linarith
  · intro t ht
    have : g t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hvu.le)
    simp [this]
  · intro t ht
    have : g t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hvu).2 (by linarith))
    simp [this]

theorem small_side {a b : ℝ} {T : X →L[ℂ] X} {C : ℝ} (hC : 0 < C)
    {Φ : (ℝ → ℂ) → (X →L[ℂ] X)} (hΦ : Calc a b T C Φ)
    (hcau : ∀ S : ℕ → X →L[ℂ] X, ∀ C' : ℝ, (∀ n, ‖S n‖ ≤ C') →
      (∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) → ∀ x, CauchySeq (fun n => S n x))
    (x : X) (s ε σ : ℝ) (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1) :
    ∃ δ > 0, ∀ f : ℝ → ℂ, ContDiff ℝ 1 f →
      (∀ t ∈ tsupport f, 0 < σ * (t - s) ∧ σ * (t - s) < δ) → vN a b f ≤ 1 → ‖Φ f x‖ ≤ ε := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hdlt : ∀ n m, n < m → d m < d n := fun n m h => Nat.one_div_lt_one_div h
  have hdle : ∀ n m, n ≤ m → d m ≤ d n := fun n m h => Nat.one_div_le_one_div h
  choose φ hφc hφv hφ0 hφ1 using fun n : ℕ =>
    cutoff a b σ s (d (n + 1)) (d n) hσ (hdlt n (n + 1) (Nat.lt_succ_self n))
  have hφφ : ∀ n m, n < m → φ n * φ m = φ n := by
    intro n m h
    funext t
    rw [Pi.mul_apply]
    rcases le_total (σ * (t - s)) (d (n + 1)) with h1 | h1
    · rw [hφ0 n t h1, zero_mul]
    · rw [hφ1 m t ((hdle (n + 1) m h).trans h1), mul_one]
  have hc := hcau (fun n => Φ (φ n)) (C * 2)
    (fun n => (hΦ.bound _ (hφc n)).trans (by gcongr; exact hφv n))
    (fun n m h => ⟨by rw [← hΦ.mul _ _ (hφc n) (hφc m), hφφ n m h],
      by rw [← hΦ.mul _ _ (hφc m) (hφc n), mul_comm, hφφ n m h]⟩) x
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hc (ε / C) (by positivity)
  have hdpos : ∀ n, 0 < d n := fun n => Nat.one_div_pos_of_nat
  refine ⟨d (N + 1), hdpos _, fun f hf hsupp hv => ?_⟩
  have hK : IsCompact (tsupport f) := by
    refine (isCompact_closedBall s (d (N + 1))).of_isClosed_subset (isClosed_tsupport f) ?_
    intro t ht
    obtain ⟨h1, h2⟩ := hsupp t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hm : ∃ m, N ≤ m ∧ ∀ t ∈ tsupport f, d m ≤ σ * (t - s) := by
    rcases (tsupport f).eq_empty_or_nonempty with he | hne
    · exact ⟨N, le_rfl, fun t ht => by simp [he] at ht⟩
    · obtain ⟨t0, ht0, hmin⟩ := hK.exists_isMinOn hne
        (f := fun t => σ * (t - s)) (by fun_prop)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hsupp t0 ht0).1
      exact ⟨max k N, le_max_right _ _, fun t ht =>
        ((hdle _ _ (le_max_left k N)).trans hk.le).trans (hmin ht)⟩
  obtain ⟨m, hNm, hm⟩ := hm
  have e1 : f * φ m = f := by
    funext t
    rw [Pi.mul_apply]
    by_cases ht : t ∈ tsupport f
    · rw [hφ1 m t (hm t ht), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have e2 : f * φ N = (0 : ℂ) • f := by
    funext t
    rw [Pi.mul_apply, zero_smul, Pi.zero_apply]
    by_cases ht : t ∈ tsupport f
    · rw [hφ0 N t (hsupp t ht).2.le, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have h1 : Φ f (Φ (φ m) x) = Φ f x := by
    have := hΦ.mul f (φ m) hf (hφc m)
    rw [e1] at this
    exact (DFunLike.congr_fun this x).symm
  have h2 : Φ f (Φ (φ N) x) = 0 := by
    have := hΦ.mul f (φ N) hf (hφc N)
    rw [e2, hΦ.smul 0 f hf, zero_smul] at this
    exact (DFunLike.congr_fun this x).symm
  have h3 := hN m hNm
  rw [dist_eq_norm] at h3
  calc ‖Φ f x‖ = ‖Φ f (Φ (φ m) x - Φ (φ N) x)‖ := by rw [map_sub, h1, h2, sub_zero]
    _ ≤ C * ‖Φ (φ m) x - Φ (φ N) x‖ := by
        refine (Φ f).le_of_opNorm_le ((hΦ.bound f hf).trans ?_) _
        exact mul_le_of_le_one_right hC.le hv
    _ ≤ C * (ε / C) := by gcongr
    _ = ε := by field_simp

theorem locSmall_of_cauchy [CompleteSpace X] {a b : ℝ} (hab : a < b) {T : X →L[ℂ] X} {C : ℝ} (hC : 0 < C)
    {Φ : (ℝ → ℂ) → (X →L[ℂ] X)} (hΦ : Calc a b T C Φ)
    (hcau : ∀ S : ℕ → X →L[ℂ] X, ∀ C' : ℝ, (∀ n, ‖S n‖ ≤ C') →
      (∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) → ∀ x, CauchySeq (fun n => S n x)) :
    LocSmall a b Φ := by
  intro x s ε hε
  obtain ⟨δ1, hδ1, h1⟩ := small_side hC hΦ hcau x s ε (-1) hε (Or.inr rfl)
  obtain ⟨δ2, hδ2, h2⟩ := small_side hC hΦ hcau x s ε 1 hε (Or.inl rfl)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun f hf hs hv => ?_⟩
  have l1 := min_le_left δ1 δ2
  have l2 := min_le_right δ1 δ2
  rcases hs with hs | hs
  · refine h1 f hf (fun t ht => ?_) hv
    obtain ⟨h3, h4⟩ := hs ht
    constructor <;> linarith
  · refine h2 f hf (fun t ht => ?_) hv
    obtain ⟨h3, h4⟩ := hs ht
    constructor <;> linarith

end
end TB

namespace TB
theorem good_of_HI {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (h1 : HI X) (h2 : QR X) (h3 : ¬ AP X) (T : X →L[ℂ] X)
    (hT : ∃ a b : ℝ, a < b ∧ boundedOn a b T) :
    ∃ a b : ℝ, a < b ∧ boundedOn a b T ∧ compactOrbitsOn a b T := by
  obtain ⟨a, b, hab, hT⟩ := hT
  obtain ⟨C, hC, Φ, hΦ⟩ := exists_calc hab hT
  exact ⟨a, b, hab, hT, compactOrbits_of_locSmall hab hC hΦ
    (locSmall_of_cauchy hab hC hΦ (fun S C' hb hS x => cauchy_of_HI h1 h2 h3 S C' hb hS x))⟩

theorem main_of_space (h : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) ∧ HI X ∧ QR X ∧ ¬ AP X) :
    type_of% @OMA.S_arxiv_2208_08633.main := by
  obtain ⟨X, i1, i2, i3, h0, h1, h2, h3⟩ := h
  exact ⟨X, i1, i2, i3, h0, fun T hT => good_of_HI h1 h2 h3 T hT⟩
end TB

namespace TB
theorem main_of_good (h : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) ∧
    ∀ (S : ℕ → X →L[ℂ] X) (C : ℝ), (∀ n, ‖S n‖ ≤ C) →
      (∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) → ∀ x, CauchySeq (fun n => S n x)) :
    type_of% @OMA.S_arxiv_2208_08633.main := by
  obtain ⟨X, i1, i2, i3, h0, h1⟩ := h
  refine ⟨X, i1, i2, i3, h0, fun T hT => ?_⟩
  obtain ⟨a, b, hab, hT⟩ := hT
  obtain ⟨C, hC, Φ, hΦ⟩ := exists_calc hab hT
  exact ⟨a, b, hab, hT, compactOrbits_of_locSmall hab hC hΦ (locSmall_of_cauchy hab hC hΦ h1)⟩
end TB

namespace TS
section Space

/-- coordinates: level l, position none (the James coordinate) or some p -/
abbrev Gam (P : ℕ → Type) : Type := Σ l : ℕ, Option (P l)

/-- finitely supported rational functionals -/
abbrev FF (P : ℕ → Type) : Type := Gam P →₀ ℚ

def mm (j : ℕ) : ℕ := 2 ^ (2 ^ j)

def nn : ℕ → ℕ
  | 0 => 4
  | j + 1 => (100 * nn j * mm (j + 1)) ^ (2 ^ (j + 3))

variable (P : ℕ → Type)

/-- action of a functional on a coordinate function -/
noncomputable def ap (f : FF P) (y : Gam P → ℂ) : ℂ := f.sum (fun γ q => (q : ℂ) * y γ)

/-- restriction of a functional to the levels a..b -/
noncomputable def res (a b : ℕ) (f : FF P) : FF P := f.filter (fun γ => a ≤ γ.1 ∧ γ.1 ≤ b)

/-- the summing functional of the James coordinates on the levels a..b -/
noncomputable def gI (a b : ℕ) : FF P := ∑ l ∈ Finset.Icc a b, Finsupp.single (⟨l, none⟩ : Gam P) (1 : ℚ)

/-- the first d functionals have successive level supports -/
def Suc (d : ℕ) (F : ℕ → FF P) : Prop :=
  ∀ i k, i < k → k < d → ∀ γ ∈ (F i).support, ∀ γ' ∈ (F k).support, γ.1 < γ'.1

noncomputable def code [∀ l, Countable (P l)] : List (ℕ × FF P) → ℕ :=
  Classical.choose (Countable.exists_injective_nat (List (ℕ × FF P)))

/-- the coding function: injective, 2 mod 4, larger than every weight in the list -/
noncomputable def sig [∀ l, Countable (P l)] (L : List (ℕ × FF P)) : ℕ :=
  4 * Nat.pair (code P L) (L.map Prod.fst).sum + 2

def Special [∀ l, Countable (P l)] (j d : ℕ) (w : ℕ → Option ℕ) (F : ℕ → FF P) : Prop :=
  ∃ t : ℕ → ℕ, (∀ i < d, w i = some (t i)) ∧ (0 < d → 4 ∣ t 0 ∧ 100 * (nn j) ^ 2 ≤ mm (t 0)) ∧
    ∀ i, i + 1 < d → t (i + 1) = sig P ((List.range (i + 1)).map (fun k => (t k, F k)))

/-- the norming set; the label is the weight, none for the ground functionals -/
inductive W [∀ l, Countable (P l)] : Option ℕ → FF P → Prop
  | ev (γ : Gam P) : W none (Finsupp.single γ 1)
  | sum (a b : ℕ) : W none (gI P a b)
  | node (j d a b : ℕ) (w : ℕ → Option ℕ) (F : ℕ → FF P) (hd : d ≤ nn j)
      (hF : ∀ i, i < d → W (w i) (F i)) (hs : Suc P d F) (hsp : Odd j → Special P j d w F) :
      W (some j) (res P a b ((1 / (mm j : ℚ)) • ∑ i ∈ Finset.range d, F i))

/-- y lives on the levels lo..hi -/
def Blk (lo hi : ℕ) (y : Gam P → ℂ) : Prop := ∀ γ, y γ ≠ 0 → lo ≤ γ.1 ∧ γ.1 ≤ hi

structure RIS [∀ l, Countable (P l)] (N : ℕ) (x : ℕ → Gam P → ℂ) (js lo hi : ℕ → ℕ) (C : ℝ) : Prop where
  blk : ∀ k < N, Blk P (lo k) (hi k) (x k)
  lohi : ∀ k < N, lo k ≤ hi k
  succ : ∀ k, k + 1 < N → hi k < lo (k + 1)
  mono : ∀ k, k + 1 < N → js k < js (k + 1)
  bd : ∀ k < N, ∀ w f, W P w f → ‖ap P f (x k)‖ ≤ C
  small : ∀ k < N, ∀ i f, W P (some i) f → i < js k → ‖ap P f (x k)‖ ≤ C / mm i
  large : ∀ k, k + 1 < N → ∀ i f, W P (some i) f → js (k + 1) ≤ i → ‖ap P f (x k)‖ ≤ C / 2 ^ k
  gsum : ∀ k < N, ∀ a b, ‖ap P (gI P a b) (x k)‖ ≤ C / 2 ^ k

structure EP [∀ l, Countable (P l)] (x : Gam P → ℂ) (j : ℕ) (C : ℝ) : Prop where
  bd : ∀ w f, W P w f → ‖ap P f x‖ ≤ C
  small : ∀ i f, W P (some i) f → i < j → ‖ap P f x‖ ≤ C / mm i
  large : ∀ i f, W P (some i) f → j < i → ‖ap P f x‖ ≤ C / mm j
  base : ∀ f, W P none f → ‖ap P f x‖ ≤ C / mm j

/-- all coordinate functions on which the norming set is bounded -/
noncomputable def ESub [∀ l, Countable (P l)] : Submodule ℂ (Gam P → ℂ) where
  carrier := {y | ∃ C : ℝ, ∀ w f, W P w f → ‖ap P f y‖ ≤ C}
  zero_mem' := ⟨0, fun w f _ => by simp [ap]⟩
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun w f hf => ?_⟩
    have : ap P f (x + y) = ap P f x + ap P f y := by
      simp only [ap, Pi.add_apply, mul_add]; exact Finsupp.sum_add
    rw [this]; exact (norm_add_le _ _).trans (add_le_add (hC w f hf) (hD w f hf))
  smul_mem' := by
    rintro c x ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun w f hf => ?_⟩
    have : ap P f (c • x) = c * ap P f x := by
      simp only [ap, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum]
      exact Finsupp.sum_congr (fun γ _ => by ring)
    rw [this, norm_mul]; exact mul_le_mul_of_nonneg_left (hC w f hf) (norm_nonneg _)

/-- the Banach space; a plain def so that it does not inherit the product topology -/
def E [∀ l, Countable (P l)] : Type := ESub P

variable {P}
variable [∀ l, Countable (P l)]

noncomputable instance instACG : AddCommGroup (E P) := inferInstanceAs (AddCommGroup (ESub P))
noncomputable instance instMod : Module ℂ (E P) := inferInstanceAs (Module ℂ (ESub P))

/-- coordinate function of an element -/
noncomputable def fn : E P →ₗ[ℂ] (Gam P → ℂ) := (ESub P).subtype

noncomputable instance instNorm : Norm (E P) :=
  ⟨fun y => ⨆ f : {f : FF P // ∃ w, W P w f}, ‖ap P f.1 (fn y)‖⟩

/-! BLOCK H1 -/
theorem ap_add_left (f g : FF P) (y : Gam P → ℂ) : ap P (f + g) y = ap P f y + ap P g y := by
  unfold ap; exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
theorem ap_smul_left (q : ℚ) (f : FF P) (y : Gam P → ℂ) : ap P (q • f) y = (q : ℂ) * ap P f y := by
  unfold ap
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr (fun γ _ => by push_cast; ring)
theorem ap_zero_left (y : Gam P → ℂ) : ap P 0 y = 0 := by simp [ap]
theorem ap_sum_left {ι : Type*} (s : Finset ι) (F : ι → FF P) (y : Gam P → ℂ) :
    ap P (∑ i ∈ s, F i) y = ∑ i ∈ s, ap P (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ap]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ap_add_left, ih]
theorem ap_single (γ : Gam P) (y : Gam P → ℂ) : ap P (Finsupp.single γ 1) y = y γ := by
  unfold ap; rw [Finsupp.sum_single_index] <;> simp
theorem ap_add (f : FF P) (x y : Gam P → ℂ) : ap P f (x + y) = ap P f x + ap P f y := by
  simp only [ap, Pi.add_apply, mul_add]; exact Finsupp.sum_add
theorem ap_smul (f : FF P) (c : ℂ) (x : Gam P → ℂ) : ap P f (c • x) = c * ap P f x := by
  simp only [ap, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum]
  exact Finsupp.sum_congr (fun γ _ => by ring)
theorem ap_sub (f : FF P) (x y : Gam P → ℂ) : ap P f (x - y) = ap P f x - ap P f y := by
  have : x - y = x + (-1 : ℂ) • y := by ext; simp [sub_eq_add_neg]
  rw [this, ap_add, ap_smul]; ring
theorem ap_zero (f : FF P) : ap P f 0 = 0 := by simp [ap]
theorem ap_sum {ι : Type*} (f : FF P) (s : Finset ι) (x : ι → Gam P → ℂ) :
    ap P f (∑ i ∈ s, x i) = ∑ i ∈ s, ap P f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ap]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ap_add, ih]
theorem res_apply (a b : ℕ) (f : FF P) (γ : Gam P) :
    res P a b f γ = if a ≤ γ.1 ∧ γ.1 ≤ b then f γ else 0 := by
  unfold res; rw [Finsupp.filter_apply]
theorem ap_eq_sum (f : FF P) (y : Gam P → ℂ) {s : Finset (Gam P)} (h : f.support ⊆ s) :
    ap P f y = ∑ γ ∈ s, (f γ : ℂ) * y γ := by
  unfold ap; exact Finsupp.sum_of_support_subset f h _ (fun _ _ => by simp)
theorem res_supp (a b : ℕ) (f : FF P) {γ : Gam P} (h : γ ∈ (res P a b f).support) :
    γ ∈ f.support ∧ a ≤ γ.1 ∧ γ.1 ≤ b := by
  rw [Finsupp.mem_support_iff, res_apply] at h
  rw [Finsupp.mem_support_iff]
  split_ifs at h with h1
  · exact ⟨h, h1⟩
  · exact absurd rfl h
theorem ap_res (a b : ℕ) (f : FF P) (y : Gam P → ℂ) :
    ap P (res P a b f) y = ap P f (fun γ => if a ≤ γ.1 ∧ γ.1 ≤ b then y γ else 0) := by
  rw [ap_eq_sum (res P a b f) y (s := f.support) (fun γ h => (res_supp a b f h).1),
    ap_eq_sum f _ (Finset.Subset.refl _)]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [res_apply]; split_ifs <;> simp
theorem res_res (a b a' b' : ℕ) (f : FF P) :
    res P a b (res P a' b' f) = res P (max a a') (min b b') f := by
  ext γ
  simp only [res_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  omega
theorem res_eq_self {a b : ℕ} {f : FF P} (h : ∀ γ ∈ f.support, a ≤ γ.1 ∧ γ.1 ≤ b) : res P a b f = f := by
  ext γ
  rw [res_apply]
  split_ifs with h1
  · rfl
  · by_contra h2
    exact h1 (h γ (Finsupp.mem_support_iff.2 (Ne.symm h2)))
open Classical in
theorem gI_apply (a b : ℕ) (γ : Gam P) :
    gI P a b γ = if γ = ⟨γ.1, none⟩ ∧ a ≤ γ.1 ∧ γ.1 ≤ b then 1 else 0 := by
  classical
  unfold gI
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem γ.1 (Finset.mem_Icc.2 h.2)]
    · rw [if_pos h.1.symm]
    · intro l _ hl
      rw [if_neg]
      intro h'; exact hl (congrArg Sigma.fst h')
  · refine Finset.sum_eq_zero (fun l hl => ?_)
    rw [if_neg]
    rintro rfl
    exact h ⟨rfl, Finset.mem_Icc.1 hl⟩
theorem res_gI (a b a' b' : ℕ) : res P a b (gI P a' b') = gI P (max a a') (min b b') := by
  classical
  ext γ
  rw [res_apply, gI_apply, gI_apply]
  by_cases h3 : γ = ⟨γ.1, none⟩ ∧ max a a' ≤ γ.1 ∧ γ.1 ≤ min b b'
  · have h4 := h3.2
    rw [if_pos h3, if_pos (by omega), if_pos ⟨h3.1, by omega, by omega⟩]
  · rw [if_neg h3]
    by_cases h1 : a ≤ γ.1 ∧ γ.1 ≤ b
    · rw [if_pos h1, if_neg (fun h2 => h3 ⟨h2.1, by have := h2.2; omega, by have := h2.2; omega⟩)]
    · rw [if_neg h1]
theorem E_bdd (y : E P) : BddAbove (Set.range (fun f : {f : FF P // ∃ w, W P w f} => ‖ap P f.1 (fn y)‖)) := by
  obtain ⟨C, hC⟩ := (show ESub P from y).2
  refine ⟨C, ?_⟩
  rintro _ ⟨⟨f, w, hf⟩, rfl⟩
  exact hC w f hf
instance W_ne : Nonempty {f : FF P // ∃ w, W P w f} := ⟨⟨gI P 0 0, none, W.sum 0 0⟩⟩
theorem fn_inj0 : Function.Injective (fn : E P →ₗ[ℂ] (Gam P → ℂ)) := Subtype.coe_injective
theorem E_core : NormedSpace.Core ℂ (E P) where
  norm_nonneg y := Real.iSup_nonneg (fun _ => norm_nonneg _)
  norm_smul c y := by
    change (⨆ f : {f : FF P // ∃ w, W P w f}, ‖ap P f.1 (fn (c • y))‖) = ‖c‖ * ⨆ f : {f : FF P // ∃ w, W P w f}, ‖ap P f.1 (fn y)‖
    rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
    refine iSup_congr (fun f => ?_)
    rw [map_smul, ap_smul, norm_mul]
  norm_triangle x y := by
    refine ciSup_le (fun f => ?_)
    rw [map_add, ap_add]
    exact (norm_add_le _ _).trans (add_le_add (le_ciSup (E_bdd x) f) (le_ciSup (E_bdd y) f))
  norm_eq_zero_iff y := by
    constructor
    · intro h
      apply fn_inj0
      ext γ
      have h1 : ‖ap P (Finsupp.single γ 1) (fn y)‖ ≤ ‖y‖ := le_ciSup (E_bdd y) ⟨_, _, W.ev γ⟩
      rw [h, ap_single] at h1
      rw [map_zero]
      simpa using h1
    · rintro rfl
      change (⨆ f : {f : FF P // ∃ w, W P w f}, ‖ap P f.1 (fn (0 : E P))‖) = 0
      simp [ap_zero]

noncomputable instance instNACG : NormedAddCommGroup (E P) := NormedAddCommGroup.ofCore E_core
noncomputable instance instNS : NormedSpace ℂ (E P) := NormedSpace.ofCore E_core

theorem ap_le (y : E P) {w : Option ℕ} {f : FF P} (h : W P w f) : ‖ap P f (fn y)‖ ≤ ‖y‖ :=
  le_ciSup (E_bdd y) ⟨f, w, h⟩
theorem E_norm_le (y : E P) {C : ℝ} (hC : 0 ≤ C) (h : ∀ w f, W P w f → ‖ap P f (fn y)‖ ≤ C) : ‖y‖ ≤ C :=
  ciSup_le (fun f => by obtain ⟨f, w, hf⟩ := f; exact h w f hf)
theorem exists_ap (y : E P) {r : ℝ} (hr : 0 ≤ r) (h : r < ‖y‖) : ∃ w f, W P w f ∧ r < ‖ap P f (fn y)‖ := by
  obtain ⟨⟨f, w, hf⟩, h1⟩ := exists_lt_of_lt_ciSup h
  exact ⟨w, f, hf, h1⟩
theorem exists_E (y : Gam P → ℂ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ w f, W P w f → ‖ap P f y‖ ≤ C) :
    ∃ z : E P, fn z = y ∧ ‖z‖ ≤ C := by
  let z : E P := (⟨y, C, h⟩ : ESub P)
  exact ⟨z, rfl, E_norm_le z hC h⟩
theorem fn_inj : Function.Injective (fn : E P →ₗ[ℂ] (Gam P → ℂ)) := Subtype.coe_injective
theorem W_res {w : Option ℕ} {f : FF P} (h : W P w f) (a b : ℕ) : W P w (res P a b f) := by
  cases h with
  | ev γ =>
    by_cases h : a ≤ γ.1 ∧ γ.1 ≤ b
    · rw [res_eq_self]
      · exact W.ev γ
      · intro γ' h'
        have := Finsupp.support_single_subset h'
        rw [Finset.mem_singleton] at this
        rw [this]; exact h
    · have : res P a b (Finsupp.single γ (1 : ℚ)) = gI P 1 0 := by
        classical
        ext γ'
        rw [res_apply, gI_apply, Finsupp.single_apply]
        rw [if_neg (by omega : ¬ (γ' = ⟨γ'.1, none⟩ ∧ 1 ≤ γ'.1 ∧ γ'.1 ≤ 0))]
        split_ifs with h1 h2
        · exact absurd (h2 ▸ h1) h
        · rfl
        · rfl
      rw [this]; exact W.sum 1 0
  | sum a' b' => rw [res_gI]; exact W.sum _ _
  | node j d a' b' w F hd hF hs hsp => rw [res_res]; exact W.node j d _ _ w F hd hF hs hsp
theorem coord_le (y : E P) (γ : Gam P) : ‖fn y γ‖ ≤ ‖y‖ := by
  have := ap_le y (W.ev γ)
  rwa [ap_single] at this
theorem E_limit0 {ι : Type*} (F : Filter ι) [F.NeBot] (u : ι → E P) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ n, ‖u n‖ ≤ C)
    (y : Gam P → ℂ) (hy : ∀ γ, Filter.Tendsto (fun n => fn (u n) γ) F (nhds (y γ))) :
    ∃ z : E P, fn z = y ∧ ‖z‖ ≤ C := by
  refine exists_E y hC (fun w f hf => ?_)
  have h1 : Filter.Tendsto (fun n => ap P f (fn (u n))) F (nhds (ap P f y)) := by
    unfold ap Finsupp.sum
    exact tendsto_finset_sum _ (fun γ _ => (hy γ).const_mul _)
  exact le_of_tendsto h1.norm (Filter.Eventually.of_forall (fun n => (ap_le (u n) hf).trans (hu n)))
instance E_complete : CompleteSpace (E P) := by
  refine Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)
  have h1 : ∀ γ : Gam P, ∃ c : ℂ, Filter.Tendsto (fun n => fn (u n) γ) Filter.atTop (nhds c) := by
    intro γ
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm]
    have := coord_le (u m - u n) γ
    rwa [map_sub] at this
  choose y hy using h1
  obtain ⟨R, hR0, hR⟩ := cauchySeq_bdd hu
  obtain ⟨z, hz, -⟩ := E_limit0 Filter.atTop u (C := R + ‖u 0‖) (by positivity) (fun n => by
    have h2 := (hR n 0).le
    rw [dist_eq_norm] at h2
    calc ‖u n‖ = ‖(u n - u 0) + u 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)) y hy
  refine ⟨z, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨z', hz', hz2⟩ := E_limit0 Filter.atTop (fun m => u n - u (m + N)) (C := ε / 2) (by positivity)
    (fun m => by have := (hN n hn (m + N) (by omega)).le; rwa [dist_eq_norm] at this) (fn (u n - z)) (fun γ => by
      simp only [map_sub, Pi.sub_apply, hz]
      exact tendsto_const_nhds.sub ((Filter.tendsto_add_atTop_iff_nat N).2 (hy γ)))
  rw [dist_eq_norm, ← fn_inj hz']
  linarith
theorem exists_pr (a b : ℕ) : ∃ p : E P →L[ℂ] E P, (∀ y, ‖p y‖ ≤ ‖y‖) ∧
    ∀ y γ, fn (p y) γ = if a ≤ γ.1 ∧ γ.1 ≤ b then fn y γ else 0 := by
  have h : ∀ y : E P, ∃ z : E P, fn z = (fun γ => if a ≤ γ.1 ∧ γ.1 ≤ b then fn y γ else 0) ∧ ‖z‖ ≤ ‖y‖ :=
    fun y => exists_E _ (norm_nonneg _) (fun w f hf => by rw [← ap_res]; exact ap_le y (W_res hf a b))
  choose p hp hn using h
  let q : E P →ₗ[ℂ] E P :=
    { toFun := p
      map_add' := fun x y => fn_inj (by
        rw [map_add, hp, hp, hp]; ext γ; simp only [Pi.add_apply, map_add]; split_ifs <;> simp)
      map_smul' := fun c y => fn_inj (by
        rw [RingHom.id_apply, map_smul, hp, hp]; ext γ; simp only [Pi.smul_apply, map_smul]; split_ifs <;> simp) }
  refine ⟨q.mkContinuous 1 (fun y => by rw [one_mul]; exact hn y), fun y => hn y, fun y γ => ?_⟩
  change fn (p y) γ = _
  rw [hp]
theorem mm_pos (j : ℕ) : 0 < mm j := by unfold mm; positivity
theorem mm_ge (j : ℕ) : j + 1 ≤ mm j := by
  unfold mm
  exact (Nat.lt_two_pow_self (n := j)).trans (Nat.lt_two_pow_self (n := 2 ^ j)) |> Nat.succ_le_of_lt
theorem nn_pos (j : ℕ) : 0 < nn j := by
  cases j with
  | zero => simp [nn]
  | succ j => 
    have := mm_pos (j + 1)
    have := nn_pos j
    unfold nn; positivity
theorem nn_pow (j k : ℕ) (hk : k ≤ 2 ^ (j + 3)) : (100 * nn j * mm (j + 1)) ^ k ≤ nn (j + 1) := by
  have h1 := mm_pos (j + 1)
  have h2 := nn_pos j
  rw [nn]
  exact Nat.pow_le_pow_right (by positivity) hk
theorem nn_ge (j : ℕ) : mm j * mm j ≤ nn j := by
  cases j with
  | zero => simp [nn, mm]
  | succ j =>
    have h2 := nn_pos j
    have h3 : 2 ≤ 2 ^ (j + 3) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine le_trans ?_ (nn_pow j 2 h3)
    rw [← pow_two]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by positivity)) 2
theorem nn_mono : Monotone nn := by
  refine monotone_nat_of_le_succ (fun j => ?_)
  have h1 := mm_pos (j + 1)
  refine le_trans ?_ (nn_pow j 1 Nat.one_le_two_pow)
  rw [pow_one]; nlinarith [nn_pos j]
theorem even_node {j d : ℕ} (hj : Even j) (hd : d ≤ nn j) (w : ℕ → Option ℕ) (F : ℕ → FF P)
    (hF : ∀ i, i < d → W P (w i) (F i)) (hs : Suc P d F) :
    W P (some j) ((1 / (mm j : ℚ)) • ∑ i ∈ Finset.range d, F i) := by
  set g := (1 / (mm j : ℚ)) • ∑ i ∈ Finset.range d, F i with hg
  have h1 : res P 0 (g.support.sup (fun γ => γ.1)) g = g :=
    res_eq_self (fun γ hγ => ⟨Nat.zero_le _, Finset.le_sup (f := fun γ : Gam P => γ.1) hγ⟩)
  rw [← h1]
  exact W.node j d _ _ w F hd hF hs (fun h => absurd hj (Nat.not_even_iff_odd.2 h))
theorem tail_aux (y : E P) (c : ℂ) (hc : ‖c‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (h : ∀ N : ℕ, ∃ w g, W P w g ∧
    (∀ γ ∈ g.support, N ≤ γ.1) ∧ δ < (c * ap P g (fn y)).re) : False := by
  choose w g hW hs hg using h
  let M : ℕ → ℕ := fun N => N + (g N).support.sup (fun γ => γ.1) + 1
  have hM : ∀ N, ∀ γ ∈ (g N).support, γ.1 < M N := fun N γ hγ => by
    have := Finset.le_sup (f := fun γ : Gam P => γ.1) hγ
    simp only [M]; omega
  let S : ℕ → ℕ := fun k => Nat.rec 0 (fun _ N => M N) k
  have hS : ∀ k, S (k + 1) = M (S k) := fun k => rfl
  have hSm : Monotone S := monotone_nat_of_le_succ (fun k => by rw [hS]; simp only [M]; omega)
  have hsuc : ∀ d, Suc P d (fun k => g (S k)) := by
    intro d i k hik _ γ hγ γ' hγ'
    have h1 := hM _ γ hγ
    have h2 := hs _ γ' hγ'
    have h3 := hSm (Nat.succ_le_of_lt hik)
    rw [Nat.succ_eq_add_one, hS] at h3
    omega
  obtain ⟨m, hm⟩ := exists_nat_gt (‖y‖ / δ)
  rw [div_lt_iff₀ hδ] at hm
  have h1 := ap_le y (even_node (j := 2 * m) (even_two_mul m) le_rfl (fun k => w (S k)) (fun k => g (S k))
    (fun k _ => hW _) (hsuc _))
  have hmm : (0 : ℝ) < mm (2 * m) := by exact_mod_cast mm_pos _
  have h2 : (nn (2 * m) : ℝ) * δ ≤ mm (2 * m) * ‖y‖ := by
    have h3 : (nn (2 * m) : ℝ) * δ ≤ (c * ∑ k ∈ Finset.range (nn (2 * m)), ap P (g (S k)) (fn y)).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      calc (nn (2 * m) : ℝ) * δ = ∑ k ∈ Finset.range (nn (2 * m)), δ := by simp
        _ ≤ _ := Finset.sum_le_sum (fun k _ => (hg (S k)).le)
    refine h3.trans ((Complex.re_le_norm _).trans ?_)
    rw [ap_smul_left, ap_sum_left, norm_mul] at h1
    rw [norm_mul]
    have h4 : ‖((1 / (mm (2 * m) : ℚ) : ℚ) : ℂ)‖ = 1 / (mm (2 * m) : ℝ) := by
      push_cast; rw [norm_div, norm_one, Complex.norm_natCast]
    rw [h4, div_mul_eq_mul_div, one_mul, div_le_iff₀ hmm] at h1
    calc _ ≤ 1 * ‖∑ k ∈ Finset.range (nn (2 * m)), ap P (g (S k)) (fn y)‖ :=
          mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1.trans (mul_comm _ _).le
  have h5 : (mm (2 * m) : ℝ) * mm (2 * m) ≤ nn (2 * m) := by exact_mod_cast nn_ge _
  have h6 : (m : ℝ) ≤ mm (2 * m) := by
    have := mm_ge (2 * m); exact_mod_cast (by omega : m ≤ mm (2 * m))
  have h7 : (mm (2 * m) : ℝ) * (mm (2 * m) * δ) ≤ mm (2 * m) * ‖y‖ := by nlinarith
  have h8 := le_of_mul_le_mul_left h7 hmm
  nlinarith
/-- bounded completeness: tails go to zero -/
theorem tail (y : E P) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ a b, N ≤ a → ∀ w f, W P w f →
    ‖ap P (res P a b f) (fn y)‖ ≤ ε := by
  have h : ∀ c : ℂ, ‖c‖ ≤ 1 → ∃ N : ℕ, ∀ w g, W P w g → (∀ γ ∈ g.support, N ≤ γ.1) →
      (c * ap P g (fn y)).re ≤ ε / 2 := by
    intro c hc
    by_contra h
    push_neg at h
    refine tail_aux y c hc (half_pos hε) (fun N => ?_)
    obtain ⟨w, g, h1, h2, h3⟩ := h N
    exact ⟨w, g, h1, h2, h3⟩
  obtain ⟨N1, h1⟩ := h 1 (by simp)
  obtain ⟨N2, h2⟩ := h (-1) (by simp)
  obtain ⟨N3, h3⟩ := h Complex.I (by simp)
  obtain ⟨N4, h4⟩ := h (-Complex.I) (by simp)
  refine ⟨N1 + N2 + N3 + N4, fun a b hab w f hf => ?_⟩
  have hW := W_res hf a b
  have hs : ∀ γ ∈ (res P a b f).support, a ≤ γ.1 := fun γ hγ => (res_supp a b f hγ).2.1
  replace h1 := h1 w _ hW (fun γ hγ => by have := hs γ hγ; omega)
  replace h2 := h2 w _ hW (fun γ hγ => by have := hs γ hγ; omega)
  replace h3 := h3 w _ hW (fun γ hγ => by have := hs γ hγ; omega)
  replace h4 := h4 w _ hW (fun γ hγ => by have := hs γ hγ; omega)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h1 h2 h3 h4
  have h5 := abs_le.2 ⟨by linarith, h1⟩
  have h6 := abs_le.2 ⟨by linarith, h4⟩
  linarith
/-- coordinatewise limits of bounded families stay in the space -/
theorem E_limit {ι : Type*} (F : Filter ι) [F.NeBot] (u : ι → E P) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ n, ‖u n‖ ≤ C)
    (y : Gam P → ℂ) (hy : ∀ γ, Filter.Tendsto (fun n => fn (u n) γ) F (nhds (y γ))) :
    ∃ z : E P, fn z = y ∧ ‖z‖ ≤ C := E_limit0 F u hC hu y hy
theorem lev {w : Option ℕ} {f : FF P} (h : W P w f) (l : ℕ) (s : Finset (Gam P)) (hs : ∀ γ ∈ s, γ.1 = l) :
    ∑ γ ∈ s, |f γ| ≤ 1 ∧ ∀ i, w = some i → ∑ γ ∈ s, |f γ| ≤ 1 / (mm i : ℚ) := by
  classical
  induction h with
  | ev γ =>
    refine ⟨?_, fun i hi => by cases hi⟩
    calc ∑ γ' ∈ s, |(Finsupp.single γ (1 : ℚ)) γ'| = ∑ γ' ∈ s, if γ = γ' then 1 else 0 := by
          refine Finset.sum_congr rfl (fun γ' _ => ?_)
          rw [Finsupp.single_apply]; split_ifs <;> simp
      _ ≤ 1 := by rw [Finset.sum_ite_eq]; split_ifs <;> norm_num
  | sum a b =>
    refine ⟨?_, fun i hi => by cases hi⟩
    calc ∑ γ' ∈ s, |gI P a b γ'| ≤ ∑ γ' ∈ s, if (⟨l, none⟩ : Gam P) = γ' then 1 else 0 := by
          refine Finset.sum_le_sum (fun γ' h' => ?_)
          rw [gI_apply]
          have := hs γ' h'
          by_cases h1 : (⟨l, none⟩ : Gam P) = γ'
          · rw [if_pos h1]; split_ifs <;> simp
          · rw [if_neg h1, if_neg]
            · simp
            · rintro ⟨h2, -⟩
              rw [this] at h2; exact h1 h2.symm
      _ ≤ 1 := by rw [Finset.sum_ite_eq]; split_ifs <;> norm_num
  | node j d a b w F hd hF hS hsp ih =>
    have hm : (0 : ℚ) < mm j := by exact_mod_cast mm_pos j
    have hm1 : (1 : ℚ) ≤ mm j := by exact_mod_cast mm_pos j
    have key : ∑ γ ∈ s, |res P a b ((1 / (mm j : ℚ)) • ∑ i ∈ Finset.range d, F i) γ| ≤ 1 / (mm j : ℚ) := by
      have h1 : ∀ γ ∈ s, |res P a b ((1 / (mm j : ℚ)) • ∑ i ∈ Finset.range d, F i) γ| ≤
          (1 / (mm j : ℚ)) * ∑ i ∈ Finset.range d, |F i γ| := by
        intro γ _
        rw [res_apply]
        split_ifs
        · rw [Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity), Finsupp.finsetSum_apply]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        · rw [abs_zero]; positivity
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_of_le_one_right (by positivity) ?_
      by_cases h2 : ∃ i ∈ Finset.range d, ∑ γ ∈ s, |F i γ| ≠ 0
      · obtain ⟨i, hi, h3⟩ := h2
        rw [Finset.sum_eq_single_of_mem i hi]
        · exact (ih i (Finset.mem_range.1 hi)).1
        · intro k hk hki
          by_contra h4
          obtain ⟨γ, hγ, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
          obtain ⟨γ', hγ', h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
          have h5' := Finsupp.mem_support_iff.2 (abs_ne_zero.1 h5)
          have h6' := Finsupp.mem_support_iff.2 (abs_ne_zero.1 h6)
          have e1 := hs γ hγ
          have e2 := hs γ' hγ'
          rcases lt_or_gt_of_ne hki with h7 | h7
          · have := hS k i h7 (Finset.mem_range.1 hi) γ' h6' γ h5'; omega
          · have := hS i k h7 (Finset.mem_range.1 hk) γ h5' γ' h6'; omega
      · push_neg at h2
        rw [Finset.sum_eq_zero h2]; norm_num
    refine ⟨key.trans ?_, fun i hi => ?_⟩
    · rw [div_le_one hm]; exact hm1
    · cases hi; exact key
/-- a functional has l1-norm at most 1 (at most 1/m_i for weight i) on each level -/
theorem block_bound {lo hi : ℕ} (h : lo ≤ hi) {y : Gam P → ℂ} (hy : Blk P lo hi y) {B : ℝ} (hB : ∀ γ, ‖y γ‖ ≤ B) :
    (∀ w f, W P w f → ‖ap P f y‖ ≤ (hi - lo + 1) * B) ∧
    ∀ i f, W P (some i) f → ‖ap P f y‖ ≤ (hi - lo + 1) * B / mm i := by
  classical
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, none⟩)
  have key : ∀ (f : FF P) (c : ℚ), (∀ l (s : Finset (Gam P)), (∀ γ ∈ s, γ.1 = l) → ∑ γ ∈ s, |f γ| ≤ c) →
      ‖ap P f y‖ ≤ (hi - lo + 1) * B * c := by
    intro f c hc
    set s := f.support.filter (fun γ => lo ≤ γ.1 ∧ γ.1 ≤ hi) with hsd
    have h1 : ap P f y = ∑ γ ∈ s, (f γ : ℂ) * y γ := by
      rw [ap_eq_sum f y (Finset.Subset.refl _), hsd, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      split_ifs with h2
      · rfl
      · have : y γ = 0 := by by_contra h3; exact h2 (hy γ h3)
        rw [this, mul_zero]
    have h2 : ‖ap P f y‖ ≤ (∑ γ ∈ s, ((|f γ| : ℚ) : ℝ)) * B := by
      rw [h1, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun γ _ => ?_))
      rw [norm_mul]
      refine mul_le_mul (le_of_eq ?_) (hB γ) (norm_nonneg _) (by positivity)
      rw [Rat.cast_abs, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    have h3 : ∑ γ ∈ s, |f γ| ≤ ((hi + 1 - lo : ℕ) : ℚ) * c := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.Icc lo hi) (g := fun γ => γ.1)
        (fun γ hγ => Finset.mem_Icc.2 (Finset.mem_filter.1 hγ).2)]
      refine (Finset.sum_le_card_nsmul _ _ c (fun l _ => hc l _ (fun γ hγ => (Finset.mem_filter.1 hγ).2))).trans ?_
      rw [Nat.card_Icc, nsmul_eq_mul]
    have h4 : (∑ γ ∈ s, ((|f γ| : ℚ) : ℝ)) ≤ (hi - lo + 1) * c := by
      have : ((∑ γ ∈ s, |f γ| : ℚ) : ℝ) ≤ (((hi + 1 - lo : ℕ) : ℚ) * c : ℚ) := by exact_mod_cast h3
      rw [Rat.cast_sum] at this
      refine this.trans (le_of_eq ?_)
      push_cast [Nat.cast_sub (by omega : lo ≤ hi + 1)]
      ring
    refine h2.trans ?_
    calc _ ≤ ((hi - lo + 1) * c : ℝ) * B := mul_le_mul_of_nonneg_right h4 hB0
      _ = _ := by ring
  refine ⟨fun w f hf => ?_, fun i f hf => ?_⟩
  · have := key f 1 (fun l s hs => (lev hf l s hs).1)
    simpa using this
  · have := key f (1 / (mm i : ℚ)) (fun l s hs => (lev hf l s hs).2 i rfl)
    refine this.trans (le_of_eq ?_)
    push_cast; ring
theorem ap_congr (f : FF P) {x y : Gam P → ℂ} (h : ∀ γ ∈ f.support, x γ = y γ) : ap P f x = ap P f y := by
  unfold ap; exact Finsupp.sum_congr (fun γ hγ => by rw [h γ hγ])
theorem ap_disj (f : FF P) {y : Gam P → ℂ} {lo hi : ℕ} (hy : Blk P lo hi y)
    (h : ∀ γ ∈ f.support, ¬ (lo ≤ γ.1 ∧ γ.1 ≤ hi)) : ap P f y = 0 := by
  rw [← ap_zero f]
  exact ap_congr f (fun γ hγ => by by_contra h1; exact h γ hγ (hy γ h1))
theorem ap_res_blk (f : FF P) {y : Gam P → ℂ} {lo hi : ℕ} (hy : Blk P lo hi y) :
    ap P (res P lo hi f) y = ap P f y := by
  rw [ap_res]
  refine ap_congr f (fun γ _ => ?_)
  split_ifs with h
  · rfl
  · by_contra h1; exact h (hy γ (Ne.symm h1))
theorem gI_split {a b c : ℕ} (h : a ≤ b + 1) (h' : b ≤ c) : gI P a c = gI P a b + gI P (b + 1) c := by
  classical
  ext γ
  rw [Finsupp.add_apply, gI_apply, gI_apply, gI_apply]
  by_cases h1 : γ = ⟨γ.1, none⟩
  · by_cases h2 : a ≤ γ.1 ∧ γ.1 ≤ c
    · by_cases h3 : γ.1 ≤ b
      · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, by omega, h3⟩, if_neg (fun h => by have := h.2; omega)]; norm_num
      · rw [if_pos ⟨h1, h2⟩, if_neg (fun h => by have := h.2; omega), if_pos ⟨h1, by omega, by omega⟩]; norm_num
    · rw [if_neg (fun h => h2 h.2), if_neg (fun h => by have := h.2; omega),
        if_neg (fun h => by have := h.2; omega)]; norm_num
  · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]; norm_num
theorem yx_chain {T : Type*} (G : T → Prop) (R : T → T → Prop) (h0 : ∃ t, G t)
    (h : ∀ s, G s → ∃ t, G t ∧ R s t) : ∃ t : ℕ → T, (∀ i, G (t i)) ∧ ∀ i, R (t i) (t (i + 1)) := by
  obtain ⟨t0, h0⟩ := h0
  choose f hf hR using h
  let t : ℕ → {t : T // G t} := fun k => Nat.rec ⟨t0, h0⟩ (fun _ s => ⟨f s.1 s.2, hf s.1 s.2⟩) k
  exact ⟨fun k => (t k).1, fun k => (t k).2, fun k => hR _ _⟩
theorem yx_g : ∃ g : E P →ₗ[ℂ] ℂ, ∀ y, Filter.Tendsto (fun b => ap P (gI P 0 b) (fn y)) Filter.atTop (nhds (g y)) := by
  have h : ∀ y : E P, ∃ c, Filter.Tendsto (fun b => ap P (gI P 0 b) (fn y)) Filter.atTop (nhds c) := by
    intro y
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := tail y (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have h2 := hN (N + 1) n (by omega) none _ (W.sum (N + 1) n)
    rw [res_gI, max_self, min_self] at h2
    rw [dist_eq_norm, gI_split (Nat.zero_le _) hn, ap_add_left, add_sub_cancel_left]
    linarith
  choose g hg using h
  refine ⟨{ toFun := g, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ }, hg⟩
  · refine tendsto_nhds_unique (hg (x + y)) ?_
    have := (hg x).add (hg y)
    simp only [map_add, ap_add]; exact this
  · refine tendsto_nhds_unique (hg (c • x)) ?_
    have := (hg x).const_mul c
    simp only [map_smul, ap_smul]; exact this
theorem yx_hump [∀ l, Finite (P l)] (X0 : Submodule ℂ (E P)) (hinf : ¬ FiniteDimensional ℂ X0) (M0 : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ x' ∈ X0, ∃ (y : E P) (M1 : ℕ), M0 < M1 ∧ Blk P (M0 + 1) M1 (fn y) ∧ ‖x' - y‖ ≤ η ∧ ‖y‖ ≤ 1 ∧ 1 / 2 ≤ ‖y‖ ∧
      ∀ b, M1 ≤ b → ‖ap P (gI P 0 b) (fn y)‖ ≤ η := by
  obtain ⟨g, hg⟩ := yx_g (P := P)
  have hfin : Finite {γ : Gam P // γ.1 ≤ M0} :=
    Finite.of_surjective (fun p : Σ l : Fin (M0 + 1), Option (P l.1) =>
        (⟨⟨p.1.1, p.2⟩, Nat.lt_succ_iff.1 p.1.2⟩ : {γ : Gam P // γ.1 ≤ M0}))
      (fun ⟨⟨l, o⟩, h⟩ => ⟨⟨⟨l, Nat.lt_succ_iff.2 h⟩, o⟩, rfl⟩)
  let Φ : X0 →ₗ[ℂ] ({γ : Gam P // γ.1 ≤ M0} → ℂ) × ℂ :=
    (LinearMap.prod (LinearMap.pi (fun γ => (LinearMap.proj (R := ℂ) (φ := fun _ : Gam P => ℂ) γ.1).comp fn)) g).comp X0.subtype
  have h1 : ∃ u : X0, u ≠ 0 ∧ Φ u = 0 := by
    by_contra h
    push_neg at h
    apply hinf
    have hi : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 (fun u hu => by
      by_contra h2; exact h u h2 hu)
    exact Module.Finite.of_injective Φ hi
  obtain ⟨u, hu0, hu⟩ := h1
  have hu1 : ∀ γ : Gam P, γ.1 ≤ M0 → fn (u : E P) γ = 0 := fun γ hγ => congrFun (congrArg Prod.fst hu) ⟨γ, hγ⟩
  have hu2 : g (u : E P) = 0 := congrArg Prod.snd hu
  have hn : ‖(u : E P)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact fun h => hu0 (Subtype.ext h)
  obtain ⟨x', hx'⟩ : ∃ x' : E P, x' = ((‖(u : E P)‖⁻¹ : ℝ) : ℂ) • (u : E P) := ⟨_, rfl⟩
  have hx1 : ‖x'‖ = 1 := by
    rw [hx', norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hx0 : ∀ γ : Gam P, γ.1 ≤ M0 → fn x' γ = 0 := fun γ hγ => by
    rw [hx', map_smul, Pi.smul_apply, hu1 γ hγ, smul_zero]
  have hxg : g x' = 0 := by rw [hx', map_smul, hu2, smul_zero]
  have hη' : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  obtain ⟨N, hN⟩ := tail x' hη'
  have h3 := hg x'
  rw [hxg] at h3
  obtain ⟨N', hN'⟩ := (Metric.tendsto_atTop.1 h3) η hη
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = N + N' + M0 + 1 := ⟨_, rfl⟩
  obtain ⟨p, hp1, hp2⟩ := exists_pr (P := P) 0 M1
  have h4 : ‖x' - p x'‖ ≤ min η (1 / 2) := by
    refine E_norm_le _ hη'.le (fun w f hf => ?_)
    have : ap P f (fn (x' - p x')) = ap P (res P (M1 + 1) (f.support.sup (fun γ => γ.1)) f) (fn x') := by
      rw [ap_res]
      refine ap_congr f (fun γ hγ => ?_)
      have h5 := Finset.le_sup (f := fun γ : Gam P => γ.1) hγ
      rw [map_sub, Pi.sub_apply, hp2]
      by_cases h6 : γ.1 ≤ M1
      · rw [if_pos ⟨Nat.zero_le _, h6⟩, if_neg (by omega), sub_self]
      · rw [if_neg (by omega), if_pos ⟨by omega, h5⟩, sub_zero]
    rw [this]; exact hN _ _ (by omega) w f hf
  refine ⟨x', by rw [hx']; exact X0.smul_mem _ u.2, p x', M1, by omega, ?_, h4.trans (min_le_left _ _),
    (hp1 x').trans hx1.le, ?_, ?_⟩
  · intro γ hγ
    rw [hp2] at hγ
    split_ifs at hγ with h5
    · refine ⟨?_, h5.2⟩
      by_contra h6
      exact hγ (hx0 γ (by omega))
    · exact absurd rfl hγ
  · have h5 : ‖x'‖ ≤ ‖x' - p x'‖ + ‖p x'‖ := by
      calc ‖x'‖ = ‖(x' - p x') + p x'‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have h6 := h4.trans (min_le_right _ _)
    linarith
  · intro b hb
    have h5 : fn (p x') = fun γ => if 0 ≤ γ.1 ∧ γ.1 ≤ M1 then fn x' γ else 0 := funext (hp2 x')
    rw [h5, ← ap_res, res_gI, max_self, min_eq_left hb]
    have := hN' M1 (by omega)
    rw [dist_zero_right] at this
    exact this.le
def YS (d lo hi : ℕ) (S : FF P) : Prop := ∃ (w : ℕ → Option ℕ) (F : ℕ → FF P), (∀ i < d, W P (w i) (F i)) ∧ Suc P d F ∧
  (∀ i < d, ∀ γ ∈ (F i).support, lo ≤ γ.1 ∧ γ.1 ≤ hi) ∧ S = ∑ i ∈ Finset.range d, F i
theorem YS_add {d1 d2 lo1 hi1 lo2 hi2 : ℕ} {S1 S2 : FF P} (h1 : YS d1 lo1 hi1 S1) (h2 : YS d2 lo2 hi2 S2)
    (h : hi1 < lo2) (h3 : lo1 ≤ hi1) (h4 : lo2 ≤ hi2) : YS (d1 + d2) lo1 hi2 (S1 + S2) := by
  obtain ⟨w1, F1, a1, b1, c1, rfl⟩ := h1
  obtain ⟨w2, F2, a2, b2, c2, rfl⟩ := h2
  refine ⟨fun i => if i < d1 then w1 i else w2 (i - d1), fun i => if i < d1 then F1 i else F2 (i - d1), ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h5 : i < d1
    · simp only [if_pos h5]; exact a1 i h5
    · simp only [if_neg h5]; exact a2 _ (by omega)
  · intro i k hik hk γ hγ γ' hγ'
    by_cases h5 : i < d1
    · simp only [if_pos h5] at hγ
      have e1 := c1 i h5 γ hγ
      by_cases h6 : k < d1
      · simp only [if_pos h6] at hγ'; exact b1 i k hik h6 γ hγ γ' hγ'
      · simp only [if_neg h6] at hγ'
        have e2 := c2 (k - d1) (by omega) γ' hγ'; omega
    · have h6 : ¬ k < d1 := by omega
      simp only [if_neg h5] at hγ; simp only [if_neg h6] at hγ'
      exact b2 (i - d1) (k - d1) (by omega) (by omega) γ hγ γ' hγ'
  · intro i hi γ hγ
    by_cases h5 : i < d1
    · simp only [if_pos h5] at hγ; have := c1 i h5 γ hγ; omega
    · simp only [if_neg h5] at hγ; have := c2 (i - d1) (by omega) γ hγ; omega
  · rw [Finset.sum_range_add]
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => by rw [if_pos (Finset.mem_range.1 hi)])
    · exact Finset.sum_congr rfl (fun i _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left])
theorem YS_supp {d lo hi : ℕ} {S : FF P} (h : YS d lo hi S) : ∀ γ ∈ S.support, lo ≤ γ.1 ∧ γ.1 ≤ hi := by
  obtain ⟨w, F, -, -, c, rfl⟩ := h
  intro γ hγ
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hγ
  obtain ⟨i, hi, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  exact c i (Finset.mem_range.1 hi) γ (Finsupp.mem_support_iff.2 h1)
theorem YS_chain {d : ℕ} {lo hi : ℕ → ℕ} {S : ℕ → FF P} (h : ∀ i, YS d (lo i) (hi i) (S i))
    (h1 : ∀ i, lo i ≤ hi i) (h2 : ∀ i, hi i < lo (i + 1)) (n : ℕ) :
    YS ((n + 1) * d) (lo 0) (hi n) (∑ i ∈ Finset.range (n + 1), S i) := by
  have h3 : ∀ n, lo 0 ≤ lo n := fun n => monotone_nat_of_le_succ (fun i => (h1 i).trans (h2 i).le) (Nat.zero_le n)
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul (n + 1) d]
    exact YS_add ih (h (n + 1)) (h2 n) ((h3 n).trans (h1 n)) (h1 _)
theorem yx_sep {lo hi : ℕ → ℕ} (h1 : ∀ i, lo i ≤ hi i) (h2 : ∀ i, hi i < lo (i + 1)) {i l : ℕ} (h : i < l) :
    hi i < lo l :=
  (h2 i).trans_le (monotone_nat_of_le_succ (fun i => (h1 i).trans (h2 i).le) (Nat.succ_le_of_lt h))
theorem yx_diag {lo hi : ℕ → ℕ} (h1 : ∀ i, lo i ≤ hi i) (h2 : ∀ i, hi i < lo (i + 1)) {S : ℕ → FF P}
    {y : ℕ → Gam P → ℂ} (hS : ∀ i, ∀ γ ∈ (S i).support, lo i ≤ γ.1 ∧ γ.1 ≤ hi i)
    (hy : ∀ i, Blk P (lo i) (hi i) (y i)) (n : ℕ) :
    ap P (∑ i ∈ Finset.range n, S i) (∑ i ∈ Finset.range n, y i) = ∑ i ∈ Finset.range n, ap P (S i) (y i) := by
  rw [ap_sum_left]
  refine Finset.sum_congr rfl (fun i hi' => ?_)
  rw [ap_sum]
  refine Finset.sum_eq_single_of_mem i hi' (fun l _ hl => ap_disj _ (hy l) (fun γ hγ h => ?_))
  have h3 := hS i γ hγ
  rcases lt_or_gt_of_ne hl with h4 | h4
  · have := yx_sep h1 h2 h4; omega
  · have := yx_sep h1 h2 h4; omega
theorem Blk_sum {lo hi : ℕ → ℕ} (h1 : ∀ i, lo i ≤ hi i) (h2 : ∀ i, hi i < lo (i + 1)) 
    {y : ℕ → Gam P → ℂ} (hy : ∀ i, Blk P (lo i) (hi i) (y i)) (n : ℕ) (c : ℂ) :
    Blk P (lo 0) (hi n) (c • ∑ i ∈ Finset.range (n + 1), y i) := by
  intro γ hγ
  have h3 : (∑ i ∈ Finset.range (n + 1), y i) γ ≠ 0 := fun h => hγ (by rw [Pi.smul_apply, h, smul_zero])
  rw [Finset.sum_apply] at h3
  obtain ⟨i, hi', h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  have h5 := hy i γ h4
  have h6 := monotone_nat_of_le_succ (fun i => (h1 i).trans (h2 i).le) (Nat.zero_le i)
  have h7 := monotone_nat_of_le_succ (fun i => (h2 i).le.trans (h1 (i + 1))) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi'))
  omega
theorem yx_nsum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (c : ℂ) (n : ℕ) (v : ℕ → V) {δ : ℝ}
    (h : ∀ i < n, ‖v i‖ ≤ δ) : ‖c • ∑ i ∈ Finset.range n, v i‖ ≤ ‖c‖ * (n * δ) := by
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le_of_le _ (fun i hi => h i (Finset.mem_range.1 hi))).trans ?_
  simp
theorem yx_minv (j : ℕ) : ‖((1 / (mm j : ℚ) : ℚ) : ℂ)‖ = 1 / (mm j : ℝ) := by
  push_cast; rw [norm_div, norm_one, Complex.norm_natCast]
def YB (X0 : Submodule ℂ (E P)) (δ : ℝ) (m k M : ℕ) (t : E P × ℕ × ℕ × FF P) : Prop :=
  M < t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ Blk P t.2.1 t.2.2.1 (fn t.1) ∧ ‖t.1‖ ≤ 2 ∧
  (∀ b, t.2.2.1 ≤ b → ‖ap P (gI P 0 b) (fn t.1)‖ ≤ δ) ∧ (∃ x' ∈ X0, ‖x' - t.1‖ ≤ δ) ∧
  YS (m ^ k) t.2.1 t.2.2.1 t.2.2.2 ∧ (2 : ℝ) ^ k / 4 ≤ (ap P t.2.2.2 (fn t.1)).re
def YA (X0 : Submodule ℂ (E P)) (η : ℝ) (m M0 : ℕ) (lo hi : ℕ → ℕ) (z : ℕ → E P) : Prop :=
  M0 < lo 0 ∧ (∀ i, lo i ≤ hi i) ∧ (∀ i, hi i < lo (i + 1)) ∧ (∀ i, Blk P (lo i) (hi i) (fn (z i))) ∧
  (∀ i, ‖z i‖ ≤ 2) ∧ (∀ i b, hi i ≤ b → ‖ap P (gI P 0 b) (fn (z i))‖ ≤ η) ∧
  (∀ i, ∃ x' ∈ X0, ‖x' - z i‖ ≤ η) ∧ (m : ℝ) ≤ ‖∑ i ∈ Finset.range m, z i‖
theorem yx_base [∀ l, Finite (P l)] (X0 : Submodule ℂ (E P)) (hinf : ¬ FiniteDimensional ℂ X0) (m M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, YB X0 δ m 0 M t := by
  obtain ⟨x', hx', y, M1, h1, h2, h3, h4, h5, h6⟩ := yx_hump X0 hinf M hδ
  obtain ⟨w, f, hf, h7⟩ := exists_ap y (r := 1 / 4) (by norm_num) (by linarith)
  have hv : ‖ap P f (fn y)‖ ≠ 0 := by intro h; rw [h] at h7; norm_num at h7
  obtain ⟨c, hc, hcv⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * ap P f (fn y) = ((‖ap P f (fn y)‖ : ℝ) : ℂ) := by
    refine ⟨(starRingEnd ℂ) (ap P f (fn y)) / ((‖ap P f (fn y)‖ : ℝ) : ℂ), ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self hv]
    · rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff (by exact_mod_cast hv)]; ring
  refine ⟨(c • y, M + 1, M1, res P (M + 1) M1 f), Nat.lt_succ_self _, h1, ?_, ?_, ?_, ⟨c • x', X0.smul_mem _ hx', ?_⟩, ?_, ?_⟩
  · intro γ hγ
    change fn (c • y) γ ≠ 0 at hγ
    rw [map_smul, Pi.smul_apply] at hγ
    exact h2 γ (fun h => hγ (by rw [h, smul_zero]))
  · change ‖c • y‖ ≤ 2
    rw [norm_smul, hc]; linarith
  · intro b hb
    change ‖ap P (gI P 0 b) (fn (c • y))‖ ≤ δ
    rw [map_smul, ap_smul, norm_mul, hc, one_mul]; exact h6 b hb
  · change ‖c • x' - c • y‖ ≤ δ
    rw [← smul_sub, norm_smul, hc, one_mul]; exact h3
  · refine ⟨fun _ => w, fun _ => res P (M + 1) M1 f, fun _ _ => W_res hf _ _, ?_, fun _ _ γ hγ => (res_supp _ _ f hγ).2, ?_⟩
    · intro i k hik hk; rw [pow_zero] at hk; omega
    · simp
  · change (2 : ℝ) ^ 0 / 4 ≤ (ap P (res P (M + 1) M1 f) (fn (c • y))).re
    rw [map_smul, ap_smul, ap_res_blk f h2, hcv, Complex.ofReal_re, pow_zero]; exact h7.le
theorem yx_step (X0 : Submodule ℂ (E P)) (n M0 : ℕ) {η : ℝ} (hη : 0 < η)
    (H : ¬ ∃ lo hi z, YA X0 η (n + 1) M0 lo hi z) (k : ℕ)
    (hQ : ∀ (M : ℕ) (δ : ℝ), 0 < δ → ∃ t, YB X0 δ (n + 1) k M t) :
    ∀ (M : ℕ) (δ : ℝ), 0 < δ → ∃ t, YB X0 δ (n + 1) (k + 1) M t := by
  intro M δ hδ
  have hδ' : 0 < min (δ / 2) η := lt_min (half_pos hδ) hη
  obtain ⟨t, ht, htR⟩ := yx_chain (fun t => YB X0 (min (δ / 2) η) (n + 1) k (max M M0) t)
    (fun s t => s.2.2.1 < t.2.1) (hQ _ _ hδ') (fun s _ => by
      obtain ⟨t, h⟩ := hQ (max (max M M0) s.2.2.1) _ hδ'
      exact ⟨t, ⟨lt_of_le_of_lt (le_max_left _ _) h.1, h.2⟩, lt_of_le_of_lt (le_max_right _ _) h.1⟩)
  obtain ⟨lo, hlo⟩ : ∃ lo : ℕ → ℕ, lo = fun i => (t i).2.1 := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℕ → ℕ, hi = fun i => (t i).2.2.1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ → E P, z = fun i => (t i).1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → FF P, S = fun i => (t i).2.2.2 := ⟨_, rfl⟩
  have b1 : ∀ i, max M M0 < lo i := fun i => by rw [hlo]; exact (ht i).1
  have a1 : ∀ i, lo i ≤ hi i := fun i => by rw [hlo, hhi]; exact (ht i).2.1
  have a2 : ∀ i, hi i < lo (i + 1) := fun i => by rw [hlo, hhi]; exact htR i
  have b2 : ∀ i, Blk P (lo i) (hi i) (fn (z i)) := fun i => by rw [hlo, hhi, hz]; exact (ht i).2.2.1
  have b3 : ∀ i, ‖z i‖ ≤ 2 := fun i => by rw [hz]; exact (ht i).2.2.2.1
  have b4 : ∀ i b, hi i ≤ b → ‖ap P (gI P 0 b) (fn (z i))‖ ≤ min (δ / 2) η := fun i => by
    rw [hhi, hz]; exact (ht i).2.2.2.2.1
  have b5 : ∀ i, ∃ x' ∈ X0, ‖x' - z i‖ ≤ min (δ / 2) η := fun i => by rw [hz]; exact (ht i).2.2.2.2.2.1
  have b6 : ∀ i, YS ((n + 1) ^ k) (lo i) (hi i) (S i) := fun i => by
    rw [hlo, hhi, hS]; exact (ht i).2.2.2.2.2.2.1
  have b7 : ∀ i, (2 : ℝ) ^ k / 4 ≤ (ap P (S i) (fn (z i))).re := fun i => by
    rw [hS, hz]; exact (ht i).2.2.2.2.2.2.2
  clear hlo hhi hz hS ht htR
  have hN : ‖∑ i ∈ Finset.range (n + 1), z i‖ < ((n + 1 : ℕ) : ℝ) := by
    by_contra h
    push_neg at h
    exact H ⟨lo, hi, z, lt_of_le_of_lt (le_max_right _ _) (b1 0), a1, a2, b2, b3,
      fun i b hb => (b4 i b hb).trans (min_le_right _ _),
      fun i => by obtain ⟨x', h1, h2⟩ := b5 i; exact ⟨x', h1, h2.trans (min_le_right _ _)⟩, h⟩
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((2 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hc' : ‖c‖ = 2 / ((n + 1 : ℕ) : ℝ) := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hb : ‖c‖ * (((n + 1 : ℕ) : ℝ) * min (δ / 2) η) ≤ δ := by
    rw [hc', ← mul_assoc, div_mul_cancel₀ _ hn.ne']; linarith [min_le_left (δ / 2) η]
  have mlo : Monotone lo := monotone_nat_of_le_succ (fun i => (a1 i).trans (a2 i).le)
  have mhi : Monotone hi := monotone_nat_of_le_succ (fun i => (a2 i).le.trans (a1 (i + 1)))
  choose x' hx' hx2 using b5
  refine ⟨(c • ∑ i ∈ Finset.range (n + 1), z i, lo 0, hi n, ∑ i ∈ Finset.range (n + 1), S i),
    lt_of_le_of_lt (le_max_left _ _) (b1 0), (mlo (Nat.zero_le n)).trans (a1 n), ?_, ?_, ?_,
    ⟨c • ∑ i ∈ Finset.range (n + 1), x' i, X0.smul_mem _ (X0.sum_mem (fun i _ => hx' i)), ?_⟩, ?_, ?_⟩
  · change Blk P (lo 0) (hi n) (fn (c • ∑ i ∈ Finset.range (n + 1), z i))
    rw [map_smul, map_sum]
    exact Blk_sum a1 a2 b2 n c
  · change ‖c • ∑ i ∈ Finset.range (n + 1), z i‖ ≤ 2
    rw [norm_smul, hc', div_mul_eq_mul_div, div_le_iff₀ hn]; linarith
  · intro b hb'
    change ‖ap P (gI P 0 b) (fn (c • ∑ i ∈ Finset.range (n + 1), z i))‖ ≤ δ
    rw [map_smul, map_sum, ap_smul, ap_sum, ← smul_eq_mul]
    exact (yx_nsum c (n + 1) (fun i => ap P (gI P 0 b) (fn (z i))) (fun i hi' =>
      b4 i b ((mhi (Nat.lt_succ_iff.1 hi')).trans hb'))).trans hb
  · change ‖c • ∑ i ∈ Finset.range (n + 1), x' i - c • ∑ i ∈ Finset.range (n + 1), z i‖ ≤ δ
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact (yx_nsum c (n + 1) (fun i => x' i - z i) (fun i _ => hx2 i)).trans hb
  · change YS ((n + 1) ^ (k + 1)) (lo 0) (hi n) (∑ i ∈ Finset.range (n + 1), S i)
    rw [pow_succ']
    exact YS_chain b6 a1 a2 n
  · change (2 : ℝ) ^ (k + 1) / 4 ≤ (ap P (∑ i ∈ Finset.range (n + 1), S i) (fn (c • ∑ i ∈ Finset.range (n + 1), z i))).re
    rw [map_smul, map_sum, ap_smul, yx_diag a1 a2 (fun i => YS_supp (b6 i)) b2, hc, Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : ((n + 1 : ℕ) : ℝ) * (2 ^ k / 4) ≤ ∑ i ∈ Finset.range (n + 1), (ap P (S i) (fn (z i))).re := by
      calc ((n + 1 : ℕ) : ℝ) * (2 ^ k / 4) = ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ k / 4 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => b7 i)
    calc (2 : ℝ) ^ (k + 1) / 4 = 2 / ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (2 ^ k / 4)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hn.ne', pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
theorem yx_avg [∀ l, Finite (P l)] (X0 : Submodule ℂ (E P)) (hinf : ¬ FiniteDimensional ℂ X0) (n M0 : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ lo hi z, YA X0 η (n + 1) M0 lo hi z := by
  by_contra H
  have Q : ∀ (k M : ℕ) (δ : ℝ), 0 < δ → ∃ t, YB X0 δ (n + 1) k M t := by
    intro k
    induction k with
    | zero => intro M δ hδ; exact yx_base X0 hinf _ M hδ
    | succ k ih => exact yx_step X0 n M0 hη H k ih
  obtain ⟨t, h1, h2, h3, h4, h5, h6, ⟨w, F, a, b, c, hS⟩, h8⟩ := Q (2 ^ (2 * n + 1 + 1) + 4) 0 1 one_pos
  have hle : (n + 1) ^ (2 ^ (2 * n + 1 + 1) + 4) ≤ nn (2 * n + 1 + 1) := by
    have e1 : 2 ^ (2 * n + 1 + 3) = 4 * 2 ^ (2 * n + 1 + 1) := by ring
    have e2 : 2 ^ 2 ≤ 2 ^ (2 * n + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine (Nat.pow_le_pow_left ?_ _).trans (nn_pow (2 * n + 1) _ (by omega))
    have e3 := mm_ge (2 * n + 1 + 1)
    have e4 := nn_pos (2 * n + 1)
    exact (by omega : n + 1 ≤ mm (2 * n + 1 + 1)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hW := (ap_le t.1 (even_node (j := 2 * n + 1 + 1) ⟨n + 1, by ring⟩ hle w F a b)).trans h4
  have hmm : (0 : ℝ) < mm (2 * n + 1 + 1) := by exact_mod_cast mm_pos _
  rw [← hS, ap_smul_left, norm_mul, yx_minv, div_mul_eq_mul_div, one_mul, div_le_iff₀ hmm] at hW
  have h9 := h8.trans ((Complex.re_le_norm _).trans hW)
  have h10 : (2 : ℝ) ^ (2 ^ (2 * n + 1 + 1) + 4) = 16 * mm (2 * n + 1 + 1) := by
    unfold mm; push_cast; rw [pow_add]; ring
  rw [h10] at h9
  linarith
theorem ap_ne {f : FF P} {y : Gam P → ℂ} (h : ap P f y ≠ 0) : ∃ γ ∈ f.support, y γ ≠ 0 := by
  by_contra h1
  push_neg at h1
  exact h (by rw [← ap_zero f]; exact ap_congr f h1)
theorem res_node (a b d : ℕ) (q : ℚ) (F : ℕ → FF P) :
    res P a b (q • ∑ i ∈ Finset.range d, F i) = q • ∑ i ∈ Finset.range d, res P a b (F i) := by
  ext γ
  simp only [res_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply]
  split_ifs <;> simp
theorem yx_cnt {lo hi : ℕ → ℕ} (h1 : ∀ i, lo i ≤ hi i) (h2 : ∀ i, hi i < lo (i + 1))
    {y : ℕ → Gam P → ℂ} (hy : ∀ i, Blk P (lo i) (hi i) (y i)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w f, W P w f → ∀ i, ‖ap P f (y i)‖ ≤ B) (m i : ℕ) (hm : nn i ≤ m) {f : FF P} (hf : W P (some i) f) :
    ‖ap P f (∑ l ∈ Finset.range m, y l)‖ ≤ 2 * m * B / mm i := by
  classical
  cases hf with
  | node _ d a b w F hd hF hs hsp =>
    rw [res_node, ap_smul_left, ap_sum_left, norm_mul, yx_minv, div_mul_eq_mul_div, one_mul]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    set T := (Finset.range d ×ˢ Finset.range m).filter (fun p => ap P (res P a b (F p.1)) (y p.2) ≠ 0) with hT
    have key : ∀ p ∈ T, ∀ p' ∈ T, p.1 < p'.1 → p.2 ≤ p'.2 := by
      intro p hp p' hp' hlt
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1', hp2'⟩ := Finset.mem_filter.1 hp'
      obtain ⟨γ, g1, g2⟩ := ap_ne hp2
      obtain ⟨γ', g1', g2'⟩ := ap_ne hp2'
      have e1 := hs p.1 p'.1 hlt (Finset.mem_range.1 (Finset.mem_product.1 hp1').1) γ (res_supp _ _ _ g1).1 γ' (res_supp _ _ _ g1').1
      have e2 := hy _ γ g2
      have e3 := hy _ γ' g2'
      by_contra h
      have e4 := yx_sep h1 h2 (not_le.1 h)
      omega
    have hcard : T.card ≤ d + m := by
      rw [← Finset.card_range (d + m)]
      refine Finset.card_le_card_of_injOn (fun p => p.1 + p.2) ?_ ?_
      · intro p hp
        have h3 := Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
        have h4 := Finset.mem_range.1 h3.1
        have h5 := Finset.mem_range.1 h3.2
        simp only [Finset.coe_range, Set.mem_Iio]; omega
      · intro p hp p' hp' he
        have he' : p.1 + p.2 = p'.1 + p'.2 := he
        have k1 := key p (Finset.mem_coe.1 hp) p' (Finset.mem_coe.1 hp')
        have k2 := key p' (Finset.mem_coe.1 hp') p (Finset.mem_coe.1 hp)
        rcases lt_trichotomy p.1 p'.1 with h | h | h
        · have := k1 h; omega
        · exact Prod.ext h (by omega)
        · have := k2 h; omega
    calc ‖∑ c ∈ Finset.range d, ap P (res P a b (F c)) (∑ l ∈ Finset.range m, y l)‖
        ≤ ∑ c ∈ Finset.range d, ∑ l ∈ Finset.range m, ‖ap P (res P a b (F c)) (y l)‖ :=
          norm_sum_le_of_le _ (fun c _ => by rw [ap_sum]; exact norm_sum_le _ _)
      _ = ∑ p ∈ Finset.range d ×ˢ Finset.range m, ‖ap P (res P a b (F p.1)) (y p.2)‖ :=
          (Finset.sum_product' (Finset.range d) (Finset.range m) (fun c l => ‖ap P (res P a b (F c)) (y l)‖)).symm
      _ = ∑ p ∈ T, ‖ap P (res P a b (F p.1)) (y p.2)‖ := by
          rw [hT, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          split_ifs with h
          · rfl
          · rw [not_not.1 h, norm_zero]
      _ ≤ T.card • B := Finset.sum_le_card_nsmul _ _ _ (fun p hp => by
          have h3 := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
          exact hB _ _ (W_res (hF p.1 (Finset.mem_range.1 h3.1)) a b) p.2)
      _ ≤ 2 * m * B := by
          rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hB0
          exact_mod_cast (by omega : T.card ≤ 2 * m)
theorem yx_gI {lo hi : ℕ → ℕ} (h1 : ∀ i, lo i ≤ hi i) (h2 : ∀ i, hi i < lo (i + 1))
    {y : ℕ → Gam P → ℂ} (hy : ∀ i, Blk P (lo i) (hi i) (y i)) {B η : ℝ} (hB0 : 0 ≤ B) (hη : 0 ≤ η)
    (hB : ∀ w f, W P w f → ∀ i, ‖ap P f (y i)‖ ≤ B)
    (hG : ∀ i b, hi i ≤ b → ‖ap P (gI P 0 b) (y i)‖ ≤ η) (m a b : ℕ) :
    ‖ap P (gI P a b) (∑ l ∈ Finset.range m, y l)‖ ≤ 2 * (m * η + B) := by
  classical
  have key : ∀ b, ‖ap P (gI P 0 b) (∑ l ∈ Finset.range m, y l)‖ ≤ m * η + B := by
    intro b
    have h3 : ∀ l ∈ Finset.range m, ‖ap P (gI P 0 b) (y l)‖ ≤ η + if lo l ≤ b ∧ b < hi l then B else 0 := by
      intro l _
      by_cases h4 : hi l ≤ b
      · rw [if_neg (by omega), add_zero]; exact hG l b h4
      · by_cases h5 : lo l ≤ b
        · rw [if_pos ⟨h5, by omega⟩]; exact (hB _ _ (W.sum 0 b) l).trans (by linarith)
        · rw [if_neg (by omega), add_zero, ap_disj _ (hy l), norm_zero]
          · exact hη
          · intro γ hγ h6
            rw [Finsupp.mem_support_iff, gI_apply] at hγ
            exact hγ (if_neg (fun h7 => by have := h7.2; omega))
    rw [ap_sum]
    refine (norm_sum_le_of_le _ h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, nsmul_eq_mul]
    have h4 : ((Finset.range m).filter (fun l => lo l ≤ b ∧ b < hi l)).card ≤ 1 := by
      refine Finset.card_le_one.2 (fun l hl k hk => ?_)
      have h5 := (Finset.mem_filter.1 hl).2
      have h6 := (Finset.mem_filter.1 hk).2
      rcases lt_trichotomy l k with h | h | h
      · have := yx_sep h1 h2 h; omega
      · exact h
      · have := yx_sep h1 h2 h; omega
    have h5 : (((Finset.range m).filter (fun l => lo l ≤ b ∧ b < hi l)).card : ℝ) ≤ 1 := by exact_mod_cast h4
    nlinarith
  have h0 : 0 ≤ m * η + B := by positivity
  cases a with
  | zero => exact (key b).trans (by linarith)
  | succ a =>
    by_cases hab : a ≤ b
    · have h3 := key b
      have h4 := key a
      have h5 : ap P (gI P (a + 1) b) (∑ l ∈ Finset.range m, y l) = ap P (gI P 0 b) (∑ l ∈ Finset.range m, y l) -
          ap P (gI P 0 a) (∑ l ∈ Finset.range m, y l) := by
        rw [gI_split (Nat.zero_le _) hab, ap_add_left, add_sub_cancel_left]
      rw [h5]
      exact (norm_sub_le _ _).trans (by linarith)
    · have h3 : gI P (a + 1) b = 0 := by
        ext γ
        rw [gI_apply, if_neg (fun h7 => by have := h7.2; omega)]; rfl
      rw [h3, ap_zero_left, norm_zero]; linarith
theorem yx_good [∀ l, Finite (P l)] (X0 : Submodule ℂ (E P)) (hinf : ¬ FiniteDimensional ℂ X0) (s M0 : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (x x' : E P) (lo hi : ℕ) (w : Option ℕ) (φ : FF P), x' ∈ X0 ∧ ‖x' - x‖ ≤ η ∧ M0 < lo ∧ lo ≤ hi ∧
      Blk P lo hi (fn x) ∧ W P w φ ∧ (∀ γ ∈ φ.support, lo ≤ γ.1 ∧ γ.1 ≤ hi) ∧ ap P φ (fn x) = 1 ∧ ‖x‖ ≤ 4 ∧
      (∀ i f, W P (some i) f → i ≤ s → ‖ap P f (fn x)‖ ≤ 8 / mm i) ∧ ∀ a b, ‖ap P (gI P a b) (fn x)‖ ≤ η := by
  obtain ⟨K, hK⟩ := exists_nat_gt (32 / η)
  rw [div_lt_iff₀ hη] at hK
  obtain ⟨lo, hi, z, h1, h2, h3, h4, h5, h6, h7, h8⟩ := yx_avg X0 hinf (nn s + K) M0 (η := η / 16) (by positivity)
  obtain ⟨n, hn⟩ : ∃ n, n = nn s + K := ⟨_, rfl⟩
  rw [← hn] at h8
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmK : (K : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ n + 1)
  have hmη : 32 < ((n + 1 : ℕ) : ℝ) * η := hK.trans_le (mul_le_mul_of_nonneg_right hmK hη.le)
  obtain ⟨w, f, hf, hv⟩ := exists_ap (∑ i ∈ Finset.range (n + 1), z i) (r := ((n + 1 : ℕ) : ℝ) / 2) (by positivity) (by linarith)
  obtain ⟨v, hvd⟩ : ∃ v, v = ap P f (fn (∑ i ∈ Finset.range (n + 1), z i)) := ⟨_, rfl⟩
  rw [← hvd] at hv
  have hv0 : 0 < ‖v‖ := by linarith
  have hvi : ‖v⁻¹‖ ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
    rw [norm_inv, inv_le_comm₀ hv0 (by positivity), inv_div]; exact hv.le
  have hs : ∀ a C : ℝ, 0 ≤ a → a ≤ ((n + 1 : ℕ) : ℝ) * C → ‖v⁻¹‖ * a ≤ 2 * C := by
    intro a C ha haC
    calc ‖v⁻¹‖ * a ≤ 2 / ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * C) := mul_le_mul hvi haC ha (by positivity)
      _ = 2 * C := by rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hB : ∀ w f, W P w f → ∀ i, ‖ap P f (fn (z i))‖ ≤ 2 := fun w f hf i => (ap_le (z i) hf).trans (h5 i)
  have hblk : Blk P (lo 0) (hi n) (fn (v⁻¹ • ∑ i ∈ Finset.range (n + 1), z i)) := by
    rw [map_smul, map_sum]; exact Blk_sum h2 h3 h4 n _
  choose x' hx' hx2 using h7
  refine ⟨v⁻¹ • ∑ i ∈ Finset.range (n + 1), z i, v⁻¹ • ∑ i ∈ Finset.range (n + 1), x' i, lo 0, hi n, w,
    res P (lo 0) (hi n) f, X0.smul_mem _ (X0.sum_mem (fun i _ => hx' i)), ?_, h1, ?_, hblk, W_res hf _ _,
    fun γ hγ => (res_supp _ _ _ hγ).2, ?_, ?_, ?_, ?_⟩
  · rw [← smul_sub, ← Finset.sum_sub_distrib]
    refine (yx_nsum v⁻¹ (n + 1) (fun i => x' i - z i) (fun i _ => hx2 i)).trans ?_
    exact (hs _ (η / 16) (by positivity) le_rfl).trans (by linarith)
  · exact (monotone_nat_of_le_succ (fun i => (h2 i).trans (h3 i).le) (Nat.zero_le n)).trans (h2 n)
  · rw [ap_res_blk f hblk, map_smul, ap_smul, ← hvd, inv_mul_cancel₀ (norm_pos_iff.1 hv0)]
  · refine (yx_nsum v⁻¹ (n + 1) z (fun i _ => h5 i)).trans ?_
    exact (hs _ 2 (by positivity) le_rfl).trans (by norm_num)
  · intro i g hg his
    rw [map_smul, map_sum, ap_smul, norm_mul]
    have h9 := yx_cnt h2 h3 h4 (by norm_num : (0 : ℝ) ≤ 2) hB (n + 1) i (by have := nn_mono his; omega) hg
    refine (hs _ (4 / mm i) (norm_nonneg _) (h9.trans (le_of_eq (by ring)))).trans (le_of_eq (by ring))
  · intro a b
    rw [map_smul, map_sum, ap_smul, norm_mul]
    have h9 := yx_gI h2 h3 h4 (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ η / 16) hB h6 (n + 1) a b
    refine (hs _ (η / 2) (norm_nonneg _) (h9.trans ?_)).trans (le_of_eq (by ring))
    nlinarith
theorem EP_mono {x : Gam P → ℂ} {j : ℕ} {C D : ℝ} (h : EP P x j C) (hCD : C ≤ D) : EP P x j D where
  bd w f hf := (h.bd w f hf).trans hCD
  small i f hf hi := (h.small i f hf hi).trans (div_le_div_of_nonneg_right hCD (Nat.cast_nonneg _))
  large i f hf hi := (h.large i f hf hi).trans (div_le_div_of_nonneg_right hCD (Nat.cast_nonneg _))
  base f hf := (h.base f hf).trans (div_le_div_of_nonneg_right hCD (Nat.cast_nonneg _))
def YG (X0 : Submodule ℂ (E P)) (η : ℝ) (M : ℕ) (t : E P × E P × ℕ × ℕ × Option ℕ × FF P × ℕ) : Prop :=
  t.2.1 ∈ X0 ∧ ‖t.2.1 - t.1‖ ≤ η ∧ M < t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2.1 ∧ Blk P t.2.2.1 t.2.2.2.1 (fn t.1) ∧
  W P t.2.2.2.2.1 t.2.2.2.2.2.1 ∧ (∀ γ ∈ t.2.2.2.2.2.1.support, t.2.2.1 ≤ γ.1 ∧ γ.1 ≤ t.2.2.2.1) ∧
  ap P t.2.2.2.2.2.1 (fn t.1) = 1 ∧ ‖t.1‖ ≤ 4 ∧
  (∀ i f, W P (some i) f → i ≤ t.2.2.2.2.2.2 → ‖ap P f (fn t.1)‖ ≤ 8 / mm i) ∧ ∀ a b, ‖ap P (gI P a b) (fn t.1)‖ ≤ η
theorem yx_next [∀ l, Finite (P l)] (X0 : Submodule ℂ (E P)) (hinf : ¬ FiniteDimensional ℂ X0) (M : ℕ) {η : ℝ} (hη : 0 < η)
    (t : E P × E P × ℕ × ℕ × Option ℕ × FF P × ℕ) (ht : YG X0 η M t) : ∃ t', YG X0 η M t' ∧
      (t.2.2.2.1 < t'.2.2.1 ∧ t.2.2.2.2.2.2 < t'.2.2.2.2.2.2 ∧
        ∀ i f, W P (some i) f → t'.2.2.2.2.2.2 ≤ i → ‖ap P f (fn t.1)‖ ≤ η) := by
  obtain ⟨x, x', lo, hi, w, φ, s⟩ := t
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ht
  dsimp only at *
  obtain ⟨K, hK⟩ := exists_nat_gt ((((hi : ℝ) - lo + 1) * 4) / η)
  rw [div_lt_iff₀ hη] at hK
  obtain ⟨y, y', lo', hi', w', φ', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ :=
    yx_good X0 hinf (s + 1 + K) (max M hi) hη
  refine ⟨(y, y', lo', hi', w', φ', s + 1 + K), ⟨g1, g2, lt_of_le_of_lt (le_max_left _ _) g3, g4, g5, g6, g7, g8, g9, g10, g11⟩,
    lt_of_le_of_lt (le_max_right _ _) g3, (by omega : s < s + 1 + K), ?_⟩
  intro i f hf hi'
  have hi2 : s + 1 + K ≤ i := hi'
  refine ((block_bound h4 h5 (B := 4) (fun γ => (coord_le x γ).trans h9)).2 i f hf).trans ?_
  have hmm : (0 : ℝ) < mm i := by exact_mod_cast mm_pos i
  rw [div_le_iff₀ hmm]
  have h12 : (K : ℝ) ≤ mm i := by have := mm_ge i; exact_mod_cast (by omega : K ≤ mm i)
  nlinarith

/-! BLOCK H2 -/
omit [∀ l, Countable (P l)] in
theorem h2_ap_lc (f : FF P) (y : Gam P → ℂ) : ap P f y = Finsupp.linearCombination ℚ y f := by
  simp [ap, Finsupp.linearCombination_apply, Rat.smul_def]

omit [∀ l, Countable (P l)] in
theorem h2_ap_node (m : ℕ) (d a b : ℕ) (F : ℕ → FF P) (y : Gam P → ℂ) :
    ap P (res P a b ((1 / (m : ℚ)) • ∑ i ∈ Finset.range d, F i)) y =
      (1 / (m : ℂ)) * ∑ i ∈ Finset.range d, ap P (res P a b (F i)) y := by
  have h1 : res P a b ((1 / (m : ℚ)) • ∑ i ∈ Finset.range d, F i) =
      (1 / (m : ℚ)) • ∑ i ∈ Finset.range d, res P a b (F i) := by
    ext γ
    simp only [res, Finsupp.filter_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    split_ifs <;> simp
  rw [h1]; simp only [h2_ap_lc, map_smul, map_sum]
  rw [Rat.smul_def]; push_cast; rfl

omit [∀ l, Countable (P l)] in
theorem h2_ap_comb (f : FF P) (s : Finset ℕ) (c : ℕ → ℂ) (x : ℕ → Gam P → ℂ) :
    ap P f (∑ k ∈ s, c k • x k) = ∑ k ∈ s, c k * ap P f (x k) := by
  simp only [ap, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => by ring

omit [∀ l, Countable (P l)] in
theorem h2_ap_smul' (f : FF P) (c : ℂ) (y : Gam P → ℂ) : ap P f (c • y) = c * ap P f y := by
  simp only [ap, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum]
  exact Finsupp.sum_congr (fun γ _ => by ring)

omit [∀ l, Countable (P l)] in
theorem h2_ap_zero_of {f : FF P} {y : Gam P → ℂ} {lo hi : ℕ} (hy : Blk P lo hi y)
    (h : ¬ ∃ γ ∈ f.support, lo ≤ γ.1 ∧ γ.1 ≤ hi) : ap P f y = 0 := by
  unfold ap Finsupp.sum
  apply Finset.sum_eq_zero; intro γ hγ
  by_cases h0 : y γ = 0
  · simp [h0]
  · exact absurd ⟨γ, hγ, hy γ h0⟩ h

omit [∀ l, Countable (P l)] in
theorem h2_res_supp {a b : ℕ} {f : FF P} {γ : Gam P} (h : γ ∈ (res P a b f).support) :
    γ ∈ f.support ∧ a ≤ γ.1 ∧ γ.1 ≤ b := by
  unfold res at h
  rw [Finsupp.support_filter, Finset.mem_filter] at h
  exact h

theorem h2_W_node {i : ℕ} {f : FF P} (hf : W P (some i) f) : ∃ (d a b : ℕ) (w : ℕ → Option ℕ) (F : ℕ → FF P),
    d ≤ nn i ∧ (∀ l < d, W P (w l) (F l)) ∧ Suc P d F ∧ (Odd i → Special P i d w F) ∧
    (∀ l < d, W P (w l) (res P a b (F l))) ∧ Suc P d (fun l => res P a b (F l)) ∧
    ∀ y, ap P f y = (1 / (mm i : ℂ)) * ∑ l ∈ Finset.range d, ap P (res P a b (F l)) y := by
  cases hf with
  | node _ d a b w F hd hF hs hsp =>
    exact ⟨d, a, b, w, F, hd, hF, hs, hsp, fun l hl => W_res (hF l hl) a b,
      fun i k hik hk γ hγ γ' hγ' => hs i k hik hk γ (h2_res_supp hγ).1 γ' (h2_res_supp hγ').1,
      fun y => h2_ap_node _ _ _ _ _ _⟩

theorem h2_mm_two (j : ℕ) : 2 ≤ mm j := by
  unfold mm
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
theorem h2_mm_mono {i j : ℕ} (h : i ≤ j) : mm i ≤ mm j := by
  unfold mm
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
theorem h2_mm_sq {i j : ℕ} (h : j < i) : mm j ^ 2 ≤ mm i := by
  refine le_trans (le_of_eq ?_) (h2_mm_mono h)
  unfold mm; rw [← pow_mul, ← pow_succ]
theorem h2_mm_ge (k : ℕ) : 2 ^ k ≤ mm k := by
  unfold mm; exact Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le
theorem h2_nn_four : ∀ j : ℕ, 4 ≤ nn j
  | 0 => le_refl _
  | j + 1 => by
    have h1 := h2_nn_four j
    have h2 := h2_mm_two (j + 1)
    rw [nn]
    calc 4 ≤ 100 * nn j * mm (j + 1) := by nlinarith
      _ = (100 * nn j * mm (j + 1)) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) Nat.one_le_two_pow
theorem h2_nn_step (j : ℕ) : nn j ≤ nn (j + 1) := by
  have h1 := h2_nn_four j
  have h2 := h2_mm_two (j + 1)
  rw [nn]
  calc nn j ≤ 100 * nn j * mm (j + 1) := by nlinarith
    _ = (100 * nn j * mm (j + 1)) ^ 1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) Nat.one_le_two_pow
theorem h2_nn_mono : Monotone nn := monotone_nat_of_le_succ h2_nn_step
theorem h2_nn_big (j : ℕ) : mm (j + 1) ^ 4 * (nn j * (10 * nn j) ^ (2 ^ (j + 2))) ≤ nn (j + 1) := by
  have h1 := h2_nn_four j
  have h2 := h2_mm_two (j + 1)
  rw [nn]
  have h3 : (2 : ℕ) ^ (j + 3) = 2 ^ (j + 2) + 2 ^ (j + 2) := by ring
  have h4 : 4 ≤ 2 ^ (j + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h3, pow_add (100 * nn j * mm (j + 1))]
  have h5 : (10 * nn j) ^ (2 ^ (j + 2)) ≤ (100 * nn j * mm (j + 1)) ^ (2 ^ (j + 2)) :=
    Nat.pow_le_pow_left (by nlinarith) _
  have h6 : mm (j + 1) ^ 4 * nn j ≤ (100 * nn j * mm (j + 1)) ^ (2 ^ (j + 2)) := by
    calc mm (j + 1) ^ 4 * nn j ≤ mm (j + 1) ^ 4 * (100 * nn j) ^ 4 := by
          apply Nat.mul_le_mul_left
          calc nn j ≤ 100 * nn j := by omega
            _ = (100 * nn j) ^ 1 := (pow_one _).symm
            _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ = (100 * nn j * mm (j + 1)) ^ 4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) h4
  calc _ = (mm (j + 1) ^ 4 * nn j) * (10 * nn j) ^ (2 ^ (j + 2)) := by ring
    _ ≤ _ := Nat.mul_le_mul h6 h5

theorem h2_js_lt {N : ℕ} {x : ℕ → Gam P → ℂ} {js lo hi : ℕ → ℕ} {C : ℝ} (h : RIS P N x js lo hi C) {k k' : ℕ}
    (hk : k < k') : k' < N → js k < js k' := by
  induction k', hk using Nat.le_induction with
  | base => intro h1; exact h.mono k h1
  | succ n hn ih => intro h1; exact (ih (by omega)).trans (h.mono n h1)
theorem h2_lh_lt {N : ℕ} {x : ℕ → Gam P → ℂ} {js lo hi : ℕ → ℕ} {C : ℝ} (h : RIS P N x js lo hi C) {k k' : ℕ}
    (hk : k < k') : k' < N → hi k < lo k' := by
  induction k', hk using Nat.le_induction with
  | base => intro h1; exact h.succ k h1
  | succ n hn ih =>
    intro h1
    exact ((ih (by omega)).trans_le (h.lohi n (by omega))).trans (h.succ n h1)

theorem h2_hull (A : Finset ℕ) {p q : ℕ} (hA : A ⊆ Finset.Ico p q) (hpq : p ≤ q) : ∃ u v, u ≤ v ∧ v ≤ q ∧ p ≤ u ∧
    A ⊆ Finset.Ico u v ∧ ∀ k ∈ Finset.Ico u v, ∃ k1 ∈ A, ∃ k2 ∈ A, k1 ≤ k ∧ k ≤ k2 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨p, p, le_refl _, hpq, le_refl _, by simp, by simp⟩
  · have h1 := Finset.mem_Ico.1 (hA (A.min'_mem hne))
    have h2 := Finset.mem_Ico.1 (hA (A.max'_mem hne))
    have h3 := A.min'_le _ (A.max'_mem hne)
    refine ⟨A.min' hne, A.max' hne + 1, by omega, by omega, h1.1, fun k hk => ?_, fun k hk => ?_⟩
    · exact Finset.mem_Ico.2 ⟨A.min'_le _ hk, Nat.lt_succ_of_le (A.le_max' _ hk)⟩
    · have := Finset.mem_Ico.1 hk
      exact ⟨_, A.min'_mem hne, _, A.max'_mem hne, this.1, by omega⟩

theorem h2_sum_low {N : ℕ} {x : ℕ → Gam P → ℂ} {js lo hi : ℕ → ℕ} {C : ℝ} (h : RIS P N x js lo hi C) (hC : 0 ≤ C)
    {i : ℕ} {f : FF P} (hf : W P (some i) f) {A : Finset ℕ} (hA : ∀ k ∈ A, k < N ∧ js k ≤ i) :
    ∑ k ∈ A, ‖ap P f (x k)‖ ≤ 3 * C := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  have h0 : A.max' hne ∈ A := A.max'_mem hne
  have hb : ∀ k ∈ A, ‖ap P f (x k)‖ ≤ C * (1 / 2) ^ k + (if k = A.max' hne then C else 0) := by
    intro k hk
    by_cases hkk : k = A.max' hne
    · rw [if_pos hkk]
      have h1 := h.bd k (hA k hk).1 _ f hf
      have h2 : 0 ≤ C * (1 / 2 : ℝ) ^ k := by positivity
      linarith
    · rw [if_neg hkk, add_zero]
      have hlt : k < A.max' hne := lt_of_le_of_ne (A.le_max' k hk) hkk
      have hk0 := hA _ h0
      have h2 : js (k + 1) ≤ i := by
        rcases Nat.lt_or_ge (k + 1) (A.max' hne) with h3 | h3
        · exact (h2_js_lt h h3 hk0.1).le.trans hk0.2
        · have h4 : k + 1 = A.max' hne := by omega
          rw [h4]; exact hk0.2
      have h5 := h.large k (by omega) i f hf h2
      rwa [one_div, inv_pow, ← div_eq_mul_inv]
  have h5 : ∑ k ∈ A, (1 / 2 : ℝ) ^ k ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.2 (hA k hk).1)
      (fun _ _ _ => by positivity)).trans (sum_geometric_two_le N)
  calc _ ≤ ∑ k ∈ A, (C * (1 / 2) ^ k + (if k = A.max' hne then C else 0)) := Finset.sum_le_sum hb
    _ = C * ∑ k ∈ A, (1 / 2 : ℝ) ^ k + C := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos h0]
    _ ≤ 3 * C := by nlinarith

theorem h2_peel {N : ℕ} {x : ℕ → Gam P → ℂ} {js lo hi : ℕ → ℕ} {C : ℝ} (h : RIS P N x js lo hi C) (hC : 0 ≤ C)
    {s : ℕ → ℂ} (hs : ∀ k, ‖s k‖ ≤ 1) {σ K : ℝ} (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hch : ∀ w f, W P w f → ∀ p q, p ≤ q → q ≤ N →
      ‖∑ k ∈ Finset.Ico p q, s k * ap P f (x k)‖ ≤ C * (((q : ℝ) - p) * σ + K))
    {i : ℕ} {f : FF P} (hf : W P (some i) f) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ N) :
    ‖∑ k ∈ Finset.Ico p q, s k * ap P f (x k)‖ ≤
      C * (3 + (1 / (mm i : ℝ)) * (min (nn i : ℝ) ((q : ℝ) - p) + (((q : ℝ) - p) * σ + nn i * K))) := by
  classical
  obtain ⟨d, a, b, w, F, hd, -, -, -, hG, hGs, hfG⟩ := h2_W_node hf
  generalize hGdef : (fun l => res P a b (F l)) = G at hGs
  have hGl : ∀ l, res P a b (F l) = G l := fun l => by rw [← hGdef]
  simp only [hGl] at hG hfG
  have hm : (0 : ℝ) < mm i := by have := h2_mm_two i; positivity
  have hM0 : ∀ l k, k < N → (¬ ∃ γ ∈ (G l).support, lo k ≤ γ.1 ∧ γ.1 ≤ hi k) → ap P (G l) (x k) = 0 :=
    fun l k hk hn => h2_ap_zero_of (h.blk k hk) hn
  generalize hMdef : (fun l k => ∃ γ ∈ (G l).support, lo k ≤ γ.1 ∧ γ.1 ≤ hi k) = M
  have hMe : ∀ l k, (∃ γ ∈ (G l).support, lo k ≤ γ.1 ∧ γ.1 ≤ hi k) = M l k := fun l k => by rw [← hMdef]
  simp only [hMe] at hM0
  have hMM : ∀ l l' k k', l < l' → l' < d → k < N → M l k → M l' k' → k ≤ k' := by
    intro l l' k k' hl hl' hk h1 h2
    rw [← hMe] at h1 h2
    obtain ⟨γ, hγ, h3, h4⟩ := h1
    obtain ⟨γ', hγ', h5, h6⟩ := h2
    by_contra hlt
    have h7 := h2_lh_lt h (not_le.1 hlt) hk
    have h8 := hGs l l' hl hl' γ hγ γ' hγ'
    omega
  have hIN : ∀ k ∈ Finset.Ico p q, k < N := fun k hk => (Finset.mem_Ico.1 hk).2.trans_le hq
  have hsn : ∀ k z, ‖s k * z‖ ≤ ‖z‖ := fun k z => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hs k)
  let Z : ℕ → Prop := fun k => ∃ l l', l < l' ∧ l' < d ∧ M l k ∧ M l' k
  have hqp : (0 : ℝ) ≤ (q : ℝ) - p := by
    have : (p : ℝ) ≤ q := by exact_mod_cast hpq
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico p q) (fun k => js k ≤ i)]
  have e1 : ‖∑ k ∈ (Finset.Ico p q).filter (fun k => js k ≤ i), s k * ap P f (x k)‖ ≤ 3 * C := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hsn k _).trans (h2_sum_low h hC hf ?_))
    intro k hk
    rw [Finset.mem_filter] at hk
    exact ⟨hIN k hk.1, hk.2⟩
  generalize hA' : (Finset.Ico p q).filter (fun k => ¬ js k ≤ i) = A'
  have hA'm : ∀ k ∈ A', k ∈ Finset.Ico p q ∧ i < js k := by
    intro k hk; rw [← hA', Finset.mem_filter] at hk; exact ⟨hk.1, not_le.1 hk.2⟩
  rw [← Finset.sum_filter_add_sum_filter_not A' Z]
  have e2 : ‖∑ k ∈ A'.filter Z, s k * ap P f (x k)‖ ≤ min (nn i : ℝ) ((q : ℝ) - p) * (C / mm i) := by
    have c1 : ((A'.filter Z).card : ℝ) ≤ min (nn i : ℝ) ((q : ℝ) - p) := by
      refine le_min ?_ ?_
      · have hz : ∀ k ∈ A'.filter Z, ∃ l l', l < l' ∧ l' < d ∧ M l k ∧ M l' k := fun k hk => (Finset.mem_filter.1 hk).2
        choose! g g' hg using hz
        have : (A'.filter Z).card ≤ (Finset.range d).card := by
          refine Finset.card_le_card_of_injOn g (fun k hk => ?_) ?_
          · have := hg k hk
            exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))
          · intro k hk k' hk' hkk
            have h1 := hg k hk
            have h2 := hg k' hk'
            have hk1 := hIN k (hA'm k (Finset.mem_filter.1 hk).1).1
            have hk2 := hIN k' (hA'm k' (Finset.mem_filter.1 hk').1).1
            have hkk' : g k = g k' := hkk
            apply le_antisymm
            · exact hMM _ _ _ _ h2.1 h2.2.1 hk1 (hkk' ▸ h1.2.2.1) h2.2.2.2
            · exact hMM _ _ _ _ h1.1 h1.2.1 hk2 (hkk' ▸ h2.2.2.1) h1.2.2.2
        rw [Finset.card_range] at this
        exact_mod_cast this.trans hd
      · have : (A'.filter Z).card ≤ (Finset.Ico p q).card :=
          Finset.card_le_card fun k hk => (hA'm k (Finset.mem_filter.1 hk).1).1
        rw [Nat.card_Ico] at this
        have h3 : ((A'.filter Z).card : ℝ) ≤ ((q - p : ℕ) : ℝ) := by exact_mod_cast this
        rwa [Nat.cast_sub hpq] at h3
    calc _ ≤ ∑ k ∈ A'.filter Z, C / mm i := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (hsn k _).trans ?_)
          have := hA'm k (Finset.mem_filter.1 hk).1
          exact h.small k (hIN k this.1) i f hf this.2
      _ = ((A'.filter Z).card : ℝ) * (C / mm i) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right c1 (by positivity)
  generalize hA3 : A'.filter (fun k => ¬ Z k) = A3
  have hA3m : ∀ k ∈ A3, k ∈ Finset.Ico p q ∧ i < js k ∧ ¬ Z k := by
    intro k hk; rw [← hA3, Finset.mem_filter] at hk; exact ⟨(hA'm k hk.1).1, (hA'm k hk.1).2, hk.2⟩
  have hA3i : ∀ k, k ∈ Finset.Ico p q → i < js k → ¬ Z k → k ∈ A3 := by
    intro k h1 h2 h3
    rw [← hA3, Finset.mem_filter, ← hA', Finset.mem_filter]; exact ⟨⟨h1, not_le.2 h2⟩, h3⟩
  have hhull := fun l => h2_hull (A3.filter (M l)) (p := p) (q := q)
    (fun k hk => (hA3m k (Finset.mem_filter.1 hk).1).1) hpq
  choose u v huv hvq hpu hsub hbt using hhull
  have e3 : ∀ l < d, ∑ k ∈ A3, s k * ap P (G l) (x k) = ∑ k ∈ Finset.Ico (u l) (v l), s k * ap P (G l) (x k) := by
    intro l hl
    have h1 : ∑ k ∈ A3.filter (M l), s k * ap P (G l) (x k) = ∑ k ∈ A3, s k * ap P (G l) (x k) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk' => ?_
      rw [hM0 l k (hIN k (hA3m k hk).1) fun hM => hk' (Finset.mem_filter.2 ⟨hk, hM⟩), mul_zero]
    rw [← h1]
    refine Finset.sum_subset (hsub l) fun k hk hk' => ?_
    have hkI := Finset.mem_Ico.1 hk
    have hkI' : k ∈ Finset.Ico p q := Finset.mem_Ico.2 ⟨(hpu l).trans hkI.1, hkI.2.trans_le (hvq l)⟩
    rw [hM0 l k (hIN k hkI') fun hM => hk' ?_, mul_zero]
    obtain ⟨k1, hk1, k2, hk2, h12, h22⟩ := hbt l k hk
    have hne1 : k1 ≠ k := fun he => hk' (he ▸ hk1)
    have hne2 : k2 ≠ k := fun he => hk' (he ▸ hk2)
    have hk1' := Finset.mem_filter.1 hk1
    have hk2' := Finset.mem_filter.1 hk2
    refine Finset.mem_filter.2 ⟨hA3i k hkI' ?_ ?_, hM⟩
    · exact (hA3m k1 hk1'.1).2.1.trans (h2_js_lt h (by omega) (hIN k hkI'))
    · rintro ⟨l1, l2, hl12, hl2, hm1, hm2⟩
      rcases Nat.lt_or_ge l l2 with hc | hc
      · have := hMM l l2 k2 k hc hl2 (hIN k2 (hA3m k2 hk2'.1).1) hk2'.2 hm2
        omega
      · have := hMM l1 l k k1 (by omega) hl (hIN k hkI') hm1 hk1'.2
        omega
  have hdis : ∀ l l', l < l' → l' < d → Disjoint (Finset.Ico (u l) (v l)) (Finset.Ico (u l') (v l')) := by
    intro l l' hl hl'
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨k1, hk1, k2, hk2, h12, h22⟩ := hbt l k hk
    obtain ⟨k3, hk3, k4, hk4, h32, h42⟩ := hbt l' k hk'
    have hk2' := Finset.mem_filter.1 hk2
    have hk3' := Finset.mem_filter.1 hk3
    have h5 := hMM l l' k2 k3 hl hl' (hIN k2 (hA3m k2 hk2'.1).1) hk2'.2 hk3'.2
    have h6 : k3 = k2 := by omega
    subst h6
    exact (hA3m k3 hk2'.1).2.2 ⟨l, l', hl, hl', hk2'.2, hk3'.2⟩
  have hcard : ∑ l ∈ Finset.range d, ((v l : ℝ) - u l) ≤ (q : ℝ) - p := by
    have h1 : ∑ l ∈ Finset.range d, (Finset.Ico (u l) (v l)).card ≤ (Finset.Ico p q).card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun k hk => ?_
        obtain ⟨l, -, hk⟩ := Finset.mem_biUnion.1 hk
        have hkI := Finset.mem_Ico.1 hk
        exact Finset.mem_Ico.2 ⟨(hpu l).trans hkI.1, hkI.2.trans_le (hvq l)⟩
      · intro l hl l' hl' hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact hdis l l' hlt (Finset.mem_range.1 hl')
        · exact (hdis l' l hlt (Finset.mem_range.1 hl)).symm
    simp only [Nat.card_Ico] at h1
    calc _ = ((∑ l ∈ Finset.range d, (v l - u l) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun l _ => (Nat.cast_sub (huv l)).symm
      _ ≤ ((q - p : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := Nat.cast_sub hpq
  have e4 : ‖∑ k ∈ A3, s k * ap P f (x k)‖ ≤ (1 / (mm i : ℝ)) * (C * (((q : ℝ) - p) * σ + nn i * K)) := by
    have h1 : ∑ k ∈ A3, s k * ap P f (x k) =
        (1 / (mm i : ℂ)) * ∑ l ∈ Finset.range d, ∑ k ∈ A3, s k * ap P (G l) (x k) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hfG, ← Finset.mul_sum]; ring
    rw [h1, norm_mul]
    have h2 : ‖(1 / (mm i : ℂ))‖ = 1 / (mm i : ℝ) := by simp
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ ∑ l ∈ Finset.range d, C * (((v l : ℝ) - u l) * σ + K) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          have hl' := Finset.mem_range.1 hl
          rw [e3 l hl']
          exact hch _ _ (hG l hl') _ _ (huv l) ((hvq l).trans hq)
      _ = C * ((∑ l ∈ Finset.range d, ((v l : ℝ) - u l)) * σ + d * K) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ _ := by
          have hd' : (d : ℝ) ≤ nn i := by exact_mod_cast hd
          have := mul_le_mul_of_nonneg_right hcard hσ
          have := mul_le_mul_of_nonneg_right hd' hK
          exact mul_le_mul_of_nonneg_left (by linarith) hC
  refine (norm_add_le _ _).trans ((add_le_add e1 ((norm_add_le _ _).trans (add_le_add e2 e4))).trans (le_of_eq ?_))
  ring

theorem h2_triv {N : ℕ} {x : ℕ → Gam P → ℂ} {js lo hi : ℕ → ℕ} {C : ℝ} (h : RIS P N x js lo hi C)
    {s : ℕ → ℂ} (hs : ∀ k, ‖s k‖ ≤ 1) :
    ∀ w f, W P w f → ∀ p q, p ≤ q → q ≤ N →
      ‖∑ k ∈ Finset.Ico p q, s k * ap P f (x k)‖ ≤ C * (((q : ℝ) - p) * 1 + 0) := by
  intro w f hf p q hpq hq
  calc _ ≤ ∑ k ∈ Finset.Ico p q, C := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hs k)).trans
          (h.bd k ((Finset.mem_Ico.1 hk).2.trans_le hq) w f hf)
    _ = _ := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hpq]; ring

theorem h2_heavy {N : ℕ} {x : ℕ → Gam P → ℂ} {js lo hi : ℕ → ℕ} {C : ℝ} (h : RIS P N x js lo hi C) (hC : 0 ≤ C)
    {s : ℕ → ℂ} (hs : ∀ k, ‖s k‖ ≤ 1) {i : ℕ} {f : FF P} (hf : W P (some i) f) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ N) :
    ‖∑ k ∈ Finset.Ico p q, s k * ap P f (x k)‖ ≤ C * (3 + ((q : ℝ) - p) * (2 / (mm i : ℝ))) := by
  have hm : (0 : ℝ) < mm i := by have := h2_mm_two i; positivity
  refine (h2_peel h hC hs zero_le_one le_rfl (h2_triv h hs) hf hpq hq).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (nn i : ℝ) ((q : ℝ) - p)) (by positivity : 0 ≤ 1 / (mm i : ℝ))
  have h2 : ((q : ℝ) - p) * (2 / (mm i : ℝ)) = 1 / (mm i : ℝ) * ((q : ℝ) - p) + 1 / (mm i : ℝ) * ((q : ℝ) - p) := by ring
  rw [h2, mul_add]
  have h3 : ((q : ℝ) - p) * 1 + (nn i : ℝ) * 0 = (q : ℝ) - p := by ring
  rw [h3]; linarith

theorem h2_base_bd {N : ℕ} {x : ℕ → Gam P → ℂ} {js lo hi : ℕ → ℕ} {C : ℝ} (h : RIS P N x js lo hi C) (hC : 0 ≤ C)
    {s : ℕ → ℂ} (hs : ∀ k, ‖s k‖ ≤ 1) {f : FF P} (hf : W P none f) {p q : ℕ} (hq : q ≤ N) :
    ‖∑ k ∈ Finset.Ico p q, s k * ap P f (x k)‖ ≤ 2 * C := by
  have hsn : ∀ k z, ‖s k * z‖ ≤ ‖z‖ := fun k z => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hs k)
  have hIN : ∀ k ∈ Finset.Ico p q, k < N := fun k hk => (Finset.mem_Ico.1 hk).2.trans_le hq
  have hbd := fun k hk => h.bd k hk _ f hf
  cases hf with
  | ev γ =>
    have he : ∀ y : Gam P → ℂ, ap P (Finsupp.single γ 1) y = y γ := fun y => by simp [ap]
    simp only [he] at hbd ⊢
    by_cases hex : ∃ k ∈ Finset.Ico p q, x k γ ≠ 0
    · obtain ⟨k, hk, hk0⟩ := hex
      rw [Finset.sum_eq_single_of_mem k hk]
      · exact (hsn k _).trans ((hbd k (hIN k hk)).trans (by linarith))
      · intro k' hk' hne
        by_contra h0
        have h1 := h.blk k (hIN k hk) γ hk0
        have h2 := h.blk k' (hIN k' hk') γ (right_ne_zero_of_mul h0)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := h2_lh_lt h hlt (hIN k hk); omega
        · have := h2_lh_lt h hlt (hIN k' hk'); omega
    · rw [Finset.sum_eq_zero, norm_zero]
      · linarith
      · intro k hk
        by_contra h0
        exact hex ⟨k, hk, right_ne_zero_of_mul h0⟩
  | sum a b =>
    calc _ ≤ ∑ k ∈ Finset.Ico p q, C * (1 / 2 : ℝ) ^ k := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (hsn k _).trans ?_)
          rw [one_div, inv_pow, ← div_eq_mul_inv]
          exact h.gsum k (hIN k hk) a b
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          have h5 : ∑ k ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ k ≤ 2 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.2 (hIN k hk))
              (fun _ _ _ => by positivity)).trans (sum_geometric_two_le N)
          nlinarith

theorem h2_est {N : ℕ} {x : ℕ → Gam P → ℂ} {js lo hi : ℕ → ℕ} {C : ℝ} (h : RIS P N x js lo hi C) (hC : 0 ≤ C)
    {s : ℕ → ℂ} (hs : ∀ k, ‖s k‖ ≤ 1) {j nb : ℕ} (hnb : 4 ≤ nb) (hlow : ∀ i < j, nn i ≤ nb) {fl : ℝ} (hfl : 0 ≤ fl)
    (hhigh : ∀ i, j ≤ i → ∀ f, W P (some i) f → ∀ p q, p ≤ q → q ≤ N →
      ‖∑ k ∈ Finset.Ico p q, s k * ap P f (x k)‖ ≤ C * (((q : ℝ) - p) * fl + 10)) (r : ℕ) :
    ∀ w f, W P w f → ∀ p q, p ≤ q → q ≤ N → ‖∑ k ∈ Finset.Ico p q, s k * ap P f (x k)‖ ≤
      C * (((q : ℝ) - p) * ((1 / 2) ^ r + fl) + (10 * (nb : ℝ)) ^ r) := by
  have hnb' : (4 : ℝ) ≤ nb := by exact_mod_cast hnb
  induction r with
  | zero =>
    intro w f hf p q hpq hq
    refine (h2_triv h hs w f hf p q hpq hq).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hqp : (p : ℝ) ≤ q := by exact_mod_cast hpq
    have := mul_nonneg (sub_nonneg.2 hqp) hfl
    simp only [pow_zero]; linarith
  | succ r ih =>
    intro w f hf p q hpq hq
    have hqp : (0 : ℝ) ≤ (q : ℝ) - p := sub_nonneg.2 (by exact_mod_cast hpq)
    have hX : (1 : ℝ) ≤ (10 * (nb : ℝ)) ^ r := one_le_pow₀ (by linarith)
    have hh : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
    rw [pow_succ, pow_succ]
    generalize (10 * (nb : ℝ)) ^ r = X at *
    generalize (1 / 2 : ℝ) ^ r = Y at *
    have hnX : (4 : ℝ) * 1 ≤ nb * X := mul_le_mul hnb' hX (by norm_num) (by linarith)
    have hq1 := mul_nonneg hqp hh
    have hq2 := mul_nonneg hqp hfl
    cases w with
    | none =>
      refine (h2_base_bd h hC hs hf hq).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hC
      nlinarith
    | some i =>
      rcases Nat.lt_or_ge i j with hij | hij
      · refine (h2_peel h hC hs (by positivity) (by linarith) ih hf hpq hq).trans (mul_le_mul_of_nonneg_left ?_ hC)
        have hm : (2 : ℝ) ≤ mm i := by exact_mod_cast h2_mm_two i
        have hn : (nn i : ℝ) ≤ nb := by exact_mod_cast hlow i hij
        have hn0 : (0 : ℝ) ≤ nn i := Nat.cast_nonneg _
        have h1 : 1 / (mm i : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm
        have h2 : min (nn i : ℝ) ((q : ℝ) - p) + (((q : ℝ) - p) * (Y + fl) + nn i * X) ≤
            nb + (((q : ℝ) - p) * (Y + fl) + nb * X) :=
          add_le_add ((min_le_left _ _).trans hn) (add_le_add_right (mul_le_mul_of_nonneg_right hn (by linarith)) _)
        have h3 : 0 ≤ min (nn i : ℝ) ((q : ℝ) - p) + (((q : ℝ) - p) * (Y + fl) + nn i * X) := by
          have := le_min hn0 hqp
          have : 0 ≤ (nn i : ℝ) * X := mul_nonneg hn0 (by linarith)
          rw [mul_add]; linarith
        have h4 := mul_le_mul h1 h2 h3 (by norm_num)
        have h5 : (nb : ℝ) ≤ nb * X := le_mul_of_one_le_right (by linarith) hX
        rw [mul_add] at h4 ⊢
        nlinarith
      · refine (hhigh i hij f hf p q hpq hq).trans (mul_le_mul_of_nonneg_left ?_ hC)
        nlinarith

theorem ep_of_ris {j : ℕ} (hj : 1 ≤ j) {x : ℕ → Gam P → ℂ} {js lo hi : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : RIS P (nn j) x js lo hi C) :
    EP P (((mm j : ℂ) / (nn j : ℂ)) • ∑ k ∈ Finset.range (nn j), x k) j (10 * C) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hs : ∀ k : ℕ, ‖(fun _ => (1 : ℂ)) k‖ ≤ 1 := fun k => by simp
  have hap : ∀ f, ap P f (((mm (j' + 1) : ℂ) / (nn (j' + 1) : ℂ)) • ∑ k ∈ Finset.range (nn (j' + 1)), x k) =
      ((mm (j' + 1) : ℂ) / (nn (j' + 1) : ℂ)) *
        ∑ k ∈ Finset.Ico 0 (nn (j' + 1)), (fun _ => (1 : ℂ)) k * ap P f (x k) := by
    intro f
    rw [h2_ap_smul', ← h2_ap_comb]; simp
  have hbig := h2_nn_big j'
  have hm2 := h2_mm_two (j' + 1)
  have hn4 := h2_nn_four j'
  have hX1 : 1 ≤ (10 * nn j') ^ (2 ^ (j' + 1)) := Nat.one_le_pow _ _ (by omega)
  have hXX : (10 * nn j') ^ (2 ^ (j' + 1)) ≤ (10 * nn j') ^ (2 ^ (j' + 2)) :=
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbig' : mm (j' + 1) ^ 4 * (nn j' * (10 * nn j') ^ (2 ^ (j' + 1))) ≤ nn (j' + 1) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hXX)).trans hbig
  have hhigh : ∀ i, j' + 1 ≤ i → ∀ f, W P (some i) f → ∀ p q, p ≤ q → q ≤ nn (j' + 1) →
      ‖∑ k ∈ Finset.Ico p q, (fun _ => (1 : ℂ)) k * ap P f (x k)‖ ≤
        C * (((q : ℝ) - p) * (2 / (mm (j' + 1) : ℝ)) + 10) := by
    intro i hi f hf p q hpq hq
    refine (h2_heavy h hC hs hf hpq hq).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hqp : (0 : ℝ) ≤ (q : ℝ) - p := sub_nonneg.2 (by exact_mod_cast hpq)
    have h1 : (mm (j' + 1) : ℝ) ≤ mm i := by exact_mod_cast h2_mm_mono hi
    have h2 : (0 : ℝ) < mm (j' + 1) := by exact_mod_cast (by omega : 0 < mm (j' + 1))
    have h3 : 2 / (mm i : ℝ) ≤ 2 / (mm (j' + 1) : ℝ) := div_le_div_of_nonneg_left (by norm_num) h2 h1
    have := mul_le_mul_of_nonneg_left h3 hqp
    linarith
  have hE := h2_est h hC hs hn4 (fun i (hi : i < j' + 1) => h2_nn_mono (Nat.lt_succ_iff.1 hi)) (by positivity) hhigh (2 ^ (j' + 1))
  have hY : (1 / 2 : ℝ) ^ (2 ^ (j' + 1)) = 1 / (mm (j' + 1) : ℝ) := by
    unfold mm; push_cast; rw [one_div_pow]
  rw [hY] at hE
  have hbigR : (mm (j' + 1) : ℝ) ^ 4 * (nn j' * (10 * (nn j' : ℝ)) ^ (2 ^ (j' + 1))) ≤ nn (j' + 1) := by exact_mod_cast hbig'
  have hX1R : (1 : ℝ) ≤ (10 * (nn j' : ℝ)) ^ (2 ^ (j' + 1)) := by exact_mod_cast hX1
  have hn4R : (4 : ℝ) ≤ nn j' := by exact_mod_cast hn4
  have hm2R : (2 : ℝ) ≤ mm (j' + 1) := by exact_mod_cast hm2
  have hnorm : ‖((mm (j' + 1) : ℂ) / (nn (j' + 1) : ℂ))‖ = (mm (j' + 1) : ℝ) / nn (j' + 1) := by simp
  have hlow : ∀ i < j' + 1, (nn i : ℝ) ≤ nn j' := fun i hi => by exact_mod_cast h2_nn_mono (Nat.lt_succ_iff.1 hi)
  have hmi : ∀ i < j' + 1, (mm i : ℝ) ≤ mm (j' + 1) := fun i hi => by exact_mod_cast h2_mm_mono hi.le
  have hmi2 : ∀ i, j' + 1 < i → (mm (j' + 1) : ℝ) ^ 2 ≤ mm i := fun i hi => by exact_mod_cast h2_mm_sq hi
  have hred : ∀ f (B T : ℝ), ‖∑ k ∈ Finset.Ico 0 (nn (j' + 1)), (fun _ => (1 : ℂ)) k * ap P f (x k)‖ ≤ B →
      (mm (j' + 1) : ℝ) * B ≤ T * nn (j' + 1) →
      ‖ap P f (((mm (j' + 1) : ℂ) / (nn (j' + 1) : ℂ)) • ∑ k ∈ Finset.range (nn (j' + 1)), x k)‖ ≤ T := by
    intro f B T h1 h2
    have h0 : (0 : ℝ) < nn (j' + 1) := by exact_mod_cast (by have := h2_nn_four (j' + 1); omega : 0 < nn (j' + 1))
    rw [hap, norm_mul, hnorm, div_mul_eq_mul_div, div_le_iff₀ h0]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  have hP := fun f (hf : W P none f) => h2_base_bd h hC hs hf (p := 0) le_rfl
  have hL := fun i f (hf : W P (some i) f) => h2_heavy h hC hs hf (Nat.zero_le _) le_rfl
  have hS := fun i f (hf : W P (some i) f) =>
    h2_peel h hC hs (by positivity) (by positivity) hE hf (Nat.zero_le _) le_rfl
  have hEE := fun w f (hf : W P w f) => hE w f hf 0 _ (Nat.zero_le _) le_rfl
  clear hE hhigh hap hY hnorm hbig' hbig hXX hX1
  generalize (10 * (nn j' : ℝ)) ^ (2 ^ (j' + 1)) = X at *
  generalize hmdef : (mm (j' + 1) : ℝ) = m at *
  generalize hndef : (nn (j' + 1) : ℝ) = n at *
  generalize (nn j' : ℝ) = nb at *
  simp only [Nat.cast_zero, sub_zero] at hL hS hEE
  have hm0 : 0 < m := by linarith
  have hnbX : 4 ≤ nb * X := by nlinarith
  have hXn : X ≤ nb * X := by nlinarith
  have hbn : nb ≤ nb * X := by nlinarith
  have hm4 : 4 ≤ m ^ 2 := by nlinarith
  have hm24 : m ^ 2 * 4 ≤ m ^ 4 := by
    calc m ^ 2 * 4 ≤ m ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_left hm4 (by positivity)
      _ = _ := by ring
  have hm14 : m ≤ m ^ 4 := by nlinarith
  have b0 : m ^ 4 * 1 ≤ m ^ 4 * (nb * X) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b1 : m ^ 2 ≤ n := by linarith [sq_nonneg m]
  have b2 : m * (nb * X) ≤ n := (mul_le_mul_of_nonneg_right hm14 (by linarith)).trans hbigR
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) b1
  refine ⟨fun w f hf => ?_, fun i f hf hi => ?_, fun i f hf hi => ?_, fun f hf => ?_⟩
  · refine hred f _ _ (hEE w f hf) ?_
    have e : m * (C * (n * (1 / m + 2 / m) + X)) = C * (3 * n + m * X) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hXn hm0.le
    have : C * (3 * n + m * X) ≤ C * (10 * n) := mul_le_mul_of_nonneg_left (by linarith) hC
    linarith
  · have hi1 := hmi i hi
    have hi2 := hlow i hi
    have hi3 : (0 : ℝ) < mm i := by have := h2_mm_two i; positivity
    have hi4 : (0 : ℝ) ≤ nn i := Nat.cast_nonneg _
    refine hred f _ _ (hS i f hf) ?_
    generalize (mm i : ℝ) = μ at *
    generalize (nn i : ℝ) = ν at *
    have h1 : min ν n ≤ ν := min_le_left _ _
    have e : 10 * C / μ * n = (C * (10 * n)) / μ := by ring
    rw [e, le_div_iff₀ hi3]
    have e2 : m * (C * (3 + 1 / μ * (min ν n + (n * (1 / m + 2 / m) + ν * X)))) * μ =
        C * (3 * (m * μ) + m * min ν n + 3 * n + m * (ν * X)) := by field_simp; ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h2 : m * μ ≤ m ^ 2 := by nlinarith
    have h3 : m * min ν n ≤ m * (nb * X) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
    have h4 : m * (ν * X) ≤ m * (nb * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi2 (by linarith)) hm0.le
    linarith
  · have hi1 := hmi2 i hi
    have hi3 : (0 : ℝ) < mm i := by have := h2_mm_two i; positivity
    refine hred f _ _ (hL i f hf) ?_
    generalize (mm i : ℝ) = μ at *
    have e : 10 * C / m * n = (C * (10 * n)) / m := by ring
    rw [hmdef, e, le_div_iff₀ hm0]
    have e2 : m * (C * (3 + n * (2 / μ))) * m = C * (3 * m ^ 2 + 2 * n * (m ^ 2 / μ)) := by ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h2 : m ^ 2 / μ ≤ 1 := (div_le_one hi3).2 hi1
    nlinarith
  · refine hred f _ _ (hP f hf) ?_
    have e : 10 * C / m * n = (C * (10 * n)) / m := by ring
    rw [hmdef, e, le_div_iff₀ hm0]
    nlinarith

theorem h2_sig_inj {L L' : List (ℕ × FF P)} (h : sig P L = sig P L') : L = L' := by
  unfold sig at h
  have h1 : Nat.pair (code P L) (L.map Prod.fst).sum = Nat.pair (code P L') (L'.map Prod.fst).sum := by omega
  exact Classical.choose_spec (Countable.exists_injective_nat (List (ℕ × FF P))) (Nat.pair_eq_pair.1 h1).1

theorem h2_sig_gt {L : List (ℕ × FF P)} {a : ℕ × FF P} (h : a ∈ L) : a.1 < sig P L := by
  have h1 : a.1 ≤ (L.map Prod.fst).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)
  have h2 := Nat.right_le_pair (code P L) (L.map Prod.fst).sum
  unfold sig; omega

theorem h2_sp_mono {d : ℕ} {u : ℕ → ℕ} {F : ℕ → FF P}
    (hu : ∀ i, i + 1 < d → u (i + 1) = sig P ((List.range (i + 1)).map (fun k => (u k, F k)))) {i k : ℕ}
    (hik : i < k) (hk : k < d) : u i < u k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hu k' hk]
  exact h2_sig_gt (a := (u i, F i)) (List.mem_map.2 ⟨i, List.mem_range.2 hik, rfl⟩)

theorem h2_alt_sum (A : Finset ℕ) (hA : ∀ k1 ∈ A, ∀ k2 ∈ A, ∀ k, k1 ≤ k → k ≤ k2 → k ∈ A) :
    ‖∑ k ∈ A, (-1 : ℂ) ^ k‖ ≤ 1 := by
  obtain ⟨u, v, huv, -, -, hsub, hbt⟩ := h2_hull A (p := 0) (q := A.sup id + 1)
    (fun k hk => Finset.mem_Ico.2 ⟨Nat.zero_le _, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩) (Nat.zero_le _)
  have h1 : A = Finset.Ico u v := by
    refine Finset.Subset.antisymm hsub fun k hk => ?_
    obtain ⟨k1, h1, k2, h2, h3, h4⟩ := hbt k hk
    exact hA k1 h1 k2 h2 k h3 h4
  rw [h1, Finset.sum_Ico_eq_sum_range]
  simp only [pow_add]
  rw [← Finset.mul_sum, neg_one_geom_sum, norm_mul]
  split_ifs <;> simp

theorem h2_one_term (A : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ k ∈ A, ∀ k' ∈ A, Q k → Q k' → k = k') : ∑ k ∈ A, (if Q k then C else 0) ≤ C := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : (A.filter Q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk k' hk'
    have h1 := Finset.mem_filter.1 hk
    have h2 := Finset.mem_filter.1 hk'
    exact hQ k h1.1 k' h2.1 h1.2 h2.2
  have h2 : ((A.filter Q).card : ℝ) ≤ 1 := by exact_mod_cast h1
  nlinarith

/-- the part of a special functional that agrees with the dependent sequence -/
theorem h2_sp_good {n : ℕ} {C : ℝ} (hC : 1 ≤ C) {x : ℕ → Gam P → ℂ} {φ : ℕ → FF P} {t lo hi : ℕ → ℕ}
    (h : RIS P n x t lo hi C) (hW : ∀ k < n, W P (some (t k)) (φ k))
    (hφ : ∀ k < n, ∀ γ ∈ (φ k).support, lo k ≤ γ.1 ∧ γ.1 ≤ hi k) (h1 : ∀ k < n, ap P (φ k) (x k) = 1)
    (a b l0 : ℕ) (hl0 : l0 ≤ n) {p q : ℕ} (hq : q ≤ n) :
    ‖∑ l ∈ Finset.range l0, ∑ k ∈ Finset.Ico p q, (-1 : ℂ) ^ k * ap P (res P a b (φ l)) (x k)‖ ≤ 3 * C := by
  classical
  have hz : ∀ l < n, ∀ k < n, k ≠ l → ap P (res P a b (φ l)) (x k) = 0 := by
    intro l hl k hk hne
    refine h2_ap_zero_of (h.blk k hk) ?_
    rintro ⟨γ, hγ, h2, h3⟩
    have h4 := hφ l hl γ (h2_res_supp hγ).1
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := h2_lh_lt h hlt hl; omega
    · have := h2_lh_lt h hlt hk; omega
  have e1 : ∀ l ∈ Finset.range l0, ∑ k ∈ Finset.Ico p q, (-1 : ℂ) ^ k * ap P (res P a b (φ l)) (x k) =
      if l ∈ Finset.Ico p q then (-1 : ℂ) ^ l * ap P (res P a b (φ l)) (x l) else 0 := by
    intro l hl
    have hl' : l < n := (Finset.mem_range.1 hl).trans_le hl0
    split_ifs with hm
    · refine Finset.sum_eq_single_of_mem l hm fun k hk hne => ?_
      rw [hz l hl' k ((Finset.mem_Ico.1 hk).2.trans_le hq) hne, mul_zero]
    · refine Finset.sum_eq_zero fun k hk => ?_
      rw [hz l hl' k ((Finset.mem_Ico.1 hk).2.trans_le hq) (fun he => hm (he ▸ hk)), mul_zero]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
  generalize hD : (Finset.range l0).filter (fun l => l ∈ Finset.Ico p q) = D
  have hDm : ∀ l, l ∈ D ↔ l < l0 ∧ p ≤ l ∧ l < q := by
    intro l; rw [← hD, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  have hDn : ∀ l ∈ D, l < n := fun l hl => ((hDm l).1 hl).1.trans_le hl0
  rw [← Finset.sum_filter_add_sum_filter_not D (fun l => a ≤ lo l ∧ hi l ≤ b)]
  have e2 : ‖∑ l ∈ D.filter (fun l => a ≤ lo l ∧ hi l ≤ b), (-1 : ℂ) ^ l * ap P (res P a b (φ l)) (x l)‖ ≤ 1 := by
    have e3 : ∑ l ∈ D.filter (fun l => a ≤ lo l ∧ hi l ≤ b), (-1 : ℂ) ^ l * ap P (res P a b (φ l)) (x l) =
        ∑ l ∈ D.filter (fun l => a ≤ lo l ∧ hi l ≤ b), (-1 : ℂ) ^ l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨hl1, hl2, hl3⟩ := Finset.mem_filter.1 hl
      have h4 : res P a b (φ l) = φ l := by
        unfold res
        rw [Finsupp.filter_eq_self_iff]
        intro γ hγ
        have := hφ l (hDn l hl1) γ (Finsupp.mem_support_iff.2 hγ)
        exact ⟨hl2.trans this.1, this.2.trans hl3⟩
      rw [h4, h1 l (hDn l hl1), mul_one]
    rw [e3]
    refine h2_alt_sum _ fun k1 hk1 k2 hk2 k h3 h4 => ?_
    obtain ⟨hk11, hk12, hk13⟩ := Finset.mem_filter.1 hk1
    obtain ⟨hk21, hk22, hk23⟩ := Finset.mem_filter.1 hk2
    have hk1' := (hDm k1).1 hk11
    have hk2' := (hDm k2).1 hk21
    refine Finset.mem_filter.2 ⟨(hDm k).2 ⟨by omega, by omega, by omega⟩, ?_, ?_⟩
    · rcases Nat.lt_or_ge k1 k with h5 | h5
      · have := h2_lh_lt h h5 (by omega)
        have := h.lohi k1 (by omega)
        omega
      · have : k = k1 := by omega
        rw [this]; exact hk12
    · rcases Nat.lt_or_ge k k2 with h5 | h5
      · have := h2_lh_lt h h5 (by omega)
        have := h.lohi k2 (by omega)
        omega
      · have : k = k2 := by omega
        rw [this]; exact hk23
  have e4 : ‖∑ l ∈ D.filter (fun l => ¬ (a ≤ lo l ∧ hi l ≤ b)), (-1 : ℂ) ^ l * ap P (res P a b (φ l)) (x l)‖ ≤ 2 * C := by
    have hC0 : 0 ≤ C := by linarith
    calc _ ≤ ∑ l ∈ D.filter (fun l => ¬ (a ≤ lo l ∧ hi l ≤ b)), ((if lo l < a ∧ a ≤ hi l then C else 0) +
          (if lo l ≤ b ∧ b < hi l then C else 0)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
          have hb := h.bd l (hDn l hl1) _ _ (W_res (hW l (hDn l hl1)) a b)
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          by_cases hex : ∃ γ ∈ (res P a b (φ l)).support, lo l ≤ γ.1 ∧ γ.1 ≤ hi l
          · obtain ⟨γ, hγ, h5, h6⟩ := hex
            have h7 := (h2_res_supp hγ).2
            by_cases h8 : a ≤ lo l
            · have h9 : lo l ≤ b ∧ b < hi l := ⟨by omega, by by_contra h9; exact hl2 ⟨h8, by omega⟩⟩
              rw [if_pos h9]
              split_ifs <;> linarith
            · rw [if_pos ⟨by omega, by omega⟩]
              split_ifs <;> linarith
          · rw [h2_ap_zero_of (h.blk l (hDn l hl1)) hex, norm_zero]
            split_ifs <;> linarith
      _ ≤ C + C := by
          rw [Finset.sum_add_distrib]
          have hin : ∀ l ∈ D.filter (fun l => ¬ (a ≤ lo l ∧ hi l ≤ b)), l < n := fun l hl =>
            hDn l (Finset.mem_filter.1 hl).1
          refine add_le_add (h2_one_term _ _ hC0 ?_) (h2_one_term _ _ hC0 ?_)
          · intro k hk k' hk' h5 h6
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
            · have := h2_lh_lt h hlt (hin k' hk'); omega
            · have := h2_lh_lt h hlt (hin k hk); omega
          · intro k hk k' hk' h5 h6
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
            · have := h2_lh_lt h hlt (hin k' hk'); omega
            · have := h2_lh_lt h hlt (hin k hk); omega
      _ = _ := by ring
  refine (norm_add_le _ _).trans ((add_le_add e2 e4).trans ?_)
  linarith

theorem h2_sp_bd {j : ℕ} (hj : Odd j) {C : ℝ} (hC : 1 ≤ C) {x : ℕ → Gam P → ℂ} {φ : ℕ → FF P} {t lo hi : ℕ → ℕ}
    (h : RIS P (nn j) x t lo hi C) (hep : ∀ k < nn j, EP P (x k) (t k) C) (hW : ∀ k < nn j, W P (some (t k)) (φ k))
    (hφ : ∀ k < nn j, ∀ γ ∈ (φ k).support, lo k ≤ γ.1 ∧ γ.1 ≤ hi k) (h1 : ∀ k < nn j, ap P (φ k) (x k) = 1)
    (ht4 : 4 ∣ t 0) (ht0 : 100 * (nn j) ^ 2 ≤ mm (t 0))
    (ht : ∀ i, i + 1 < nn j → t (i + 1) = sig P ((List.range (i + 1)).map (fun k => (t k, φ k))))
    {f : FF P} (hf : W P (some j) f) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ nn j) :
    ‖∑ k ∈ Finset.Ico p q, (-1 : ℂ) ^ k * ap P f (x k)‖ ≤ 10 * C := by
  classical
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨d, a, b, w, F, hd, hF, -, hsp, hG, -, hfG⟩ := h2_W_node hf
  obtain ⟨u, hwu, hu0, hu⟩ := hsp hj
  have hn4 := h2_nn_four j
  have hs : ∀ k : ℕ, ‖(fun k => (-1 : ℂ) ^ k) k‖ ≤ 1 := fun k => by simp
  obtain ⟨l0, hl0d, hgood, hbad⟩ : ∃ l0, l0 ≤ d ∧ (∀ l < l0, u l = t l ∧ F l = φ l) ∧
      (l0 < d → ¬ (u l0 = t l0 ∧ F l0 = φ l0)) := by
    by_cases hex : ∃ l, l < d ∧ ¬ (u l = t l ∧ F l = φ l)
    · refine ⟨Nat.find hex, (Nat.find_spec hex).1.le, fun l hl => ?_, fun _ => (Nat.find_spec hex).2⟩
      by_contra hcon
      exact Nat.find_min hex hl ⟨hl.trans (Nat.find_spec hex).1, hcon⟩
    · refine ⟨d, le_rfl, fun l hl => ?_, fun hh => absurd hh (lt_irrefl _)⟩
      by_contra hcon
      exact hex ⟨l, hl, hcon⟩
  have hum : ∀ l < d, 100 * (nn j) ^ 2 ≤ mm (u l) := by
    intro l hl
    refine (hu0 (by omega)).2.trans (h2_mm_mono ?_)
    rcases Nat.eq_zero_or_pos l with rfl | hl'
    · exact le_rfl
    · exact (h2_sp_mono hu hl' hl).le
  have htm : ∀ l < nn j, 100 * (nn j) ^ 2 ≤ mm (t l) := by
    intro l hl
    refine ht0.trans (h2_mm_mono ?_)
    rcases Nat.eq_zero_or_pos l with rfl | hl'
    · exact le_rfl
    · exact (h2_sp_mono ht hl' hl).le
  have hn0 : (4 : ℝ) ≤ nn j := by exact_mod_cast hn4
  have hqn : (q : ℝ) - p ≤ nn j := by
    have h2 : (q : ℝ) ≤ nn j := by exact_mod_cast hq
    have h3 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    linarith
  have hqp : (0 : ℝ) ≤ (q : ℝ) - p := sub_nonneg.2 (by exact_mod_cast hpq)
  have hmR : ∀ i, 100 * (nn j) ^ 2 ≤ mm i → (nn j : ℝ) ^ 2 ≤ mm i ∧ 2 * (nn j : ℝ) ≤ mm i := by
    intro i hi
    have h2 : (100 : ℝ) * (nn j : ℝ) ^ 2 ≤ mm i := by exact_mod_cast hi
    constructor <;> nlinarith
  have hsum : ∑ k ∈ Finset.Ico p q, (-1 : ℂ) ^ k * ap P f (x k) = (1 / (mm j : ℂ)) *
      (∑ l ∈ Finset.range l0, ∑ k ∈ Finset.Ico p q, (-1 : ℂ) ^ k * ap P (res P a b (φ l)) (x k) +
       ∑ l ∈ Finset.Ico l0 d, ∑ k ∈ Finset.Ico p q, (-1 : ℂ) ^ k * ap P (res P a b (F l)) (x k)) := by
    have h2 : ∑ l ∈ Finset.range l0, ∑ k ∈ Finset.Ico p q, (-1 : ℂ) ^ k * ap P (res P a b (φ l)) (x k) =
        ∑ l ∈ Finset.range l0, ∑ k ∈ Finset.Ico p q, (-1 : ℂ) ^ k * ap P (res P a b (F l)) (x k) :=
      Finset.sum_congr rfl fun l hl => by rw [(hgood l (Finset.mem_range.1 hl)).2]
    rw [h2, Finset.sum_range_add_sum_Ico _ hl0d, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfG, ← Finset.mul_sum]; ring
  have hE1 := h2_sp_good hC h hW hφ h1 a b l0 (hl0d.trans hd) (p := p) hq
  have hE2 : ‖∑ l ∈ Finset.Ico l0 d, ∑ k ∈ Finset.Ico p q, (-1 : ℂ) ^ k * ap P (res P a b (F l)) (x k)‖ ≤ 5 * C := by
    calc _ ≤ ∑ l ∈ Finset.Ico l0 d, (C / nn j + if l = l0 then 4 * C else 0) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          obtain ⟨hl1, hl2⟩ := Finset.mem_Ico.1 hl
          have hWl := hG l hl2
          rw [hwu l hl2] at hWl
          by_cases hll : l = l0
          · rw [if_pos hll]
            refine (h2_heavy h hC0 hs hWl hpq hq).trans ?_
            have h2 := (hmR _ (hum l hl2)).2
            have h3 : (0 : ℝ) < mm (u l) := by linarith
            have h4 : ((q : ℝ) - p) * (2 / (mm (u l) : ℝ)) ≤ 1 := by
              rw [← mul_div_assoc, div_le_one h3]; linarith
            have h5 : 0 ≤ C / nn j := by positivity
            nlinarith
          · rw [if_neg hll, add_zero]
            have hne : ∀ k < nn j, u l ≠ t k := by
              intro k hk he
              obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
              rw [hu l' hl2] at he
              rcases Nat.eq_zero_or_pos k with rfl | hk0
              · unfold sig at he; omega
              · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                rw [ht k' hk] at he
                have h2 := h2_sig_inj he
                have h3 := congrArg List.length h2
                simp only [List.length_map, List.length_range] at h3
                have h4 : l' = k' := by omega
                subst h4
                have h5 := List.map_inj_left.1 h2 l0 (List.mem_range.2 (by omega))
                exact hbad (by omega) (Prod.mk.injEq _ _ _ _ ▸ h5)
            calc _ ≤ ∑ k ∈ Finset.Ico p q, C / (nn j : ℝ) ^ 2 := by
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
                  have hk' := (Finset.mem_Ico.1 hk).2.trans_le hq
                  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
                  rcases Nat.lt_or_gt_of_ne (hne k hk') with hlt | hlt
                  · exact ((hep k hk').small _ _ hWl hlt).trans
                      (div_le_div_of_nonneg_left hC0 (by positivity) (hmR _ (hum l hl2)).1)
                  · exact ((hep k hk').large _ _ hWl hlt).trans
                      (div_le_div_of_nonneg_left hC0 (by positivity) (hmR _ (htm k hk')).1)
              _ = ((q : ℝ) - p) * (C / (nn j : ℝ) ^ 2) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hpq]
              _ ≤ nn j * (C / (nn j : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hqn (by positivity)
              _ = _ := by field_simp
      _ ≤ C + 4 * C := by
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ (h2_one_term _ _ (by positivity) fun k _ k' _ h2 h3 => h2.trans h3.symm)
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have h2 : ((d - l0 : ℕ) : ℝ) ≤ nn j := by exact_mod_cast (Nat.sub_le _ _).trans hd
          calc _ ≤ (nn j : ℝ) * (C / nn j) := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = C := by field_simp
      _ = _ := by ring
  have hm : (2 : ℝ) ≤ mm j := by exact_mod_cast h2_mm_two j
  have h2 : ‖(1 / (mm j : ℂ))‖ ≤ 1 := by
    have : ‖(1 / (mm j : ℂ))‖ = 1 / (mm j : ℝ) := by simp
    rw [this, div_le_one (by linarith)]; linarith
  rw [hsum, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) h2).trans ((norm_add_le _ _).trans ((add_le_add hE1 hE2).trans ?_))
  linarith

theorem dep_est {j : ℕ} (hj : Odd j) {C : ℝ} (hC : 1 ≤ C) {x : ℕ → Gam P → ℂ} {φ : ℕ → FF P} {t lo hi : ℕ → ℕ}
    (hb : ∀ k < nn j, Blk P (lo k) (hi k) (x k)) (hlh : ∀ k < nn j, lo k ≤ hi k)
    (hs : ∀ k, k + 1 < nn j → hi k < lo (k + 1)) (hep : ∀ k < nn j, EP P (x k) (t k) C)
    (hW : ∀ k < nn j, W P (some (t k)) (φ k))
    (hφ : ∀ k < nn j, ∀ γ ∈ (φ k).support, lo k ≤ γ.1 ∧ γ.1 ≤ hi k) (h1 : ∀ k < nn j, ap P (φ k) (x k) = 1)
    (hsp : Special P j (nn j) (fun k => some (t k)) φ) (w : Option ℕ) (f : FF P) (hf : W P w f) :
    ‖ap P f (∑ k ∈ Finset.range (nn j), ((-1 : ℂ) ^ k) • x k)‖ ≤ 100 * C * nn j / (mm j : ℝ) ^ 2 := by
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨t', htt, ht0, ht'⟩ := hsp
  have hte : ∀ k < nn j, t' k = t k := fun k hk => (Option.some.inj (htt k hk)).symm
  have hn4 := h2_nn_four j
  obtain ⟨ht4, ht0⟩ := ht0 (by omega)
  rw [hte 0 (by omega)] at ht4 ht0
  have ht : ∀ i, i + 1 < nn j → t (i + 1) = sig P ((List.range (i + 1)).map (fun k => (t k, φ k))) := by
    intro i hi
    rw [← hte _ hi, ht' i hi]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    rw [hte k (by omega)]
  have htk : ∀ k, k < nn j → k ≤ t k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h2 := ih (by omega)
      exact lt_of_le_of_lt h2 (h2_sp_mono ht (Nat.lt_succ_self k) hk)
  have hpow : ∀ k < nn j, C / mm (t k) ≤ C / 2 ^ k := by
    intro k hk
    refine div_le_div_of_nonneg_left hC0 (by positivity) ?_
    have h2 : 2 ^ k ≤ mm (t k) := (Nat.pow_le_pow_right (by norm_num) (htk k hk)).trans (h2_mm_ge _)
    exact_mod_cast h2
  have hR : RIS P (nn j) x t lo hi C :=
    { blk := hb
      lohi := hlh
      succ := hs
      mono := fun k hk => h2_sp_mono ht (Nat.lt_succ_self k) hk
      bd := fun k hk => (hep k hk).bd
      small := fun k hk i f hf hi => (hep k hk).small i f hf hi
      large := fun k hk i f hf hi => ((hep k (by omega)).large i f hf
        (lt_of_lt_of_le (h2_sp_mono ht (Nat.lt_succ_self k) hk) hi)).trans (hpow k (by omega))
      gsum := fun k hk a b => ((hep k hk).base _ (W.sum a b)).trans (hpow k hk) }
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := hj.pos; omega⟩
  have hs1 : ∀ k : ℕ, ‖(fun k => (-1 : ℂ) ^ k) k‖ ≤ 1 := fun k => by simp
  have hm2 : (2 : ℝ) ≤ mm (j' + 1) := by exact_mod_cast h2_mm_two (j' + 1)
  have hhigh : ∀ i, j' + 1 ≤ i → ∀ f, W P (some i) f → ∀ p q, p ≤ q → q ≤ nn (j' + 1) →
      ‖∑ k ∈ Finset.Ico p q, (fun k => (-1 : ℂ) ^ k) k * ap P f (x k)‖ ≤
        C * (((q : ℝ) - p) * (2 / (mm (j' + 1) : ℝ) ^ 2) + 10) := by
    intro i hi f hf p q hpq hq
    have hqp : (0 : ℝ) ≤ (q : ℝ) - p := sub_nonneg.2 (by exact_mod_cast hpq)
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · refine (h2_sp_bd hj hC hR hep hW hφ h1 ht4 ht0 ht hf hpq hq).trans ?_
      have : 0 ≤ C * (((q : ℝ) - p) * (2 / (mm (j' + 1) : ℝ) ^ 2)) := by positivity
      rw [mul_add]; linarith
    · refine (h2_heavy hR hC0 hs1 hf hpq hq).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      have h1 : (mm (j' + 1) : ℝ) ^ 2 ≤ mm i := by exact_mod_cast h2_mm_sq hi
      have h3 : 2 / (mm i : ℝ) ≤ 2 / (mm (j' + 1) : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      have := mul_le_mul_of_nonneg_left h3 hqp
      linarith
  have hE := h2_est hR hC0 hs1 (h2_nn_four j') (fun i (hi : i < j' + 1) => h2_nn_mono (Nat.lt_succ_iff.1 hi)) (by positivity)
    hhigh (2 ^ (j' + 2)) w f hf 0 _ (Nat.zero_le _) le_rfl
  have hY : (1 / 2 : ℝ) ^ (2 ^ (j' + 2)) = 1 / (mm (j' + 1) : ℝ) ^ 2 := by
    unfold mm; push_cast; rw [one_div_pow, ← pow_mul, ← pow_succ]
  rw [hY] at hE
  have hbigR : (mm (j' + 1) : ℝ) ^ 4 * (nn j' * (10 * (nn j' : ℝ)) ^ (2 ^ (j' + 2))) ≤ nn (j' + 1) := by
    exact_mod_cast h2_nn_big j'
  have hn4R : (4 : ℝ) ≤ nn j' := by exact_mod_cast h2_nn_four j'
  have hX1R : (1 : ℝ) ≤ (10 * (nn j' : ℝ)) ^ (2 ^ (j' + 2)) := one_le_pow₀ (by linarith)
  rw [h2_ap_comb, Finset.range_eq_Ico]
  refine hE.trans ?_
  generalize (10 * (nn j' : ℝ)) ^ (2 ^ (j' + 2)) = X at *
  generalize (mm (j' + 1) : ℝ) = m at *
  generalize (nn (j' + 1) : ℝ) = n at *
  generalize (nn j' : ℝ) = nb at *
  have hm0 : 0 < m := by linarith
  have hm4 : 4 ≤ m ^ 2 := by nlinarith
  have hXn : X ≤ nb * X := by nlinarith
  have hm24 : m ^ 2 ≤ m ^ 4 := by
    calc m ^ 2 = m ^ 2 * 1 := (mul_one _).symm
      _ ≤ m ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have b1 : m ^ 2 * X ≤ n := (mul_le_mul hm24 hXn (by linarith) (by positivity)).trans hbigR
  have hn0 : 0 ≤ n := le_trans (by positivity) b1
  rw [Nat.cast_zero, sub_zero, le_div_iff₀ (by positivity)]
  have e : C * (n * (1 / m ^ 2 + 2 / m ^ 2) + X) * m ^ 2 = C * (3 * n + m ^ 2 * X) := by field_simp; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (by linarith : 3 * n + m ^ 2 * X ≤ 100 * n) hC0
  linarith


/-- exact pairs in every infinite-dimensional subspace -/
theorem y_exact [∀ l, Finite (P l)] (X0 : Submodule ℂ (E P)) (hinf : ¬ FiniteDimensional ℂ X0) (j : ℕ) (hj : Even j) (hj1 : 1 ≤ j)
    (M : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ x' ∈ X0, ∃ (x : E P) (φ : FF P) (lo hi : ℕ), M < lo ∧ lo ≤ hi ∧
      Blk P lo hi (fn x) ∧ ‖x' - x‖ ≤ ε ∧ EP P (fn x) j 1000 ∧ W P (some j) φ ∧
      (∀ γ ∈ φ.support, lo ≤ γ.1 ∧ γ.1 ≤ hi) ∧ ap P φ (fn x) = 1 := by
  have hmm : (0 : ℝ) < mm j := by exact_mod_cast mm_pos j
  have hnn : (0 : ℝ) < nn j := by exact_mod_cast nn_pos j
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = min (1 / 2 ^ (nn j)) (ε / mm j) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact lt_min (by positivity) (by positivity)
  have hη1 : ∀ k < nn j, η ≤ 8 / 2 ^ k := by
    intro k hk
    have h1 : η ≤ 1 / 2 ^ (nn j) := by rw [hηd]; exact min_le_left _ _
    have h2 : (1 : ℝ) / 2 ^ (nn j) ≤ 1 / 2 ^ k :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk.le)
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have hη2 : η * mm j ≤ ε := by
    rw [← le_div_iff₀ hmm, hηd]; exact min_le_right _ _
  obtain ⟨t, ht, htR⟩ := yx_chain (YG X0 η M) _ (by
    obtain ⟨y, y', lo', hi', w', φ', g⟩ := yx_good X0 hinf 0 M hη
    exact ⟨(y, y', lo', hi', w', φ', 0), g⟩) (yx_next X0 hinf M hη)
  obtain ⟨x, hxd⟩ : ∃ x : ℕ → E P, x = fun i => (t i).1 := ⟨_, rfl⟩
  obtain ⟨x', hxd'⟩ : ∃ x' : ℕ → E P, x' = fun i => (t i).2.1 := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ lo : ℕ → ℕ, lo = fun i => (t i).2.2.1 := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℕ → ℕ, hi = fun i => (t i).2.2.2.1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Option ℕ, w = fun i => (t i).2.2.2.2.1 := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → FF P, φ = fun i => (t i).2.2.2.2.2.1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, s = fun i => (t i).2.2.2.2.2.2 := ⟨_, rfl⟩
  have H : ∀ i, YG X0 η M (x i, x' i, lo i, hi i, w i, φ i, s i) := fun i => by
    rw [hxd, hxd', hlo, hhi, hw, hφ, hs]; exact ht i
  have a2 : ∀ i, hi i < lo (i + 1) := fun i => by rw [hlo, hhi]; exact (htR i).1
  have a3 : ∀ i, s i < s (i + 1) := fun i => by rw [hs]; exact (htR i).2.1
  have a4 : ∀ k i f, W P (some i) f → s (k + 1) ≤ i → ‖ap P f (fn (x k))‖ ≤ η := fun k => by
    rw [hs, hxd]; exact (htR k).2.2
  clear hxd hxd' hlo hhi hw hφ hs ht htR
  have c1 : ∀ i, x' i ∈ X0 := fun i => (H i).1
  have c2 : ∀ i, ‖x' i - x i‖ ≤ η := fun i => (H i).2.1
  have c3 : M < lo 0 := (H 0).2.2.1
  have a1 : ∀ i, lo i ≤ hi i := fun i => (H i).2.2.2.1
  have c5 : ∀ i, Blk P (lo i) (hi i) (fn (x i)) := fun i => (H i).2.2.2.2.1
  have c6 : ∀ i, W P (w i) (φ i) := fun i => (H i).2.2.2.2.2.1
  have c7 : ∀ i, ∀ γ ∈ (φ i).support, lo i ≤ γ.1 ∧ γ.1 ≤ hi i := fun i => (H i).2.2.2.2.2.2.1
  have c8 : ∀ i, ap P (φ i) (fn (x i)) = 1 := fun i => (H i).2.2.2.2.2.2.2.1
  have c9 : ∀ i, ‖x i‖ ≤ 4 := fun i => (H i).2.2.2.2.2.2.2.2.1
  have c10 : ∀ k i f, W P (some i) f → i ≤ s k → ‖ap P f (fn (x k))‖ ≤ 8 / mm i := fun i => (H i).2.2.2.2.2.2.2.2.2.1
  have c11 : ∀ i a b, ‖ap P (gI P a b) (fn (x i))‖ ≤ η := fun i => (H i).2.2.2.2.2.2.2.2.2.2
  clear H
  have hris : RIS P (nn j) (fun k => fn (x k)) s lo hi 8 :=
    { blk := fun k _ => c5 k
      lohi := fun k _ => a1 k
      succ := fun k _ => a2 k
      mono := fun k _ => a3 k
      bd := fun k _ w f hf => ((ap_le (x k) hf).trans (c9 k)).trans (by norm_num)
      small := fun k _ i f hf hik => c10 k i f hf hik.le
      large := fun k hk i f hf hik => (a4 k i f hf hik).trans (hη1 k (by omega))
      gsum := fun k hk a b => (c11 k a b).trans (hη1 k hk) }
  have hep := EP_mono (ep_of_ris hj1 (by norm_num : (0 : ℝ) ≤ 8) hris) (by norm_num : (10 * 8 : ℝ) ≤ 1000)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (mm j : ℂ) / (nn j : ℂ) := ⟨_, rfl⟩
  rw [← hc] at hep
  have hc' : ‖c‖ = mm j / nn j := by rw [hc, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  obtain ⟨N, hN⟩ : ∃ N, nn j = N + 1 := ⟨nn j - 1, by have := nn_pos j; omega⟩
  have mlo : Monotone lo := monotone_nat_of_le_succ (fun i => (a1 i).trans (a2 i).le)
  have mhi : Monotone hi := monotone_nat_of_le_succ (fun i => (a2 i).le.trans (a1 (i + 1)))
  refine ⟨c • ∑ k ∈ Finset.range (nn j), x' k, X0.smul_mem _ (X0.sum_mem (fun i _ => c1 i)),
    c • ∑ k ∈ Finset.range (nn j), x k, (1 / (mm j : ℚ)) • ∑ k ∈ Finset.range (nn j), φ k, lo 0, hi N, c3,
    (mlo (Nat.zero_le N)).trans (a1 N), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, map_sum, hN]; exact Blk_sum a1 a2 c5 N c
  · rw [← smul_sub, ← Finset.sum_sub_distrib]
    refine (yx_nsum c (nn j) (fun i => x' i - x i) (fun i _ => c2 i)).trans ?_
    rw [hc', ← mul_assoc, div_mul_cancel₀ _ hnn.ne', mul_comm]; exact hη2
  · rw [map_smul, map_sum]; exact hep
  · refine even_node hj le_rfl w φ (fun i _ => c6 i) (fun i k hik _ γ hγ γ' hγ' => ?_)
    have h1 := c7 i γ hγ
    have h2 := c7 k γ' hγ'
    have h3 := yx_sep a1 a2 hik
    omega
  · intro γ hγ
    rw [Finsupp.mem_support_iff, Finsupp.smul_apply, Finsupp.finsetSum_apply] at hγ
    obtain ⟨i, hi', h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hγ)
    have h2 := c7 i γ (Finsupp.mem_support_iff.2 h1)
    have h3 := mlo (Nat.zero_le i)
    have h4 : hi i ≤ hi N := mhi (by have := Finset.mem_range.1 hi'; omega)
    omega
  · rw [map_smul, map_sum, ap_smul, ap_smul_left, yx_diag a1 a2 c7 c5, Finset.sum_congr rfl (fun i _ => c8 i), hc]
    have h1 : (mm j : ℂ) ≠ 0 := by exact_mod_cast (mm_pos j).ne'
    have h2 : (nn j : ℂ) ≠ 0 := by exact_mod_cast (nn_pos j).ne'
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    field_simp

theorem h2_level_low {B : ℕ} {y : Gam P → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ γ : Gam P, γ.1 ≤ B → ‖y γ‖ ≤ ε)
    {w : Option ℕ} {f : FF P} (hf : W P w f) : ‖ap P (res P 0 B f) y‖ ≤ ((B : ℝ) + 1) * ε := by
  have h1 : ap P (res P 0 B f) y = ap P (res P 0 B f) (fun γ => if γ.1 ≤ B then y γ else 0) := by
    unfold ap
    refine Finsupp.sum_congr fun γ hγ => ?_
    beta_reduce
    rw [if_pos (h2_res_supp hγ).2.2]
  rw [h1]
  have h2 := (block_bound (Nat.zero_le B) (y := fun γ : Gam P => if γ.1 ≤ B then y γ else 0) (B := ε)
    (fun γ hγ => ⟨Nat.zero_le _, by by_contra hc; exact hγ (if_neg hc)⟩)
    (fun γ => by
      by_cases hc : γ.1 ≤ B
      · simpa only [if_pos hc] using h γ hc
      · simpa only [if_neg hc, norm_zero] using hε)).1 w _ (W_res hf 0 B)
  simpa using h2

theorem h2_coord_tail (y : E P) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ γ : Gam P, N ≤ γ.1 → ‖fn y γ‖ ≤ ε := by
  obtain ⟨N, hN⟩ := tail y hε
  refine ⟨N, fun γ hγ => ?_⟩
  have h1 := hN γ.1 γ.1 hγ _ _ (W.ev γ)
  have h2 : res P γ.1 γ.1 (Finsupp.single γ 1) = Finsupp.single γ 1 := by
    unfold res; exact Finsupp.filter_single_of_pos _ ⟨le_rfl, le_rfl⟩
  rw [h2] at h1
  simpa [ap] using h1

theorem h2_EP_mono {x : Gam P → ℂ} {j : ℕ} {C C' : ℝ} (hC : C ≤ C') (h : EP P x j C) : EP P x j C' :=
  ⟨fun w f hf => (h.bd w f hf).trans hC,
   fun i f hf hi => (h.small i f hf hi).trans (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _)),
   fun i f hf hi => (h.large i f hf hi).trans (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _)),
   fun f hf => (h.base f hf).trans (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _))⟩

omit [∀ l, Countable (P l)] in
theorem h2_ap_sub' (f : FF P) (y z : Gam P → ℂ) : ap P f (y - z) = ap P f y - ap P f z := by
  simp only [ap, Pi.sub_apply, mul_sub]; exact Finsupp.sum_sub

theorem h2_pre_exact {j : ℕ} (hj : Even j) (hj1 : 1 ≤ j) {V : ℕ → Gam P → ℂ} {g : ℕ → Gam P} {L : ℕ → ℕ}
    (hL : ∀ i k, i < k → L i + 1 < L k) (hV : ∀ i, Blk P (L i) (L i + 1) (V i)) (hV1 : ∀ i δ, ‖V i δ‖ ≤ 1)
    (hV0 : ∀ i l, V i ⟨l, none⟩ = 0) (hg : ∀ i, (g i).1 = L i ∨ (g i).1 = L i + 1) (hVg : ∀ i, V i (g i) = 1)
    {x : Gam P → ℂ} (hx : x = ((mm j : ℂ) / (nn j : ℂ)) • ∑ q ∈ Finset.range (nn j), (V (2 * q) - V (2 * q + 1))) :
    Blk P (L 0) (L (2 * nn j) + 1) x ∧ EP P x j 1000 ∧ ∃ φ, W P (some j) φ ∧
      (∀ γ ∈ φ.support, L 0 ≤ γ.1 ∧ γ.1 ≤ L (2 * nn j) + 1) ∧ ap P φ x = 1 ∧
      ∀ y, ap P φ y = (1 / (mm j : ℂ)) * ∑ q ∈ Finset.range (nn j), y (g (2 * q)) := by
  have hm0 : (mm j : ℂ) ≠ 0 := by have := h2_mm_two j; exact_mod_cast (by omega : mm j ≠ 0)
  have hn0 : (nn j : ℂ) ≠ 0 := by have := h2_nn_four j; exact_mod_cast (by omega : nn j ≠ 0)
  have hLm : ∀ i k, i ≤ k → L i ≤ L k := by
    intro i k hik
    rcases Nat.eq_or_lt_of_le hik with rfl | h
    · exact le_rfl
    · have := hL i k h; omega
  have hVb : ∀ i, (∀ w f, W P w f → ‖ap P f (V i)‖ ≤ 2) ∧ ∀ i' f, W P (some i') f → ‖ap P f (V i)‖ ≤ 2 / mm i' := by
    intro i
    have h1 := block_bound (Nat.le_succ (L i)) (hV i) (hV1 i)
    have h2 : (((L i).succ : ℝ) - (L i : ℝ) + 1) * 1 = 2 := by push_cast; ring
    rw [h2] at h1
    exact h1
  have hblk : ∀ q, Blk P (L (2 * q)) (L (2 * q + 1) + 1) (V (2 * q) - V (2 * q + 1)) := by
    intro q γ hγ
    have h1 := hL (2 * q) (2 * q + 1) (by omega)
    by_cases h2 : V (2 * q) γ = 0
    · have h3 : V (2 * q + 1) γ ≠ 0 := by
        intro h3; apply hγ; simp [h2, h3]
      have := hV _ γ h3; omega
    · have := hV _ γ h2; omega
  have hR : RIS P (nn j) (fun q => V (2 * q) - V (2 * q + 1)) (fun q => q) (fun q => L (2 * q))
      (fun q => L (2 * q + 1) + 1) 4 := by
    refine ⟨fun k _ => hblk k, fun k _ => ?_, fun k _ => ?_, fun k _ => Nat.lt_succ_self k, fun k _ w f hf => ?_,
      fun k _ i f hf _ => ?_, fun k _ i f hf hi => ?_, fun k _ a b => ?_⟩
    · have := hL (2 * k) (2 * k + 1) (by omega)
      show L (2 * k) ≤ L (2 * k + 1) + 1
      omega
    · exact hL (2 * k + 1) (2 * (k + 1)) (by omega)
    · rw [h2_ap_sub']
      have h1 := (hVb (2 * k)).1 w f hf
      have h2 := (hVb (2 * k + 1)).1 w f hf
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [h2_ap_sub']
      have h1 := (hVb (2 * k)).2 i f hf
      have h2 := (hVb (2 * k + 1)).2 i f hf
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
    · rw [h2_ap_sub']
      have h1 := (hVb (2 * k)).2 i f hf
      have h2 := (hVb (2 * k + 1)).2 i f hf
      have h3 : (2 : ℝ) ^ k ≤ mm i := by
        have h4 : k + 1 ≤ i := hi
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ i)).trans (h2_mm_ge i)
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
      calc (2 : ℝ) / mm i + 2 / mm i = 4 / mm i := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
    · have h1 : ap P (gI P a b) (V (2 * k) - V (2 * k + 1)) = 0 := by
        unfold gI
        rw [h2_ap_lc, map_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [Finsupp.linearCombination_single, hV0]
      rw [h1, norm_zero]; positivity
  have hEP := h2_EP_mono (by norm_num : (10 : ℝ) * 4 ≤ 1000) (ep_of_ris hj1 (by norm_num) hR)
  rw [← hx] at hEP
  have hgl : ∀ i, L i ≤ (g i).1 ∧ (g i).1 ≤ L i + 1 := fun i => by rcases hg i with h | h <;> omega
  have hW := W.node (P := P) j (nn j) (L 0) (L (2 * nn j) + 1) (fun _ => none)
    (fun q => Finsupp.single (g (2 * q)) 1) le_rfl (fun q _ => W.ev _)
    (by
      intro i k hik _ γ hγ γ' hγ'
      have h1 := Finset.mem_singleton.1 (Finsupp.support_single_subset hγ)
      have h2 := Finset.mem_singleton.1 (Finsupp.support_single_subset hγ')
      rw [h1, h2]
      have := hL (2 * i) (2 * k) (by omega)
      have := hgl (2 * i)
      have := hgl (2 * k)
      omega)
    (fun ho => absurd hj (Nat.not_even_iff_odd.2 ho))
  have hap : ∀ y, ap P (res P (L 0) (L (2 * nn j) + 1) ((1 / (mm j : ℚ)) • ∑ q ∈ Finset.range (nn j),
      Finsupp.single (g (2 * q)) 1)) y = (1 / (mm j : ℂ)) * ∑ q ∈ Finset.range (nn j), y (g (2 * q)) := by
    intro y
    rw [h2_ap_node]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_range.1 hq
    have h1 := hLm 0 (2 * q) (by omega)
    have h2 := hLm (2 * q) (2 * nn j) (by omega)
    have h3 := hgl (2 * q)
    have h4 : res P (L 0) (L (2 * nn j) + 1) (Finsupp.single (g (2 * q)) 1) = Finsupp.single (g (2 * q)) 1 := by
      unfold res; exact Finsupp.filter_single_of_pos _ ⟨by omega, by omega⟩
    rw [h4]; simp [ap]
  refine ⟨?_, hEP, _, hW, fun γ hγ => (h2_res_supp hγ).2, ?_, hap⟩
  · intro γ hγ
    rw [hx, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hγ
    obtain ⟨q, hq, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hγ)
    have hq' := Finset.mem_range.1 hq
    have h2 := hblk q γ h1
    have h3 := hLm 0 (2 * q) (by omega)
    have h4 := hLm (2 * q + 1) (2 * nn j) (by omega)
    omega
  · rw [hap]
    have h1 : ∀ i q, V i (g (2 * q)) = if i = 2 * q then 1 else 0 := by
      intro i q
      split_ifs with h
      · rw [h]; exact hVg _
      · by_contra hne
        have h2 := hV i _ hne
        have h3 := hgl (2 * q)
        rcases Nat.lt_or_gt_of_ne h with h4 | h4
        · have := hL _ _ h4; omega
        · have := hL _ _ h4; omega
    have h2 : ∀ q ∈ Finset.range (nn j), x (g (2 * q)) = (mm j : ℂ) / (nn j : ℂ) := by
      intro q hq
      rw [hx, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_eq_single_of_mem q hq]
      · rw [Pi.sub_apply, h1, h1, if_pos rfl, if_neg (by omega)]; ring
      · intro q' _ hne
        rw [Pi.sub_apply, h1, h1, if_neg (by omega), if_neg (by omega)]; ring
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp

theorem h2_post_exact {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {D : ℕ → Gam P → ℂ} {g : ℕ → Gam P} {u : ℂ} {ε : ℝ}
    (h1 : ∀ i q, i ≠ 2 * q → ‖D i (g (2 * q))‖ ≤ ε) (h2 : ∀ i, ‖D i (g i) - u‖ ≤ ε) :
    ‖(1 / (m : ℂ)) * ∑ q ∈ Finset.range n, (((m : ℂ) / (n : ℂ)) •
      ∑ q' ∈ Finset.range n, (D (2 * q') - D (2 * q' + 1))) (g (2 * q)) - u‖ ≤ 2 * n * ε := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have e1 : (1 / (m : ℂ)) * ∑ q ∈ Finset.range n, (((m : ℂ) / (n : ℂ)) •
      ∑ q' ∈ Finset.range n, (D (2 * q') - D (2 * q' + 1))) (g (2 * q)) - u =
      (1 / (n : ℂ)) * ∑ q ∈ Finset.range n, ∑ q' ∈ Finset.range n,
        (D (2 * q') (g (2 * q)) - D (2 * q' + 1) (g (2 * q)) - if q' = q then u else 0) := by
    have e2 : ∀ q ∈ Finset.range n, ∑ q' ∈ Finset.range n,
        (D (2 * q') (g (2 * q)) - D (2 * q' + 1) (g (2 * q)) - if q' = q then u else 0) =
        ∑ q' ∈ Finset.range n, (D (2 * q') (g (2 * q)) - D (2 * q' + 1) (g (2 * q))) - u := by
      intro q hq
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hq]
    have e3 : ∀ Z : ℕ → ℂ, ∑ q ∈ Finset.range n, (Z q - u) = ∑ q ∈ Finset.range n, Z q - n * u := by
      intro Z; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl e2, e3]
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    field_simp
  rw [e1, norm_mul]
  have h3 : ‖(1 / (n : ℂ))‖ = 1 / (n : ℝ) := by simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h4 : ‖∑ q ∈ Finset.range n, ∑ q' ∈ Finset.range n,
      (D (2 * q') (g (2 * q)) - D (2 * q' + 1) (g (2 * q)) - if q' = q then u else 0)‖ ≤ n * (n * (2 * ε)) := by
    calc _ ≤ ∑ q ∈ Finset.range n, ∑ q' ∈ Finset.range n, 2 * ε := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun q' _ => ?_))
          have h5 := h1 (2 * q' + 1) q (by omega)
          split_ifs with h
          · subst h
            have h6 := h2 (2 * q')
            calc _ = ‖(D (2 * q') (g (2 * q')) - u) - D (2 * q' + 1) (g (2 * q'))‖ := by congr 1; ring
              _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
          · have h6 := h1 (2 * q') q (by omega)
            rw [sub_zero]
            exact (norm_sub_le _ _).trans (by linarith)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h3]
  calc _ ≤ 1 / (n : ℝ) * (n * (n * (2 * ε))) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

theorem h2_e_exact [∀ l, Finite (P l)] {X : Submodule ℂ (E P)} (U : X →L[ℂ] E P) {v : ℕ → X} {l : ℕ → ℕ} {γ : ℕ → Gam P}
    (F : Filter ℕ) [F.NeBot] (hlF : ∀ M, ∀ᶠ q in F, M < l q) (hb : ∀ q, Blk P (l q) (l q + 1) (fn (v q : E P)))
    (h1 : ∀ q δ, ‖fn (v q : E P) δ‖ ≤ 1) (hn : ∀ q l', fn (v q : E P) ⟨l', none⟩ = 0)
    (hγ : ∀ q, (γ q).1 = l q ∨ (γ q).1 = l q + 1) (hγ1 : ∀ q, fn (v q : E P) (γ q) = 1) {z0 : E P} {u : ℂ}
    (hz : ∀ δ, Filter.Tendsto (fun q => fn (U (v q)) δ) F (nhds (fn z0 δ)))
    (hu : Filter.Tendsto (fun q => fn (U (v q)) (γ q)) F (nhds u)) {j : ℕ} (hj : Even j) (hj1 : 1 ≤ j) (M : ℕ)
    {η : ℝ} (hη : 0 < η) : ∃ (x : X) (φ : FF P) (lo hi : ℕ), M < lo ∧ lo ≤ hi ∧ Blk P lo hi (fn (x : E P)) ∧
      EP P (fn (x : E P)) j 1000 ∧ W P (some j) φ ∧ (∀ γ ∈ φ.support, lo ≤ γ.1 ∧ γ.1 ≤ hi) ∧
      ap P φ (fn (x : E P)) = 1 ∧ ‖ap P φ (fn (U x)) - u‖ ≤ η ∧
      ∀ w f, W P w f → ‖ap P (res P 0 M f) (fn (U x))‖ ≤ η := by
  have hm2 := h2_mm_two j
  have hn4 := h2_nn_four j
  have hmR : (0 : ℝ) < mm j := by positivity
  have hnR : (0 : ℝ) < nn j := by exact_mod_cast (by omega : 0 < nn j)
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * nn j * ε ≤ η ∧ ((M : ℝ) + 1) * (2 * mm j * ε) ≤ η := by
    have h0 : (0 : ℝ) < 2 * nn j + (M + 1) * (2 * mm j) := by positivity
    refine ⟨η / (2 * nn j + (M + 1) * (2 * mm j)), by positivity, ?_, ?_⟩
    · rw [mul_div_assoc', div_le_iff₀ h0]
      have : 0 ≤ η * (((M : ℝ) + 1) * (2 * mm j)) := by positivity
      linarith
    · rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ h0]
      have : 0 ≤ η * (2 * (nn j : ℝ)) := by positivity
      linarith
  let D : ℕ → Gam P → ℂ := fun q => fn (U (v q) - z0)
  have hDe : ∀ q δ, D q δ = fn (U (v q)) δ - fn z0 δ := fun q δ => by simp [D]
  have hfin : ∀ B : ℕ, {δ : Gam P | δ.1 ≤ B}.Finite := by
    intro B
    have h2 : {δ : Gam P | δ.1 ≤ B} = ⋃ i ∈ Set.Iic B, Set.range (fun p : Option (P i) => (⟨i, p⟩ : Gam P)) := by
      ext ⟨i, p⟩
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Iic, Set.mem_range, exists_prop]
      constructor
      · intro h; exact ⟨i, h, p, rfl⟩
      · rintro ⟨i', h, p', hp⟩
        have := congrArg Sigma.fst hp
        simp only at this
        omega
    rw [h2]
    exact (Set.finite_Iic B).biUnion fun i _ => Set.finite_range _
  have hlow : ∀ B : ℕ, ∀ᶠ q in F, ∀ δ : Gam P, δ.1 ≤ B → ‖D q δ‖ ≤ ε := by
    intro B
    have h2 : ∀ δ ∈ {δ : Gam P | δ.1 ≤ B}, ∀ᶠ q in F, ‖D q δ‖ ≤ ε := by
      intro δ _
      have h3 := (hz δ).sub_const (fn z0 δ)
      rw [sub_self] at h3
      have h4 := h3.norm.eventually (Iic_mem_nhds (by rw [norm_zero]; exact hε))
      filter_upwards [h4] with q hq
      rw [hDe]; exact hq
    exact (Filter.eventually_all_finite (hfin B)).2 h2
  have hgq : ∀ q, l q ≤ (γ q).1 ∧ (γ q).1 ≤ l q + 1 := fun q => by rcases hγ q with h | h <;> omega
  have htl : ∀ (y : E P) (ε' : ℝ), 0 < ε' → ∀ᶠ q in F, ‖fn y (γ q)‖ ≤ ε' := by
    intro y ε' hε'
    obtain ⟨N, hN⟩ := h2_coord_tail y hε'
    filter_upwards [hlF N] with q hq
    exact hN _ (by have := hgq q; omega)
  have hdiag : ∀ᶠ q in F, ‖D q (γ q) - u‖ ≤ ε := by
    have h3 := (hu.sub_const u)
    rw [sub_self] at h3
    have h4 := h3.norm.eventually (Iic_mem_nhds (by rw [norm_zero]; exact half_pos hε))
    filter_upwards [h4, htl z0 (ε / 2) (half_pos hε)] with q hq hq2
    have hq' : ‖fn (U (v q)) (γ q) - u‖ ≤ ε / 2 := hq
    rw [hDe]
    calc _ = ‖(fn (U (v q)) (γ q) - u) - fn z0 (γ q)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  obtain ⟨a, haS, haR⟩ := exists_seq_of_forall_finset_exists
    (fun q => M < l q ∧ (∀ δ : Gam P, δ.1 ≤ M → ‖D q δ‖ ≤ ε) ∧ ‖D q (γ q) - u‖ ≤ ε)
    (fun p q => l p + 1 < l q ∧ (∀ δ : Gam P, δ.1 ≤ l p + 1 → ‖D q δ‖ ≤ ε) ∧ ‖D p (γ q)‖ ≤ ε)
    (fun s _ => by
      have h2 : ∀ᶠ q in F, ∀ p ∈ s, l p + 1 < l q ∧ (∀ δ : Gam P, δ.1 ≤ l p + 1 → ‖D q δ‖ ≤ ε) ∧ ‖D p (γ q)‖ ≤ ε :=
        (Filter.eventually_all_finset s).2 fun p _ => (hlF _).and ((hlow _).and (htl _ ε hε))
      exact (((hlF M).and ((hlow M).and hdiag)).and h2).exists)
  let x : X := ((mm j : ℂ) / (nn j : ℂ)) • ∑ q ∈ Finset.range (nn j), (v (a (2 * q)) - v (a (2 * q + 1)))
  have hx : fn (x : E P) = ((mm j : ℂ) / (nn j : ℂ)) • ∑ q ∈ Finset.range (nn j),
      ((fun i => fn (v (a i) : E P)) (2 * q) - (fun i => fn (v (a i) : E P)) (2 * q + 1)) := by
    simp [x, map_sum, map_sub]
  have hUx : fn (U x) = ((mm j : ℂ) / (nn j : ℂ)) • ∑ q ∈ Finset.range (nn j),
      ((fun i => D (a i)) (2 * q) - (fun i => D (a i)) (2 * q + 1)) := by
    simp [x, D, map_sum, map_sub]
  obtain ⟨hB, hEP, φ, hWφ, hsupp, hone, hapφ⟩ := h2_pre_exact (P := P) hj hj1 (V := fun i => fn (v (a i) : E P))
    (g := fun i => γ (a i)) (L := fun i => l (a i)) (fun i k hik => (haR i k hik).1) (fun i => hb _) (fun i => h1 _)
    (fun i => hn _) (fun i => hγ _) (fun i => hγ1 _) hx
  refine ⟨x, φ, l (a 0), l (a (2 * nn j)) + 1, (haS 0).1, ?_, hB, hEP, hWφ, hsupp, hone, ?_, ?_⟩
  · have := (haR 0 (2 * nn j) (by omega)).1
    omega
  · rw [hapφ, hUx]
    refine (h2_post_exact (D := fun i => D (a i)) (g := fun i => γ (a i)) (by omega) (by omega) ?_ (fun i => (haS i).2.2)).trans hε1
    intro i q hne
    rcases Nat.lt_or_gt_of_ne hne with h2 | h2
    · exact (haR _ _ h2).2.2
    · exact (haR _ _ h2).2.1 _ (hgq _).2
  · intro w f hf
    refine (h2_level_low (by positivity) (fun δ hδ => ?_) hf).trans hε2
    rw [hUx, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, norm_mul]
    have h2 : ‖((mm j : ℂ) / (nn j : ℂ))‖ = (mm j : ℝ) / nn j := by simp
    have h3 : ‖∑ q ∈ Finset.range (nn j), ((fun i => D (a i)) (2 * q) - (fun i => D (a i)) (2 * q + 1)) δ‖ ≤
        nn j * (2 * ε) := by
      calc _ ≤ ∑ q ∈ Finset.range (nn j), 2 * ε := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
            have h4 := (haS (2 * q)).2.1 δ hδ
            have h5 := (haS (2 * q + 1)).2.1 δ hδ
            rw [Pi.sub_apply]
            exact (norm_sub_le _ _).trans (by linarith)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h2]
    calc _ ≤ (mm j : ℝ) / nn j * (nn j * (2 * ε)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp

theorem h2_list_rec {α : Type*} (Q : List α → α → Prop) (h : ∀ L, ∃ p, Q L p) :
    ∃ a : ℕ → α, ∀ k, Q ((List.range k).map a) (a k) := by
  choose g hg using h
  let S : ℕ → List α := fun k => Nat.rec [] (fun _ L => L ++ [g L]) k
  have hS : ∀ k, (List.range k).map (fun i => g (S i)) = S k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.map_append, ih]; rfl
  exact ⟨fun i => g (S i), fun k => by rw [hS]; exact hg _⟩

omit [∀ l, Countable (P l)] in
theorem h2_res_id {a b : ℕ} {f : FF P} (h : ∀ γ ∈ f.support, a ≤ γ.1 ∧ γ.1 ≤ b) : res P a b f = f := by
  unfold res
  rw [Finsupp.filter_eq_self_iff]
  exact fun γ hγ => h γ (Finsupp.mem_support_iff.2 hγ)

theorem h2_nn_even (j : ℕ) : ∃ N', nn (j + 1) = 2 * N' := by
  have h : 2 ∣ nn (j + 1) := by
    rw [nn]
    exact dvd_pow (Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _) (by positivity)
  exact h

/-- one member of the dependent sequence -/
structure h2_Dat (X : Submodule ℂ (E P)) where
  x : E P
  z : X
  φ : FF P
  lo : ℕ
  hi : ℕ
  t : ℕ
  B : ℕ

/-- p is a legal next member after the list L -/
structure h2_Nxt {X : Submodule ℂ (E P)} (U : X →L[ℂ] E P) (u : ℂ) (η : ℝ) (t0 : ℕ) (L : List (h2_Dat X)) (p : h2_Dat X) : Prop where
  ht : p.t = if L.length = 0 then t0 else sig P (L.map fun p => (p.t, p.φ))
  hM : (L.map h2_Dat.B).sum < p.lo
  hlh : p.lo ≤ p.hi
  hB : p.hi ≤ p.B
  blk : Blk P p.lo p.hi (fn p.x)
  ep : EP P (fn p.x) p.t 1000
  hW : W P (some p.t) p.φ
  supp : ∀ γ ∈ p.φ.support, p.lo ≤ γ.1 ∧ γ.1 ≤ p.hi
  one : ap P p.φ (fn p.x) = 1
  near : ‖(p.z : E P) - p.x‖ ≤ η
  tl : ∀ a b, p.B < a → ∀ w f, W P w f → ‖ap P (res P a b f) (fn (U p.z))‖ ≤ η
  odd : ¬ Even L.length → U p.z = 0
  dg : Even L.length → ‖ap P p.φ (fn (U p.z)) - u‖ ≤ η
  low : ∀ w f, W P w f → ‖ap P (res P 0 (L.map h2_Dat.B).sum f) (fn (U p.z))‖ ≤ η

theorem h2_ap_fn_zero (f : FF P) : ap P f (fn (0 : E P)) = 0 := by
  rw [map_zero]; simp [ap]

theorem h2_nxt_exists [∀ l, Finite (P l)] {X X0 : Submodule ℂ (E P)} (h0 : X0 ≤ X) (hinf : ¬ FiniteDimensional ℂ X0)
    (U : X →L[ℂ] E P) (hU : ∀ x (hx : x ∈ X0), U ⟨x, h0 hx⟩ = 0) {u : ℂ}
    (hE : ∀ j, Even j → 1 ≤ j → ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ (x : X) (φ : FF P) (lo hi : ℕ), M < lo ∧ lo ≤ hi ∧
      Blk P lo hi (fn (x : E P)) ∧
      EP P (fn (x : E P)) j 1000 ∧ W P (some j) φ ∧ (∀ γ ∈ φ.support, lo ≤ γ.1 ∧ γ.1 ≤ hi) ∧
      ap P φ (fn (x : E P)) = 1 ∧ ‖ap P φ (fn (U x)) - u‖ ≤ η ∧
      ∀ w f, W P w f → ‖ap P (res P 0 M f) (fn (U x))‖ ≤ η)
    {η : ℝ} (hη : 0 < η) {t0 : ℕ} (ht0 : Even t0) (ht1 : 1 ≤ t0) (L : List (h2_Dat X)) : ∃ p, h2_Nxt U u η t0 L p := by
  have ht : Even (if L.length = 0 then t0 else sig P (L.map fun p => (p.t, p.φ))) ∧
      1 ≤ (if L.length = 0 then t0 else sig P (L.map fun p => (p.t, p.φ))) := by
    split_ifs
    · exact ⟨ht0, ht1⟩
    · unfold sig
      exact ⟨⟨2 * Nat.pair (code P (L.map fun p => (p.t, p.φ))) ((L.map fun p => (p.t, p.φ)).map Prod.fst).sum + 1, by ring⟩,
        by omega⟩
  by_cases hL : Even L.length
  · obtain ⟨x, φ, lo, hi, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hE _ ht.1 ht.2 (L.map h2_Dat.B).sum η hη
    obtain ⟨T, hT⟩ := tail (U x) hη
    exact ⟨⟨x, x, φ, lo, hi, _, max hi T⟩, rfl, a1, a2, le_max_left _ _, a3, a4, a5, a6, a7, by simpa using hη.le,
      fun a b hab w f hf => hT a b ((le_max_right hi T).trans hab.le) w f hf, fun h => absurd hL h, fun _ => a8, a9⟩
  · obtain ⟨x', hx', x, φ, lo, hi, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
      y_exact X0 hinf _ ht.1 ht.2 (L.map h2_Dat.B).sum η hη
    refine ⟨⟨x, ⟨x', h0 hx'⟩, φ, lo, hi, _, hi⟩, rfl, a1, a2, le_rfl, a3, a5, a6, a7, a8, a4,
      fun a b _ w f _ => ?_, fun _ => hU x' hx', fun h => absurd h hL, fun w f _ => ?_⟩
    · show ‖ap P (res P a b f) (fn (U ⟨x', h0 hx'⟩))‖ ≤ η
      rw [hU x' hx', h2_ap_fn_zero, norm_zero]; exact hη.le
    · show ‖ap P (res P 0 _ f) (fn (U ⟨x', h0 hx'⟩))‖ ≤ η
      rw [hU x' hx', h2_ap_fn_zero, norm_zero]; exact hη.le

theorem h2_even_sum (u : ℂ) (n : ℕ) : ∑ k ∈ Finset.range (2 * n), (if Even k then u else 0) = n * u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      if_pos (even_two_mul n), if_neg (by simp)]
    push_cast; ring

theorem h2_key_main [∀ l, Finite (P l)] {X X0 : Submodule ℂ (E P)} (h0 : X0 ≤ X) (hinf : ¬ FiniteDimensional ℂ X0)
    (U : X →L[ℂ] E P) (hU : ∀ x (hx : x ∈ X0), U ⟨x, h0 hx⟩ = 0) {u : ℂ} {c : ℝ} (hc : 0 < c) (hcu : c ≤ ‖u‖)
    (hE : ∀ j, Even j → 1 ≤ j → ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ (x : X) (φ : FF P) (lo hi : ℕ), M < lo ∧ lo ≤ hi ∧
      Blk P lo hi (fn (x : E P)) ∧
      EP P (fn (x : E P)) j 1000 ∧ W P (some j) φ ∧ (∀ γ ∈ φ.support, lo ≤ γ.1 ∧ γ.1 ≤ hi) ∧
      ap P φ (fn (x : E P)) = 1 ∧ ‖ap P φ (fn (U x)) - u‖ ≤ η ∧
      ∀ w f, W P w f → ‖ap P (res P 0 M f) (fn (U x))‖ ≤ η) : False := by
  classical
  obtain ⟨j0, hj0⟩ := exists_nat_ge (800000 * (‖U‖ + 1) / c)
  obtain ⟨N', hN'⟩ := h2_nn_even (2 * j0)
  have hodd : Odd (2 * j0 + 1) := ⟨j0, rfl⟩
  have hdep := @dep_est P _ (2 * j0 + 1) hodd 1000 (by norm_num)
  have hnode := fun (a b : ℕ) (w : ℕ → Option ℕ) (F : ℕ → FF P) => W.node (P := P) (2 * j0 + 1) (nn (2 * j0 + 1)) a b w F le_rfl
  have hmj : (j0 : ℝ) ≤ mm (2 * j0 + 1) := by
    have h1 : j0 ≤ mm (2 * j0 + 1) :=
      (by omega : j0 ≤ 2 * j0 + 1).trans ((Nat.lt_two_pow_self).le.trans (h2_mm_ge (2 * j0 + 1)))
    exact_mod_cast h1
  have hm2 := h2_mm_two (2 * j0 + 1)
  have hn4 := h2_nn_four (2 * j0 + 1)
  generalize 2 * j0 + 1 = j at *
  have hmR : (2 : ℝ) ≤ mm j := by exact_mod_cast hm2
  have hmc : 800000 * (‖U‖ + 1) ≤ mm j * c := by
    rw [div_le_iff₀ hc] at hj0
    exact hj0.trans (mul_le_mul_of_nonneg_right hmj hc.le)
  have hNR : (nn j : ℝ) = 2 * N' := by exact_mod_cast hN'
  have hN'1 : (1 : ℝ) ≤ N' := by exact_mod_cast (by omega : 1 ≤ N')
  have hU0 : 0 ≤ ‖U‖ := norm_nonneg U
  obtain ⟨η, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ ((nn j : ℝ) * nn j + ‖U‖ * nn j * mm j) * η ≤ N' * c / 4 := by
    have h1 : (0 : ℝ) < (nn j : ℝ) * nn j + ‖U‖ * nn j * mm j + 1 := by positivity
    refine ⟨N' * c / 4 / ((nn j : ℝ) * nn j + ‖U‖ * nn j * mm j + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ h1]
    have : 0 ≤ (N' : ℝ) * c / 4 := by positivity
    linarith
  obtain ⟨a, ha⟩ := h2_list_rec _ (h2_nxt_exists h0 hinf U hU hE hη (t0 := 4 * (100 * nn j ^ 2))
    ⟨2 * (100 * nn j ^ 2), by ring⟩ (by have : 1 ≤ nn j ^ 2 := Nat.one_le_pow _ _ (by omega); omega))
  have hlen : ∀ k, ((List.range k).map a).length = k := fun k => by simp
  have hBs : ∀ i k, i < k → (a i).B ≤ (((List.range k).map a).map h2_Dat.B).sum := by
    intro i k hik
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.2 hik)))
  have hlt : ∀ i k, i < k → (a i).B < (a k).lo := fun i k hik => (hBs i k hik).trans_lt (ha k).hM
  have hsp : Special P j (nn j) (fun k => some (a k).t) (fun k => (a k).φ) := by
    refine ⟨fun k => (a k).t, fun _ _ => rfl, fun _ => ?_, fun i _ => ?_⟩
    · have h1 : (a 0).t = 4 * (100 * nn j ^ 2) := by rw [(ha 0).ht, hlen, if_pos rfl]
      show 4 ∣ (a 0).t ∧ 100 * nn j ^ 2 ≤ mm (a 0).t
      rw [h1]
      exact ⟨Dvd.intro _ rfl, ((by omega : 100 * nn j ^ 2 ≤ 4 * (100 * nn j ^ 2)).trans (Nat.lt_two_pow_self).le).trans (h2_mm_ge _)⟩
    · show (a (i + 1)).t = _
      rw [(ha (i + 1)).ht, hlen, if_neg (Nat.succ_ne_zero i), List.map_map]
      rfl
  have hS1 : ‖∑ k ∈ Finset.range (nn j), ((-1 : ℂ) ^ k) • (a k).x‖ ≤ 100 * 1000 * nn j / (mm j : ℝ) ^ 2 := by
    refine E_norm_le _ (by positivity) fun w f hf => ?_
    have h1 : fn (∑ k ∈ Finset.range (nn j), ((-1 : ℂ) ^ k) • (a k).x) =
        ∑ k ∈ Finset.range (nn j), ((-1 : ℂ) ^ k) • fn (a k).x := by
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    rw [h1]
    exact hdep (fun k _ => (ha k).blk) (fun k _ => (ha k).hlh)
      (fun k _ => (ha k).hB.trans_lt (hlt k (k + 1) (Nat.lt_succ_self k))) (fun k _ => (ha k).ep)
      (fun k _ => (ha k).hW) (fun k _ => (ha k).supp) (fun k _ => (ha k).one) hsp w f hf
  let z : X := ∑ k ∈ Finset.range (nn j), ((-1 : ℂ) ^ k) • (a k).z
  have hz1 : ‖z‖ ≤ 100 * 1000 * nn j / (mm j : ℝ) ^ 2 + nn j * η := by
    have h1 : (z : E P) = ∑ k ∈ Finset.range (nn j), ((-1 : ℂ) ^ k) • (a k).x +
        ∑ k ∈ Finset.range (nn j), ((-1 : ℂ) ^ k) • (((a k).z : E P) - (a k).x) := by
      rw [← Finset.sum_add_distrib]
      simp only [z, Submodule.coe_sum, Submodule.coe_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_add]; congr 1; abel
    have h2 : ‖∑ k ∈ Finset.range (nn j), ((-1 : ℂ) ^ k) • (((a k).z : E P) - (a k).x)‖ ≤ nn j * η := by
      calc _ ≤ ∑ k ∈ Finset.range (nn j), η := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            exact (ha k).near
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Submodule.coe_norm, h1]
    exact (norm_add_le _ _).trans (add_le_add hS1 h2)
  have hUz : fn (U z) = ∑ k ∈ Finset.range (nn j), ((-1 : ℂ) ^ k) • fn (U (a k).z) := by
    simp only [z]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul]
  have hΦ := hnode 0 (((List.range (nn j)).map a).map h2_Dat.B).sum (fun k => some (a k).t) (fun k => (a k).φ)
    (fun k _ => (ha k).hW)
    (fun i k hik _ γ hγ γ' hγ' => by
      have h1 := (ha i).supp γ hγ
      have h2 := (ha k).supp γ' hγ'
      have h3 := hlt i k hik
      have h4 := (ha i).hB
      omega) (fun _ => hsp)
  have hle := (ap_le (U z) hΦ).trans (U.le_opNorm z)
  rw [h2_ap_node, norm_mul] at hle
  have hm3 : ‖(1 / (mm j : ℂ))‖ = 1 / (mm j : ℝ) := by simp
  have hsum : ∑ i ∈ Finset.range (nn j), ap P (res P 0 (((List.range (nn j)).map a).map h2_Dat.B).sum (a i).φ) (fn (U z)) =
      ∑ i ∈ Finset.range (nn j), ∑ k ∈ Finset.range (nn j), (-1 : ℂ) ^ k * ap P (a i).φ (fn (U (a k).z)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := hBs i _ (Finset.mem_range.1 hi)
    rw [h2_res_id fun γ hγ => ⟨Nat.zero_le _, ((ha i).supp γ hγ).2.trans ((ha i).hB.trans h1)⟩, hUz, h2_ap_comb]
  rw [hsum, hm3] at hle
  have hA : ∀ i k, ‖(-1 : ℂ) ^ k * ap P (a i).φ (fn (U (a k).z)) - (if k = i then (if Even k then u else 0) else 0)‖ ≤ η := by
    intro i k
    by_cases hk : Even k
    · rw [hk.neg_one_pow, one_mul, if_pos hk]
      rcases Nat.lt_trichotomy k i with h1 | h1 | h1
      · rw [if_neg h1.ne, sub_zero]
        have h2 := (ha k).tl ((a k).B + 1) (a i).hi (Nat.lt_succ_self _) _ _ (ha i).hW
        rwa [h2_res_id fun γ hγ => ⟨(hlt k i h1).trans_le ((ha i).supp γ hγ).1, ((ha i).supp γ hγ).2⟩] at h2
      · subst h1
        rw [if_pos rfl]
        exact (ha k).dg (by rw [hlen]; exact hk)
      · rw [if_neg h1.ne', sub_zero]
        have h2 := (ha k).low _ _ (ha i).hW
        rwa [h2_res_id fun γ hγ => ⟨Nat.zero_le _, ((ha i).supp γ hγ).2.trans ((ha i).hB.trans (hBs i k h1))⟩] at h2
    · rw [(ha k).odd (by rw [hlen]; exact hk), h2_ap_fn_zero, if_neg hk]
      simpa using hη.le
  have hdiff : ‖∑ i ∈ Finset.range (nn j), ∑ k ∈ Finset.range (nn j), (-1 : ℂ) ^ k * ap P (a i).φ (fn (U (a k).z)) -
      N' * u‖ ≤ nn j * (nn j * η) := by
    have h1 : (N' : ℂ) * u = ∑ i ∈ Finset.range (nn j), ∑ k ∈ Finset.range (nn j),
        (if k = i then (if Even k then u else 0) else 0) := by
      have h2 : ∀ i ∈ Finset.range (nn j), ∑ k ∈ Finset.range (nn j),
          (if k = i then (if Even k then u else 0) else 0) = if Even i then u else 0 := by
        intro i hi
        rw [Finset.sum_ite_eq', if_pos hi]
      rw [Finset.sum_congr rfl h2, hN', h2_even_sum]
    rw [h1, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.range (nn j), ∑ k ∈ Finset.range (nn j), η := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← Finset.sum_sub_distrib]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hA i k)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  generalize ∑ i ∈ Finset.range (nn j), ∑ k ∈ Finset.range (nn j), (-1 : ℂ) ^ k * ap P (a i).φ (fn (U (a k).z)) = S at *
  have h5 : (N' : ℝ) * c ≤ ‖S‖ + nn j * (nn j * η) := by
    have h6 : ‖(N' : ℂ) * u‖ = N' * ‖u‖ := by rw [norm_mul, Complex.norm_natCast]
    have h7 : ‖(N' : ℂ) * u‖ ≤ ‖S‖ + ‖S - N' * u‖ := by
      calc _ = ‖S - (S - N' * u)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h8 := mul_le_mul_of_nonneg_left hcu (Nat.cast_nonneg N' : (0 : ℝ) ≤ N')
    linarith
  have h6 : ‖S‖ ≤ mm j * (‖U‖ * (100 * 1000 * nn j / (mm j : ℝ) ^ 2 + nn j * η)) := by
    have h7 := hle.trans (mul_le_mul_of_nonneg_left hz1 hU0)
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at h7
    exact h7
  clear hle hdiff hUz hz1 hS1 hA hE ha
  rw [hNR] at *
  generalize (mm j : ℝ) = m at *
  generalize (N' : ℝ) = n at *
  generalize ‖U‖ = R at *
  have hm0 : 0 < m := by linarith
  have e1 : m * (R * (100 * 1000 * (2 * n) / m ^ 2 + 2 * n * η)) = 200000 * R * n / m + R * (2 * n) * m * η := by
    field_simp; ring
  have e2 : 200000 * R * n / m ≤ n * c / 4 := by
    rw [div_le_iff₀ hm0]
    have := mul_le_mul_of_nonneg_left hmc (by linarith : 0 ≤ n)
    nlinarith
  have e3 : 0 < n * c := by positivity
  rw [e1] at h6
  nlinarith

theorem h2_ulim (G : Ultrafilter ℕ) {g : ℕ → ℂ} {R : ℝ} (h : ∀ q, ‖g q‖ ≤ R) :
    ∃ z, Filter.Tendsto g (G : Filter ℕ) (nhds z) := by
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds' (G.map g)
    (Ultrafilter.mem_map.2 (Filter.univ_mem' fun q => by simpa using h q))
  exact ⟨z, hz⟩

theorem key_false [∀ l, Finite (P l)] (X X0 : Submodule ℂ (E P)) (h0 : X0 ≤ X) (hinf : ¬ FiniteDimensional ℂ X0)
    (U : X →L[ℂ] E P) (hU : ∀ x (hx : x ∈ X0), U ⟨x, h0 hx⟩ = 0) (e : ℕ → X) (l : ℕ → ℕ) (hl : StrictMono l)
    (γ : ℕ → Gam P) (hb : ∀ q, Blk P (l q) (l q + 1) (fn (e q : E P))) (h1 : ∀ q δ, ‖fn (e q : E P) δ‖ ≤ 1)
    (hn : ∀ q l', fn (e q : E P) ⟨l', none⟩ = 0) (hγ : ∀ q, (γ q).1 = l q ∨ (γ q).1 = l q + 1)
    (hγ1 : ∀ q, ‖fn (e q : E P) (γ q)‖ = 1) (c : ℝ) (hc : 0 < c) (hUe : ∀ q, c ≤ ‖fn (U (e q)) (γ q)‖) : False := by
  let v : ℕ → X := fun q => (fn (e q : E P) (γ q))⁻¹ • e q
  have hin : ∀ q, ‖(fn (e q : E P) (γ q))⁻¹‖ = 1 := fun q => by rw [norm_inv, hγ1, inv_one]
  have hv : ∀ q δ, fn (v q : E P) δ = (fn (e q : E P) (γ q))⁻¹ * fn (e q : E P) δ := fun q δ => by simp [v]
  have hUv : ∀ q δ, fn (U (v q)) δ = (fn (e q : E P) (γ q))⁻¹ * fn (U (e q)) δ := fun q δ => by simp [v]
  have hv1 : ∀ q δ, ‖fn (v q : E P) δ‖ ≤ 1 := fun q δ => by rw [hv, norm_mul, hin, one_mul]; exact h1 q δ
  have hvb : ∀ q, Blk P (l q) (l q + 1) (fn (v q : E P)) := fun q δ hδ => by
    rw [hv] at hδ; exact hb q δ (right_ne_zero_of_mul hδ)
  have hvn : ∀ q, ‖v q‖ ≤ 2 := by
    intro q
    rw [Submodule.coe_norm]
    refine E_norm_le _ (by norm_num) fun w f hf => ?_
    have h2 := (block_bound (Nat.le_succ (l q)) (hvb q) (hv1 q)).1 w f hf
    have h3 : (((l q).succ : ℝ) - (l q : ℝ) + 1) * 1 = 2 := by push_cast; ring
    rwa [h3] at h2
  have hR : ∀ q, ‖U (v q)‖ ≤ ‖U‖ * 2 := fun q =>
    (U.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hvn q) (norm_nonneg U))
  let G : Ultrafilter ℕ := Filter.hyperfilter ℕ
  choose y hy using fun δ => h2_ulim G (g := fun q => fn (U (v q)) δ) (fun q => (coord_le _ δ).trans (hR q))
  obtain ⟨u, hu⟩ := h2_ulim G (g := fun q => fn (U (v q)) (γ q)) (fun q => (coord_le _ _).trans (hR q))
  obtain ⟨z0, hz0, -⟩ := E_limit (G : Filter ℕ) (fun q => U (v q)) (by positivity) hR y hy
  have hcu : c ≤ ‖u‖ := by
    refine ge_of_tendsto' hu.norm fun q => ?_
    rw [hUv, norm_mul, hin, one_mul]; exact hUe q
  refine h2_key_main h0 hinf U hU hc hcu fun j hj hj1 M η hη => ?_
  refine h2_e_exact U (v := v) (l := l) (γ := γ) (G : Filter ℕ) (fun M => ?_) hvb hv1 (fun q l' => ?_) hγ (fun q => ?_)
    (z0 := z0) (fun δ => ?_) hu hj hj1 M hη
  · exact Nat.hyperfilter_le_atTop (hl.tendsto_atTop.eventually_gt_atTop M)
  · rw [hv, hn, mul_zero]
  · rw [hv, inv_mul_cancel₀]
    intro h2; have := hγ1 q; rw [h2, norm_zero] at this; exact zero_ne_one this
  · rw [hz0]; exact hy δ

end Space

/-! BLOCK H3 -/
theorem exp_avg {Ω : Type*} [Fintype Ω] (u : Ω → ℝ) {r : ℝ} (hr : r ≤ 1) (hu : ∀ ω, |u ω| ≤ r) (h0 : ∑ ω, u ω = 0) :
    ∑ ω, Real.exp (u ω) ≤ Fintype.card Ω * (1 + r ^ 2) := by
  have h : ∀ ω, Real.exp (u ω) ≤ 1 + u ω + r ^ 2 := fun ω => by
    have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ((hu ω).trans hr))).2
    have h2 : u ω ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu ω) 2
    linarith
  calc ∑ ω, Real.exp (u ω) ≤ ∑ ω, (1 + u ω + r ^ 2) := Finset.sum_le_sum fun ω _ => h ω
    _ = Fintype.card Ω * (1 + r ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0]; simp; ring

theorem cosh_avg {Ω : Type*} [Fintype Ω] (u : Ω → ℝ) {r : ℝ} (hr : r ≤ 1) (hu : ∀ ω, |u ω| ≤ r) (h0 : ∑ ω, u ω = 0) (y : ℝ) :
    ∑ ω, Real.cosh (y + u ω) ≤ Fintype.card Ω * ((1 + r ^ 2) * Real.cosh y) := by
  have h1 := exp_avg u hr hu h0
  have h2 := exp_avg (fun ω => - u ω) hr (by simpa using hu) (by simp [h0])
  have e : ∑ ω, Real.cosh (y + u ω) =
      (Real.exp y * ∑ ω, Real.exp (u ω) + Real.exp (-y) * ∑ ω, Real.exp (-u ω)) / 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add]
  rw [e, Real.cosh_eq y]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-y)).le
  have h5 : (Fintype.card Ω : ℝ) * ((1 + r ^ 2) * ((Real.exp y + Real.exp (-y)) / 2)) =
    (Real.exp y * (Fintype.card Ω * (1 + r ^ 2)) + Real.exp (-y) * (Fintype.card Ω * (1 + r ^ 2))) / 2 := by ring
  rw [h5]
  linarith

theorem select_real {T Ω H : Type*} [DecidableEq T] [Fintype Ω] [Nonempty Ω] [Fintype H] (u : T → Ω → H → ℝ) {r : ℝ}
    (hr : r ≤ 1) (hu : ∀ t ω h, |u t ω h| ≤ r) (h0 : ∀ t h, ∑ ω, u t ω h = 0) (A : Finset T) :
    ∃ ω : T → Ω, ∑ h, Real.cosh (∑ t ∈ A, u t (ω t) h) ≤ Fintype.card H * (1 + r ^ 2) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary Ω, by simp⟩
  | insert t A ht ih =>
    obtain ⟨ω, hω⟩ := ih
    have h1 : ∑ ω' : Ω, ∑ h, Real.cosh (∑ s ∈ A, u s (ω s) h + u t ω' h) ≤
        ∑ ω' : Ω, (1 + r ^ 2) * ∑ h, Real.cosh (∑ s ∈ A, u s (ω s) h) := by
      rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ => cosh_avg _ hr (fun ω => hu t ω h) (h0 t h) _
    obtain ⟨ω', -, h2⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h1
    refine ⟨Function.update ω t ω', ?_⟩
    have e : ∀ h, ∑ s ∈ insert t A, u s (Function.update ω t ω' s) h = ∑ s ∈ A, u s (ω s) h + u t ω' h := by
      intro h
      rw [Finset.sum_insert ht, Function.update_self, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun s hs => by
        rw [Function.update_of_ne (show s ≠ t by rintro rfl; exact ht hs)]
    simp only [e]
    rw [Finset.card_insert_of_notMem ht, pow_succ]
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_left hω (by positivity : (0:ℝ) ≤ 1 + r ^ 2)
    linarith

theorem select {T Ω H : Type*} [Fintype T] [Nonempty T] [Fintype Ω] [Nonempty Ω] [Fintype H] [Nonempty H]
    (z : T → Ω → H → ℂ) {B : ℝ} (hB : 0 < B)
    (hz : ∀ t ω h, ‖z t ω h‖ ≤ B) (h0 : ∀ t h, ∑ ω, z t ω h = 0) :
    ∃ ω : T → Ω, ∀ h, ‖∑ t, z t (ω t) h‖ ≤
      2 * B * √(Fintype.card T) * (1 + Real.log (4 * Fintype.card H)) := by
  classical
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = Fintype.card T := ⟨_, rfl⟩
  have hN : 1 ≤ N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = √N := ⟨_, rfl⟩
  have hq : 1 ≤ q := by rw [hqdef]; exact Real.one_le_sqrt.2 hN
  have hqq : q ^ 2 = N := by rw [hqdef]; exact Real.sq_sqrt (by linarith)
  have hq0 : 0 < q := by linarith
  let w : Bool → ℂ →ₗ[ℝ] ℝ := fun c => if c then Complex.reLm else Complex.imLm
  have hw : ∀ c x, |w c x| ≤ ‖x‖ := by
    intro c x
    cases c
    · exact Complex.abs_im_le_norm x
    · exact Complex.abs_re_le_norm x
  obtain ⟨ω, hω⟩ := select_real (H := H × Bool) (fun t ω h => (B * q)⁻¹ * w h.2 (z t ω h.1)) (r := q⁻¹)
    (inv_le_one_of_one_le₀ hq)
    (fun t ω h => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (B * q)⁻¹)]
      calc (B * q)⁻¹ * |w h.2 (z t ω h.1)| ≤ (B * q)⁻¹ * B := by
            gcongr; exact (hw _ _).trans (hz _ _ _)
        _ = q⁻¹ := by field_simp)
    (fun t h => by rw [← Finset.mul_sum, ← map_sum, h0, map_zero, mul_zero]) Finset.univ
  have key : ∀ h c, |w c (∑ t, z t (ω t) h)| ≤ B * q * (1 + Real.log (4 * Fintype.card H)) := by
    intro h c
    have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
    have h1 : Real.cosh ((B * q)⁻¹ * w c (∑ t, z t (ω t) h)) ≤ 2 * Fintype.card H * Real.exp 1 := by
      have h2 := Finset.single_le_sum (f := fun h : H × Bool =>
        Real.cosh (∑ t, (B * q)⁻¹ * w h.2 (z t (ω t) h.1))) (fun _ _ => (Real.cosh_pos _).le) (Finset.mem_univ (h, c))
      have h3 := h2.trans hω
      simp only [← Finset.mul_sum, ← map_sum] at h3
      refine h3.trans ?_
      have h4 : (1 + q⁻¹ ^ 2) ^ (Finset.univ : Finset T).card ≤ Real.exp 1 := by
        calc (1 + q⁻¹ ^ 2) ^ (Finset.univ : Finset T).card
            ≤ (Real.exp (q⁻¹ ^ 2)) ^ (Finset.univ : Finset T).card := by
              gcongr; rw [add_comm]; exact Real.add_one_le_exp _
          _ = Real.exp 1 := by
              rw [← Real.exp_nat_mul, Finset.card_univ, ← hNdef, ← hqq]; congr 1; field_simp
      rw [Fintype.card_prod, Fintype.card_bool]
      push_cast
      calc (Fintype.card H : ℝ) * 2 * (1 + q⁻¹ ^ 2) ^ (Finset.univ : Finset T).card
          ≤ (Fintype.card H : ℝ) * 2 * Real.exp 1 := by gcongr
        _ = _ := by ring
    have h5 : |(B * q)⁻¹ * w c (∑ t, z t (ω t) h)| ≤ 1 + Real.log (4 * Fintype.card H) := by
      rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by positivity)]
      rw [← Real.cosh_abs, Real.cosh_eq] at h1
      have := Real.exp_pos (-|(B * q)⁻¹ * w c (∑ t, z t (ω t) h)|)
      linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < (B * q)⁻¹), inv_mul_le_iff₀ (by positivity)] at h5
    exact h5
  refine ⟨ω, fun h => ?_⟩
  have h1 := Complex.norm_le_abs_re_add_abs_im (∑ t, z t (ω t) h)
  have h2 : |(∑ t, z t (ω t) h).re| ≤ _ := key h true
  have h3 : |(∑ t, z t (ω t) h).im| ≤ _ := key h false
  rw [← hNdef, ← hqdef]
  linarith

theorem chars (l : ℕ) : ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P) (χ : Fin 3 → Fin (2 ^ l) → P → ℂ),
    Fintype.card P = 3 * 2 ^ l ∧ (∀ c u g, ‖χ c u g‖ = 1) ∧
    ∀ c u c' u', (c, u) ≠ (c', u') → ∑ g, (starRingEnd ℂ) (χ c u g) * χ c' u' g = 0 := by
  have : NeZero (3 * 2 ^ l) := ⟨by positivity⟩
  have hc : Fintype.card (Fin 3 × Fin (2 ^ l)) = Fintype.card (AddChar (ZMod (3 * 2 ^ l)) ℂ) := by
    rw [AddChar.card_eq, ZMod.card]; simp
  let F := Fintype.equivOfCardEq hc
  refine ⟨ZMod (3 * 2 ^ l), inferInstance, inferInstance, fun c u => F (c, u), ZMod.card _,
    fun c u g => AddChar.norm_apply _ _, fun c u c' u' h => ?_⟩
  have h1 : F (c', u') - F (c, u) ≠ 0 := fun h2 => h (F.injective (sub_eq_zero.1 h2).symm)
  rw [← AddChar.sum_eq_zero_iff_ne_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← AddChar.map_neg_eq_conj, AddChar.sub_apply, mul_comm]

noncomputable def dD (m : ℕ) : ℝ := 12 * (1 + Real.log (36 * 4 ^ m)) * (√2)⁻¹ ^ m

theorem dD_nonneg (m : ℕ) : 0 ≤ dD m := by
  have h1 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
  have : 0 ≤ Real.log (36 * 4 ^ m) := Real.log_nonneg (by linarith)
  unfold dD; positivity

theorem dD_summable : Summable dD := by
  have h1 : ‖(√2)⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 h1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 1 h1
  refine ((h0.mul_left (12 * (1 + Real.log 36))).add (h2.mul_left (12 * Real.log 4))).congr fun m => ?_
  rw [dD, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring

theorem select' {Ω H : Type*} [Fintype Ω] [Nonempty Ω] [Fintype H] [Nonempty H] (m : ℕ)
    (z : Fin (2 ^ m) → Ω → H → ℂ) (hz : ∀ t ω h, ‖z t ω h‖ ≤ 6) (h0 : ∀ t h, ∑ ω, z t ω h = 0)
    (hH : Fintype.card H ≤ 9 * 4 ^ m) :
    ∃ ω : Fin (2 ^ m) → Ω, ∀ h, ‖∑ t, z t (ω t) h‖ ≤ 2 ^ m * dD m := by
  obtain ⟨ω, hω⟩ := select z (by norm_num : (0:ℝ) < 6) hz h0
  refine ⟨ω, fun h => (hω h).trans ?_⟩
  have h1 : √((Fintype.card (Fin (2 ^ m)) : ℕ) : ℝ) = 2 ^ m * (√2)⁻¹ ^ m := by
    rw [Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    have h2 : (2 : ℝ) * (√2)⁻¹ = √2 := by
      have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      field_simp; linarith
    rw [h2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  have hc : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hH' : (Fintype.card H : ℝ) ≤ 9 * 4 ^ m := by exact_mod_cast hH
  have h3 : Real.log (4 * Fintype.card H) ≤ Real.log (36 * 4 ^ m) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [h1, dD]
  have h4 : (0 : ℝ) ≤ 2 ^ m * (√2)⁻¹ ^ m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

def sg (c : Bool) : ℂ := if c then 1 else -1
theorem sg_conj (c : Bool) : (starRingEnd ℂ) (sg c) = sg c := by cases c <;> simp [sg]
theorem sg_mul (c : Bool) : sg c * sg c = 1 := by cases c <;> simp [sg]
theorem sg_norm (c : Bool) : ‖sg c‖ = 1 := by cases c <;> simp [sg]

theorem davie_exists : ∃ (P : ℕ → Type) (_ : ∀ l, Fintype (P l)) (_ : ∀ l, Nonempty (P l))
    (J : ℕ → Type) (_ : ∀ n, Fintype (J n)) (_ : ∀ n, Nonempty (J n))
    (a : ∀ n, J n → P n → ℂ) (b : ∀ n, J n → P (n + 1) → ℂ) (δ : ℕ → ℝ),
    (∀ n j g, ‖a n j g‖ = 1) ∧ (∀ n j g, ‖b n j g‖ = 1) ∧ Summable δ ∧ (∀ n, 0 ≤ δ n) ∧
    (∀ n j, ∀ j' ≠ j, ∑ g, (starRingEnd ℂ) (a n j g) * a n j' g = 0) ∧
    (∀ n j, ∀ j' ≠ j, ∑ g, (starRingEnd ℂ) (b n j g) * b n j' g = 0) ∧
    (∀ n j j', ∑ g, (starRingEnd ℂ) (a (n + 1) j g) * b n j' g = 0) ∧
    (∀ n (g h : P (n + 1)), ‖(Fintype.card (J (n + 1)) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (a (n + 1) j g) * a (n + 1) j h
        - (Fintype.card (J n) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (b n j g) * b n j h‖ ≤ δ n) ∧
    (∀ n (g : P (n + 1)) (h : P n), ‖(Fintype.card (J n) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (b n j g) * a n j h‖ ≤ δ n) ∧
    (∀ n (g : P (n + 1)) (h : P (n + 2)),
        ‖(Fintype.card (J (n + 1)) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (a (n + 1) j g) * b (n + 1) j h‖ ≤ δ n) := by
  choose P iF iN χ hcard hχ1 hχ0 using chars
  have S1 : ∀ l, ∃ s : Fin (2 ^ l) → Fin 3, ∀ p : P l × P l,
      ‖∑ u, (∑ c, (starRingEnd ℂ) (χ l c u p.1) * χ l c u p.2
        - 3 * ((starRingEnd ℂ) (χ l (s u) u p.1) * χ l (s u) u p.2))‖ ≤ 2 ^ l * dD l := by
    intro l
    have hx : ∀ c u (p : P l × P l), ‖(starRingEnd ℂ) (χ l c u p.1) * χ l c u p.2‖ = 1 := fun c u p => by
      rw [norm_mul, RCLike.norm_conj, hχ1, hχ1, one_mul]
    refine select' l (fun u s (p : P l × P l) => ∑ c, (starRingEnd ℂ) (χ l c u p.1) * χ l c u p.2
        - 3 * ((starRingEnd ℂ) (χ l s u p.1) * χ l s u p.2)) ?_ ?_ ?_
    · intro u s p
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖∑ c, (starRingEnd ℂ) (χ l c u p.1) * χ l c u p.2‖ ≤ 3 := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        rw [Finset.sum_congr rfl fun c _ => hx c u p]
        simp
      rw [norm_mul, hx]
      norm_num
      linarith
    · intro u p
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    · rw [Fintype.card_prod, hcard, show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
      exact le_of_eq (by ring)
  choose s hs using S1
  have hF : ∀ n, Nonempty (Fin (2 ^ (n + 1)) ≃ Fin 2 × Fin (2 ^ n)) := fun n =>
    ⟨Fintype.equivOfCardEq (by simp [pow_succ, mul_comm])⟩
  let F := fun n => (hF n).some
  let a : ∀ n, Fin (2 ^ (n + 1)) → P n → ℂ := fun n j => χ n ((s n (F n j).2).succAbove (F n j).1) (F n j).2
  have ha : ∀ n j g, ‖a n j g‖ = 1 := fun n j g => hχ1 _ _ _ _
  have S2 : ∀ n, ∃ e : Fin (2 ^ (n + 1)) → Bool, ∀ p : P (n + 1) × P n,
      ‖∑ j, (starRingEnd ℂ) (sg (e j) * χ (n + 1) (s (n + 1) j) j p.1) * a n j p.2‖ ≤
        2 ^ (n + 1) * dD (n + 1) := by
    intro n
    refine select' (n + 1) (fun j e (p : P (n + 1) × P n) =>
      (starRingEnd ℂ) (sg e * χ (n + 1) (s (n + 1) j) j p.1) * a n j p.2) ?_ ?_ ?_
    · intro j e p
      rw [norm_mul, RCLike.norm_conj, norm_mul, sg_norm, hχ1, ha]
      norm_num
    · intro j p
      rw [Fintype.sum_bool]
      simp [sg]
    · rw [Fintype.card_prod, hcard, hcard, show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
      have : 0 < 2 ^ n := by positivity
      rw [pow_succ]
      nlinarith
  choose e he using S2
  let b : ∀ n, Fin (2 ^ (n + 1)) → P (n + 1) → ℂ := fun n j g => sg (e n j) * χ (n + 1) (s (n + 1) j) j g
  have hb : ∀ n j g, ‖b n j g‖ = 1 := fun n j g => by
    simp only [b]; rw [norm_mul, sg_norm, hχ1, one_mul]
  have hinv : ∀ m : ℕ, ‖((Fintype.card (Fin (2 ^ m)) : ℕ) : ℂ)⁻¹‖ = (2 ^ m)⁻¹ := fun m => by
    rw [Fintype.card_fin]; simp
  have h9 : ∀ n (g : P (n + 1)) (h : P n),
      ‖((Fintype.card (Fin (2 ^ (n + 1))) : ℕ) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (b n j g) * a n j h‖ ≤ dD (n + 1) := by
    intro n g h
    rw [norm_mul, hinv, inv_mul_le_iff₀ (by positivity)]
    exact he n (g, h)
  refine ⟨P, iF, iN, fun n => Fin (2 ^ (n + 1)), fun n => inferInstance, fun n => inferInstance, a, b,
    fun n => dD (n + 1) + dD (n + 2), ha, hb, ?_, fun n => add_nonneg (dD_nonneg _) (dD_nonneg _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((summable_nat_add_iff 1).2 dD_summable).add ((summable_nat_add_iff 2).2 dD_summable)
  · intro n j j' hj
    refine hχ0 _ _ _ _ _ fun h => hj ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← h2] at h1
    exact (F n).injective (Prod.ext (Fin.succAbove_right_injective h1).symm h2.symm)
  · intro n j j' hj
    have h1 := hχ0 (n + 1) (s (n + 1) j) j (s (n + 1) j') j' fun h => hj (Prod.mk.inj h).2.symm
    simp only [b, map_mul]
    calc _ = sg (e n j) * sg (e n j') * ∑ g, (starRingEnd ℂ) (χ (n + 1) (s (n + 1) j) j g) * χ (n + 1) (s (n + 1) j') j' g := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ => by rw [sg_conj]; ring
      _ = 0 := by rw [h1, mul_zero]
  · intro n j j'
    have h1 := hχ0 (n + 1) ((s (n + 1) (F (n + 1) j).2).succAbove (F (n + 1) j).1) (F (n + 1) j).2 (s (n + 1) j') j'
      fun h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rw [h2] at h1
        exact Fin.succAbove_ne _ _ h1
    simp only [b]
    calc _ = sg (e n j') * ∑ g, (starRingEnd ℂ) (a (n + 1) j g) * χ (n + 1) (s (n + 1) j') j' g := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ => by ring
      _ = 0 := by rw [h1, mul_zero]
  · intro n g h
    have e1 : ∑ j, (starRingEnd ℂ) (a (n + 1) j g) * a (n + 1) j h =
        ∑ u, (∑ c, (starRingEnd ℂ) (χ (n + 1) c u g) * χ (n + 1) c u h
          - (starRingEnd ℂ) (χ (n + 1) (s (n + 1) u) u g) * χ (n + 1) (s (n + 1) u) u h) := by
      rw [(F (n + 1)).sum_comp (fun p => (starRingEnd ℂ) (χ (n + 1) ((s (n + 1) p.2).succAbove p.1) p.2 g) *
        χ (n + 1) ((s (n + 1) p.2).succAbove p.1) p.2 h), Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fin.sum_univ_succAbove _ (s (n + 1) u)]
      ring
    have e2 : ∑ j, (starRingEnd ℂ) (b n j g) * b n j h =
        ∑ u, (starRingEnd ℂ) (χ (n + 1) (s (n + 1) u) u g) * χ (n + 1) (s (n + 1) u) u h := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [b, map_mul, sg_conj]
      linear_combination ((starRingEnd ℂ) (χ (n + 1) (s (n + 1) u) u g) * χ (n + 1) (s (n + 1) u) u h) * sg_mul (e n u)
    have h1 := hs (n + 1) (g, h)
    have e3 : ((Fintype.card (Fin (2 ^ (n + 1 + 1))) : ℕ) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (a (n + 1) j g) * a (n + 1) j h
        - ((Fintype.card (Fin (2 ^ (n + 1))) : ℕ) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (b n j g) * b n j h =
        ((Fintype.card (Fin (2 ^ (n + 1 + 1))) : ℕ) : ℂ)⁻¹ *
          ∑ u, (∑ c, (starRingEnd ℂ) (χ (n + 1) c u g) * χ (n + 1) c u h
            - 3 * ((starRingEnd ℂ) (χ (n + 1) (s (n + 1) u) u g) * χ (n + 1) (s (n + 1) u) u h)) := by
      rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [pow_succ (2 : ℂ) (n + 1)]
      have : (2 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp
      ring
    refine (congrArg norm e3).trans_le ?_
    rw [norm_mul, hinv, inv_mul_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have h2 := dD_nonneg (n + 1)
    have h3 := dD_nonneg (n + 2)
    have h4 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    rw [pow_succ (2 : ℝ) (n + 1)]
    nlinarith [mul_nonneg h4.le h2, mul_nonneg h4.le h3]
  · intro n g h
    exact (h9 n g h).trans (le_add_of_nonneg_right (dD_nonneg _))
  · intro n g h
    refine le_trans (le_of_eq ?_) ((h9 (n + 1) h g).trans (le_add_of_nonneg_left (dD_nonneg _)))
    rw [norm_mul, norm_mul, ← RCLike.norm_conj (∑ j, (starRingEnd ℂ) (b (n + 1) j h) * a (n + 1) j g), map_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, RCLike.conj_conj, mul_comm]

section Const
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem exists_min_nat (f : ℕ → ℕ) : ∃ M, ∀ n, f M ≤ f n := by
  obtain ⟨M, hM⟩ := Nat.sInf_mem (Set.range_nonempty f)
  exact ⟨M, fun n => hM ▸ Nat.sInf_le ⟨n, rfl⟩⟩

theorem const_of_cofin (S : ℕ → X →L[ℂ] X)
    (hS : ∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) (N : ℕ)
    (hN : FiniteDimensional ℂ (LinearMap.range ((1 - S N : X →L[ℂ] X) : X →ₗ[ℂ] X))) :
    ∃ M, ∀ m, M ≤ m → S m = S M := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → X →L[ℂ] X, ∀ k, R k = 1 - S k := ⟨_, fun k => rfl⟩
  rw [← hRdef] at hN
  have hR : ∀ k m, k < m → R k * R m = R m ∧ R m * R k = R m := by
    intro k m h
    obtain ⟨h1, h2⟩ := hS k m h
    rw [hRdef, hRdef]
    constructor
    · calc (1 - S k) * (1 - S m) = 1 - S k - S m + S k * S m := by noncomm_ring
        _ = 1 - S m := by rw [h1]; abel
    · calc (1 - S m) * (1 - S k) = 1 - S k - S m + S m * S k := by noncomm_ring
        _ = 1 - S m := by rw [h2]; abel
  have hle : ∀ k m, k < m →
      LinearMap.range (R m : X →ₗ[ℂ] X) ≤ LinearMap.range (R k : X →ₗ[ℂ] X) := by
    rintro k m h _ ⟨x, rfl⟩
    exact ⟨R m x, DFunLike.congr_fun (hR k m h).1 x⟩
  have hfd : ∀ m, N ≤ m → FiniteDimensional ℂ (LinearMap.range (R m : X →ₗ[ℂ] X)) := by
    intro m hm
    rcases hm.eq_or_lt with rfl | h
    · exact hN
    · have := hN
      exact Submodule.finiteDimensional_of_le (hle _ _ h)
  obtain ⟨j, hj⟩ := exists_min_nat
    (fun j => Module.finrank ℂ (LinearMap.range (R (N + j) : X →ₗ[ℂ] X)))
  have heq : ∀ m, N + j ≤ m →
      LinearMap.range (R m : X →ₗ[ℂ] X) = LinearMap.range (R (N + j) : X →ₗ[ℂ] X) := by
    intro m hm
    rcases hm.eq_or_lt with h | h
    · rw [h]
    · have := hfd (N + j) (by omega)
      refine Submodule.eq_of_le_of_finrank_le (hle _ _ h) ?_
      have := hj (m - N)
      rwa [Nat.add_sub_cancel' (by omega : N ≤ m)] at this
  refine ⟨N + j + 1, fun m hm => ?_⟩
  rcases hm.eq_or_lt with h | h
  · rw [h]
  have hRR : R m = R (N + j + 1) := by
    ext x
    have hx : R (N + j + 1) x ∈ LinearMap.range (R (m + 1) : X →ₗ[ℂ] X) := by
      rw [heq (m + 1) (by omega), ← heq (N + j + 1) (by omega)]
      exact ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hx
    have hz' : R (m + 1) z = R (N + j + 1) x := hz
    have e1 : R m (R (m + 1) z) = R (m + 1) z := DFunLike.congr_fun (hR m (m + 1) (by omega)).1 z
    have e2 : R m (R (N + j + 1) x) = R m x := DFunLike.congr_fun (hR _ m h).2 x
    rw [← e2, ← hz', e1]
  rw [hRdef, hRdef] at hRR
  exact sub_right_injective hRR

theorem const_of_fin (S : ℕ → X →L[ℂ] X)
    (hS : ∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) (W : Submodule ℂ X)
    [FiniteDimensional ℂ W] (hW : ∀ n, LinearMap.range (S n : X →ₗ[ℂ] X) ≤ W) :
    ∃ M, ∀ m, M ≤ m → S m = S M := by
  have hle : ∀ k m, k < m →
      LinearMap.range (S k : X →ₗ[ℂ] X) ≤ LinearMap.range (S m : X →ₗ[ℂ] X) := by
    rintro k m h _ ⟨x, rfl⟩
    exact ⟨S k x, DFunLike.congr_fun (hS k m h).2 x⟩
  obtain ⟨M, hM⟩ := exists_min_nat
    (fun j => Module.finrank ℂ W - Module.finrank ℂ (LinearMap.range (S j : X →ₗ[ℂ] X)))
  have heq : ∀ m, M ≤ m →
      LinearMap.range (S M : X →ₗ[ℂ] X) = LinearMap.range (S m : X →ₗ[ℂ] X) := by
    intro m hm
    rcases hm.eq_or_lt with h | h
    · rw [h]
    · have := Submodule.finiteDimensional_of_le (hW m)
      refine Submodule.eq_of_le_of_finrank_le (hle _ _ h) ?_
      have h1 := hM m
      have h2 := Submodule.finrank_mono (hW m)
      have h3 := Submodule.finrank_mono (hW M)
      omega
  refine ⟨M + 1, fun m hm => ?_⟩
  rcases hm.eq_or_lt with h | h
  · rw [h]
  ext x
  have hx : S m x ∈ LinearMap.range (S M : X →ₗ[ℂ] X) := by
    rw [heq m (by omega)]
    exact ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := hx
  have hz' : S M z = S m x := hz
  have e1 : S (M + 1) (S M z) = S M z := DFunLike.congr_fun (hS M (M + 1) (by omega)).2 z
  have e2 : S (M + 1) (S m x) = S (M + 1) x := DFunLike.congr_fun (hS _ m h).1 x
  rw [← e2, ← hz', e1]

theorem cauchy_of_const (S : ℕ → X →L[ℂ] X) (h : ∃ M, ∀ m, M ≤ m → S m = S M) (x : X) :
    CauchySeq (fun n => S n x) := by
  obtain ⟨M, hM⟩ := h
  exact (tendsto_atTop_of_eventually_const (i₀ := M) (fun i hi => by rw [hM i hi])).cauchySeq

end Const

section Good
open Filter Topology

theorem avg_le {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℂ} {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) :
    ‖(Fintype.card ι : ℂ)⁻¹ * ∑ i, f i‖ ≤ B := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp

theorem avg_comm {ι κ : Type*} [Fintype ι] [Fintype κ] (c d : ℂ) (f : ι → κ → ℂ) :
    c * ∑ i, d * ∑ k, f i k = d * ∑ k, c * ∑ i, f i k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/-- pointwise ultrafilter limit of a bounded sequence of functionals -/
theorem ulim {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (L : ℕ → V →ₗ[ℂ] ℂ) (C : ℝ)
    (h : ∀ n v, ‖L n v‖ ≤ C * ‖v‖) :
    ∃ l : V →L[ℂ] ℂ, ∀ v, Tendsto (fun n => L n v) (hyperfilter ℕ : Filter ℕ) (𝓝 (l v)) := by
  have key : ∀ v, ∃ l : ℂ, ‖l‖ ≤ C * ‖v‖ ∧ Tendsto (fun n => L n v) (hyperfilter ℕ : Filter ℕ) (𝓝 l) := by
    intro v
    obtain ⟨l, hl, hl'⟩ := (isCompact_closedBall (0 : ℂ) (C * ‖v‖)).ultrafilter_le_nhds
      ((hyperfilter ℕ).map (fun n => L n v))
      (by
        rw [le_principal_iff]
        exact (Eventually.of_forall (fun n => mem_closedBall_zero_iff.2 (h n v)) :
          ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), L n v ∈ Metric.closedBall (0 : ℂ) (C * ‖v‖)))
    exact ⟨l, mem_closedBall_zero_iff.1 hl, hl'⟩
  choose l hl hlt using key
  let l0 : V →ₗ[ℂ] ℂ :=
    { toFun := l
      map_add' := fun x y => tendsto_nhds_unique (hlt _) (by simpa using (hlt x).add (hlt y))
      map_smul' := fun c x => tendsto_nhds_unique (hlt _) (by simpa using (hlt x).const_mul c) }
  exact ⟨l0.mkContinuous C hl, hlt⟩

variable {P : ℕ → Type} [∀ l, Fintype (P l)] {J : ℕ → Type}
  (a : ∀ n, J n → P n → ℂ) (b : ∀ n, J n → P (n + 1) → ℂ)

/-- the vector with values a on level n and b on level n+1 -/
noncomputable def ev (n : ℕ) (j : J n) : Gam P → ℂ
  | ⟨_, none⟩ => 0
  | ⟨l, some g⟩ => if h : l = n then a n j (h ▸ g) else if h : l = n + 1 then b n j (h ▸ g) else 0

theorem ev_none (n : ℕ) (j : J n) (l : ℕ) : ev a b n j ⟨l, none⟩ = 0 := rfl
theorem ev_a (n : ℕ) (j : J n) (g : P n) : ev a b n j ⟨n, some g⟩ = a n j g := by simp [ev]
theorem ev_b (n : ℕ) (j : J n) (g : P (n + 1)) : ev a b n j ⟨n + 1, some g⟩ = b n j g := by simp [ev]
theorem ev_off {n : ℕ} {j : J n} {l : ℕ} (h1 : l ≠ n) (h2 : l ≠ n + 1) (o : Option (P l)) :
    ev a b n j ⟨l, o⟩ = 0 := by
  cases o <;> simp [ev, h1, h2]

theorem ev_blk (n : ℕ) (j : J n) : Blk P n (n + 1) (ev a b n j) := by
  rintro ⟨l, o⟩ h
  by_contra h'
  exact h (ev_off a b (by rintro rfl; exact h' ⟨le_rfl, Nat.le_succ _⟩)
    (by rintro rfl; exact h' ⟨Nat.le_succ _, le_rfl⟩) o)

noncomputable def Ab (n : ℕ) (j : J n) (y : Gam P → ℂ) : ℂ :=
  (Fintype.card (P (n + 1)) : ℂ)⁻¹ * ∑ g, (starRingEnd ℂ) (b n j g) * y ⟨n + 1, some g⟩
noncomputable def Aa (n : ℕ) (j : J n) (y : Gam P → ℂ) : ℂ :=
  (Fintype.card (P n) : ℂ)⁻¹ * ∑ g, (starRingEnd ℂ) (a n j g) * y ⟨n, some g⟩

theorem Ab_add (n : ℕ) (j : J n) (x y : Gam P → ℂ) : Ab b n j (x + y) = Ab b n j x + Ab b n j y := by
  simp only [Ab, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem Aa_add (n : ℕ) (j : J n) (x y : Gam P → ℂ) : Aa a n j (x + y) = Aa a n j x + Aa a n j y := by
  simp only [Aa, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem Ab_smul (n : ℕ) (j : J n) (c : ℂ) (y : Gam P → ℂ) : Ab b n j (c • y) = c * Ab b n j y := by
  simp only [Ab, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by ring
theorem Aa_smul (n : ℕ) (j : J n) (c : ℂ) (y : Gam P → ℂ) : Aa a n j (c • y) = c * Aa a n j y := by
  simp only [Aa, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by ring
theorem Ab_lim {ι : Type*} {F : Filter ι} {u : ι → Gam P → ℂ} {y : Gam P → ℂ}
    (h : ∀ γ, Tendsto (fun i => u i γ) F (𝓝 (y γ))) (n : ℕ) (j : J n) :
    Tendsto (fun i => Ab b n j (u i)) F (𝓝 (Ab b n j y)) :=
  tendsto_const_nhds.mul (tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.mul (h _))
theorem Aa_lim {ι : Type*} {F : Filter ι} {u : ι → Gam P → ℂ} {y : Gam P → ℂ}
    (h : ∀ γ, Tendsto (fun i => u i γ) F (𝓝 (y γ))) (n : ℕ) (j : J n) :
    Tendsto (fun i => Aa a n j (u i)) F (𝓝 (Aa a n j y)) :=
  tendsto_const_nhds.mul (tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.mul (h _))

/-- the space: the averages on two neighbouring levels agree -/
noncomputable def XX : Submodule ℂ (E P) where
  carrier := {y | ∀ n j, Ab b n j (fn y) = Aa a n j (fn y)}
  zero_mem' := fun n j => by simp [Ab, Aa]
  add_mem' := fun {x y} hx hy n j => by rw [map_add, Ab_add, Aa_add, hx n j, hy n j]
  smul_mem' := fun c x hx n j => by rw [map_smul, Ab_smul, Aa_smul, hx n j]

theorem fn_cont (γ : Gam P) : Continuous (fun y : E P => fn y γ) :=
  (LinearMap.mkContinuous ((LinearMap.proj γ : (Gam P → ℂ) →ₗ[ℂ] ℂ).comp fn) 1
    (fun y => by rw [one_mul]; exact coord_le y γ)).continuous

theorem XX_closed : IsClosed (XX a b : Set (E P)) := by
  have h : (XX a b : Set (E P)) = ⋂ n, ⋂ j, {y | Ab b n j (fn y) = Aa a n j (fn y)} := by
    ext y; simp only [Set.mem_iInter]; rfl
  rw [h]
  refine isClosed_iInter fun n => isClosed_iInter fun j => isClosed_eq ?_ ?_
  · exact continuous_const.mul (continuous_finsetSum _ fun g _ => continuous_const.mul (fn_cont _))
  · exact continuous_const.mul (continuous_finsetSum _ fun g _ => continuous_const.mul (fn_cont _))

/-- the James direction is not weakly null: the space is not reflexive -/
theorem XX_not_refl : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (XX a b)) := by
  classical
  intro hsurj
  have hu : ∀ l : ℕ, ∃ u : XX a b, fn (u : E P) = Pi.single (⟨l, none⟩ : Gam P) (1 : ℂ) ∧ ‖u‖ ≤ 1 := by
    intro l
    have h1 : Blk P l l (Pi.single (⟨l, none⟩ : Gam P) (1 : ℂ)) := by
      intro γ h
      by_cases h2 : γ = ⟨l, none⟩
      · rw [h2]; exact ⟨le_rfl, le_rfl⟩
      · exact absurd (Pi.single_eq_of_ne h2 _) h
    have h2 : ∀ γ, ‖(Pi.single (⟨l, none⟩ : Gam P) (1 : ℂ) : Gam P → ℂ) γ‖ ≤ 1 := by
      intro γ
      by_cases h2 : γ = ⟨l, none⟩
      · rw [h2, Pi.single_eq_same, norm_one]
      · rw [Pi.single_eq_of_ne h2, norm_zero]; exact zero_le_one
    have h3 := (block_bound le_rfl h1 h2).1
    obtain ⟨z, hz, hz1⟩ := exists_E _ (by norm_num) (by simpa using h3 : ∀ w f, W P w f → ‖ap P f _‖ ≤ (1:ℝ))
    refine ⟨⟨z, fun n j => ?_⟩, hz, hz1⟩
    rw [hz]
    have h4 : ∀ m (g : P m), (Pi.single (⟨l, none⟩ : Gam P) (1 : ℂ) : Gam P → ℂ) ⟨m, some g⟩ = 0 := by
      intro m g
      refine Pi.single_eq_of_ne (fun h => ?_) _
      obtain ⟨h5, h6⟩ := Sigma.mk.inj h
      subst h5
      cases h6
    simp [Ab, Aa, h4]
  choose u hu1 hu2 using hu
  obtain ⟨g, hg⟩ := ulim (V := XX a b)
    (fun n => { toFun := fun y => ap P (gI P 0 n) (fn (y : E P))
                map_add' := fun x y => by
                  simp only [ap, Submodule.coe_add, map_add, Pi.add_apply, mul_add]; exact Finsupp.sum_add
                map_smul' := fun c x => by
                  simp only [ap, Submodule.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum,
                    RingHom.id_apply]
                  exact Finsupp.sum_congr (fun γ _ => by ring) }) 1
    (fun n y => by rw [one_mul]; exact ap_le (y : E P) (W.sum 0 n))
  obtain ⟨ψ, hψ⟩ := ulim (V := StrongDual ℂ (XX a b))
    (fun n => { toFun := fun f => f (u n), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) 1
    (fun n f => (f.le_opNorm _).trans (by rw [mul_comm]; gcongr; exact hu2 n))
  obtain ⟨y, hy⟩ := hsurj ψ
  have hy' : ∀ f : StrongDual ℂ (XX a b), Tendsto (fun n => f (u n)) (hyperfilter ℕ : Filter ℕ) (𝓝 (f y)) := by
    intro f
    have h1 := hψ f
    rwa [← hy, NormedSpace.dual_def] at h1
  have hgu : ∀ l, g (u l) = 1 := by
    intro l
    refine tendsto_nhds_unique (hg (u l)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop l)] with n hn
    change 1 = ap P (gI P 0 n) (fn (u l : E P))
    rw [hu1]
    simp only [ap, gI]
    rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; push_cast; ring)]
    simp only [Finsupp.sum_single_index, Rat.cast_zero, zero_mul, Rat.cast_one, one_mul]
    rw [Finset.sum_eq_single l]
    · rw [Pi.single_eq_same]
    · intro m _ hm
      exact Pi.single_eq_of_ne (fun h => hm (Sigma.mk.inj h).1) _
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨Nat.zero_le _, hn⟩) h
  have hy0 : y = 0 := by
    refine Subtype.ext (fn_inj ?_)
    funext γ
    let c : StrongDual ℂ (XX a b) := (LinearMap.mkContinuous
      ((LinearMap.proj γ : (Gam P → ℂ) →ₗ[ℂ] ℂ).comp fn) 1
      (fun y => by rw [one_mul]; exact coord_le y γ)).comp (XX a b).subtypeL
    have h1 := hy' c
    have h2 : Tendsto (fun n => c (u n)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop γ.1)] with n hn
      change 0 = fn (u n : E P) γ
      have h5 : (Pi.single (⟨n, none⟩ : Gam P) (1 : ℂ) : Gam P → ℂ) γ = 0 :=
        Pi.single_eq_of_ne (fun h => by rw [h] at hn; exact lt_irrefl _ hn) _
      rw [hu1, h5]
    have h3 : c y = 0 := tendsto_nhds_unique h1 h2
    have h4 : fn (y : E P) γ = 0 := h3
    rw [h4]; simp
  have h1 := hy' g
  rw [hy0, map_zero] at h1
  simp only [hgu] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

variable [∀ l, Nonempty (P l)] [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]

/-- the properties of the character systems -/
structure Dav (δ : ℕ → ℝ) : Prop where
  ha : ∀ n j g, ‖a n j g‖ = 1
  hb : ∀ n j g, ‖b n j g‖ = 1
  hs : Summable δ
  h0 : ∀ n, 0 ≤ δ n
  oa : ∀ n j, ∀ j' ≠ j, ∑ g, (starRingEnd ℂ) (a n j g) * a n j' g = 0
  ob : ∀ n j, ∀ j' ≠ j, ∑ g, (starRingEnd ℂ) (b n j g) * b n j' g = 0
  oab : ∀ n j j', ∑ g, (starRingEnd ℂ) (a (n + 1) j g) * b n j' g = 0
  s1 : ∀ n (g h : P (n + 1)), ‖(Fintype.card (J (n + 1)) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (a (n + 1) j g) * a (n + 1) j h
        - (Fintype.card (J n) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (b n j g) * b n j h‖ ≤ δ n
  s2 : ∀ n (g : P (n + 1)) (h : P n), ‖(Fintype.card (J n) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (b n j g) * a n j h‖ ≤ δ n
  s3 : ∀ n (g : P (n + 1)) (h : P (n + 2)),
        ‖(Fintype.card (J (n + 1)) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (a (n + 1) j g) * b (n + 1) j h‖ ≤ δ n

variable {a b} {δ : ℕ → ℝ}

theorem ev_le (D : Dav a b δ) (n : ℕ) (j : J n) (γ : Gam P) : ‖ev a b n j γ‖ ≤ 1 := by
  obtain ⟨l, o⟩ := γ
  by_cases h1 : l = n
  · subst h1
    cases o
    · rw [ev_none, norm_zero]; exact zero_le_one
    · rw [ev_a, D.ha]
  · by_cases h2 : l = n + 1
    · subst h2
      cases o
      · rw [ev_none, norm_zero]; exact zero_le_one
      · rw [ev_b, D.hb]
    · rw [ev_off a b h1 h2, norm_zero]; exact zero_le_one

theorem avg_one {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℂ} (h : ∀ i, ‖f i‖ = 1) :
    (Fintype.card ι : ℂ)⁻¹ * ∑ i, (starRingEnd ℂ) (f i) * f i = 1 := by
  have h1 : ∀ i, (starRingEnd ℂ) (f i) * f i = 1 := fun i => by rw [Complex.conj_mul', h]; simp
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  simp

theorem Ab_ev_self (D : Dav a b δ) (n : ℕ) (j : J n) : Ab b n j (ev a b n j) = 1 := by
  simp only [Ab, ev_b]; exact avg_one (D.hb n j)
theorem Aa_ev_self (D : Dav a b δ) (n : ℕ) (j : J n) : Aa a n j (ev a b n j) = 1 := by
  simp only [Aa, ev_a]; exact avg_one (D.ha n j)

theorem ev_mem (D : Dav a b δ) (n' : ℕ) (j' : J n') (n : ℕ) (j : J n) :
    Ab b n j (ev a b n' j') = Aa a n j (ev a b n' j') := by
  by_cases h : n' = n
  · subst h
    by_cases hj : j' = j
    · subst hj; rw [Ab_ev_self D, Aa_ev_self D]
    · simp only [Ab, Aa, ev_a, ev_b]; rw [D.oa n' j j' hj, D.ob n' j j' hj, mul_zero, mul_zero]
  · have h1 : Ab b n j (ev a b n' j') = 0 := by
      by_cases h2 : n' = n + 1
      · subst h2
        simp only [Ab, ev_a]
        have h3 := congrArg (starRingEnd ℂ) (D.oab n j' j)
        rw [map_sum, map_zero] at h3
        rw [← mul_zero (Fintype.card (P (n + 1)) : ℂ)⁻¹, ← h3]
        congr 1
        exact Finset.sum_congr rfl fun g _ => by rw [map_mul, RCLike.conj_conj, mul_comm]
      · simp only [Ab, ev_off a b (Ne.symm h2) (show n + 1 ≠ n' + 1 by omega), mul_zero, Finset.sum_const_zero]
    have h4 : Aa a n j (ev a b n' j') = 0 := by
      by_cases h2 : n = n' + 1
      · subst h2; simp only [Aa, ev_b]; rw [D.oab, mul_zero]
      · simp only [Aa, ev_off a b (Ne.symm h) h2, mul_zero, Finset.sum_const_zero]
    rw [h1, h4]

theorem exists_ee (D : Dav a b δ) : ∃ ee : ∀ n, J n → XX a b, ∀ n j, fn (ee n j : E P) = ev a b n j := by
  have h : ∀ n j, ∃ z : XX a b, fn (z : E P) = ev a b n j := by
    intro n j
    have h1 := (block_bound (Nat.le_succ n) (ev_blk a b n j) (ev_le D n j)).1
    have h2 : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) - (n : ℝ) + 1) * 1 := by push_cast; linarith
    obtain ⟨z, hz, -⟩ := exists_E (ev a b n j) h2 h1
    exact ⟨⟨z, fun n' j' => by rw [hz]; exact ev_mem D n j n' j'⟩, hz⟩
  choose ee hee using h
  exact ⟨ee, hee⟩

/-- the trace functional of level n -/
noncomputable def beta (ee : ∀ n, J n → XX a b) (n : ℕ) (T : XX a b →L[ℂ] XX a b) : ℂ :=
  (Fintype.card (J n) : ℂ)⁻¹ * ∑ j, Ab b n j (fn (T (ee n j) : E P))

theorem beta_one (D : Dav a b δ) {ee : ∀ n, J n → XX a b} (hee : ∀ n j, fn (ee n j : E P) = ev a b n j) (n : ℕ) :
    beta ee n 1 = 1 := by
  have h : ∀ j, Ab b n j (fn ((1 : XX a b →L[ℂ] XX a b) (ee n j) : E P)) = 1 := fun j => by
    change Ab b n j (fn (ee n j : E P)) = 1
    rw [hee, Ab_ev_self D]
  rw [beta, Finset.sum_congr rfl fun j _ => h j]
  simp

theorem beta_sub (ee : ∀ n, J n → XX a b) (n : ℕ) (S T : XX a b →L[ℂ] XX a b) :
    beta ee n (S + T) = beta ee n S + beta ee n T := by
  simp only [beta, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Ab_add, ← map_add]
  rfl

theorem beta_step (D : Dav a b δ) {ee : ∀ n, J n → XX a b} (hee : ∀ n j, fn (ee n j : E P) = ev a b n j) (n : ℕ)
    (T : XX a b →L[ℂ] XX a b) : ‖beta ee (n + 1) T - beta ee n T‖ ≤ 3 * δ n * ‖T‖ := by
  let Φ : P (n + 1) → XX a b := fun g =>
    (Fintype.card (J (n + 1)) : ℂ)⁻¹ • ∑ j, (starRingEnd ℂ) (a (n + 1) j g) • ee (n + 1) j
      - (Fintype.card (J n) : ℂ)⁻¹ • ∑ j, (starRingEnd ℂ) (b n j g) • ee n j
  let L : Gam P → XX a b →ₗ[ℂ] ℂ := fun γ =>
    ((LinearMap.proj γ : (Gam P → ℂ) →ₗ[ℂ] ℂ).comp fn).comp (XX a b).subtype
  have hL : ∀ (M : XX a b →ₗ[ℂ] ℂ) g, M (Φ g) =
      (Fintype.card (J (n + 1)) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (a (n + 1) j g) * M (ee (n + 1) j)
      - (Fintype.card (J n) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (b n j g) * M (ee n j) := by
    intro M g
    simp only [Φ, map_sub, map_smul, map_sum, smul_eq_mul]
  have e1 : beta ee (n + 1) T - beta ee n T =
      (Fintype.card (P (n + 1)) : ℂ)⁻¹ * ∑ g, L ⟨n + 1, some g⟩ (T (Φ g)) := by
    have h1 : beta ee (n + 1) T = (Fintype.card (J (n + 1)) : ℂ)⁻¹ * ∑ j, Aa a (n + 1) j (fn (T (ee (n + 1) j) : E P)) := by
      rw [beta]; congr 1
      exact Finset.sum_congr rfl fun j _ => (T (ee (n + 1) j)).2 (n + 1) j
    rw [h1, beta]
    simp only [Aa, Ab]
    rw [avg_comm (Fintype.card (J (n + 1)) : ℂ)⁻¹, avg_comm (Fintype.card (J n) : ℂ)⁻¹, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    exact (hL ((L ⟨n + 1, some g⟩).comp (T : XX a b →ₗ[ℂ] XX a b)) g).symm
  have e2 : ∀ g γ, fn (Φ g : E P) γ =
      (Fintype.card (J (n + 1)) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (a (n + 1) j g) * ev a b (n + 1) j γ
      - (Fintype.card (J n) : ℂ)⁻¹ * ∑ j, (starRingEnd ℂ) (b n j g) * ev a b n j γ := by
    intro g γ
    refine (hL (L γ) g).trans ?_
    have h1 : ∀ m j, L γ (ee m j) = ev a b m j γ := fun m j => congrFun (hee m j) γ
    simp only [h1]
  have e3 : ∀ g l o, l ≠ n → l ≠ n + 1 → l ≠ n + 2 → fn (Φ g : E P) ⟨l, o⟩ = 0 := by
    intro g l o h1 h2 h3
    rw [e2]
    simp only [ev_off a b h1 h2, ev_off a b h2 h3, mul_zero, Finset.sum_const_zero, sub_zero]
  have e4 : ∀ g γ, ‖fn (Φ g : E P) γ‖ ≤ δ n := by
    rintro g ⟨l, _ | h⟩
    · rw [e2]
      simp only [ev_none, mul_zero, Finset.sum_const_zero, sub_zero, norm_zero]
      exact D.h0 n
    · by_cases h1 : l = n
      · subst h1
        rw [e2]
        simp only [ev_a, ev_off a b (show l ≠ l + 1 by omega) (show l ≠ l + 1 + 1 by omega), mul_zero,
          Finset.sum_const_zero, zero_sub, norm_neg]
        exact D.s2 l g h
      · by_cases h2 : l = n + 1
        · subst h2
          rw [e2]
          simp only [ev_a, ev_b]
          exact D.s1 n g h
        · by_cases h3 : l = n + 2
          · subst h3
            rw [e2]
            simp only [ev_off a b h1 h2, mul_zero, Finset.sum_const_zero, sub_zero]
            simp only [show n + 2 = n + 1 + 1 from rfl, ev_b]
            exact D.s3 n g h
          · rw [e3 g l _ h1 h2 h3, norm_zero]
            exact D.h0 n
  have e5 : ∀ g, ‖Φ g‖ ≤ 3 * δ n := by
    intro g
    have h1 : Blk P n (n + 2) (fn (Φ g : E P)) := by
      rintro ⟨l, o⟩ h
      by_contra h'
      exact h (e3 g l o (by rintro rfl; exact h' ⟨le_rfl, Nat.le_add_right _ _⟩)
        (by rintro rfl; exact h' ⟨Nat.le_add_right _ _, Nat.le_succ _⟩)
        (by rintro rfl; exact h' ⟨Nat.le_add_right _ _, le_rfl⟩))
    have h2 := (block_bound (by omega) h1 (e4 g)).1
    refine E_norm_le (Φ g : E P) (by have := D.h0 n; positivity) fun w f hf => (h2 w f hf).trans (le_of_eq ?_)
    push_cast; ring
  rw [e1]
  refine avg_le fun g => ?_
  calc ‖L ⟨n + 1, some g⟩ (T (Φ g))‖ ≤ ‖T (Φ g)‖ := coord_le (T (Φ g) : E P) _
    _ ≤ ‖T‖ * ‖Φ g‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (3 * δ n) := by gcongr; exact e5 g
    _ = _ := by ring

theorem beta_tail (D : Dav a b δ) {ee : ∀ n, J n → XX a b} (hee : ∀ n j, fn (ee n j : E P) = ev a b n j) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ T n m, n ≤ m → ‖beta ee m T - beta ee n T‖ ≤ r n * ‖T‖ := by
  refine ⟨fun n => 3 * ∑' k, δ (k + n), ?_, fun T n m hnm => ?_⟩
  · simpa using (tendsto_sum_nat_add δ).const_mul 3
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have h1 : ‖beta ee (n + k) T - beta ee n T‖ ≤ 3 * (∑ i ∈ Finset.range k, δ (i + n)) * ‖T‖ := by
      clear hnm
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have h2 := beta_step D hee (n + k) T
        have h3 := norm_add_le (beta ee (n + k + 1) T - beta ee (n + k) T) (beta ee (n + k) T - beta ee n T)
        rw [sub_add_sub_cancel] at h3
        rw [add_comm n k] at h2 h3 ih
        rw [show n + (k + 1) = k + n + 1 by ring]
        linarith
    refine h1.trans ?_
    have h4 := ((summable_nat_add_iff n).2 D.hs).sum_le_tsum (Finset.range k) (fun i _ => D.h0 (i + n))
    change _ ≤ 3 * (∑' k, δ (k + n)) * ‖T‖
    gcongr

theorem beta_small (D : Dav a b δ) {ee : ∀ n, J n → XX a b} (hee : ∀ n j, fn (ee n j : E P) = ev a b n j) {r : ℕ → ℝ}
    (hr : ∀ T n m, n ≤ m → ‖beta ee m T - beta ee n T‖ ≤ r n * ‖T‖) (T : XX a b →L[ℂ] XX a b)
    (Y : Submodule ℂ (XX a b)) (hY : ¬ FiniteDimensional ℂ Y) (hT : ∀ y ∈ Y, T y = 0) (n : ℕ) :
    ‖beta ee n T‖ ≤ r n * ‖T‖ := by
  refine le_of_forall_pos_le_add fun c hc => ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ∀ q, ∃ j : J (n + q), ∃ g : P (n + q + 1), c ≤ ‖fn (T (ee (n + q) j) : E P) ⟨n + q + 1, some g⟩‖ := by
    intro q
    by_contra hcon
    push Not at hcon
    have h2 : ‖beta ee (n + q) T‖ ≤ c := avg_le fun j => avg_le fun g => by
      rw [norm_mul, RCLike.norm_conj, D.hb, one_mul]; exact (hcon j g).le
    have h3 := hr T n (n + q) (Nat.le_add_right _ _)
    have h4 := norm_sub_norm_le (beta ee n T) (beta ee (n + q) T)
    rw [norm_sub_rev] at h4
    linarith
  choose jj gg hg using h1
  refine key_false (XX a b) (Y.map (XX a b).subtype) (Submodule.map_subtype_le _ _) ?_ ((XX a b).subtypeL ∘L T) ?_
    (fun q => ee (n + q) (jj q)) (fun q => n + q) (fun x y h => Nat.add_lt_add_left h n)
    (fun q => ⟨n + q + 1, some (gg q)⟩) ?_ ?_ ?_ (fun q => Or.inr rfl) ?_ c hc hg
  · intro h
    exact hY (((XX a b).equivSubtypeMap Y).symm.finiteDimensional)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    change ((T y : XX a b) : E P) = 0
    rw [hT y hy]; rfl
  · intro q
    simp only [hee]; exact ev_blk a b _ _
  · intro q γ
    simp only [hee]; exact ev_le D _ _ _
  · intro q l'
    simp only [hee]; rfl
  · intro q
    simp only [hee, ev_b]; exact D.hb _ _ _

theorem XX_cauchy (D : Dav a b δ) (S : ℕ → XX a b →L[ℂ] XX a b) (C : ℝ) (hC : ∀ n, ‖S n‖ ≤ C)
    (hS : ∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) (x : XX a b) : CauchySeq (fun n => S n x) := by
  by_contra hx
  have hC0 : 0 ≤ C := (norm_nonneg (S 0)).trans (hC 0)
  obtain ⟨ee, hee⟩ := exists_ee D
  obtain ⟨r, hr0, hr⟩ := beta_tail D hee
  have hSx : ∀ n (y : XX a b), ‖S n y‖ ≤ C * ‖y‖ := fun n y => (S n).le_of_opNorm_le (hC n) y
  -- the traces of all S n are uniformly small
  have h1 : ∀ n m, ‖beta ee m (S n)‖ ≤ r m * ‖S n‖ := by
    intro n m
    refine beta_small D hee hr (S n) (LinearMap.range ((1 - S (n + 1) : XX a b →L[ℂ] XX a b) : XX a b →ₗ[ℂ] XX a b))
      (fun h => hx (cauchy_of_const S (const_of_cofin S hS _ h) x)) ?_ m
    rintro _ ⟨y, rfl⟩
    have h2 : S n (S (n + 1) y) = S n y := DFunLike.congr_fun (hS n (n + 1) (Nat.lt_succ_self n)).1 y
    change S n (y - S (n + 1) y) = 0
    rw [map_sub, h2, sub_self]
  -- the limit operator
  have h3 : ∀ γ : Gam P, ∃ l : XX a b →L[ℂ] ℂ, ∀ y, Tendsto (fun n => fn (S n y : E P) γ) (hyperfilter ℕ : Filter ℕ) (𝓝 (l y)) :=
    fun γ => ulim (V := XX a b) (fun n => (((LinearMap.proj γ : (Gam P → ℂ) →ₗ[ℂ] ℂ).comp fn).comp (XX a b).subtype).comp
      (S n : XX a b →ₗ[ℂ] XX a b)) C (fun n y => (coord_le (S n y : E P) γ).trans (hSx n y))
  choose l hl using h3
  have h4 : ∀ y : XX a b, ∃ z : XX a b, (∀ γ, fn (z : E P) γ = l γ y) ∧ ‖z‖ ≤ C * ‖y‖ := by
    intro y
    obtain ⟨z, hz, hz1⟩ := E_limit (hyperfilter ℕ : Filter ℕ) (fun n => (S n y : E P)) (by positivity : 0 ≤ C * ‖y‖)
      (fun n => hSx n y) (fun γ => l γ y) (fun γ => hl γ y)
    refine ⟨⟨z, fun n j => ?_⟩, fun γ => congrFun hz γ, hz1⟩
    rw [hz]
    refine tendsto_nhds_unique (Ab_lim b (fun γ => hl γ y) n j) ((Aa_lim a (fun γ => hl γ y) n j).congr fun k => ?_)
    exact ((S k y).2 n j).symm
  choose q hq hq1 using h4
  let Q : XX a b →L[ℂ] XX a b := LinearMap.mkContinuous
    { toFun := q
      map_add' := fun x y => Subtype.ext (fn_inj (funext fun γ => by
        rw [Submodule.coe_add, map_add, Pi.add_apply, hq, hq, hq, map_add]))
      map_smul' := fun c x => Subtype.ext (fn_inj (funext fun γ => by
        rw [RingHom.id_apply, Submodule.coe_smul, map_smul, Pi.smul_apply, hq, hq, map_smul])) } C hq1
  have hQ : ∀ y γ, fn (Q y : E P) γ = l γ y := hq
  have h5 : ∀ m, ‖beta ee m Q‖ ≤ |r m| * C := by
    intro m
    have h6 : Tendsto (fun n => beta ee m (S n)) (hyperfilter ℕ : Filter ℕ) (𝓝 (beta ee m Q)) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => Ab_lim b (fun γ => ?_) m j)
      rw [hQ]; exact hl γ _
    refine le_of_tendsto h6.norm (Eventually.of_forall fun n => (h1 n m).trans ?_)
    calc r m * ‖S n‖ ≤ |r m| * ‖S n‖ := by gcongr; exact le_abs_self _
      _ ≤ |r m| * C := by gcongr; exact hC n
  have h7 : ∀ m, ‖beta ee m (1 - Q)‖ ≤ r m * ‖1 - Q‖ := by
    refine beta_small D hee hr (1 - Q) (LinearMap.ker ((1 - Q : XX a b →L[ℂ] XX a b) : XX a b →ₗ[ℂ] XX a b)) ?_
      (fun y hy => hy)
    intro hfin
    refine hx (cauchy_of_const S (const_of_fin S hS
      (LinearMap.ker ((1 - Q : XX a b →L[ℂ] XX a b) : XX a b →ₗ[ℂ] XX a b)) ?_) x)
    rintro n _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    change S n y - Q (S n y) = 0
    rw [sub_eq_zero]
    refine Subtype.ext (fn_inj (funext fun γ => ?_))
    rw [hQ]
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hl γ (S n y))
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop n)] with m hm
    have h8 : S m (S n y) = S n y := DFunLike.congr_fun (hS n m hm).2 y
    rw [h8]
  have h9 : ∀ m, 1 ≤ |r m| * (‖1 - Q‖ + C) := by
    intro m
    have h10 : beta ee m (1 - Q) + beta ee m Q = 1 := by
      rw [← beta_sub, sub_add_cancel, beta_one D hee]
    have h11 := norm_add_le (beta ee m (1 - Q)) (beta ee m Q)
    rw [h10, norm_one] at h11
    have h12 : r m * ‖1 - Q‖ ≤ |r m| * ‖1 - Q‖ := by gcongr; exact le_abs_self _
    have := h5 m
    have := h7 m
    linarith
  have h13 : Tendsto (fun m => |r m| * (‖1 - Q‖ + C)) atTop (𝓝 0) := by
    simpa using (hr0.abs).mul_const (‖1 - Q‖ + C)
  exact absurd (ge_of_tendsto' h13 h9) (by norm_num)

end Good

theorem exists_good_space : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) ∧
    ∀ (S : ℕ → X →L[ℂ] X) (C : ℝ), (∀ n, ‖S n‖ ≤ C) →
      (∀ n m, n < m → S n * S m = S n ∧ S m * S n = S n) → ∀ x, CauchySeq (fun n => S n x) := by
  obtain ⟨P, iF, iN, J, jF, jN, a, b, δ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := davie_exists
  have hcl := XX_closed a b
  exact ⟨XX a b, inferInstance, inferInstance, hcl.completeSpace_coe, XX_not_refl a b,
    fun S C hC hS x => XX_cauchy (δ := δ) ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ S C hC hS x⟩

end TS

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_08633.main :=
  TB.main_of_good TS.exists_good_space
