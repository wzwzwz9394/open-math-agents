import OMAStatements.S_mo_439915

section
open OMA.S_mo_439915 MeasureTheory ProbabilityTheory
open scoped Topology

lemma stein1 (g g' : ℝ → ℝ) (M : ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (hg'c : Continuous g')
    (hb : ∀ x, |g x| ≤ M) (hb' : ∀ x, |g' x| ≤ M) :
    ∫ x, x * g x ∂gaussianReal 0 1 = ∫ x, g' x ∂gaussianReal 0 1 := by
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  set P := gaussianPDFReal 0 1 with hP
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hPd : ∀ x, HasDerivAt P (-(x * P x)) x := by
    intro x
    have e : P = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) := by
      funext y; simp [hP, gaussianPDFReal]
    rw [e]
    refine ((((hasDerivAt_pow 2 x).neg).div_const 2).exp.const_mul
      (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_
    simp only [Pi.neg_apply]; push_cast; ring_nf
  have hxP : Integrable (fun x => x * P x) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [hP, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]; ring
  have bd : ∀ (q w : ℝ → ℝ), Continuous q → (∀ x, |q x| ≤ M) → Integrable w →
      Integrable (fun x => w x * q x) := fun q w hq hqb hw =>
    hw.mul_bdd (c := M) hq.aestronglyMeasurable (.of_forall hqb)
  have hPi : Integrable P := integrable_gaussianPDFReal 0 1
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hPd x) (fun x _ => hg x)
    (bd g' P hg'c hb' hPi) (bd g _ hgc hb hxP.neg) (bd g P hgc hb hPi), ← integral_neg]
  congr 1; ext x; ring

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (γ ι) := by
  unfold γ; infer_instance

lemma mp_update (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun q : ℝ × (ι → ℝ) => Function.update q.2 i q.1)
      ((gaussianReal 0 1).prod (γ ι)) (γ ι) := by
  have hm : Measurable (fun q : ℝ × (ι → ℝ) => Function.update q.2 i q.1) :=
    measurable_update'.comp measurable_swap
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hpre : (fun q : ℝ × (ι → ℝ) => Function.update q.2 i q.1) ⁻¹' (Set.univ.pi s)
      = s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext ⟨x, ξ⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨by simpa using h i, fun j => ?_⟩, fun h j => ?_⟩ <;> by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using h j
    · simp [hj, h.1]
    · simpa [hj] using h.2 j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, γ, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun j => gaussianReal 0 1 (s j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun j => gaussianReal 0 1 (Function.update s i Set.univ j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

theorem OMA.solution : type_of% @OMA.S_mo_439915.main := by
  intro ι E _ _ _ e f M c c' t0 hf hpos hb hc hc' hmode φ
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0).1
  set χ : (ι → ℝ) → (ι → ℝ) → E := fun s ξ => ∑ i, (s i * ξ i) • e i with hχ
  have hχc : ∀ s, Continuous (χ s) := fun s => by simp only [hχ]; fun_prop
  have int_bd : ∀ (F : (ι → ℝ) → ℝ) (C : ℝ), Continuous F → (∀ ξ, |F ξ| ≤ C) →
      Integrable F (γ ι) := fun F C hF hC => .of_bound hF.aestronglyMeasurable C (.of_forall hC)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfdc : Continuous (fderiv ℝ f) := hfd.continuous
  -- the three functions
  set f1 : E → E → ℝ := fun v y => fderiv ℝ f y v with hf1def
  set f2 : E → E → ℝ := fun v y => fderiv ℝ (fderiv ℝ f) y v v with hf2def
  have hf1c : ∀ v, Continuous (f1 v) := fun v => hfdc.clm_apply continuous_const
  have hf2cc : ∀ v, Continuous (f2 v) := fun v =>
    ((hfd.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const
  have hf1b : ∀ v y, |f1 v y| ≤ M * ‖v‖ := fun v y => (fderiv ℝ f y).le_of_opNorm_le (hb y).2.1 v
  have hf2b : ∀ v y, |f2 v y| ≤ M * ‖v‖ * ‖v‖ := fun v y =>
    (fderiv ℝ (fderiv ℝ f) y).le_of_opNorm₂_le_of_le (hb y).2.2 le_rfl le_rfl
  have hline : ∀ (v y : E) (s : ℝ), HasDerivAt (fun s : ℝ => y + s • v) v s := fun v y s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have hd1 : ∀ v y (s : ℝ), HasDerivAt (fun s : ℝ => f (y + s • v)) (f1 v (y + s • v)) s :=
    fun v y s => (hf1 _).hasFDerivAt.comp_hasDerivAt s (hline v y s)
  have hd2 : ∀ v y (s : ℝ), HasDerivAt (fun s : ℝ => f1 v (y + s • v)) (f2 v (y + s • v)) s :=
    fun v y s => by
      have h :=
        ((hfd.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hline v y s)).clm_apply (hasDerivAt_const s v)
      simp only [map_zero, add_zero] at h
      exact h
  set s0 : ι → ℝ := fun i => Real.sqrt (c t0 i) with hs0
  set z : E → ℝ := fun y => ∫ ξ, f (y + χ s0 ξ) ∂γ ι with hz
  set z1 : E → E → ℝ := fun v y => ∫ ξ, f1 v (y + χ s0 ξ) ∂γ ι with hz1
  set z2 : E → E → ℝ := fun v y => ∫ ξ, f2 v (y + χ s0 ξ) ∂γ ι with hz2
  have hZ : Z e f c t0 = z := rfl
  -- spatial derivatives
  have spatial : ∀ (F F' : E → ℝ) (C C' : ℝ) (v : E), Continuous F → Continuous F' →
      (∀ y, |F y| ≤ C) → (∀ y, |F' y| ≤ C') →
      (∀ y (s : ℝ), HasDerivAt (fun s : ℝ => F (y + s • v)) (F' (y + s • v)) s) → ∀ y,
      HasDerivAt (fun s : ℝ => ∫ ξ, F (y + s • v + χ s0 ξ) ∂γ ι)
        (∫ ξ, F' (y + χ s0 ξ) ∂γ ι) 0 := by
    intro F F' C C' v hF hF' hC hC' hD y
    have cont : ∀ (H : E → ℝ), Continuous H → ∀ s : ℝ,
        Continuous (fun ξ => H (y + s • v + χ s0 ξ)) := fun H hH s =>
      hH.comp (continuous_const.add (hχc s0))
    simpa using (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ ι)
      (F := fun (s : ℝ) ξ => F (y + s • v + χ s0 ξ))
      (F' := fun (s : ℝ) ξ => F' (y + s • v + χ s0 ξ))
      (bound := fun _ => C') Filter.univ_mem
      (.of_forall fun s => (cont F hF s).aestronglyMeasurable)
      (int_bd _ C (cont F hF 0) fun _ => hC _)
      (cont F' hF' 0).aestronglyMeasurable
      (.of_forall fun ξ s _ => hC' _)
      (integrable_const _)
      (.of_forall fun ξ s _ => by
        simpa only [add_right_comm y (χ s0 ξ)] using hD (y + χ s0 ξ) s)).2
  have hzline : ∀ v y, HasDerivAt (fun s : ℝ => z (y + s • v)) (z1 v y) 0 := fun v y =>
    spatial _ _ _ _ _ hf.continuous (hf1c v) (fun y => (hb y).1) (hf1b v) (hd1 v) y
  have Dz1 : ∀ v y, HasDerivAt (fun s : ℝ => z1 v (y + s • v)) (z2 v y) 0 := fun v y =>
    spatial _ _ _ _ _ (hf1c v) (hf2cc v) (hf1b v) (hf2b v) (hd2 v) y
  have DDz : ∀ v y, D v (D v z) y = z2 v y := fun v y => by
    rw [show D v z = z1 v from funext fun y => (hzline v y).deriv]
    exact (Dz1 v y).deriv
  have hξ : ∀ i, Integrable (fun ξ : ι → ℝ => ξ i) (γ ι) := fun i =>
    integrable_eval IsGaussian.integrable_id
  have hint : ∀ i, Integrable (fun ξ => ξ i * f1 (e i) (φ + χ s0 ξ)) (γ ι) := fun i =>
    (hξ i).mul_bdd (c := M * ‖e i‖)
      ((hf1c (e i)).comp (continuous_const.add (hχc s0))).aestronglyMeasurable
      (.of_forall fun ξ => hf1b _ _)
  -- Stein identity
  have stein : ∀ i, ∫ ξ, ξ i * f1 (e i) (φ + χ s0 ξ) ∂γ ι = s0 i * z2 (e i) φ := by
    intro i
    have hmp := mp_update ι i
    have split : ∀ F : (ι → ℝ) → ℝ, Integrable F (γ ι) →
        ∫ ξ, F ξ ∂γ ι = ∫ ξ, (∫ x, F (Function.update ξ i x) ∂gaussianReal 0 1) ∂γ ι := by
      intro F hF
      have h1 : ∫ ξ, F ξ ∂γ ι
          = ∫ q, F (Function.update q.2 i q.1) ∂(gaussianReal 0 1).prod (γ ι) := by
        conv_lhs => rw [← hmp.map_eq]
        rw [integral_map hmp.measurable.aemeasurable]
        rw [hmp.map_eq]; exact hF.aestronglyMeasurable
      exact h1.trans (integral_prod_symm _ ((hmp.integrable_comp hF.aestronglyMeasurable).2 hF))
    have hχu : ∀ (ξ : ι → ℝ) (x : ℝ),
        χ s0 (Function.update ξ i x) = χ s0 (Function.update ξ i 0) + (s0 i * x) • e i := by
      intro ξ x
      simp only [hχ]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [Function.update_self, mul_zero, zero_smul, add_zero]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    have hint2 : Integrable (fun ξ => s0 i * f2 (e i) (φ + χ s0 ξ)) (γ ι) :=
      (int_bd _ (M * ‖e i‖ * ‖e i‖) ((hf2cc (e i)).comp (continuous_const.add (hχc s0)))
        fun _ => hf2b _ _).const_mul _
    rw [split _ (hint i)]
    have e2 : s0 i * z2 (e i) φ = ∫ ξ, s0 i * f2 (e i) (φ + χ s0 ξ) ∂γ ι := by
      rw [integral_const_mul]
    rw [e2, split _ hint2]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    set a : E := φ + χ s0 (Function.update ξ i 0) with ha
    have hA : ∀ x, φ + χ s0 (Function.update ξ i x) = a + (s0 i * x) • e i := fun x => by
      rw [hχu ξ x, ha, add_assoc]
    simp only [Function.update_self, hA]
    refine stein1 _ _ (M * ‖e i‖ + |s0 i| * (M * ‖e i‖ * ‖e i‖))
      (fun x => ?_) ?_ (fun x => ?_) (fun x => ?_)
    · exact ((hd2 (e i) a (s0 i * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (s0 i))).congr_deriv (mul_comm _ _)
    · exact continuous_const.mul ((hf2cc (e i)).comp (by fun_prop))
    · exact (hf1b _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (hf2b _ _) (abs_nonneg _)).trans (le_add_of_nonneg_left ?_)
      positivity
  -- derivative of the square roots
  have roots : ∀ i, ∃ (σ : ℝ → ℝ) (B : ℝ), (∀ᶠ t in 𝓝 t0,
      HasDerivAt (fun s => Real.sqrt (c s i)) (σ t) t ∧ |σ t| ≤ B) ∧
      σ t0 * s0 i = c' t0 i / 2 := by
    intro i
    rcases hmode i with hp | hzero
    · set σ : ℝ → ℝ := fun t => c' t i / (2 * Real.sqrt (c t i)) with hσ
      have hci : ContinuousAt (fun t => c t i) t0 := (hc i).self_of_nhds.continuousAt
      have hs : 0 < Real.sqrt (c t0 i) := Real.sqrt_pos.2 hp
      have hσc : ContinuousAt σ t0 :=
        (hc' i).div (continuousAt_const.mul hci.sqrt) (mul_ne_zero two_ne_zero hs.ne')
      refine ⟨σ, |σ t0| + 1, ?_, ?_⟩
      · filter_upwards [hc i, hci.eventually_const_lt hp,
          hσc.abs.eventually_lt_const (lt_add_one _)] with t a b d
        exact ⟨a.sqrt b.ne', d.le⟩
      · simp only [hσ, hs0]
        field_simp
    · refine ⟨fun _ => 0, 0, ?_, ?_⟩
      · filter_upwards [hzero.eventually_nhds] with t ht
        exact ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (ht.mono fun s hs => by simp [hs]),
          by simp⟩
      · rw [(hc i).self_of_nhds.unique ((hasDerivAt_const t0 (0 : ℝ)).congr_of_eventuallyEq hzero)]
        simp
  choose σ B hσ hσ0 using roots
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.eventually_all.2 hσ)
  have hzt : HasDerivAt (fun t => Z e f c t φ) ((1 / 2) * ∑ i, c' t0 i * z2 (e i) φ) t0 := by
    set χ' : ℝ → (ι → ℝ) → E := fun t ξ => ∑ i, (σ i t * ξ i) • e i with hχ'
    set Fp : ℝ → (ι → ℝ) → ℝ := fun t ξ =>
      fderiv ℝ f (φ + χ (fun i => Real.sqrt (c t i)) ξ) (χ' t ξ) with hFp
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ ι)
      (F := fun t ξ => f (φ + χ (fun i => Real.sqrt (c t i)) ξ)) (F' := Fp) (x₀ := t0)
      (Metric.ball_mem_nhds _ hδ)
      (.of_forall fun t => (hf.continuous.comp (continuous_const.add (hχc _))).aestronglyMeasurable)
      (int_bd _ M (hf.continuous.comp (continuous_const.add (hχc _))) fun _ => (hb _).1)
      ((hfdc.comp (continuous_const.add (hχc _))).clm_apply (hχc (σ · t0))).aestronglyMeasurable
      (.of_forall fun ξ t ht => by
        refine (fderiv ℝ f _).le_of_opNorm_le_of_le (hb _).2.1
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        gcongr
        exact (hball t ht i).2)
      ((integrable_finsetSum Finset.univ fun i _ =>
        ((hξ i).abs.const_mul (B i)).mul_const ‖e i‖).const_mul M)
      (.of_forall fun ξ t ht => (hf1 _).hasFDerivAt.comp_hasDerivAt t
        ((HasDerivAt.fun_sum fun i _ =>
          ((hball t ht i).1.mul_const (ξ i)).smul_const (e i)).const_add φ))).2.congr_deriv ?_
    have e1 : ∀ ξ, Fp t0 ξ = ∑ i, σ i t0 * (ξ i * f1 (e i) (φ + χ s0 ξ)) := fun ξ => by
      simp only [hFp, hχ', map_sum, map_smul, smul_eq_mul, hf1def, hs0, mul_assoc]
    rw [integral_congr_ae (ae_of_all _ e1),
      integral_finsetSum _ fun i _ => (hint i).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, stein i, ← mul_assoc, hσ0 i]
    ring
  refine ⟨by simpa only [hZ, DDz] using hzt, ?_⟩
  have zpos : ∀ y, 0 < z y := fun y => by
    refine (integral_pos_iff_support_of_nonneg (fun ξ => (hpos _).le)
      (int_bd (fun ξ => f (y + χ s0 ξ)) M (hf.continuous.comp (continuous_const.add (hχc s0)))
        fun _ => (hb _).1)).2 ?_
    simp [Function.support, (hpos _).ne']
  have DG : ∀ v y, D v (G e f c t0) y = z1 v y / z y := fun v y => by
    have h := (hzline v y).log (zpos _).ne'
    simp only [zero_smul, add_zero] at h
    exact h.deriv
  have DDG : ∀ v y, D v (D v (G e f c t0)) y = (z2 v y * z y - z1 v y * z1 v y) / z y ^ 2 :=
    fun v y => by
      rw [show D v (G e f c t0) = fun y => z1 v y / z y from funext (DG v)]
      have h := (Dz1 v y).div (hzline v y) (by simpa using (zpos y).ne')
      simp only [zero_smul, add_zero] at h
      exact h.deriv
  refine (hzt.log (zpos φ).ne').congr_deriv ?_
  have hz0 := (zpos φ).ne'
  rw [hZ, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DDG, DG]
  field_simp
  ring

end
