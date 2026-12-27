import OMAStatements.S_mo_510794
-- Earlier partial proof by: gpt-6.3-astra
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8fdeed13c18ff8917a8e133814a844100a15e721/proofs/mo-510794.R1.H3.lean (via LTS Wiki)

-- Credit: @waleed91919

/-
Proof of OMA.R_mo_510794_R1.H3: Heinz vertical flux inequality `H * r ≤ 1` for an immersed
constant mean curvature `H` disk spanning a horizontal circle of radius `r`.

Method:
1. Signed mean curvature is continuous on connected `D2` with constant absolute value `H > 0`,
   hence constant (`+H` or `-H`).
2. Pointwise Laplace-Beltrami identity in arbitrary coordinates:
   `∂_0 P + ∂_1 Q = 2 * h_signed * (cross3 u0 u1)_2` where
   `P = (G * u0_2 - F * u1_2) / √(EG - F²)` and `Q = (E * u1_2 - F * u0_2) / √(EG - F²)`.
3. Polar Green's lemma on `[0, 1] × [0, 2π]` via 1D FTC and Fubini applied to `(P, Q)` and
   to `P2 = (u_0 * u1_1 - u_1 * u1_0) / 2`, `Q2 = (u_1 * u0_0 - u_0 * u0_1) / 2`.
4. On `S1`, `c(θ) = u(cos θ, sin θ)` stays on the circle `{q_2 = z, q_0² + q_1² = r²}` with
   `c'(θ) ≠ 0`, giving `|P cos θ + Q sin θ| ≤ ‖c'(θ)‖` and `|c_0 c'_1 - c_1 c'_0| = r * ‖c'(θ)‖ > 0`
   of constant sign, hence `H * r * ∫ ‖c'‖ ≤ ∫ ‖c'‖` and `H * r ≤ 1`.
-/

namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
noncomputable def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
noncomputable def e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
noncomputable def pdS (j : Fin 2) (f : E2 -> ℝ) (p : E2) : ℝ :=
 fderiv ℝ f p (EuclideanSpace.single j 1)
noncomputable def polar (r θ : ℝ) : E2 :=
 (r * Real.cos θ) • e0 + (r * Real.sin θ) • e1
lemma e0_apply_zero : e0 0 = 1 := by simp [e0]
lemma e0_apply_one : e0 1 = 0 := by simp [e0]
lemma e1_apply_zero : e1 0 = 0 := by simp [e1]
lemma e1_apply_one : e1 1 = 1 := by simp [e1]
lemma polar_apply_zero (r θ : ℝ) : polar r θ 0 = r * Real.cos θ := by
 simp [polar, e0_apply_zero, e1_apply_zero]
lemma polar_apply_one (r θ : ℝ) : polar r θ 1 = r * Real.sin θ := by
 simp [polar, e0_apply_one, e1_apply_one]
lemma norm_polar_sq (r θ : ℝ) : ‖polar r θ‖ ^ 2 = r ^ 2 := by
 rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, polar_apply_zero, polar_apply_one]
 have h := Real.cos_sq_add_sin_sq θ
 nlinarith
lemma pol_D2 {r : ℝ} (hr0 : 0 <= r) (hr1 : r <= 1) (θ : ℝ) : polar r θ ∈ D2 := by
 rw [D2, Metric.mem_closedBall, dist_zero_right]
 have hsq : ‖polar r θ‖ ^ 2 <= 1 ^ 2 := by
  rw [norm_polar_sq]
  nlinarith
 nlinarith [norm_nonneg (polar r θ)]
lemma pol1_S1 (θ : ℝ) : polar 1 θ ∈ S1 := by
 rw [S1, Metric.mem_sphere, dist_zero_right]
 have hsq : ‖polar 1 θ‖ ^ 2 = 1 ^ 2 := by
  rw [norm_polar_sq]
 nlinarith [norm_nonneg (polar 1 θ)]
lemma polar_periodic (r : ℝ) : polar r (2 * π) = polar r 0 := by
 ext i
 fin_cases i
 ·simp [polar_apply_zero]
 ·simp [polar_apply_one]
lemma cont_pol : Continuous (fun p : ℝ × ℝ => polar p.1 p.2) := by
 unfold polar
 fun_prop
lemma hasDerivAt_polar_r (r θ : ℝ) :
  HasDerivAt (fun t => polar t θ) (Real.cos θ • e0 + Real.sin θ • e1) r := by
 have h0 : HasDerivAt (fun t : ℝ => (t * Real.cos θ) • e0) (Real.cos θ • e0) r := by
  simpa using ((hasDerivAt_id r).mul_const (Real.cos θ)).smul_const e0
 have h1 : HasDerivAt (fun t : ℝ => (t * Real.sin θ) • e1) (Real.sin θ • e1) r := by
  simpa using ((hasDerivAt_id r).mul_const (Real.sin θ)).smul_const e1
 exact h0.add h1
lemma hasDerivAt_polar_theta (r θ : ℝ) :
  HasDerivAt (fun t => polar r t) ((-(r * Real.sin θ)) • e0 + (r * Real.cos θ) • e1) θ := by
 have h0 : HasDerivAt (fun t : ℝ => (r * Real.cos t) • e0) ((-(r * Real.sin θ)) • e0) θ := by
  have hc : HasDerivAt (fun t : ℝ => r * Real.cos t) (-(r * Real.sin θ)) θ := by
   simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
  exact hc.smul_const e0
 have h1 : HasDerivAt (fun t : ℝ => (r * Real.sin t) • e1) ((r * Real.cos θ) • e1) θ := by
  have hs : HasDerivAt (fun t : ℝ => r * Real.sin t) (r * Real.cos θ) θ :=
   (Real.hasDerivAt_sin θ).const_mul r
  exact hs.smul_const e1
 exact h0.add h1
lemma hasDerivAt_comp_polar_r {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E2 -> F} {r θ : ℝ} (hf : DifferentiableAt ℝ f (polar r θ)) :
  HasDerivAt (fun t => f (polar t θ))
   (Real.cos θ • fderiv ℝ f (polar r θ) e0 + Real.sin θ • fderiv ℝ f (polar r θ) e1) r := by
 have h := hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polar_r r θ)
 simpa [Function.comp_def, map_add, map_smul] using h
lemma hd_pol_th {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E2 -> F} {r θ : ℝ} (hf : DifferentiableAt ℝ f (polar r θ)) :
  HasDerivAt (fun t => f (polar r t))
   ((-(r * Real.sin θ)) • fderiv ℝ f (polar r θ) e0 +
    (r * Real.cos θ) • fderiv ℝ f (polar r θ) e1) θ := by
 have h := hf.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polar_theta r θ)
 simpa [Function.comp_def, map_add, map_smul] using h
lemma hasDerivAt_scalar_polar_r {f : E2 -> ℝ} {r θ : ℝ}
  (hf : DifferentiableAt ℝ f (polar r θ)) :
  HasDerivAt (fun t => f (polar t θ))
   (Real.cos θ * pdS 0 f (polar r θ) + Real.sin θ * pdS 1 f (polar r θ)) r := by
 simpa [pdS, e0, e1, smul_eq_mul] using hasDerivAt_comp_polar_r hf
lemma hasDerivAt_scalar_polar_theta {f : E2 -> ℝ} {r θ : ℝ}
  (hf : DifferentiableAt ℝ f (polar r θ)) :
  HasDerivAt (fun t => f (polar r t))
   (-(r * Real.sin θ) * pdS 0 f (polar r θ) +
    (r * Real.cos θ) * pdS 1 f (polar r θ)) θ := by
 simpa [pdS, e0, e1, smul_eq_mul] using hd_pol_th hf
lemma intervalIntegral_swap_continuous {F : ℝ -> ℝ -> ℝ} {a b c d : ℝ}
  (hab : a <= b) (hcd : c <= d)
  (hF : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc c d)) :
  (∫ r in a..b, ∫ θ in c..d, F r θ) = ∫ θ in c..d, ∫ r in a..b, F r θ := by
 simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
 have hint_Icc : IntegrableOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc c d)
   (volume.prod volume) :=
  hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
 have hint : Integrable (Function.uncurry F)
   ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
  rw [Measure.prod_restrict]
  exact hint_Icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
 exact MeasureTheory.integral_integral_swap hint
lemma polar_green {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U)
  {P Q : E2 -> ℝ} (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
  (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
    r * (pdS 0 P (polar r θ) + pdS 1 Q (polar r θ))) =
   ∫ θ in (0 : ℝ)..(2 * π),
    (P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ) := by
 have hP_diff : ∀ p ∈ D2, DifferentiableAt ℝ P p := fun p hp =>
  (hP.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hDU hp))
 have hQ_diff : ∀ p ∈ D2, DifferentiableAt ℝ Q p := fun p hp =>
  (hQ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hDU hp))
 have hP_cont : ContinuousOn P D2 := hP.continuousOn.mono hDU
 have hQ_cont : ContinuousOn Q D2 := hQ.continuousOn.mono hDU
 have hP0_cont : ContinuousOn (pdS 0 P) D2 := by
  have hfd : ContinuousOn (fderiv ℝ P) U := by
   have h1 := hP.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
   refine h1.congr fun p hp => ?_
   exact (fderivWithin_of_isOpen hU hp).symm
  exact ((ContinuousLinearMap.apply ℝ ℝ e0).continuous.comp_continuousOn hfd).mono hDU
 have hP1_cont : ContinuousOn (pdS 1 P) D2 := by
  have hfd : ContinuousOn (fderiv ℝ P) U := by
   have h1 := hP.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
   refine h1.congr fun p hp => ?_
   exact (fderivWithin_of_isOpen hU hp).symm
  exact ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.comp_continuousOn hfd).mono hDU
 have hQ0_cont : ContinuousOn (pdS 0 Q) D2 := by
  have hfd : ContinuousOn (fderiv ℝ Q) U := by
   have h1 := hQ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
   refine h1.congr fun p hp => ?_
   exact (fderivWithin_of_isOpen hU hp).symm
  exact ((ContinuousLinearMap.apply ℝ ℝ e0).continuous.comp_continuousOn hfd).mono hDU
 have hQ1_cont : ContinuousOn (pdS 1 Q) D2 := by
  have hfd : ContinuousOn (fderiv ℝ Q) U := by
   have h1 := hQ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
   refine h1.congr fun p hp => ?_
   exact (fderivWithin_of_isOpen hU hp).symm
  exact ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.comp_continuousOn hfd).mono hDU
 let f : ℝ -> ℝ -> ℝ := fun r θ => r * (P (polar r θ) * Real.cos θ + Q (polar r θ) * Real.sin θ)
 let g : ℝ -> ℝ -> ℝ := fun r θ => -P (polar r θ) * Real.sin θ + Q (polar r θ) * Real.cos θ
 let fr : ℝ -> ℝ -> ℝ := fun r θ =>
  (P (polar r θ) * Real.cos θ + Q (polar r θ) * Real.sin θ) +
  r * ((Real.cos θ * pdS 0 P (polar r θ) + Real.sin θ * pdS 1 P (polar r θ)) * Real.cos θ +
   (Real.cos θ * pdS 0 Q (polar r θ) + Real.sin θ * pdS 1 Q (polar r θ)) * Real.sin θ)
 let gθ : ℝ -> ℝ -> ℝ := fun r θ =>
  -(P (polar r θ) * Real.cos θ + Q (polar r θ) * Real.sin θ) +
  (-(-(r * Real.sin θ) * pdS 0 P (polar r θ) +
    (r * Real.cos θ) * pdS 1 P (polar r θ)) * Real.sin θ +
   (-(r * Real.sin θ) * pdS 0 Q (polar r θ) +
    (r * Real.cos θ) * pdS 1 Q (polar r θ)) * Real.cos θ)
 have hsum_eq : ∀ r θ : ℝ,
   fr r θ + gθ r θ = r * (pdS 0 P (polar r θ) + pdS 1 Q (polar r θ)) := by
  intro r θ
  dsimp only [fr, gθ]
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination
   r * (pdS 0 P (polar r θ) + pdS 1 Q (polar r θ)) * hcs
 let rect : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * π)
 have hmaps : MapsTo (fun p : ℝ × ℝ => polar p.1 p.2) rect D2 := by
  rintro ⟨r, θ⟩ ⟨⟨hr0, hr1⟩, _⟩
  exact pol_D2 hr0 hr1 θ
 have hfr_cont : ContinuousOn (Function.uncurry fr) rect := by
  have hp := hP_cont.comp cont_pol.continuousOn hmaps
  have hq := hQ_cont.comp cont_pol.continuousOn hmaps
  have hp0 := hP0_cont.comp cont_pol.continuousOn hmaps
  have hp1 := hP1_cont.comp cont_pol.continuousOn hmaps
  have hq0 := hQ0_cont.comp cont_pol.continuousOn hmaps
  have hq1 := hQ1_cont.comp cont_pol.continuousOn hmaps
  have hfst : ContinuousOn (fun p : ℝ × ℝ => p.1) rect := continuous_fst.continuousOn
  have hcos : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) rect :=
   (Real.continuous_cos.comp continuous_snd).continuousOn
  have hsin : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) rect :=
   (Real.continuous_sin.comp continuous_snd).continuousOn
  exact (hp.mul hcos |>.add (hq.mul hsin)).add
   (hfst.mul (((hcos.mul hp0).add (hsin.mul hp1)).mul hcos |>.add
    (((hcos.mul hq0).add (hsin.mul hq1)).mul hsin)))
 have hgθ_cont : ContinuousOn (Function.uncurry gθ) rect := by
  have hp := hP_cont.comp cont_pol.continuousOn hmaps
  have hq := hQ_cont.comp cont_pol.continuousOn hmaps
  have hp0 := hP0_cont.comp cont_pol.continuousOn hmaps
  have hp1 := hP1_cont.comp cont_pol.continuousOn hmaps
  have hq0 := hQ0_cont.comp cont_pol.continuousOn hmaps
  have hq1 := hQ1_cont.comp cont_pol.continuousOn hmaps
  have hfst : ContinuousOn (fun p : ℝ × ℝ => p.1) rect := continuous_fst.continuousOn
  have hcos : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) rect :=
   (Real.continuous_cos.comp continuous_snd).continuousOn
  have hsin : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) rect :=
   (Real.continuous_sin.comp continuous_snd).continuousOn
  exact ((hp.mul hcos).add (hq.mul hsin)).neg.add
   ((((hfst.mul hsin).neg.mul hp0).add ((hfst.mul hcos).mul hp1)).neg.mul hsin |>.add
    ((((hfst.mul hsin).neg.mul hq0).add ((hfst.mul hcos).mul hq1)).mul hcos))
 have hpi : (0 : ℝ) <= 2 * π := by positivity
 have hftc_r : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
   ∫ r in (0 : ℝ)..1, fr r θ = P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ := by
  intro θ hθ
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => f t θ) (fr r θ) r := by
   intro r hr
   rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) <= 1)] at hr
   have hmem : polar r θ ∈ D2 := pol_D2 hr.1 hr.2 θ
   have hdP := hasDerivAt_scalar_polar_r (hP_diff _ hmem)
   have hdQ := hasDerivAt_scalar_polar_r (hQ_diff _ hmem)
   have hcomb : HasDerivAt
     (fun t => P (polar t θ) * Real.cos θ + Q (polar t θ) * Real.sin θ) _ r :=
    (hdP.mul_const (Real.cos θ)).add (hdQ.mul_const (Real.sin θ))
   have hmul : HasDerivAt (fun t => f t θ) _ r := (hasDerivAt_id r).mul hcomb
   exact hmul.congr_deriv (by dsimp only [fr, id]; ring)
  have hint : IntervalIntegrable (fun r => fr r θ) volume 0 1 := by
   refine ContinuousOn.intervalIntegrable ?_
   rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) <= 1)]
   change ContinuousOn (Function.uncurry fr ∘ fun r : ℝ => (r, θ)) (Set.Icc (0 : ℝ) 1)
   exact hfr_cont.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun r hr => ⟨hr, hθ⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [f]
 have hftc_θ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
   ∫ θ in (0 : ℝ)..(2 * π), gθ r θ = 0 := by
  intro r hr
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt (fun t => g r t) (gθ r θ) θ := by
   intro θ _
   have hmem : polar r θ ∈ D2 := pol_D2 hr.1 hr.2 θ
   have hdP := hasDerivAt_scalar_polar_theta (hP_diff _ hmem)
   have hdQ := hasDerivAt_scalar_polar_theta (hQ_diff _ hmem)
   have h1 : HasDerivAt (fun t => -P (polar r t) * Real.sin t) _ θ :=
    (hdP.neg).mul (Real.hasDerivAt_sin θ)
   have h2 : HasDerivAt (fun t => Q (polar r t) * Real.cos t) _ θ :=
    hdQ.mul (Real.hasDerivAt_cos θ)
   have hadd : HasDerivAt (fun t => g r t) _ θ := h1.add h2
   exact hadd.congr_deriv (by simp only [Pi.neg_apply]; dsimp only [gθ]; ring)
  have hint : IntervalIntegrable (fun θ => gθ r θ) volume 0 (2 * π) := by
   refine ContinuousOn.intervalIntegrable ?_
   rw [Set.uIcc_of_le hpi]
   change ContinuousOn (Function.uncurry gθ ∘ fun θ : ℝ => (r, θ)) (Set.Icc (0 : ℝ) (2 * π))
   exact hgθ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun θ hθ => ⟨hr, hθ⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [g, polar_periodic]
 have hstep1 :
   (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
     r * (pdS 0 P (polar r θ) + pdS 1 Q (polar r θ))) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π), (fr r θ + gθ r θ) := by
  simp_rw [hsum_eq]
 rw [hstep1]
 have hstep2 :
   (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π), (fr r θ + gθ r θ)) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π), fr r θ := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) <= 1)] at hr
  have hif : IntervalIntegrable (fun θ => fr r θ) volume 0 (2 * π) := by
   refine ContinuousOn.intervalIntegrable ?_
   rw [Set.uIcc_of_le hpi]
   change ContinuousOn (Function.uncurry fr ∘ fun θ : ℝ => (r, θ)) (Set.Icc (0 : ℝ) (2 * π))
   exact hfr_cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun θ hθ => ⟨hr, hθ⟩)
  have hig : IntervalIntegrable (fun θ => gθ r θ) volume 0 (2 * π) := by
   refine ContinuousOn.intervalIntegrable ?_
   rw [Set.uIcc_of_le hpi]
   change ContinuousOn (Function.uncurry gθ ∘ fun θ : ℝ => (r, θ)) (Set.Icc (0 : ℝ) (2 * π))
   exact hgθ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun θ hθ => ⟨hr, hθ⟩)
  rw [intervalIntegral.integral_add hif hig, hftc_θ r hr, add_zero]
 rw [hstep2, intervalIntegral_swap_continuous (by norm_num) hpi hfr_cont]
 refine intervalIntegral.integral_congr fun θ hθ => ?_
 rw [Set.uIcc_of_le hpi] at hθ
 exact hftc_r θ hθ
lemma in3_eq (a b : E3) :
  inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
 rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
 simp [mul_comm]
lemma c3_a0 (a b : E3) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := by
 simp [cross3]
lemma c3_a1 (a b : E3) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := by
 simp [cross3]
lemma c3_a2 (a b : E3) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := by
 simp [cross3]
lemma det1_c3 (a b : E3) :
  inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2 = ‖cross3 a b‖ ^ 2 := by
 rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
  c3_a0, c3_a1, c3_a2,
  in3_eq, in3_eq, in3_eq]
 ring
lemma det1_pos_of_inj {u : E2 -> E3} {p : E2}
  (hinj : Function.Injective (fderiv ℝ u p)) :
  0 < inner ℝ (pderiv2 0 u p) (pderiv2 0 u p) *
    inner ℝ (pderiv2 1 u p) (pderiv2 1 u p) -
    (inner ℝ (pderiv2 0 u p) (pderiv2 1 u p)) ^ 2 := by
 rw [det1_c3]
 refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
 intro hcr
 set a := pderiv2 0 u p
 set b := pderiv2 1 u p
 have ha0 : a ≠ 0 := by
  intro h
  have : (e0 : E2) = 0 := hinj (by simpa [a, pderiv2, e0] using h)
  have h0 := congrArg (fun v : E2 => v 0) this
  simp [e0_apply_zero] at h0
 have hsq : inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2 = 0 := by
  rw [det1_c3, hcr, norm_zero, zero_pow two_ne_zero]
 have haa : 0 < inner ℝ a a := real_inner_self_pos.mpr ha0
 let c : ℝ := inner ℝ a b / inner ℝ a a
 have hcomb : b - c • a = 0 := by
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  have hba : inner ℝ b a = inner ℝ a b := real_inner_comm a b
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
   inner_smul_left, inner_smul_right]
  simp only [conj_trivial, hba]
  dsimp only [c]
  field_simp [haa.ne']
  nlinarith only [hsq]
 have hlin : fderiv ℝ u p (e1 - c • e0) = 0 := by
  rw [map_sub, map_smul]
  exact hcomb
 have hvec : e1 - c • e0 = 0 := hinj (by simpa using hlin)
 have h1 := congrArg (fun v : E2 => v 1) hvec
 simp [e0_apply_one, e1_apply_one] at h1
lemma lb_alg
  (a0 a1 a2 b0 b1 b2 x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℝ) :
  let E := a0 ^ 2 + a1 ^ 2 + a2 ^ 2
  let F := a0 * b0 + a1 * b1 + a2 * b2
  let G := b0 ^ 2 + b1 ^ 2 + b2 ^ 2
  let det1 := E * G - F ^ 2
  let cr0 := a1 * b2 - a2 * b1
  let cr1 := a2 * b0 - a0 * b2
  let cr2 := a0 * b1 - a1 * b0
  let E0 := 2 * (x0 * a0 + x1 * a1 + x2 * a2)
  let E1 := 2 * (y0 * a0 + y1 * a1 + y2 * a2)
  let F0 := (x0 * b0 + x1 * b1 + x2 * b2) + (a0 * y0 + a1 * y1 + a2 * y2)
  let F1 := (y0 * b0 + y1 * b1 + y2 * b2) + (a0 * z0 + a1 * z1 + a2 * z2)
  let G0 := 2 * (y0 * b0 + y1 * b1 + y2 * b2)
  let G1 := 2 * (z0 * b0 + z1 * b1 + z2 * b2)
  let D0 := E0 * G + E * G0 - 2 * F * F0
  let D1 := E1 * G + E * G1 - 2 * F * F1
  let num0 := 2 * det1 * (G0 * a2 + G * x2 - F0 * b2 - F * y2) - (G * a2 - F * b2) * D0
  let num1 := 2 * det1 * (E1 * b2 + E * z2 - F1 * a2 - F * y2) - (E * b2 - F * a2) * D1
  let L' := x0 * cr0 + x1 * cr1 + x2 * cr2
  let M' := y0 * cr0 + y1 * cr1 + y2 * cr2
  let N' := z0 * cr0 + z1 * cr1 + z2 * cr2
  num0 + num1 = 2 * (E * N' - 2 * F * M' + G * L') * cr2 := by
 dsimp only
 ring
lemma p2_symm {U : Set E2} (hU : IsOpen U) {u : E2 -> E3}
  (hu : ContDiffOn ℝ ∞ u U) {p : E2} (hp : p ∈ U) :
  pderiv2 1 (pderiv2 0 u) p = pderiv2 0 (pderiv2 1 u) p := by
 have hu_at : ContDiffAt ℝ 2 u p :=
  (hu.contDiffAt (hU.mem_nhds hp)).of_le (WithTop.coe_le_coe.mpr le_top)
 have hev : ∀ᶠ q in 𝓝 p, HasFDerivAt u (fderiv ℝ u q) q := by
  filter_upwards [hU.mem_nhds hp] with q hq
  exact ((hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
 have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) p := by
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ u) p := hu_at.fderiv_right (by norm_num)
  exact hfd_cd.differentiableAt one_ne_zero
 have hsymm := second_derivative_symmetric_of_eventually hev hfd_at.hasFDerivAt e1 e0
 have h10 : pderiv2 1 (pderiv2 0 u) p = fderiv ℝ (fderiv ℝ u) p e1 e0 := by
  have h := (hfd_at.hasFDerivAt.clm_apply (hasFDerivAt_const e0 p)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ u y e0) p e1 = fderiv ℝ (fderiv ℝ u) p e1 e0
  rw [h]
  simp
 have h01 : pderiv2 0 (pderiv2 1 u) p = fderiv ℝ (fderiv ℝ u) p e0 e1 := by
  have h := (hfd_at.hasFDerivAt.clm_apply (hasFDerivAt_const e1 p)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ u y e1) p e0 = fderiv ℝ (fderiv ℝ u) p e0 e1
  rw [h]
  simp
 rw [h10, h01, hsymm]
lemma cdo_p2 {U : Set E2} (hU : IsOpen U) {u : E2 -> E3}
  (hu : ContDiffOn ℝ ∞ u U) (j : Fin 2) :
  ContDiffOn ℝ ∞ (pderiv2 j u) U := by
 have hfd : ContDiffOn ℝ ∞ (fderiv ℝ u) U := by
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ u U) U :=
   hu.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
  refine h1.congr fun p hp => ?_
  exact (fderivWithin_of_isOpen hU hp).symm
 exact (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn hfd
lemma cdo_co {U : Set E2} {f : E2 -> E3} (hf : ContDiffOn ℝ ∞ f U) (k : Fin 3) :
  ContDiffOn ℝ ∞ (fun p => f p k) U := by
 simpa [Function.comp_def] using (EuclideanSpace.proj k).contDiff.comp_contDiffOn hf
lemma pdS_coord {u : E2 -> E3} {p : E2} (j : Fin 2) (k : Fin 3)
  (hu : DifferentiableAt ℝ u p) :
  pdS j (fun q => u q k) p = pderiv2 j u p k := by
 let proj : E3 →L[ℝ] ℝ := EuclideanSpace.proj k
 have h := (proj.hasFDerivAt.comp p hu.hasFDerivAt).fderiv
 change fderiv ℝ (proj ∘ u) p (EuclideanSpace.single j 1) =
  proj (fderiv ℝ u p (EuclideanSpace.single j 1))
 rw [h]
 rfl
lemma pdS_inner {f g : E2 -> E3} {p : E2} (j : Fin 2)
  (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
  pdS j (fun q => inner ℝ (f q) (g q)) p =
   inner ℝ (pderiv2 j f p) (g p) + inner ℝ (f p) (pderiv2 j g p) := by
 have h := (hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv
 unfold pdS pderiv2
 rw [h]
 simp [real_inner_comm, add_comm]
lemma pdS_add {f g : E2 -> ℝ} {p : E2} (j : Fin 2)
  (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
  pdS j (fun q => f q + g q) p = pdS j f p + pdS j g p := by
 have h : HasFDerivAt (fun q => f q + g q) (fderiv ℝ f p + fderiv ℝ g p) p :=
  hf.hasFDerivAt.add hg.hasFDerivAt
 unfold pdS
 rw [h.fderiv]
 rfl
lemma pdS_sub {f g : E2 -> ℝ} {p : E2} (j : Fin 2)
  (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
  pdS j (fun q => f q - g q) p = pdS j f p - pdS j g p := by
 have h : HasFDerivAt (fun q => f q - g q) (fderiv ℝ f p - fderiv ℝ g p) p :=
  hf.hasFDerivAt.sub hg.hasFDerivAt
 unfold pdS
 rw [h.fderiv]
 rfl
lemma pdS_mul {f g : E2 -> ℝ} {p : E2} (j : Fin 2)
  (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
  pdS j (fun q => f q * g q) p = pdS j f p * g p + f p * pdS j g p := by
 have h : HasFDerivAt (fun q => f q * g q)
   (f p • fderiv ℝ g p + g p • fderiv ℝ f p) p :=
  hf.hasFDerivAt.mul hg.hasFDerivAt
 unfold pdS
 rw [h.fderiv]
 simp [smul_eq_mul, mul_comm, add_comm]
lemma pdS_div_const {f : E2 -> ℝ} {p : E2} (j : Fin 2) (c : ℝ)
  (hf : DifferentiableAt ℝ f p) :
  pdS j (fun q => f q / c) p = pdS j f p / c := by
 have h : HasFDerivAt (fun q => f q / c) (c⁻¹ • fderiv ℝ f p) p := by
  simpa only [div_eq_mul_inv, mul_comm] using hf.hasFDerivAt.const_mul c⁻¹
 unfold pdS
 rw [h.fderiv]
 simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
lemma pdS_div {f g : E2 -> ℝ} {p : E2} (j : Fin 2)
  (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
  pdS j (fun q => f q / g q) p =
   (pdS j f p * g p - f p * pdS j g p) / (g p) ^ 2 := by
 have hinv : HasFDerivAt (fun q => (g q)⁻¹) ((-(g p ^ 2)⁻¹) • fderiv ℝ g p) p := by
  simpa only [Function.comp_def] using
   (hasDerivAt_inv hg0).comp_hasFDerivAt p hg.hasFDerivAt
 have hmul : HasFDerivAt (fun q => f q * (g q)⁻¹)
   (f p • ((-(g p ^ 2)⁻¹) • fderiv ℝ g p) + (g p)⁻¹ • fderiv ℝ f p) p :=
  hf.hasFDerivAt.mul hinv
 have hdiv_eq : (fun q => f q / g q) = fun q => f q * (g q)⁻¹ :=
  funext fun q => div_eq_mul_inv (f q) (g q)
 unfold pdS
 rw [hdiv_eq, hmul.fderiv]
 simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
  Pi.smul_apply, smul_eq_mul]
 field_simp [hg0]
 ring
lemma pdS_sqrt {f : E2 -> ℝ} {p : E2} (j : Fin 2)
  (hf : DifferentiableAt ℝ f p) (hf0 : f p ≠ 0) :
  pdS j (fun q => Real.sqrt (f q)) p = pdS j f p / (2 * Real.sqrt (f p)) := by
 have h : HasFDerivAt (fun q => Real.sqrt (f q))
   ((1 / (2 * Real.sqrt (f p))) • fderiv ℝ f p) p := by
  simpa only [Function.comp_def, one_div] using
   (Real.hasDerivAt_sqrt hf0).comp_hasFDerivAt p hf.hasFDerivAt
 unfold pdS
 rw [h.fderiv]
 simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
noncomputable def flux (u : E2 -> E3) (θ : ℝ) : ℝ :=
 ((inner ℝ (pderiv2 1 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) * pderiv2 0 u (polar 1 θ) 2 -
   inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) * pderiv2 1 u (polar 1 θ) 2) /
  Real.sqrt (inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 0 u (polar 1 θ)) *
   inner ℝ (pderiv2 1 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) -
   (inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ))) ^ 2)) * Real.cos θ +
 ((inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 0 u (polar 1 θ)) * pderiv2 1 u (polar 1 θ) 2 -
   inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) * pderiv2 0 u (polar 1 θ) 2) /
  Real.sqrt (inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 0 u (polar 1 θ)) *
   inner ℝ (pderiv2 1 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) -
   (inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ))) ^ 2)) * Real.sin θ
noncomputable def bvel (u : E2 -> E3) (θ : ℝ) : E3 :=
 -(Real.sin θ) • pderiv2 0 u (polar 1 θ) + Real.cos θ • pderiv2 1 u (polar 1 θ)
lemma flux_sq_alg (a0 a1 a2 b0 b1 b2 c s : ℝ) :
  (((b0 * b0 + b1 * b1 + b2 * b2) * a2 - (a0 * b0 + a1 * b1 + a2 * b2) * b2) * c +
   ((a0 * a0 + a1 * a1 + a2 * a2) * b2 - (a0 * b0 + a1 * b1 + a2 * b2) * a2) * s) ^ 2 =
  ((a0 * a0 + a1 * a1 + a2 * a2) * (b0 * b0 + b1 * b1 + b2 * b2) -
    (a0 * b0 + a1 * b1 + a2 * b2) ^ 2) *
   ((-s * a0 + c * b0) ^ 2 + (-s * a1 + c * b1) ^ 2) -
  (a0 * b1 - a1 * b0) ^ 2 *
   ((-s * a0 + c * b0) ^ 2 + (-s * a1 + c * b1) ^ 2 + (-s * a2 + c * b2) ^ 2) := by
 ring
lemma flux_sq_gen (a b : E3) (c s : ℝ)
  (hdet : 0 < inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2) :
  (((inner ℝ b b * a 2 - inner ℝ a b * b 2) /
     Real.sqrt (inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2)) * c +
    ((inner ℝ a a * b 2 - inner ℝ a b * a 2) /
     Real.sqrt (inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2)) * s) ^ 2 =
   ((-s • a + c • b) 0) ^ 2 + ((-s • a + c • b) 1) ^ 2 -
    (cross3 a b 2) ^ 2 * ‖-s • a + c • b‖ ^ 2 /
     (inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2) := by
 have hW : Real.sqrt (inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2) ^ 2 =
   inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2 := Real.sq_sqrt hdet.le
 have halg := flux_sq_alg (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) c s
 have h1 : ∀ X Y W : ℝ, (X / W * c + Y / W * s) ^ 2 = (X * c + Y * s) ^ 2 / W ^ 2 := by
  intro X Y W
  ring
 have h2 : ∀ A K D : ℝ, D ≠ 0 -> (A - K / D) * D = A * D - K := by
  intro A K D h
  field_simp
 rw [h1, hW, div_eq_iff hdet.ne', h2 _ _ _ hdet.ne', EuclideanSpace.real_norm_sq_eq,
  Fin.sum_univ_three]
 simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c3_a2, in3_eq]
 linear_combination halg
lemma bvel_ne_zero {u : E2 -> E3} {θ : ℝ}
  (hinj : Function.Injective (fderiv ℝ u (polar 1 θ))) : bvel u θ ≠ 0 := by
 intro h0
 have hlin : fderiv ℝ u (polar 1 θ) (-(Real.sin θ) • e0 + Real.cos θ • e1) = 0 := by
  simpa [bvel, pderiv2, e0, e1, map_add, map_smul] using h0
 have hvec : -(Real.sin θ) • e0 + Real.cos θ • e1 = 0 := hinj (by simpa using hlin)
 have h0' := congrArg (fun v : E2 => v 0) hvec
 have h1' := congrArg (fun v : E2 => v 1) hvec
 simp [e0_apply_zero, e0_apply_one, e1_apply_zero, e1_apply_one] at h0' h1'
 have hcs := Real.cos_sq_add_sin_sq θ
 nlinarith
theorem flux_sq {u : E2 -> E3} {θ : ℝ} (hinj : Function.Injective (fderiv ℝ u (polar 1 θ))) :
  (flux u θ) ^ 2 = (bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2 -
   (cross3 (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) 2) ^ 2 * ‖bvel u θ‖ ^ 2 /
    (inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 0 u (polar 1 θ)) *
     inner ℝ (pderiv2 1 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) -
     (inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ))) ^ 2) :=
 flux_sq_gen _ _ _ _ (det1_pos_of_inj hinj)
theorem abs_flux_le {u : E2 -> E3} {θ : ℝ}
  (hinj : Function.Injective (fderiv ℝ u (polar 1 θ))) :
  |flux u θ| <= Real.sqrt ((bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2) := by
 have hdet := det1_pos_of_inj hinj
 rw [<- Real.sqrt_sq_eq_abs]
 apply Real.sqrt_le_sqrt
 rw [flux_sq hinj]
 exact sub_le_self _ (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hdet.le)
theorem abs_flux_eq_iff {u : E2 -> E3} {θ : ℝ}
  (hinj : Function.Injective (fderiv ℝ u (polar 1 θ))) :
  |flux u θ| = Real.sqrt ((bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2) ↔
   cross3 (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) 2 = 0 := by
 have hdet := det1_pos_of_inj hinj
 have hnorm : 0 < ‖bvel u θ‖ ^ 2 := pow_pos (norm_pos_iff.mpr (bvel_ne_zero hinj)) 2
 have hsq := flux_sq hinj
 constructor
 ·intro h
  have h1 : (flux u θ) ^ 2 = (bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2 := by
   rw [<- sq_abs, h]
   exact Real.sq_sqrt (by positivity)
  rw [h1] at hsq
  have h2 : (cross3 (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) 2) ^ 2 *
    ‖bvel u θ‖ ^ 2 / (inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 0 u (polar 1 θ)) *
     inner ℝ (pderiv2 1 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) -
     (inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ))) ^ 2) = 0 := by
   linarith
  rcases div_eq_zero_iff.mp h2 with h3 | h3
  ·rcases mul_eq_zero.mp h3 with h4 | h4
   ·exact pow_eq_zero_iff two_ne_zero |>.mp h4
   ·exact absurd h4 hnorm.ne'
  ·exact absurd h3 hdet.ne'
 ·intro h
  rw [h] at hsq
  rw [<- Real.sqrt_sq_eq_abs, hsq]
  simp
theorem flux_identity {H : ℝ} (hH : 0 < H) {u : E2 -> E3} {U : Set E2} (hUopen : IsOpen U)
  (hDU : D2 ⊆ U) (huSmooth : ContDiffOn ℝ ∞ u U)
  (huInj : ∀ p ∈ D2, Function.Injective (fderiv ℝ u p))
  (huH : ∀ p ∈ D2, absMeanCurv u p = H) :
  (∀ θ, HasDerivAt (fun t => u (polar 1 t)) (bvel u θ) θ) /\ Continuous (bvel u) /\
  Continuous (flux u) /\
  ∃ s : ℝ, |s| = H /\
   (∫ θ in (0 : ℝ)..(2 * π), flux u θ) =
    s * ∫ θ in (0 : ℝ)..(2 * π),
     (u (polar 1 θ) 0 * bvel u θ 1 - u (polar 1 θ) 1 * bvel u θ 0) := by
 let u0 : E2 -> E3 := pderiv2 0 u
 let u1 : E2 -> E3 := pderiv2 1 u
 let u00 : E2 -> E3 := pderiv2 0 u0
 let u01 : E2 -> E3 := pderiv2 0 u1
 let u11 : E2 -> E3 := pderiv2 1 u1
 have hu0S : ContDiffOn ℝ ∞ u0 U := cdo_p2 hUopen huSmooth 0
 have hu1S : ContDiffOn ℝ ∞ u1 U := cdo_p2 hUopen huSmooth 1
 have hu00S : ContDiffOn ℝ ∞ u00 U := cdo_p2 hUopen hu0S 0
 have hu01S : ContDiffOn ℝ ∞ u01 U := cdo_p2 hUopen hu1S 0
 have hu11S : ContDiffOn ℝ ∞ u11 U := cdo_p2 hUopen hu1S 1
 let E : E2 -> ℝ := fun p => inner ℝ (u0 p) (u0 p)
 let F : E2 -> ℝ := fun p => inner ℝ (u0 p) (u1 p)
 let G : E2 -> ℝ := fun p => inner ℝ (u1 p) (u1 p)
 let det1 : E2 -> ℝ := fun p => E p * G p - (F p) ^ 2
 let W : E2 -> ℝ := fun p => Real.sqrt (det1 p)
 have hdet_pos : ∀ p ∈ D2, 0 < det1 p := fun p hp => det1_pos_of_inj (huInj p hp)
 have hES : ContDiffOn ℝ ∞ E U := hu0S.inner ℝ hu0S
 have hFS : ContDiffOn ℝ ∞ F U := hu0S.inner ℝ hu1S
 have hGS : ContDiffOn ℝ ∞ G U := hu1S.inner ℝ hu1S
 have hdetS : ContDiffOn ℝ ∞ det1 U := (hES.mul hGS).sub (hFS.pow 2)
 let V : Set E2 := U ∩ {p | 0 < det1 p}
 have hVopen : IsOpen V := hdetS.continuousOn.isOpen_inter_preimage hUopen isOpen_Ioi
 have hDV : D2 ⊆ V := fun p hp => ⟨hDU hp, hdet_pos p hp⟩
 have hVU : V ⊆ U := Set.inter_subset_left
 have hWS : ContDiffOn ℝ ∞ W V := by
  refine ContDiffOn.sqrt (hdetS.mono hVU) fun p hp => hp.2.ne'
 let hSigned : E2 -> ℝ := fun p =>
  let ν := (1 / W p) • cross3 (u0 p) (u1 p)
  (E p * inner ℝ (u11 p) ν - 2 * F p * inner ℝ (u01 p) ν + G p * inner ℝ (u00 p) ν) /
   (2 * det1 p)
 have hhAbs : ∀ p ∈ D2, |hSigned p| = H := fun p hp => huH p hp
 have hhCont : ContinuousOn hSigned D2 := by
  have hcrCont : ContinuousOn (fun p => cross3 (u0 p) (u1 p)) D2 := by
   have hc0 := (hu0S.continuousOn.mono hDU)
   have hc1 := (hu1S.continuousOn.mono hDU)
   have hcoord : ∀ j : Fin 3, ContinuousOn (fun p => cross3 (u0 p) (u1 p) j) D2 := by
    intro j
    fin_cases j
    ·exact (((EuclideanSpace.proj 1).continuous.comp_continuousOn hc0).mul
      ((EuclideanSpace.proj 2).continuous.comp_continuousOn hc1)).sub
      (((EuclideanSpace.proj 2).continuous.comp_continuousOn hc0).mul
       ((EuclideanSpace.proj 1).continuous.comp_continuousOn hc1))
    ·exact (((EuclideanSpace.proj 2).continuous.comp_continuousOn hc0).mul
      ((EuclideanSpace.proj 0).continuous.comp_continuousOn hc1)).sub
      (((EuclideanSpace.proj 0).continuous.comp_continuousOn hc0).mul
       ((EuclideanSpace.proj 2).continuous.comp_continuousOn hc1))
    ·exact (((EuclideanSpace.proj 0).continuous.comp_continuousOn hc0).mul
      ((EuclideanSpace.proj 1).continuous.comp_continuousOn hc1)).sub
      (((EuclideanSpace.proj 1).continuous.comp_continuousOn hc0).mul
       ((EuclideanSpace.proj 0).continuous.comp_continuousOn hc1))
   have hpi : ContinuousOn (fun p => (EuclideanSpace.equiv (Fin 3) ℝ) (cross3 (u0 p) (u1 p))) D2 :=
    continuousOn_pi.mpr hcoord
   exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hpi
  have hνCont : ContinuousOn (fun p => (1 / W p) • cross3 (u0 p) (u1 p)) D2 := by
   refine (continuousOn_const.div (hWS.continuousOn.mono hDV)
    fun p hp => (Real.sqrt_pos.mpr (hdet_pos p hp)).ne').smul hcrCont
  have hL : ContinuousOn (fun p => inner ℝ (u00 p) ((1 / W p) • cross3 (u0 p) (u1 p))) D2 :=
   (hu00S.continuousOn.mono hDU).inner hνCont
  have hM : ContinuousOn (fun p => inner ℝ (u01 p) ((1 / W p) • cross3 (u0 p) (u1 p))) D2 :=
   (hu01S.continuousOn.mono hDU).inner hνCont
  have hN : ContinuousOn (fun p => inner ℝ (u11 p) ((1 / W p) • cross3 (u0 p) (u1 p))) D2 :=
   (hu11S.continuousOn.mono hDU).inner hνCont
  refine ((((hES.continuousOn.mono hDU).mul hN).sub
   ((continuousOn_const.mul (hFS.continuousOn.mono hDU)).mul hM)).add
   ((hGS.continuousOn.mono hDU).mul hL)).div
   (continuousOn_const.mul (hdetS.continuousOn.mono hDU))
   fun p hp => mul_ne_zero two_ne_zero (hdet_pos p hp).ne'
 have hD2conn : IsPreconnected D2 := (convex_closedBall (0 : E2) 1).isPreconnected
 have hconstH : ∃ s : ℝ, |s| = H /\ ∀ p ∈ D2, hSigned p = s := by
  have h0D2 : (0 : E2) ∈ D2 := Metric.mem_closedBall_self (by norm_num)
  refine ⟨hSigned 0, hhAbs 0 h0D2, ?_⟩
  intro p hp
  by_contra hne
  have h1 := eq_or_eq_neg_of_abs_eq (hhAbs 0 h0D2)
  have h2 := eq_or_eq_neg_of_abs_eq (hhAbs p hp)
  have hopp : hSigned p = -hSigned 0 := by
   rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
   ·exact absurd (h2.trans h1.symm) hne
   ·linarith
   ·linarith
   ·exact absurd (h2.trans h1.symm) hne
  rcases le_total (hSigned 0) (hSigned p) with hle | hle
  ·have h0in : (0 : ℝ) ∈ Set.Icc (hSigned 0) (hSigned p) := ⟨by linarith, by linarith⟩
   obtain ⟨q, hqD, hq0⟩ := hD2conn.intermediate_value h0D2 hp hhCont h0in
   have := hhAbs q hqD
   rw [hq0, abs_zero] at this
   linarith
  ·have h0in : (0 : ℝ) ∈ Set.Icc (hSigned p) (hSigned 0) := ⟨by linarith, by linarith⟩
   obtain ⟨q, hqD, hq0⟩ := hD2conn.intermediate_value hp h0D2 hhCont h0in
   have := hhAbs q hqD
   rw [hq0, abs_zero] at this
   linarith
 obtain ⟨sH, hsH_abs, hsH_eq⟩ := hconstH
 let P : E2 -> ℝ := fun p => (G p * u0 p 2 - F p * u1 p 2) / W p
 let Q : E2 -> ℝ := fun p => (E p * u1 p 2 - F p * u0 p 2) / W p
 have hu0_2S : ContDiffOn ℝ ∞ (fun p => u0 p 2) V := cdo_co (hu0S.mono hVU) 2
 have hu1_2S : ContDiffOn ℝ ∞ (fun p => u1 p 2) V := cdo_co (hu1S.mono hVU) 2
 have hPS : ContDiffOn ℝ 1 P V := by
  refine (((((hGS.mono hVU).mul hu0_2S).sub ((hFS.mono hVU).mul hu1_2S)).div hWS
   fun p hp => (Real.sqrt_pos.mpr hp.2).ne')).of_le (by simp)
 have hQS : ContDiffOn ℝ 1 Q V := by
  refine (((((hES.mono hVU).mul hu1_2S).sub ((hFS.mono hVU).mul hu0_2S)).div hWS
   fun p hp => (Real.sqrt_pos.mpr hp.2).ne')).of_le (by simp)
 have hdivPQ : ∀ p ∈ D2,
   pdS 0 P p + pdS 1 Q p = 2 * sH * cross3 (u0 p) (u1 p) 2 := by
  intro p hp
  have hpV : p ∈ V := hDV hp
  have hpU : p ∈ U := hDU hp
  have hnhU : U ∈ 𝓝 p := hUopen.mem_nhds hpU
  have hnhV : V ∈ 𝓝 p := hVopen.mem_nhds hpV
  have du0 : DifferentiableAt ℝ u0 p := (hu0S.differentiableOn (by simp)).differentiableAt hnhU
  have du1 : DifferentiableAt ℝ u1 p := (hu1S.differentiableOn (by simp)).differentiableAt hnhU
  have dE : DifferentiableAt ℝ E p := (hES.differentiableOn (by simp)).differentiableAt hnhU
  have dF : DifferentiableAt ℝ F p := (hFS.differentiableOn (by simp)).differentiableAt hnhU
  have dG : DifferentiableAt ℝ G p := (hGS.differentiableOn (by simp)).differentiableAt hnhU
  have ddet : DifferentiableAt ℝ det1 p := (hdetS.differentiableOn (by simp)).differentiableAt hnhU
  have dW : DifferentiableAt ℝ W p := (hWS.differentiableOn (by simp)).differentiableAt hnhV
  have du0_2 : DifferentiableAt ℝ (fun q => u0 q 2) p :=
   (hu0_2S.differentiableOn (by simp)).differentiableAt hnhV
  have du1_2 : DifferentiableAt ℝ (fun q => u1 q 2) p :=
   (hu1_2S.differentiableOn (by simp)).differentiableAt hnhV
  have hsym : pderiv2 1 u0 p = u01 p := p2_symm hUopen huSmooth hpU
  have hdetp : 0 < det1 p := hdet_pos p hp
  have hWp : 0 < W p := Real.sqrt_pos.mpr hdetp
  have hWsq : (W p) ^ 2 = det1 p := Real.sq_sqrt hdetp.le
  have hE0 : pdS 0 E p = 2 * inner ℝ (u00 p) (u0 p) := by
   dsimp only [E]; rw [pdS_inner 0 du0 du0, real_inner_comm (u0 p)]; ring
  have hE1 : pdS 1 E p = 2 * inner ℝ (u01 p) (u0 p) := by
   dsimp only [E]; rw [pdS_inner 1 du0 du0, hsym, real_inner_comm (u0 p)]; ring
  have hF0 : pdS 0 F p = inner ℝ (u00 p) (u1 p) + inner ℝ (u0 p) (u01 p) := by
   dsimp only [F]; exact pdS_inner 0 du0 du1
  have hF1 : pdS 1 F p = inner ℝ (u01 p) (u1 p) + inner ℝ (u0 p) (u11 p) := by
   dsimp only [F]; rw [pdS_inner 1 du0 du1, hsym]
  have hG0 : pdS 0 G p = 2 * inner ℝ (u01 p) (u1 p) := by
   dsimp only [G]; rw [pdS_inner 0 du1 du1, real_inner_comm (u1 p)]; ring
  have hG1 : pdS 1 G p = 2 * inner ℝ (u11 p) (u1 p) := by
   dsimp only [G]; rw [pdS_inner 1 du1 du1, real_inner_comm (u1 p)]; ring
  have hD0 : pdS 0 det1 p =
    pdS 0 E p * G p + E p * pdS 0 G p - 2 * F p * pdS 0 F p := by
   have ha : pdS 0 (fun q => E q * G q) p = pdS 0 E p * G p + E p * pdS 0 G p :=
    pdS_mul 0 dE dG
   have hb : pdS 0 (fun q => F q * F q) p = pdS 0 F p * F p + F p * pdS 0 F p :=
    pdS_mul 0 dF dF
   have hdet_eq : det1 = fun q => E q * G q - F q * F q := by ext q; dsimp only [det1]; ring
   rw [hdet_eq]
   have hc : pdS 0 (fun q => E q * G q - F q * F q) p =
     (pdS 0 E p * G p + E p * pdS 0 G p) -
      (pdS 0 F p * F p + F p * pdS 0 F p) :=
    (pdS_sub 0 (dE.mul dG) (dF.mul dF)).trans (congrArg₂ (· - ·) ha hb)
   rw [hc]
   ring
  have hD1 : pdS 1 det1 p =
    pdS 1 E p * G p + E p * pdS 1 G p - 2 * F p * pdS 1 F p := by
   have ha : pdS 1 (fun q => E q * G q) p = pdS 1 E p * G p + E p * pdS 1 G p :=
    pdS_mul 1 dE dG
   have hb : pdS 1 (fun q => F q * F q) p = pdS 1 F p * F p + F p * pdS 1 F p :=
    pdS_mul 1 dF dF
   have hdet_eq : det1 = fun q => E q * G q - F q * F q := by ext q; dsimp only [det1]; ring
   rw [hdet_eq]
   have hc : pdS 1 (fun q => E q * G q - F q * F q) p =
     (pdS 1 E p * G p + E p * pdS 1 G p) -
      (pdS 1 F p * F p + F p * pdS 1 F p) :=
    (pdS_sub 1 (dE.mul dG) (dF.mul dF)).trans (congrArg₂ (· - ·) ha hb)
   rw [hc]
   ring
  have hW0 : pdS 0 W p = pdS 0 det1 p / (2 * W p) := pdS_sqrt 0 ddet hdetp.ne'
  have hW1 : pdS 1 W p = pdS 1 det1 p / (2 * W p) := pdS_sqrt 1 ddet hdetp.ne'
  have hP0 : pdS 0 P p =
    ((pdS 0 G p * u0 p 2 + G p * u00 p 2 -
      pdS 0 F p * u1 p 2 - F p * u01 p 2) * W p -
     (G p * u0 p 2 - F p * u1 p 2) * (pdS 0 det1 p / (2 * W p))) / (W p) ^ 2 := by
   have ha : pdS 0 (fun q => G q * u0 q 2) p = pdS 0 G p * u0 p 2 + G p * u00 p 2 := by
    rw [pdS_mul 0 dG du0_2, pdS_coord 0 2 du0]
   have hb : pdS 0 (fun q => F q * u1 q 2) p = pdS 0 F p * u1 p 2 + F p * u01 p 2 := by
    rw [pdS_mul 0 dF du1_2, pdS_coord 0 2 du1]
   have hc : pdS 0 (fun q => G q * u0 q 2 - F q * u1 q 2) p =
     (pdS 0 G p * u0 p 2 + G p * u00 p 2) - (pdS 0 F p * u1 p 2 + F p * u01 p 2) :=
    (pdS_sub 0 (dG.mul du0_2) (dF.mul du1_2)).trans (congrArg₂ (· - ·) ha hb)
   have hd : pdS 0 P p =
     (pdS 0 (fun q => G q * u0 q 2 - F q * u1 q 2) p * W p -
      (G p * u0 p 2 - F p * u1 p 2) * pdS 0 W p) / (W p) ^ 2 :=
    pdS_div 0 ((dG.mul du0_2).sub (dF.mul du1_2)) dW hWp.ne'
   rw [hd, hc, hW0]
   ring
  have hQ1 : pdS 1 Q p =
    ((pdS 1 E p * u1 p 2 + E p * u11 p 2 -
      pdS 1 F p * u0 p 2 - F p * u01 p 2) * W p -
     (E p * u1 p 2 - F p * u0 p 2) * (pdS 1 det1 p / (2 * W p))) / (W p) ^ 2 := by
   have ha : pdS 1 (fun q => E q * u1 q 2) p = pdS 1 E p * u1 p 2 + E p * u11 p 2 := by
    rw [pdS_mul 1 dE du1_2, pdS_coord 1 2 du1]
   have hb : pdS 1 (fun q => F q * u0 q 2) p = pdS 1 F p * u0 p 2 + F p * u01 p 2 := by
    rw [pdS_mul 1 dF du0_2, pdS_coord 1 2 du0, hsym]
   have hc : pdS 1 (fun q => E q * u1 q 2 - F q * u0 q 2) p =
     (pdS 1 E p * u1 p 2 + E p * u11 p 2) - (pdS 1 F p * u0 p 2 + F p * u01 p 2) :=
    (pdS_sub 1 (dE.mul du1_2) (dF.mul du0_2)).trans (congrArg₂ (· - ·) ha hb)
   have hd : pdS 1 Q p =
     (pdS 1 (fun q => E q * u1 q 2 - F q * u0 q 2) p * W p -
      (E p * u1 p 2 - F p * u0 p 2) * pdS 1 W p) / (W p) ^ 2 :=
    pdS_div 1 ((dE.mul du1_2).sub (dF.mul du0_2)) dW hWp.ne'
   rw [hd, hc, hW1]
   ring
  rw [<- hsH_eq p hp]
  dsimp only [hSigned]
  have hcr : ∀ v : E3, inner ℝ v ((1 / W p) • cross3 (u0 p) (u1 p)) =
    (v 0 * cross3 (u0 p) (u1 p) 0 + v 1 * cross3 (u0 p) (u1 p) 1 +
     v 2 * cross3 (u0 p) (u1 p) 2) / W p := by
   intro v
   rw [inner_smul_right, in3_eq]
   ring
  rw [hP0, hQ1, hcr (u11 p), hcr (u01 p), hcr (u00 p)]
  have h2detW : 2 * det1 p * W p ≠ 0 := by positivity
  rw [<- sub_eq_zero]
  have hclr : ∀ X Y : ℝ, (2 * det1 p * W p) * X = (2 * det1 p * W p) * Y -> X - Y = 0 := by
   intro X Y hxy
   have := mul_left_cancel₀ h2detW hxy
   linarith
  apply hclr
  have hLHS : (2 * det1 p * W p) *
    (((pdS 0 G p * u0 p 2 + G p * u00 p 2 -
       pdS 0 F p * u1 p 2 - F p * u01 p 2) * W p -
      (G p * u0 p 2 - F p * u1 p 2) * (pdS 0 det1 p / (2 * W p))) / (W p) ^ 2 +
     ((pdS 1 E p * u1 p 2 + E p * u11 p 2 -
       pdS 1 F p * u0 p 2 - F p * u01 p 2) * W p -
      (E p * u1 p 2 - F p * u0 p 2) * (pdS 1 det1 p / (2 * W p))) / (W p) ^ 2) =
    (2 * det1 p * (pdS 0 G p * u0 p 2 + G p * u00 p 2 -
      pdS 0 F p * u1 p 2 - F p * u01 p 2) -
     (G p * u0 p 2 - F p * u1 p 2) * pdS 0 det1 p) +
    (2 * det1 p * (pdS 1 E p * u1 p 2 + E p * u11 p 2 -
      pdS 1 F p * u0 p 2 - F p * u01 p 2) -
     (E p * u1 p 2 - F p * u0 p 2) * pdS 1 det1 p) := by
   field_simp [hWp.ne']
   rw [hWsq]
   try ring
  have hRHS : (2 * det1 p * W p) *
    (2 * ((E p * ((u11 p 0 * cross3 (u0 p) (u1 p) 0 + u11 p 1 * cross3 (u0 p) (u1 p) 1 +
       u11 p 2 * cross3 (u0 p) (u1 p) 2) / W p) -
      2 * F p * ((u01 p 0 * cross3 (u0 p) (u1 p) 0 + u01 p 1 * cross3 (u0 p) (u1 p) 1 +
       u01 p 2 * cross3 (u0 p) (u1 p) 2) / W p) +
      G p * ((u00 p 0 * cross3 (u0 p) (u1 p) 0 + u00 p 1 * cross3 (u0 p) (u1 p) 1 +
       u00 p 2 * cross3 (u0 p) (u1 p) 2) / W p)) / (2 * det1 p)) *
     cross3 (u0 p) (u1 p) 2) =
    2 * (E p * (u11 p 0 * cross3 (u0 p) (u1 p) 0 + u11 p 1 * cross3 (u0 p) (u1 p) 1 +
       u11 p 2 * cross3 (u0 p) (u1 p) 2) -
      2 * F p * (u01 p 0 * cross3 (u0 p) (u1 p) 0 + u01 p 1 * cross3 (u0 p) (u1 p) 1 +
       u01 p 2 * cross3 (u0 p) (u1 p) 2) +
      G p * (u00 p 0 * cross3 (u0 p) (u1 p) 0 + u00 p 1 * cross3 (u0 p) (u1 p) 1 +
       u00 p 2 * cross3 (u0 p) (u1 p) 2)) *
     cross3 (u0 p) (u1 p) 2 := by
   field_simp [hWp.ne', hdetp.ne']
  rw [hLHS, hRHS, hD0, hD1, hE0, hE1, hF0, hF1, hG0, hG1]
  simp only [E, F, G, det1, in3_eq, c3_a0, c3_a1, c3_a2]
  simpa only [pow_two] using lb_alg
   (u0 p 0) (u0 p 1) (u0 p 2) (u1 p 0) (u1 p 1) (u1 p 2)
   (u00 p 0) (u00 p 1) (u00 p 2) (u01 p 0) (u01 p 1) (u01 p 2)
   (u11 p 0) (u11 p 1) (u11 p 2)
 let P2 : E2 -> ℝ := fun p => (u p 0 * u1 p 1 - u p 1 * u1 p 0) / 2
 let Q2 : E2 -> ℝ := fun p => (u p 1 * u0 p 0 - u p 0 * u0 p 1) / 2
 have hu_0S : ContDiffOn ℝ ∞ (fun p => u p 0) U := cdo_co huSmooth 0
 have hu_1S : ContDiffOn ℝ ∞ (fun p => u p 1) U := cdo_co huSmooth 1
 have hu0_0S : ContDiffOn ℝ ∞ (fun p => u0 p 0) U := cdo_co hu0S 0
 have hu0_1S : ContDiffOn ℝ ∞ (fun p => u0 p 1) U := cdo_co hu0S 1
 have hu1_0S : ContDiffOn ℝ ∞ (fun p => u1 p 0) U := cdo_co hu1S 0
 have hu1_1S : ContDiffOn ℝ ∞ (fun p => u1 p 1) U := cdo_co hu1S 1
 have hP2S : ContDiffOn ℝ 1 P2 U :=
  (((hu_0S.mul hu1_1S).sub (hu_1S.mul hu1_0S)).div_const 2).of_le (by simp)
 have hQ2S : ContDiffOn ℝ 1 Q2 U :=
  (((hu_1S.mul hu0_0S).sub (hu_0S.mul hu0_1S)).div_const 2).of_le (by simp)
 have hdivP2Q2 : ∀ p ∈ D2, pdS 0 P2 p + pdS 1 Q2 p = cross3 (u0 p) (u1 p) 2 := by
  intro p hp
  have hnhU : U ∈ 𝓝 p := hUopen.mem_nhds (hDU hp)
  have du : DifferentiableAt ℝ u p := (huSmooth.differentiableOn (by simp)).differentiableAt hnhU
  have du0 : DifferentiableAt ℝ u0 p := (hu0S.differentiableOn (by simp)).differentiableAt hnhU
  have du1 : DifferentiableAt ℝ u1 p := (hu1S.differentiableOn (by simp)).differentiableAt hnhU
  have du_0 : DifferentiableAt ℝ (fun q => u q 0) p :=
   (hu_0S.differentiableOn (by simp)).differentiableAt hnhU
  have du_1 : DifferentiableAt ℝ (fun q => u q 1) p :=
   (hu_1S.differentiableOn (by simp)).differentiableAt hnhU
  have du0_0 : DifferentiableAt ℝ (fun q => u0 q 0) p :=
   (hu0_0S.differentiableOn (by simp)).differentiableAt hnhU
  have du0_1 : DifferentiableAt ℝ (fun q => u0 q 1) p :=
   (hu0_1S.differentiableOn (by simp)).differentiableAt hnhU
  have du1_0 : DifferentiableAt ℝ (fun q => u1 q 0) p :=
   (hu1_0S.differentiableOn (by simp)).differentiableAt hnhU
  have du1_1 : DifferentiableAt ℝ (fun q => u1 q 1) p :=
   (hu1_1S.differentiableOn (by simp)).differentiableAt hnhU
  have hsym : pderiv2 1 u0 p = u01 p := p2_symm hUopen huSmooth (hDU hp)
  have hP2_0 : pdS 0 P2 p =
    (u0 p 0 * u1 p 1 + u p 0 * u01 p 1 - u0 p 1 * u1 p 0 - u p 1 * u01 p 0) / 2 := by
   have ha : pdS 0 (fun q => u q 0 * u1 q 1) p = u0 p 0 * u1 p 1 + u p 0 * u01 p 1 := by
    rw [pdS_mul 0 du_0 du1_1, pdS_coord 0 0 du, pdS_coord 0 1 du1]
   have hb : pdS 0 (fun q => u q 1 * u1 q 0) p = u0 p 1 * u1 p 0 + u p 1 * u01 p 0 := by
    rw [pdS_mul 0 du_1 du1_0, pdS_coord 0 1 du, pdS_coord 0 0 du1]
   have hc : pdS 0 (fun q => u q 0 * u1 q 1 - u q 1 * u1 q 0) p =
     (u0 p 0 * u1 p 1 + u p 0 * u01 p 1) - (u0 p 1 * u1 p 0 + u p 1 * u01 p 0) :=
    (pdS_sub 0 (du_0.mul du1_1) (du_1.mul du1_0)).trans (congrArg₂ (· - ·) ha hb)
   have hd : pdS 0 P2 p =
     pdS 0 (fun q => u q 0 * u1 q 1 - u q 1 * u1 q 0) p / 2 :=
    pdS_div_const 0 2 ((du_0.mul du1_1).sub (du_1.mul du1_0))
   rw [hd, hc]
   ring
  have hQ2_1 : pdS 1 Q2 p =
    (u1 p 1 * u0 p 0 + u p 1 * u01 p 0 - u1 p 0 * u0 p 1 - u p 0 * u01 p 1) / 2 := by
   have ha : pdS 1 (fun q => u q 1 * u0 q 0) p = u1 p 1 * u0 p 0 + u p 1 * u01 p 0 := by
    rw [pdS_mul 1 du_1 du0_0, pdS_coord 1 1 du, pdS_coord 1 0 du0, hsym]
   have hb : pdS 1 (fun q => u q 0 * u0 q 1) p = u1 p 0 * u0 p 1 + u p 0 * u01 p 1 := by
    rw [pdS_mul 1 du_0 du0_1, pdS_coord 1 0 du, pdS_coord 1 1 du0, hsym]
   have hc : pdS 1 (fun q => u q 1 * u0 q 0 - u q 0 * u0 q 1) p =
     (u1 p 1 * u0 p 0 + u p 1 * u01 p 0) - (u1 p 0 * u0 p 1 + u p 0 * u01 p 1) :=
    (pdS_sub 1 (du_1.mul du0_0) (du_0.mul du0_1)).trans (congrArg₂ (· - ·) ha hb)
   have hd : pdS 1 Q2 p =
     pdS 1 (fun q => u q 1 * u0 q 0 - u q 0 * u0 q 1) p / 2 :=
    pdS_div_const 1 2 ((du_1.mul du0_0).sub (du_0.mul du0_1))
   rw [hd, hc]
   ring
  rw [hP2_0, hQ2_1, c3_a2]
  ring
 have hgreen1 := polar_green hVopen hDV hPS hQS
 have hgreen2 := polar_green hUopen hDU hP2S hQ2S
 have hint_eq :
   (∫ θ in (0 : ℝ)..(2 * π), (P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ)) =
    2 * sH * ∫ θ in (0 : ℝ)..(2 * π),
     (P2 (polar 1 θ) * Real.cos θ + Q2 (polar 1 θ) * Real.sin θ) := by
  rw [<- hgreen1, <- hgreen2, <- intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ρ hρ => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) <= 1)] at hρ
  rw [<- intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hmem : polar ρ θ ∈ D2 := pol_D2 hρ.1 hρ.2 θ
  rw [hdivPQ _ hmem, hdivP2Q2 _ hmem]
  ring
 let c : ℝ -> E3 := fun θ => u (polar 1 θ)
 let w : ℝ -> E3 := fun θ => -(Real.sin θ) • u0 (polar 1 θ) + Real.cos θ • u1 (polar 1 θ)
 have hc_deriv : ∀ θ : ℝ, HasDerivAt c (w θ) θ := by
  intro θ
  have hmem : polar 1 θ ∈ D2 := pol_D2 (by norm_num) le_rfl θ
  have du : DifferentiableAt ℝ u (polar 1 θ) :=
   (huSmooth.differentiableOn (by simp)).differentiableAt (hUopen.mem_nhds (hDU hmem))
  simpa [c, w, u0, u1, pderiv2, e0, e1] using hd_pol_th (r := 1) du
 have hw_cont : Continuous w := by
  have hp1 : Continuous (fun θ : ℝ => polar 1 θ) :=
   cont_pol.comp (continuous_const.prodMk continuous_id)
  have hmaps1 : MapsTo (fun θ : ℝ => polar 1 θ) Set.univ D2 := fun θ _ =>
   pol_D2 (by norm_num) le_rfl θ
  have hu0c : Continuous (fun θ => u0 (polar 1 θ)) :=
   continuousOn_univ.mp ((hu0S.continuousOn.mono hDU).comp hp1.continuousOn hmaps1)
  have hu1c : Continuous (fun θ => u1 (polar 1 θ)) :=
   continuousOn_univ.mp ((hu1S.continuousOn.mono hDU).comp hp1.continuousOn hmaps1)
  exact (Real.continuous_sin.neg.smul hu0c).add (Real.continuous_cos.smul hu1c)
 let ψ : ℝ -> ℝ := fun θ => c θ 0 * w θ 1 - c θ 1 * w θ 0
 have hP2_bdry : ∀ θ : ℝ,
   P2 (polar 1 θ) * Real.cos θ + Q2 (polar 1 θ) * Real.sin θ = ψ θ / 2 := by
  intro θ
  dsimp only [P2, Q2, ψ, c, w]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
 have hPQ_cont : Continuous (fun θ : ℝ =>
   P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ) := by
  have hp1 : Continuous (fun θ : ℝ => polar 1 θ) :=
   cont_pol.comp (continuous_const.prodMk continuous_id)
  have hmaps1 : MapsTo (fun θ : ℝ => polar 1 θ) Set.univ D2 := fun θ _ =>
   pol_D2 (by norm_num) le_rfl θ
  have hPc : Continuous (fun θ => P (polar 1 θ)) :=
   continuousOn_univ.mp ((hPS.continuousOn.mono hDV).comp hp1.continuousOn hmaps1)
  have hQc : Continuous (fun θ => Q (polar 1 θ)) :=
   continuousOn_univ.mp ((hQS.continuousOn.mono hDV).comp hp1.continuousOn hmaps1)
  exact (hPc.mul Real.continuous_cos).add (hQc.mul Real.continuous_sin)
 refine ⟨hc_deriv, hw_cont, hPQ_cont, sH, hsH_abs, ?_⟩
 have hL : (∫ θ in (0 : ℝ)..(2 * π), flux u θ) =
   ∫ θ in (0 : ℝ)..(2 * π),
    (P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ) := rfl
 have hR : (∫ θ in (0 : ℝ)..(2 * π),
   (u (polar 1 θ) 0 * bvel u θ 1 - u (polar 1 θ) 1 * bvel u θ 0)) =
   ∫ θ in (0 : ℝ)..(2 * π), ψ θ := rfl
 have h2eq : (∫ θ in (0 : ℝ)..(2 * π),
   (P2 (polar 1 θ) * Real.cos θ + Q2 (polar 1 θ) * Real.sin θ)) =
   (∫ θ in (0 : ℝ)..(2 * π), ψ θ) / 2 := by
  simp_rw [hP2_bdry]
  exact intervalIntegral.integral_div 2 ψ
 rw [hL, hR, hint_eq, h2eq]
 ring
lemma sign_of_ne_zero {f : ℝ -> ℝ} (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
  (∀ x, 0 < f x) ∨ (∀ x, f x < 0) := by
 by_contra hcon
 rw [not_or, not_forall, not_forall] at hcon
 obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hcon
 have h0 : (0 : ℝ) ∈ Set.Icc (f x) (f y) := ⟨not_lt.mp hx, not_lt.mp hy⟩
 obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ x)
  (Set.mem_univ y) hf.continuousOn h0
 exact h t ht
lemma exists_continuous_lift {γ β : ℝ -> E3} (hγ : Continuous γ) (hper : ∀ t, γ (t + 1) = γ t)
  (hinj : ∀ s t, γ s = γ t -> ∃ k : ℤ, s = t + k) (hβ : Continuous β)
  (hrange : Set.range β ⊆ Set.range γ) :
  ∃ τ : ℝ -> ℝ, Continuous τ /\ ∀ θ, γ (τ θ) = β θ := by
 have hP : Function.Periodic γ 1 := hper
 have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
 let g : AddCircle (1 : ℝ) -> E3 := hP.lift
 have hg : Continuous g :=
  (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr hγ
 have hginj : Function.Injective g := by
  intro x y hxy
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨k, hk⟩ := hinj s t hxy
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩)
  rw [hk]
  simp
 have hemb := hg.isClosedEmbedding hginj
 have hex : ∀ θ, ∃ x : AddCircle (1 : ℝ), g x = β θ := by
  intro θ
  obtain ⟨t, ht⟩ := hrange ⟨θ, rfl⟩
  exact ⟨(t : AddCircle (1 : ℝ)), ht⟩
 choose b hb using hex
 have hbc : Continuous b := by
  rw [hemb.isEmbedding.continuous_iff]
  have hgb : g ∘ b = β := funext hb
  rw [hgb]
  exact hβ
 obtain ⟨t0, ht0⟩ := QuotientAddGroup.mk_surjective (b 0)
 obtain ⟨F, ⟨_, hF⟩, _⟩ :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts ⟨b, hbc⟩ 0 t0 ht0
 refine ⟨F, F.continuous, fun θ => ?_⟩
 have h1 : ((F θ : ℝ) : AddCircle (1 : ℝ)) = b θ := congrFun hF θ
 have h2 : g ((F θ : ℝ) : AddCircle (1 : ℝ)) = β θ := by
  rw [h1]
  exact hb θ
 exact h2
lemma lift_hasDerivAt {γ β : ℝ -> E3} {τ : ℝ -> ℝ} (hγ : ContDiff ℝ 1 γ)
  (hγ' : ∀ t, deriv γ t ≠ 0) (hβ : ContDiff ℝ 1 β) (hτ : Continuous τ)
  (h : ∀ θ, γ (τ θ) = β θ) (θ : ℝ) :
  HasDerivAt τ ((inner ℝ (deriv γ (τ θ)) (deriv γ (τ θ)))⁻¹ *
   inner ℝ (deriv γ (τ θ)) (deriv β θ)) θ := by
 let L : E3 →L[ℝ] ℝ := innerSL ℝ (deriv γ (τ θ))
 have hs : HasStrictDerivAt γ (deriv γ (τ θ)) (τ θ) :=
  hγ.contDiffAt.hasStrictDerivAt one_ne_zero
 have hs2 : HasStrictDerivAt (fun t => L (γ t)) (L (deriv γ (τ θ))) (τ θ) :=
  L.hasStrictFDerivAt.comp_hasStrictDerivAt (τ θ) hs
 have hne : L (deriv γ (τ θ)) ≠ 0 := by
  change inner ℝ (deriv γ (τ θ)) (deriv γ (τ θ)) ≠ (0 : ℝ)
  exact inner_self_ne_zero.mpr (hγ' _)
 obtain ⟨g, hleft, hg⟩ : ∃ g : ℝ -> ℝ, (∀ᶠ x in 𝓝 (τ θ), g (L (γ x)) = x) /\
   HasDerivAt g (L (deriv γ (τ θ)))⁻¹ (L (γ (τ θ))) :=
  ⟨_, hs2.eventually_left_inverse hne, (hs2.to_localInverse hne).hasDerivAt⟩
 have hb : HasDerivAt (fun x => L (β x)) (L (deriv β θ)) θ :=
  L.hasFDerivAt.comp_hasDerivAt θ ((hβ.differentiable one_ne_zero θ).hasDerivAt)
 rw [h θ] at hg
 have hcomp : HasDerivAt (fun x => g (L (β x)))
   ((L (deriv γ (τ θ)))⁻¹ * L (deriv β θ)) θ :=
  HasDerivAt.comp θ (h₂ := g) (h := fun x => L (β x)) hg hb
 have hev : τ =ᶠ[𝓝 θ] fun x => g (L (β x)) := by
  have h3 := (hτ.tendsto θ).eventually hleft
  filter_upwards [h3] with x hx
  rw [<- h x]
  exact hx.symm
 exact hcomp.congr_of_eventuallyEq hev
theorem exists_lift {γ β : ℝ -> E3} (hγ : ContDiff ℝ 1 γ) (hper : ∀ t, γ (t + 1) = γ t)
  (hinj : ∀ s t, γ s = γ t -> ∃ k : ℤ, s = t + k) (hγ' : ∀ t, deriv γ t ≠ 0)
  (hβ : ContDiff ℝ 1 β) (hβper : ∀ θ, β (θ + 2 * π) = β θ) (hβ' : ∀ θ, deriv β θ ≠ 0)
  (hrange : Set.range β ⊆ Set.range γ) :
  ∃ (τ τ' : ℝ -> ℝ) (n : ℤ), n ≠ 0 /\ Continuous τ' /\ (∀ θ, HasDerivAt τ (τ' θ) θ) /\
   (∀ θ, β θ = γ (τ θ)) /\ (∀ θ, deriv β θ = τ' θ • deriv γ (τ θ)) /\
   ((∀ θ, 0 < τ' θ) ∨ (∀ θ, τ' θ < 0)) /\ ∀ θ, τ (θ + 2 * π) = τ θ + n := by
 obtain ⟨τ, hτ, h⟩ := exists_continuous_lift hγ.continuous hper hinj hβ.continuous hrange
 let τ' : ℝ -> ℝ := fun θ => (inner ℝ (deriv γ (τ θ)) (deriv γ (τ θ)))⁻¹ *
  inner ℝ (deriv γ (τ θ)) (deriv β θ)
 have hd : ∀ θ, HasDerivAt τ (τ' θ) θ := fun θ => lift_hasDerivAt hγ hγ' hβ hτ h θ
 have hγc : Continuous (fun θ => deriv γ (τ θ)) := (hγ.continuous_deriv le_rfl).comp hτ
 have hβc : Continuous (deriv β) := hβ.continuous_deriv le_rfl
 have hinner : ∀ θ, inner ℝ (deriv γ (τ θ)) (deriv γ (τ θ)) ≠ (0 : ℝ) :=
  fun θ => inner_self_ne_zero.mpr (hγ' _)
 have hc1 : Continuous (fun θ => (inner ℝ (deriv γ (τ θ)) (deriv γ (τ θ)) : ℝ)) :=
  hγc.inner hγc
 have hc2 : Continuous (fun θ => (inner ℝ (deriv γ (τ θ)) (deriv β θ) : ℝ)) :=
  hγc.inner hβc
 have hτ'c : Continuous τ' := (hc1.inv₀ hinner).mul hc2
 have hchain : ∀ θ, deriv β θ = τ' θ • deriv γ (τ θ) := by
  intro θ
  have h1 : HasDerivAt (fun x => γ (τ x)) (τ' θ • deriv γ (τ θ)) θ :=
   HasDerivAt.scomp θ ((hγ.differentiable one_ne_zero (τ θ)).hasDerivAt) (hd θ)
  have h2 : (fun x => γ (τ x)) = β := funext h
  rw [h2] at h1
  exact h1.deriv
 have hne : ∀ θ, τ' θ ≠ 0 := by
  intro θ h0
  apply hβ' θ
  rw [hchain θ, h0, zero_smul]
 have hsign := sign_of_ne_zero hτ'c hne
 have hk : ∀ θ, ∃ k : ℤ, τ (θ + 2 * π) = τ θ + k := fun θ =>
  hinj _ _ (by rw [h, h, hβper])
 choose k hk using hk
 have hkc : Continuous (fun θ => ((k θ : ℤ) : ℝ)) := by
  have hkeq : (fun θ => ((k θ : ℤ) : ℝ)) = fun θ => τ (θ + 2 * π) - τ θ := by
   funext θ
   rw [hk θ]
   ring
  rw [hkeq]
  exact (hτ.comp (continuous_id.add continuous_const)).sub hτ
 have hkc' : Continuous k :=
  Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr hkc
 have hkconst : ∀ θ, k θ = k 0 := fun θ =>
  PreconnectedSpace.constant inferInstance hkc'
 have hpi_pos : (0 : ℝ) < 2 * π := by positivity
 have hk0 : k 0 ≠ 0 := by
  intro h0
  have h1 := hk 0
  rw [h0, Int.cast_zero, add_zero] at h1
  rcases hsign with hs | hs
  ·have hm : StrictMono τ := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]
    exact hs x
   have h2 := hm (show (0 : ℝ) < 0 + 2 * π by linarith)
   linarith
  ·have hm : StrictAnti τ := strictAnti_of_deriv_neg fun x => by
    rw [(hd x).deriv]
    exact hs x
   have h2 := hm (show (0 : ℝ) < 0 + 2 * π by linarith)
   linarith
 refine ⟨τ, τ', k 0, hk0, hτ'c, hd, fun θ => (h θ).symm, hchain, hsign, fun θ => ?_⟩
 rw [hk θ, hkconst θ]
lemma integral_lift {G τ τ' : ℝ -> ℝ} {n : ℤ} (hG : Continuous G) (hGper : ∀ t, G (t + 1) = G t)
  (hτ'c : Continuous τ') (hd : ∀ θ, HasDerivAt τ (τ' θ) θ)
  (hn : ∀ θ, τ (θ + 2 * π) = τ θ + n) :
  (∫ θ in (0 : ℝ)..(2 * π), G (τ θ) * τ' θ) = n * ∫ t in (0 : ℝ)..1, G t := by
 have h1 : (∫ θ in (0 : ℝ)..(2 * π), G (τ θ) * τ' θ) = ∫ t in τ 0..τ (2 * π), G t :=
  intervalIntegral.integral_comp_mul_deriv (fun x _ => hd x) hτ'c.continuousOn hG
 have h2 : τ (2 * π) = τ 0 + n • (1 : ℝ) := by
  have h3 := hn 0
  rw [zero_add] at h3
  rw [h3]
  simp
 have hP : Function.Periodic G 1 := hGper
 rw [h1, h2, hP.intervalIntegral_add_zsmul_eq n (τ 0) (fun a b => hG.intervalIntegrable a b),
  hP.intervalIntegral_add_eq (τ 0) 0, zero_add, zsmul_eq_mul]
lemma eq_of_abs_integral_eq {f g : ℝ -> ℝ} {T : ℝ} (hT : 0 < T) (hf : Continuous f)
  (hg : Continuous g) (hfg : ∀ x, |f x| <= g x)
  (h : |∫ x in (0 : ℝ)..T, f x| = ∫ x in (0 : ℝ)..T, g x) :
  (∀ x ∈ Set.Icc 0 T, f x = g x) ∨ (∀ x ∈ Set.Icc 0 T, f x = -g x) := by
 have key : ∀ k : ℝ -> ℝ, Continuous k -> (∀ x, 0 <= k x) -> (∫ x in (0 : ℝ)..T, k x) = 0 ->
   ∀ x ∈ Set.Icc 0 T, k x = 0 := by
  intro k hk hk0 hint x hx
  by_contra hne
  have hpos : 0 < k x := lt_of_le_of_ne (hk0 x) (Ne.symm hne)
  have h1 := intervalIntegral.integral_pos hT hk.continuousOn (fun y _ => hk0 y) ⟨x, hx, hpos⟩
  linarith
 have hif : IntervalIntegrable f volume 0 T := hf.intervalIntegrable 0 T
 have hig : IntervalIntegrable g volume 0 T := hg.intervalIntegrable 0 T
 rcases abs_choice (∫ x in (0 : ℝ)..T, f x) with hc | hc
 ·left
  intro x hx
  have h2 : (∫ x in (0 : ℝ)..T, (g x - f x)) = 0 := by
   rw [intervalIntegral.integral_sub hig hif]
   linarith
  have h3 : g x - f x = 0 := key (fun x => g x - f x) (hg.sub hf)
   (fun y => sub_nonneg.mpr ((le_abs_self _).trans (hfg y))) h2 x hx
  linarith
 ·right
  intro x hx
  have h2 : (∫ x in (0 : ℝ)..T, (g x + f x)) = 0 := by
   rw [intervalIntegral.integral_add hig hif]
   linarith
  have h3 : g x + f x = 0 := key (fun x => g x + f x) (hg.add hf)
   (fun y => by
    have h4 := neg_abs_le (f y)
    have h5 := hfg y
    change 0 <= g y + f y
    linarith) h2 x hx
  linarith
lemma polar_add_two_pi (θ : ℝ) : polar 1 (θ + 2 * π) = polar 1 θ := by
 simp only [polar, Real.cos_add_two_pi, Real.sin_add_two_pi]
lemma flux_add_two_pi (u : E2 -> E3) (θ : ℝ) : flux u (θ + 2 * π) = flux u θ := by
 simp only [flux, polar_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
lemma contDiff_polar_one : ContDiff ℝ 1 (fun θ : ℝ => polar 1 θ) := by
 unfold polar
 exact ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const).add
  ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)
lemma cont_co {f : ℝ -> E3} (hf : Continuous f) (j : Fin 3) :
  Continuous (fun t => f t j) :=
 (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp hf
lemma exists_polar {p : E2} (hp : p ∈ S1) : ∃ θ : ℝ, p = polar 1 θ := by
 have h1 : ‖p‖ = 1 := by
  rw [S1, Metric.mem_sphere, dist_zero_right] at hp
  exact hp
 have h2 : p 0 ^ 2 + p 1 ^ 2 = 1 := by
  have h3 := EuclideanSpace.real_norm_sq_eq p
  rw [h1, Fin.sum_univ_two] at h3
  linarith
 obtain ⟨x, hx0, hx1⟩ : ∃ x : ℂ, x.re = p 0 /\ x.im = p 1 := ⟨⟨p 0, p 1⟩, rfl, rfl⟩
 have hx : ‖x‖ = 1 := by
  have h3 : ‖x‖ ^ 2 = 1 := by
   rw [Complex.sq_norm, Complex.normSq_apply, hx0, hx1]
   linarith
  have h0 := norm_nonneg x
  nlinarith
 have hxne : x ≠ 0 := by
  intro h
  rw [h, norm_zero] at hx
  exact zero_ne_one hx
 have hcos := Complex.cos_arg hxne
 have hsin := Complex.sin_arg x
 rw [hx, div_one, hx0] at hcos
 rw [hx, div_one, hx1] at hsin
 refine ⟨Complex.arg x, ?_⟩
 ext i
 fin_cases i
 ·change p 0 = polar 1 (Complex.arg x) 0
  rw [polar_apply_zero, hcos, one_mul]
 ·change p 1 = polar 1 (Complex.arg x) 1
  rw [polar_apply_one, hsin, one_mul]
lemma disk_integrals {H : ℝ} (hH : 0 < H) {γ : ℝ -> E3} (hγ : ContDiff ℝ ∞ γ)
  (hper : ∀ t, γ (t + 1) = γ t) (hinj : ∀ s t, γ s = γ t -> ∃ k : ℤ, s = t + k)
  (hhor : ∀ t, (deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2 ≠ 0)
  {u : E2 -> E3} (hu : IsCMCDisk H γ u) :
  Continuous (flux u) /\ Continuous (bvel u) /\
  (∀ θ, 0 < Real.sqrt ((bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2)) /\
  ∃ (s : ℝ) (n : ℤ), n ≠ 0 /\ |s| = H /\
   (∫ θ in (0 : ℝ)..(2 * π), flux u θ) =
    s * (n * ∫ t in (0 : ℝ)..1, (γ t 0 * deriv γ t 1 - γ t 1 * deriv γ t 0)) /\
   (∫ θ in (0 : ℝ)..(2 * π), Real.sqrt ((bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2)) =
    |(n : ℝ)| * ∫ t in (0 : ℝ)..1, Real.sqrt ((deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2) := by
 obtain ⟨⟨U, hUo, hDU, huS⟩, huI, huH, hub⟩ := hu
 obtain ⟨hcd, hwc, hfc, s, hs, hint⟩ := flux_identity hH hUo hDU huS huI huH
 have hmem : ∀ θ, polar 1 θ ∈ D2 := fun θ => pol_D2 zero_le_one le_rfl θ
 have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by simp)
 have hγ' : ∀ t, deriv γ t ≠ 0 := by
  intro t h0
  apply hhor t
  rw [h0]
  simp
 have hβ : ContDiff ℝ 1 (fun θ => u (polar 1 θ)) :=
  (huS.of_le (by simp)).comp_contDiff contDiff_polar_one (fun θ => hDU (hmem θ))
 have hdβ : ∀ θ, deriv (fun θ => u (polar 1 θ)) θ = bvel u θ := fun θ => (hcd θ).deriv
 have hβr : Set.range (fun θ => u (polar 1 θ)) ⊆ Set.range γ := by
  rintro _ ⟨θ, rfl⟩
  rw [<- hub]
  exact ⟨polar 1 θ, pol1_S1 θ, rfl⟩
 obtain ⟨τ, τ', n, hn0, hτ'c, hd, hlift, hw', hsign, hn⟩ :=
  exists_lift hγ1 hper hinj hγ' hβ (fun θ => by simp only [polar_add_two_pi])
   (fun θ => by rw [hdβ]; exact bvel_ne_zero (huI _ (hmem θ))) hβr
 have hw : ∀ θ, bvel u θ = τ' θ • deriv γ (τ θ) := fun θ => (hdβ θ).symm.trans (hw' θ)
 have hul : ∀ θ, u (polar 1 θ) = γ (τ θ) := hlift
 have hτ'ne : ∀ θ, τ' θ ≠ 0 := by
  intro θ h0
  rcases hsign with h | h
  ·exact (h θ).ne' h0
  ·exact (h θ).ne h0
 have hdc : Continuous (deriv γ) := hγ1.continuous_deriv le_rfl
 have hdper : ∀ t, deriv γ (t + 1) = deriv γ t := by
  intro t
  have h1 : (fun x => γ (x + 1)) = γ := funext hper
  have h2 := deriv_comp_add_const γ 1 t
  rw [h1] at h2
  exact h2.symm
 have hsq : ∀ θ, (bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2 =
   (τ' θ) ^ 2 * ((deriv γ (τ θ) 0) ^ 2 + (deriv γ (τ θ) 1) ^ 2) := by
  intro θ
  rw [hw θ]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring
 have hsqrt : ∀ θ, Real.sqrt ((bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2) =
   |τ' θ| * Real.sqrt ((deriv γ (τ θ) 0) ^ 2 + (deriv γ (τ θ) 1) ^ 2) := by
  intro θ
  rw [hsq θ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
 have hA := integral_lift (G := fun t => γ t 0 * deriv γ t 1 - γ t 1 * deriv γ t 0)
  (((cont_co hγ1.continuous 0).mul (cont_co hdc 1)).sub
   ((cont_co hγ1.continuous 1).mul (cont_co hdc 0)))
  (fun t => by simp only [hper, hdper]) hτ'c hd hn
 have hL := integral_lift
  (G := fun t => Real.sqrt ((deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2))
  ((((cont_co hdc 0).pow 2).add ((cont_co hdc 1).pow 2)).sqrt)
  (fun t => by simp only [hdper]) hτ'c hd hn
 have hI : 0 <= ∫ t in (0 : ℝ)..1, Real.sqrt ((deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2) :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
 have h0 : 0 <= ∫ θ in (0 : ℝ)..(2 * π), Real.sqrt ((bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2) :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => Real.sqrt_nonneg _
 refine ⟨hfc, hwc, fun θ => ?_, s, n, hn0, hs, ?_, ?_⟩
 ·rw [hsqrt θ]
  exact mul_pos (abs_pos.mpr (hτ'ne θ))
   (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (hhor (τ θ)).symm))
 ·rw [hint, <- hA]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  change u (polar 1 θ) 0 * bvel u θ 1 - u (polar 1 θ) 1 * bvel u θ 0 =
   (γ (τ θ) 0 * deriv γ (τ θ) 1 - γ (τ θ) 1 * deriv γ (τ θ) 0) * τ' θ
  rw [hw θ, hul θ]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring
 ·have hcase : (∫ θ in (0 : ℝ)..(2 * π),
     Real.sqrt ((bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2)) =
     n * (∫ t in (0 : ℝ)..1, Real.sqrt ((deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2)) ∨
    (∫ θ in (0 : ℝ)..(2 * π), Real.sqrt ((bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2)) =
     -(n * ∫ t in (0 : ℝ)..1, Real.sqrt ((deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2)) := by
   rcases hsign with h | h
   ·left
    rw [<- hL]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change Real.sqrt ((bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2) =
     Real.sqrt ((deriv γ (τ θ) 0) ^ 2 + (deriv γ (τ θ) 1) ^ 2) * τ' θ
    rw [hsqrt θ, abs_of_pos (h θ), mul_comm]
   ·right
    rw [<- hL, <- intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change Real.sqrt ((bvel u θ 0) ^ 2 + (bvel u θ 1) ^ 2) =
     -(Real.sqrt ((deriv γ (τ θ) 0) ^ 2 + (deriv γ (τ θ) 1) ^ 2) * τ' θ)
    rw [hsqrt θ, abs_of_neg (h θ)]
    ring
  rw [<- abs_of_nonneg h0]
  rcases hcase with h | h
  ·rw [h, abs_mul, abs_of_nonneg hI]
  ·rw [h, abs_neg, abs_mul, abs_of_nonneg hI]
theorem flux_rigidity {H : ℝ} (hH : 0 < H) {γ : ℝ -> E3} (hγ : ContDiff ℝ ∞ γ)
  (hper : ∀ t, γ (t + 1) = γ t) (hinj : ∀ s t, γ s = γ t -> ∃ k : ℤ, s = t + k)
  (hhor : ∀ t, (deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2 ≠ 0)
  {u₁ : E2 -> E3} (hu₁ : IsCMCDisk H γ u₁)
  (hv : ∀ p ∈ S1, cross3 (pderiv2 0 u₁ p) (pderiv2 1 u₁ p) 2 = 0)
  (hpos : ∀ θ, 0 < flux u₁ θ) {u₂ : E2 -> E3} (hu₂ : IsCMCDisk H γ u₂) :
  (∀ p ∈ S1, cross3 (pderiv2 0 u₂ p) (pderiv2 1 u₂ p) 2 = 0) /\
   ((∀ θ, 0 < flux u₂ θ) ∨ (∀ θ, flux u₂ θ < 0)) := by
 obtain ⟨_, _, _, s1, n1, hn1, hs1, hi1, hl1⟩ := disk_integrals hH hγ hper hinj hhor hu₁
 obtain ⟨hf2, hb2, hp2, s2, n2, _, hs2, hi2, hl2⟩ := disk_integrals hH hγ hper hinj hhor hu₂
 have hmem : ∀ θ, polar 1 θ ∈ D2 := fun θ => pol_D2 zero_le_one le_rfl θ
 have hpi : (0 : ℝ) < 2 * π := by positivity
 have hIL : 0 <= ∫ t in (0 : ℝ)..1, Real.sqrt ((deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2) :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
 have h1 : (∫ θ in (0 : ℝ)..(2 * π), flux u₁ θ) =
   ∫ θ in (0 : ℝ)..(2 * π), Real.sqrt ((bvel u₁ θ 0) ^ 2 + (bvel u₁ θ 1) ^ 2) := by
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h2 := (abs_flux_eq_iff (hu₁.2.1 _ (hmem θ))).mpr (hv _ (pol1_S1 θ))
  rw [abs_of_pos (hpos θ)] at h2
  exact h2
 rw [hi1, hl1] at h1
 generalize (∫ t in (0 : ℝ)..1, Real.sqrt ((deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2)) = IL
  at hIL h1 hl2
 generalize (∫ t in (0 : ℝ)..1, (γ t 0 * deriv γ t 1 - γ t 1 * deriv γ t 0)) = IA at h1 hi2
 have h3 : IL = H * |IA| := by
  have h4 := congrArg abs h1
  rw [abs_mul, abs_mul, abs_mul, hs1, abs_abs, abs_of_nonneg hIL] at h4
  have h5 : (0 : ℝ) < |(n1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn1)
  have h6 : |(n1 : ℝ)| * IL = |(n1 : ℝ)| * (H * |IA|) := by
   rw [<- h4]
   ring
  exact mul_left_cancel₀ h5.ne' h6
 have h6 : |∫ θ in (0 : ℝ)..(2 * π), flux u₂ θ| =
   ∫ θ in (0 : ℝ)..(2 * π), Real.sqrt ((bvel u₂ θ 0) ^ 2 + (bvel u₂ θ 1) ^ 2) := by
  rw [hi2, hl2, abs_mul, abs_mul, hs2, h3]
  ring
 have hgc : Continuous
   (fun θ => Real.sqrt ((bvel u₂ θ 0) ^ 2 + (bvel u₂ θ 1) ^ 2)) :=
  (((cont_co hb2 0).pow 2).add ((cont_co hb2 1).pow 2)).sqrt
 have hdich := eq_of_abs_integral_eq hpi hf2 hgc
  (fun θ => abs_flux_le (hu₂.2.1 _ (hmem θ))) h6
 have hred : ∀ θ : ℝ, ∃ φ ∈ Set.Icc (0 : ℝ) (2 * π),
   polar 1 θ = polar 1 φ /\ flux u₂ θ = flux u₂ φ := by
  intro θ
  have hP : Function.Periodic (fun θ => (polar 1 θ, flux u₂ θ)) (2 * π) := fun x => by
   simp only [polar_add_two_pi, flux_add_two_pi]
  obtain ⟨φ, hφ, heq⟩ := hP.exists_mem_Ico₀ hpi θ
  exact ⟨φ, Set.Ico_subset_Icc_self hφ, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
 constructor
 ·intro p hp
  obtain ⟨θ, rfl⟩ := exists_polar hp
  obtain ⟨φ, hφ, hpol, _⟩ := hred θ
  rw [hpol]
  refine (abs_flux_eq_iff (hu₂.2.1 _ (hmem φ))).mp ?_
  rcases hdich with h | h
  ·rw [h φ hφ, abs_of_pos (hp2 φ)]
  ·rw [h φ hφ, abs_neg, abs_of_pos (hp2 φ)]
 ·rcases hdich with h | h
  ·left
   intro θ
   obtain ⟨φ, hφ, _, hfl⟩ := hred θ
   rw [hfl, h φ hφ]
   exact hp2 φ
  ·right
   intro θ
   obtain ⟨φ, hφ, _, hfl⟩ := hred θ
   rw [hfl, h φ hφ]
   exact neg_lt_zero.mpr (hp2 φ)
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
lemma lw_bound {s e : ℝ} (hs : 0 <= s) (he : 0 < e) :
  0 <= e * s / (s + e) ^ 2 /\ e * s / (s + e) ^ 2 <= 1 := by
 have h : 0 < (s + e) ^ 2 := by positivity
 refine ⟨by positivity, ?_⟩
 rw [div_le_one h]
 nlinarith [mul_nonneg he.le hs, sq_nonneg s, sq_nonneg e]
lemma lw_lim {s : ℝ} (hs : 0 <= s) :
  Tendsto (fun e : ℝ => e * s / (s + e) ^ 2) (𝓝[>] 0) (𝓝 0) := by
 rcases eq_or_lt_of_le hs with h | h
 ·subst h
  simp
 ·have hc : ContinuousAt (fun e : ℝ => e * s / (s + e) ^ 2) 0 := by
   refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
   simpa using h.ne'
  have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using h2
lemma lw_sect {g : ℝ -> ℝ -> ℝ} (hg : Continuous (Function.uncurry g)) (r : ℝ) :
  Continuous (fun θ => g r θ) := by
 have h : Continuous (fun θ : ℝ => (r, θ)) := by fun_prop
 exact hg.comp h
lemma lw_cont {σ : ℝ -> ℝ -> ℝ} (hσ : Continuous (Function.uncurry σ))
  (h0 : ∀ r θ, 0 <= σ r θ) {e : ℝ} (he : 0 < e) :
  Continuous (Function.uncurry fun r θ => e * σ r θ / (σ r θ + e) ^ 2) := by
 have h1 : Continuous fun p : ℝ × ℝ => σ p.1 p.2 := hσ
 have h2 : Continuous fun p : ℝ × ℝ => e * σ p.1 p.2 / (σ p.1 p.2 + e) ^ 2 := by
  refine (continuous_const.mul h1).div ((h1.add continuous_const).pow 2) fun p => ?_
  have := h0 p.1 p.2
  positivity
 exact h2
lemma lw_tendsto {σ : ℝ -> ℝ -> ℝ} (hσ : Continuous (Function.uncurry σ))
  (h0 : ∀ r θ, 0 <= σ r θ) {c : ℝ} (hc : 0 <= c) :
  Tendsto (fun e : ℝ => ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..c, e * σ r θ / (σ r θ + e) ^ 2)
   (𝓝[>] 0) (𝓝 0) := by
 have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
 have hb : ∀ e : ℝ, 0 < e -> ∀ r θ, ‖e * σ r θ / (σ r θ + e) ^ 2‖ <= 1 := by
  intro e he r θ
  rw [Real.norm_eq_abs, abs_of_nonneg (lw_bound (h0 r θ) he).1]
  exact (lw_bound (h0 r θ) he).2
 have hin : ∀ r, Tendsto (fun e : ℝ => ∫ θ in (0 : ℝ)..c, e * σ r θ / (σ r θ + e) ^ 2)
   (𝓝[>] 0) (𝓝 0) := by
  intro r
  have h : Tendsto (fun e : ℝ => ∫ θ in (0 : ℝ)..c, e * σ r θ / (σ r θ + e) ^ 2)
    (𝓝[>] 0) (𝓝 (∫ _θ in (0 : ℝ)..c, (0 : ℝ))) := by
   refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
   ·filter_upwards [hpos] with e he
    exact (lw_sect (lw_cont hσ h0 he) r).aestronglyMeasurable
   ·filter_upwards [hpos] with e he
    exact Eventually.of_forall fun θ _ => hb e he r θ
   ·exact intervalIntegrable_const
   ·exact Eventually.of_forall fun θ _ => lw_lim (h0 r θ)
  simpa using h
 have h : Tendsto (fun e : ℝ => ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..c,
   e * σ r θ / (σ r θ + e) ^ 2) (𝓝[>] 0) (𝓝 (∫ _r in (0 : ℝ)..1, (0 : ℝ))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
   (fun _ => c) ?_ ?_ ?_ ?_
  ·filter_upwards [hpos] with e he
   exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (lw_cont hσ h0 he) 0 c).aestronglyMeasurable
  ·filter_upwards [hpos] with e he
   refine Eventually.of_forall fun r _ => ?_
   have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := c) (C := 1)
    (f := fun θ => e * σ r θ / (σ r θ + e) ^ 2) (fun θ _ => hb e he r θ)
   rwa [sub_zero, abs_of_nonneg hc, one_mul] at h1
  ·exact intervalIntegrable_const
  ·exact Eventually.of_forall fun r _ => hin r
 simpa using h
lemma lw_lower {σ J : ℝ -> ℝ -> ℝ} (hσ : Continuous (Function.uncurry σ))
  (hJ : Continuous (Function.uncurry J)) (h0 : ∀ r θ, 0 <= σ r θ) {K c e : ℝ}
  (hc : 0 <= c) (he : 0 < e) (hK : 0 <= K) (hJK : ∀ r θ, -(K * σ r θ) <= J r θ) :
  -(2 * K) * (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..c, e * σ r θ / (σ r θ + e) ^ 2) <=
   ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..c, r * (2 * e * J r θ / (σ r θ + e) ^ 2) := by
 have hg := lw_cont hσ h0 he
 have hJ' : Continuous
   (Function.uncurry fun r θ => r * (2 * e * J r θ / (σ r θ + e) ^ 2)) := by
  have h1 : Continuous fun p : ℝ × ℝ => σ p.1 p.2 := hσ
  have h2 : Continuous fun p : ℝ × ℝ => J p.1 p.2 := hJ
  have h3 : Continuous fun p : ℝ × ℝ =>
    p.1 * (2 * e * J p.1 p.2 / (σ p.1 p.2 + e) ^ 2) := by
   refine continuous_fst.mul
    ((continuous_const.mul h2).div ((h1.add continuous_const).pow 2) fun p => ?_)
   have := h0 p.1 p.2
   positivity
  exact h3
 rw [<- intervalIntegral.integral_const_mul]
 refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun r hr => ?_
 ·exact (continuous_const.mul
   (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 c)).intervalIntegrable _ _
 ·exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
   hJ' 0 c).intervalIntegrable _ _
 ·rw [<- intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hc ?_ ?_ fun θ _ => ?_
  ·exact (continuous_const.mul (lw_sect hg r)).intervalIntegrable _ _
  ·exact (lw_sect hJ' r).intervalIntegrable _ _
  ·have hs := h0 r θ
   have hD : 0 < (σ r θ + e) ^ 2 := by positivity
   have a1 : r * (-(K * σ r θ)) <= r * J r θ := mul_le_mul_of_nonneg_left (hJK r θ) hr.1
   have a2 : r * (K * σ r θ) <= 1 * (K * σ r θ) :=
    mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hK hs)
   have a3 : -(K * σ r θ) <= r * J r θ := by linarith
   have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 <= 2 * e)
   have e1' : -(2 * K) * (e * σ r θ / (σ r θ + e) ^ 2) =
     (2 * e * -(K * σ r θ)) / (σ r θ + e) ^ 2 := by ring
   have e2' : r * (2 * e * J r θ / (σ r θ + e) ^ 2) =
     (2 * e * (r * J r θ)) / (σ r θ + e) ^ 2 := by ring
   rw [e1', e2']
   exact div_le_div_of_nonneg_right a4 hD.le
lemma lw_bdry {N ρ : ℝ -> ℝ} (hN : Continuous N) (hρ : Continuous ρ)
  (hpos : ∀ θ, 0 < ρ θ) (c : ℝ) :
  Tendsto (fun e : ℝ => ∫ θ in (0 : ℝ)..c, N θ / (ρ θ + e)) (𝓝[>] 0)
   (𝓝 (∫ θ in (0 : ℝ)..c, N θ / ρ θ)) := by
 have he0 : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
 refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
  (fun θ => ‖N θ / ρ θ‖) ?_ ?_ ?_ ?_
 ·filter_upwards [he0] with e he
  exact (hN.div (hρ.add continuous_const) fun θ => (add_pos (hpos θ) he).ne').aestronglyMeasurable
 ·filter_upwards [he0] with e he
  refine Eventually.of_forall fun θ _ => ?_
  rw [norm_div, norm_div]
  have h1 := hpos θ
  have h2 : ‖ρ θ‖ <= ‖ρ θ + e‖ := by
   rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1, abs_of_pos (add_pos h1 he)]
   linarith
  exact div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr h1.ne') h2
 ·exact (hN.div hρ fun θ => (hpos θ).ne').norm.intervalIntegrable _ _
 ·refine Eventually.of_forall fun θ _ => ?_
  have hc : ContinuousAt (fun e : ℝ => N θ / (ρ θ + e)) 0 := by
   refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
   simpa using (hpos θ).ne'
  have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using h2
lemma lw_alg (A B X Y Q : ℂ) {m K : ℝ} (hm : 0 < m)
  (hAB : m <= ((starRingEnd ℂ) A * B).im) (h : ‖A * X + B * Y‖ <= K * ‖Q‖) :
  -(K ^ 2 / (4 * m) * (Q.re * Q.re + Q.im * Q.im)) <= X.re * Y.im - X.im * Y.re := by
 have h2 : ‖A * X + B * Y‖ ^ 2 <= K ^ 2 * ‖Q‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow] at h1
 rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h2
 simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at h2
 simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hAB
 have h3 : 0 <= (A.re * X.re + A.im * X.im + B.re * Y.re + B.im * Y.im) ^ 2 +
   (A.re * X.im - A.im * X.re + B.re * Y.im - B.im * Y.re) ^ 2 := by positivity
 have h4 : -(K ^ 2 * (Q.re * Q.re + Q.im * Q.im)) <=
   4 * ((A.re * B.im + -A.im * B.re) * (X.re * Y.im - X.im * Y.re)) := by
  nlinarith only [h2, h3]
 have hrho : 0 <= Q.re * Q.re + Q.im * Q.im := by
  nlinarith only [mul_self_nonneg Q.re, mul_self_nonneg Q.im]
 rcases le_total 0 (X.re * Y.im - X.im * Y.re) with hJ | hJ
 ·have : 0 <= K ^ 2 / (4 * m) * (Q.re * Q.re + Q.im * Q.im) := by positivity
  linarith
 ·have h5 := mul_le_mul_of_nonpos_right hAB hJ
  have e1' : -(K ^ 2 / (4 * m) * (Q.re * Q.re + Q.im * Q.im)) =
    -(K ^ 2 * (Q.re * Q.re + Q.im * Q.im)) / (4 * m) := by ring
  rw [e1', div_le_iff₀ (by positivity)]
  linarith
lemma cdo_pdS {U : Set E2} (hU : IsOpen U) {u : E2 -> ℝ}
  (hu : ContDiffOn ℝ ∞ u U) (j : Fin 2) :
  ContDiffOn ℝ ∞ (pdS j u) U := by
 have hfd : ContDiffOn ℝ ∞ (fderiv ℝ u) U := by
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ u U) U :=
   hu.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
  refine h1.congr fun p hp => ?_
  exact (fderivWithin_of_isOpen hU hp).symm
 exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn hfd
lemma pdS_symm {U : Set E2} (hU : IsOpen U) {u : E2 -> ℝ}
  (hu : ContDiffOn ℝ ∞ u U) {p : E2} (hp : p ∈ U) :
  pdS 1 (pdS 0 u) p = pdS 0 (pdS 1 u) p := by
 have hu_at : ContDiffAt ℝ 2 u p :=
  (hu.contDiffAt (hU.mem_nhds hp)).of_le (WithTop.coe_le_coe.mpr le_top)
 have hev : ∀ᶠ q in 𝓝 p, HasFDerivAt u (fderiv ℝ u q) q := by
  filter_upwards [hU.mem_nhds hp] with q hq
  exact ((hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
 have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) p := by
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ u) p := hu_at.fderiv_right (by norm_num)
  exact hfd_cd.differentiableAt one_ne_zero
 have hsymm := second_derivative_symmetric_of_eventually hev hfd_at.hasFDerivAt e1 e0
 have h10 : pdS 1 (pdS 0 u) p = fderiv ℝ (fderiv ℝ u) p e1 e0 := by
  have h := (hfd_at.hasFDerivAt.clm_apply (hasFDerivAt_const e0 p)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ u y e0) p e1 = fderiv ℝ (fderiv ℝ u) p e1 e0
  rw [h]
  simp
 have h01 : pdS 0 (pdS 1 u) p = fderiv ℝ (fderiv ℝ u) p e0 e1 := by
  have h := (hfd_at.hasFDerivAt.clm_apply (hasFDerivAt_const e1 p)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ u y e1) p e0 = fderiv ℝ (fderiv ℝ u) p e0 e1
  rw [h]
  simp
 rw [h10, h01, hsymm]
lemma pdS_quot {a b c d : E2 -> ℝ} {p : E2} (j : Fin 2) (e : ℝ)
  (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
  (hc : DifferentiableAt ℝ c p) (hd : DifferentiableAt ℝ d p)
  (hne : a p * a p + b p * b p + e ≠ 0) :
  pdS j (fun q => (a q * c q - b q * d q) / (a q * a q + b q * b q + e)) p =
   ((pdS j a p * c p + a p * pdS j c p -
      (pdS j b p * d p + b p * pdS j d p)) * (a p * a p + b p * b p + e) -
    (a p * c p - b p * d p) *
     (pdS j a p * a p + a p * pdS j a p +
      (pdS j b p * b p + b p * pdS j b p) + 0)) /
    (a p * a p + b p * b p + e) ^ 2 := by
 have dac : DifferentiableAt ℝ (fun q => a q * c q) p := ha.mul hc
 have dbd : DifferentiableAt ℝ (fun q => b q * d q) p := hb.mul hd
 have daa : DifferentiableAt ℝ (fun q => a q * a q) p := ha.mul ha
 have dbb : DifferentiableAt ℝ (fun q => b q * b q) p := hb.mul hb
 have dnum : DifferentiableAt ℝ (fun q => a q * c q - b q * d q) p := dac.sub dbd
 have ds : DifferentiableAt ℝ (fun q => a q * a q + b q * b q) p := daa.add dbb
 have dden : DifferentiableAt ℝ (fun q => a q * a q + b q * b q + e) p :=
  ds.add (differentiableAt_const e)
 have hnum : pdS j (fun q => a q * c q - b q * d q) p =
   pdS j (fun q => a q * c q) p - pdS j (fun q => b q * d q) p :=
  pdS_sub j dac dbd
 have hs : pdS j (fun q => a q * a q + b q * b q) p =
   pdS j (fun q => a q * a q) p + pdS j (fun q => b q * b q) p :=
  pdS_add j daa dbb
 have hce : pdS j (fun _ : E2 => e) p = 0 := by simp [pdS]
 have hden : pdS j (fun q => a q * a q + b q * b q + e) p =
   pdS j (fun q => a q * a q + b q * b q) p + pdS j (fun _ : E2 => e) p :=
  pdS_add j ds (differentiableAt_const e)
 have hdiv : pdS j
    (fun q => (a q * c q - b q * d q) / (a q * a q + b q * b q + e)) p =
   (pdS j (fun q => a q * c q - b q * d q) p * (a p * a p + b p * b p + e) -
    (a p * c p - b p * d p) * pdS j (fun q => a q * a q + b q * b q + e) p) /
    (a p * a p + b p * b p + e) ^ 2 :=
  pdS_div j dnum dden hne
 rw [hdiv, hnum, hden, hs, hce, pdS_mul j ha hc, pdS_mul j hb hd,
  pdS_mul j ha ha, pdS_mul j hb hb]
noncomputable def lwP (a b : E2 -> ℝ) (e : ℝ) (q : E2) : ℝ :=
 (a q * pdS 1 b q - b q * pdS 1 a q) / (a q * a q + b q * b q + e)
lemma lw_div {U : Set E2} (hU : IsOpen U) {a b : E2 -> ℝ}
  (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) {p : E2} (hp : p ∈ U)
  {e : ℝ} (he : 0 < e) :
  pdS 0 (lwP a b e) p +
   pdS 1 (fun q => (b q * pdS 0 a q - a q * pdS 0 b q) /
    (b q * b q + a q * a q + e)) p =
   2 * e * (pdS 0 a p * pdS 1 b p - pdS 0 b p * pdS 1 a p) /
    (a p * a p + b p * b p + e) ^ 2 := by
 have dd : ∀ f : E2 -> ℝ, ContDiffOn ℝ ∞ f U -> DifferentiableAt ℝ f p := fun f hf =>
  (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp)
 have h1 : a p * a p + b p * b p + e ≠ 0 := by
  have := mul_self_nonneg (a p)
  have := mul_self_nonneg (b p)
  positivity
 have h2 : b p * b p + a p * a p + e ≠ 0 := by
  have := mul_self_nonneg (a p)
  have := mul_self_nonneg (b p)
  positivity
 have hcomm : b p * b p + a p * a p + e = a p * a p + b p * b p + e := by ring
 have q1 : pdS 0 (lwP a b e) p = _ := pdS_quot 0 e (dd a ha) (dd b hb)
  (dd _ (cdo_pdS hU hb 1)) (dd _ (cdo_pdS hU ha 1)) h1
 have q2 := pdS_quot 1 e (dd b hb) (dd a ha)
  (dd _ (cdo_pdS hU ha 0)) (dd _ (cdo_pdS hU hb 0)) h2
 rw [q1, q2, pdS_symm hU ha hp, pdS_symm hU hb hp, hcomm, <- add_div]
 congr 1
 ring
lemma lwP_contDiffOn {U : Set E2} (hU : IsOpen U) {a b : E2 -> ℝ}
  (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) {e : ℝ} (he : 0 < e) (j : Fin 2) :
  ContDiffOn ℝ 1 (fun q => (a q * pdS j b q - b q * pdS j a q) /
   (a q * a q + b q * b q + e)) U := by
 have hle : (1 : WithTop ℕ∞) <= ∞ := by simp
 have ha1 := ha.of_le hle
 have hb1 := hb.of_le hle
 have h1 := (cdo_pdS hU hb j).of_le hle
 have h2 := (cdo_pdS hU ha j).of_le hle
 refine ContDiffOn.div ((ha1.mul h1).sub (hb1.mul h2))
  (((ha1.mul ha1).add (hb1.mul hb1)).add contDiffOn_const) fun q _ => ?_
 have := mul_self_nonneg (a q)
 have := mul_self_nonneg (b q)
 positivity
lemma lw_real {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {a b : E2 -> ℝ}
  (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) {K : ℝ} (hK : 0 <= K)
  (hJK : ∀ p ∈ D2, -(K * (a p * a p + b p * b p)) <=
   pdS 0 a p * pdS 1 b p - pdS 0 b p * pdS 1 a p)
  (hS : ∀ p ∈ S1, 0 < a p * a p + b p * b p) :
  0 <= ∫ θ in (0 : ℝ)..(2 * π),
   (a (polar 1 θ) * (-(1 * Real.sin θ) * pdS 0 b (polar 1 θ) +
     (1 * Real.cos θ) * pdS 1 b (polar 1 θ)) -
    b (polar 1 θ) * (-(1 * Real.sin θ) * pdS 0 a (polar 1 θ) +
     (1 * Real.cos θ) * pdS 1 a (polar 1 θ))) /
    (a (polar 1 θ) * a (polar 1 θ) + b (polar 1 θ) * b (polar 1 θ)) := by
 have hc : (0 : ℝ) <= 2 * π := by positivity
 have hcl : Continuous fun r : ℝ => max 0 (min r 1) := by fun_prop
 have hmem : ∀ x : ℝ × ℝ, polar (max 0 (min x.1 1)) x.2 ∈ D2 := fun x =>
  pol_D2 (le_max_left _ _) (max_le zero_le_one (min_le_right _ _)) _
 have hpc : Continuous fun x : ℝ × ℝ => polar (max 0 (min x.1 1)) x.2 :=
  cont_pol.comp ((hcl.comp continuous_fst).prodMk continuous_snd)
 have key : ∀ f : E2 -> ℝ, ContDiffOn ℝ ∞ f U ->
   Continuous fun x : ℝ × ℝ => f (polar (max 0 (min x.1 1)) x.2) := fun f hf =>
  (hf.continuousOn.mono hDU).comp_continuous hpc hmem
 have hp1 : Continuous fun θ : ℝ => polar 1 θ :=
  cont_pol.comp (by fun_prop : Continuous fun θ : ℝ => ((1 : ℝ), θ))
 have key1 : ∀ f : E2 -> ℝ, ContDiffOn ℝ ∞ f U -> Continuous fun θ : ℝ => f (polar 1 θ) :=
  fun f hf => (hf.continuousOn.mono hDU).comp_continuous hp1
   fun θ => pol_D2 zero_le_one le_rfl θ
 have ha0 := cdo_pdS hU ha 0
 have ha1 := cdo_pdS hU ha 1
 have hb0 := cdo_pdS hU hb 0
 have hb1 := cdo_pdS hU hb 1
 obtain ⟨σ, hσd⟩ : ∃ σ : ℝ -> ℝ -> ℝ, ∀ r θ, σ r θ =
   a (polar (max 0 (min r 1)) θ) * a (polar (max 0 (min r 1)) θ) +
   b (polar (max 0 (min r 1)) θ) * b (polar (max 0 (min r 1)) θ) := ⟨_, fun _ _ => rfl⟩
 obtain ⟨J, hJd⟩ : ∃ J : ℝ -> ℝ -> ℝ, ∀ r θ, J r θ =
   pdS 0 a (polar (max 0 (min r 1)) θ) * pdS 1 b (polar (max 0 (min r 1)) θ) -
   pdS 0 b (polar (max 0 (min r 1)) θ) * pdS 1 a (polar (max 0 (min r 1)) θ) :=
  ⟨_, fun _ _ => rfl⟩
 have hσ : Continuous (Function.uncurry σ) := by
  have h : Function.uncurry σ = fun x : ℝ × ℝ =>
    a (polar (max 0 (min x.1 1)) x.2) * a (polar (max 0 (min x.1 1)) x.2) +
    b (polar (max 0 (min x.1 1)) x.2) * b (polar (max 0 (min x.1 1)) x.2) :=
   funext fun x => hσd x.1 x.2
  rw [h]
  exact ((key a ha).mul (key a ha)).add ((key b hb).mul (key b hb))
 have hJc : Continuous (Function.uncurry J) := by
  have h : Function.uncurry J = fun x : ℝ × ℝ =>
    pdS 0 a (polar (max 0 (min x.1 1)) x.2) *
     pdS 1 b (polar (max 0 (min x.1 1)) x.2) -
    pdS 0 b (polar (max 0 (min x.1 1)) x.2) *
     pdS 1 a (polar (max 0 (min x.1 1)) x.2) :=
   funext fun x => hJd x.1 x.2
  rw [h]
  exact ((key _ ha0).mul (key _ hb1)).sub ((key _ hb0).mul (key _ ha1))
 have h0 : ∀ r θ, 0 <= σ r θ := by
  intro r θ
  rw [hσd]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
 have hJK' : ∀ r θ, -(K * σ r θ) <= J r θ := by
  intro r θ
  rw [hσd, hJd]
  exact hJK _ (hmem (r, θ))
 have hN : Continuous fun θ : ℝ =>
   a (polar 1 θ) * (-(1 * Real.sin θ) * pdS 0 b (polar 1 θ) +
     (1 * Real.cos θ) * pdS 1 b (polar 1 θ)) -
    b (polar 1 θ) * (-(1 * Real.sin θ) * pdS 0 a (polar 1 θ) +
     (1 * Real.cos θ) * pdS 1 a (polar 1 θ)) := by
  have c1 := key1 a ha
  have c2 := key1 b hb
  have c3 := key1 _ ha0
  have c4 := key1 _ ha1
  have c5 := key1 _ hb0
  have c6 := key1 _ hb1
  have cs : Continuous fun θ : ℝ => -(1 * Real.sin θ) :=
   (continuous_const.mul Real.continuous_sin).neg
  have cc : Continuous fun θ : ℝ => 1 * Real.cos θ :=
   continuous_const.mul Real.continuous_cos
  exact (c1.mul ((cs.mul c5).add (cc.mul c6))).sub (c2.mul ((cs.mul c3).add (cc.mul c4)))
 have hρ : Continuous fun θ : ℝ =>
   a (polar 1 θ) * a (polar 1 θ) + b (polar 1 θ) * b (polar 1 θ) :=
  ((key1 a ha).mul (key1 a ha)).add ((key1 b hb).mul (key1 b hb))
 have hB := lw_bdry hN hρ (fun θ => hS _ (pol1_S1 θ)) (2 * π)
 have hT := (lw_tendsto hσ h0 hc).const_mul (-(2 * K))
 rw [mul_zero] at hT
 refine le_of_tendsto_of_tendsto hT hB ?_
 filter_upwards [self_mem_nhdsWithin] with e he
 have he' : 0 < e := he
 refine (lw_lower hσ hJc h0 hc he' hK hJK').trans (le_of_eq ?_)
 have hg := polar_green hU hDU (P := lwP a b e)
  (Q := fun q => (b q * pdS 0 a q - a q * pdS 0 b q) /
    (b q * b q + a q * a q + e))
  (lwP_contDiffOn hU ha hb he' 1) (lwP_contDiffOn hU hb ha he' 0)
 have hL : (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
    r * (2 * e * J r θ / (σ r θ + e) ^ 2)) =
   ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
    r * (pdS 0 (lwP a b e) (polar r θ) +
     pdS 1 (fun q => (b q * pdS 0 a q - a q * pdS 0 b q) /
      (b q * b q + a q * a q + e)) (polar r θ)) := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le zero_le_one] at hr
  have hr' : max 0 (min r 1) = r := by rw [min_eq_left hr.2, max_eq_right hr.1]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h := lw_div hU ha hb (hDU (pol_D2 hr.1 hr.2 θ)) he'
  rw [h, hσd, hJd, hr']
 rw [hL, hg]
 refine intervalIntegral.integral_congr fun θ _ => ?_
 have hcomm : b (polar 1 θ) * b (polar 1 θ) + a (polar 1 θ) * a (polar 1 θ) + e =
   a (polar 1 θ) * a (polar 1 θ) + b (polar 1 θ) * b (polar 1 θ) + e := by ring
 simp only [lwP]
 rw [hcomm]
 ring
theorem lemmaW {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {q A B : E2 -> ℂ}
  (hq : ContDiffOn ℝ ∞ q U) (hA : ContinuousOn A U) (hB : ContinuousOn B U)
  (hAB : ∀ p ∈ D2, 0 < ((starRingEnd ℂ) (A p) * B p).im) {K : ℝ}
  (hPq : ∀ p ∈ D2, ‖A p * fderiv ℝ q p (EuclideanSpace.single 0 1) +
   B p * fderiv ℝ q p (EuclideanSpace.single 1 1)‖ <= K * ‖q p‖)
  (hS : ∀ p ∈ S1, q p ≠ 0) :
  0 <= ∫ θ in (0 : ℝ)..(2 * π),
   ((starRingEnd ℂ) (q (polar 1 θ)) * deriv (fun t => q (polar 1 t)) θ).im /
    ‖q (polar 1 θ)‖ ^ 2 := by
 have hd : ∀ p ∈ U, DifferentiableAt ℝ q p := fun p hp =>
  (hq.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp)
 have ha : ContDiffOn ℝ ∞ (fun p => (q p).re) U := Complex.reCLM.contDiff.comp_contDiffOn hq
 have hb : ContDiffOn ℝ ∞ (fun p => (q p).im) U := Complex.imCLM.contDiff.comp_contDiffOn hq
 have hre : ∀ p ∈ U, ∀ j, pdS j (fun p => (q p).re) p =
   (fderiv ℝ q p (EuclideanSpace.single j 1)).re := by
  intro p hp j
  have h : HasFDerivAt (fun p => (q p).re) (Complex.reCLM.comp (fderiv ℝ q p)) p :=
   Complex.reCLM.hasFDerivAt.comp p (hd p hp).hasFDerivAt
  unfold pdS
  rw [h.fderiv]
  rfl
 have him : ∀ p ∈ U, ∀ j, pdS j (fun p => (q p).im) p =
   (fderiv ℝ q p (EuclideanSpace.single j 1)).im := by
  intro p hp j
  have h : HasFDerivAt (fun p => (q p).im) (Complex.imCLM.comp (fderiv ℝ q p)) p :=
   Complex.imCLM.hasFDerivAt.comp p (hd p hp).hasFDerivAt
  unfold pdS
  rw [h.fderiv]
  rfl
 obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m /\
   ∀ p ∈ D2, m <= ((starRingEnd ℂ) (A p) * B p).im := by
  have hcomp : IsCompact D2 := isCompact_closedBall 0 1
  have hne : D2.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcont : ContinuousOn (fun p => ((starRingEnd ℂ) (A p) * B p).im) D2 :=
   Complex.continuous_im.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn (hA.mono hDU)).mul (hB.mono hDU))
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨_, hAB x hx, fun p hp => hmin hp⟩
 have hmain := lw_real hU hDU ha hb (K := K ^ 2 / (4 * m)) (by positivity)
  (fun p hp => by
   rw [hre p (hDU hp), hre p (hDU hp), him p (hDU hp), him p (hDU hp)]
   exact lw_alg _ _ _ _ _ hm0 (hm p hp) (hPq p hp))
  (fun p hp => by
   have h := Complex.normSq_pos.mpr (hS p hp)
   rwa [Complex.normSq_apply] at h)
 refine hmain.trans_eq (intervalIntegral.integral_congr fun θ _ => ?_)
 have hpU : polar 1 θ ∈ U := hDU (pol_D2 zero_le_one le_rfl θ)
 have hder := (hd_pol_th (hd _ hpU)).deriv
 rw [hder, hre _ hpU, hre _ hpU, him _ hpU, him _ hpU, Complex.sq_norm, Complex.normSq_apply]
 congr 1
 simp only [e0, e1, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
  Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
 ring
lemma cod_alg (E F G W L M N h E0 E1 F0 F1 G0 G1 L0 L1 M0 M1 N0 N1 W0 W1 : ℝ)
  (hC1 : W ^ 2 * (L1 - M0) = (-M * G + N * F) * E0 / 2 + (-N * E + M * F) * (F0 - E1 / 2) -
   (-L * G + M * F) * E1 / 2 - (-M * E + L * F) * G0 / 2)
  (hC2 : W ^ 2 * (M1 - N0) = (-M * G + N * F) * E1 / 2 + (-N * E + M * F) * G0 / 2 -
   (-L * G + M * F) * (F1 - G0 / 2) - (-M * E + L * F) * G1 / 2)
  (hH : E * N - 2 * F * M + G * L = 2 * h * W ^ 2)
  (hH0 : E0 * N + E * N0 - 2 * F0 * M - 2 * F * M0 + G0 * L + G * L0 = 4 * h * W * W0)
  (hH1 : E1 * N + E * N1 - 2 * F1 * M - 2 * F * M1 + G1 * L + G * L1 = 4 * h * W * W1)
  (hWq : W ^ 2 = E * G - F ^ 2)
  (hWd0 : 2 * W * W0 = E0 * G + E * G0 - 2 * F * F0)
  (hWd1 : 2 * W * W1 = E1 * G + E * G1 - 2 * F * F1)
  (q0r q0i q1r q1i : ℝ)
  (h0r : q0r = L0 * (F * F - W * W) + L * (2 * F * F0 - 2 * W * W0) -
   2 * (M0 * E * F + M * E0 * F + M * E * F0) + N0 * (E * E) + 2 * N * E * E0)
  (h1r : q1r = L1 * (F * F - W * W) + L * (2 * F * F1 - 2 * W * W1) -
   2 * (M1 * E * F + M * E1 * F + M * E * F1) + N1 * (E * E) + 2 * N * E * E1)
  (h0i : q0i = 2 * (M0 * E * W + M * E0 * W + M * E * W0) -
   2 * (L0 * F * W + L * F0 * W + L * F * W0))
  (h1i : q1i = 2 * (M1 * E * W + M * E1 * W + M * E * W1) -
   2 * (L1 * F * W + L * F1 * W + L * F * W1)) :
  (E * W ^ 2) * (-F * q0r + W * q0i + E * q1r) =
    (E ^ 3 * G1 - 2 * E ^ 2 * F * F1 - E ^ 2 * F * G0 + E * E1 * F ^ 2 + E * E1 * W ^ 2 + 2 * E * F ^ 2 * F0 + 2 * E * F0 * W ^ 2 - E0 * F ^ 3 - 3 * E0 * F * W ^ 2) * (L * (F * F - W * W) - 2 * M * E * F + N * (E * E)) -
    (-2 * E0 * W ^ 3) * (2 * M * E * W - 2 * L * F * W) /\
  (E * W ^ 2) * (-F * q0i - W * q0r + E * q1i) =
    (E ^ 3 * G1 - 2 * E ^ 2 * F * F1 - E ^ 2 * F * G0 + E * E1 * F ^ 2 + E * E1 * W ^ 2 + 2 * E * F ^ 2 * F0 + 2 * E * F0 * W ^ 2 - E0 * F ^ 3 - 3 * E0 * F * W ^ 2) * (2 * M * E * W - 2 * L * F * W) +
    (-2 * E0 * W ^ 3) * (L * (F * F - W * W) - 2 * M * E * F + N * (E * E)) := by
 subst h0r h1r h0i h1i
 constructor
 ·linear_combination
   (-E ^ 2 * (E * G - F ^ 2 + W ^ 2))  *  hC1 +
   (-E ^ 2 * F * W ^ 2)  *  hH0 +
   (E ^ 3 * W ^ 2)  *  hH1 +
   (-E ^ 2 * W ^ 2 * (2 * F * h - M))  *  hWd0 +
   (E ^ 2 * W ^ 2 * (2 * E * h - L))  *  hWd1 +
   (E ^ 2 * (-E ^ 2 * G1 - E * E1 * G + 2 * E * F * F1 + E * F * G0 + E0 * F * G - 2 * F ^ 2 * F0))  *  hH +
   (-E ^ 3 * E1 * N/2 - E ^ 3 * F0 * N + E ^ 3 * G0 * M/2 - E ^ 3 * G1 * L + 3 * E ^ 2 * E0 * F * N/2 - E ^ 2 * E0 * G * M/2 + E ^ 2 * E1 * F * M - E ^ 2 * E1 * G * L/2 + E ^ 2 * F * F0 * M + 2 * E ^ 2 * F * F1 * L + E ^ 2 * F * G0 * L/2 + E ^ 2 * M0 * W ^ 2 - 2 * E * E0 * F ^ 2 * M + E * E0 * F * G * L - 2 * E * E0 * M * W ^ 2 - E * E1 * F ^ 2 * L + E * E1 * L * W ^ 2 - 2 * E * F ^ 2 * F0 * L - E * F * L0 * W ^ 2 + E0 * F ^ 3 * L + E0 * F * L * W ^ 2)  *  hWq
 ·linear_combination
   (-2 * E ^ 2 * F * W)  *  hC1 +
   (2 * E ^ 3 * W)  *  hC2 +
   (E ^ 2 * W ^ 3)  *  hH0 +
   (E * W * (-E * F * M + 2 * E * W ^ 2 * h + F ^ 2 * L + L * W ^ 2))  *  hWd0 +
   (E ^ 2 * W * (E * M - F * L))  *  hWd1 +
   (-E ^ 2 * W * (E * G0 + E0 * G - 2 * F * F0))  *  hH +
   (-E ^ 2 * E0 * N * W - 2 * E ^ 2 * F1 * L * W + 2 * E * E0 * F * M * W - E * E0 * G * L * W + 2 * E * E1 * F * L * W + 2 * E * F * F0 * L * W + E * L0 * W ^ 3 - 2 * E0 * F ^ 2 * L * W - 2 * E0 * L * W ^ 3)  *  hWq
lemma cod_dr {E F W L M N : E2 -> ℝ} {p : E2} (j : Fin 2)
  (dE : DifferentiableAt ℝ E p) (dF : DifferentiableAt ℝ F p) (dW : DifferentiableAt ℝ W p)
  (dL : DifferentiableAt ℝ L p) (dM : DifferentiableAt ℝ M p) (dN : DifferentiableAt ℝ N p) :
  pdS j (fun p => L p * (F p * F p - W p * W p) - 2 * M p * E p * F p +
    N p * (E p * E p)) p =
   pdS j L p * (F p * F p - W p * W p) +
    L p * (2 * F p * pdS j F p - 2 * W p * pdS j W p) -
   2 * (pdS j M p * E p * F p + M p * pdS j E p * F p + M p * E p * pdS j F p) +
   pdS j N p * (E p * E p) + 2 * N p * E p * pdS j E p := by
 have hE := dE.hasFDerivAt
 have hF := dF.hasFDerivAt
 have hW := dW.hasFDerivAt
 have hL := dL.hasFDerivAt
 have hM := dM.hasFDerivAt
 have hN := dN.hasFDerivAt
 have h := ((hL.mul ((hF.mul hF).sub (hW.mul hW))).sub
  (((hM.const_mul 2).mul hE).mul hF)).add (hN.mul (hE.mul hE))
 have h2 : HasFDerivAt (fun p => L p * (F p * F p - W p * W p) - 2 * M p * E p * F p +
  N p * (E p * E p)) _ p := h
 unfold pdS
 rw [h2.fderiv]
 simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
  Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
 ring
lemma cod_di {E F W L M : E2 -> ℝ} {p : E2} (j : Fin 2)
  (dE : DifferentiableAt ℝ E p) (dF : DifferentiableAt ℝ F p) (dW : DifferentiableAt ℝ W p)
  (dL : DifferentiableAt ℝ L p) (dM : DifferentiableAt ℝ M p) :
  pdS j (fun p => 2 * M p * E p * W p - 2 * L p * F p * W p) p =
   2 * (pdS j M p * E p * W p + M p * pdS j E p * W p + M p * E p * pdS j W p) -
   2 * (pdS j L p * F p * W p + L p * pdS j F p * W p +
    L p * F p * pdS j W p) := by
 have hE := dE.hasFDerivAt
 have hF := dF.hasFDerivAt
 have hW := dW.hasFDerivAt
 have hL := dL.hasFDerivAt
 have hM := dM.hasFDerivAt
 have h := (((hM.const_mul 2).mul hE).mul hW).sub (((hL.const_mul 2).mul hF).mul hW)
 have h2 : HasFDerivAt (fun p => 2 * M p * E p * W p - 2 * L p * F p * W p) _ p := h
 unfold pdS
 rw [h2.fderiv]
 simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
  Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
 ring
lemma cod_dH {E F G W L M N : E2 -> ℝ} {p : E2} (j : Fin 2) (h : ℝ)
  (dE : DifferentiableAt ℝ E p) (dF : DifferentiableAt ℝ F p) (dG : DifferentiableAt ℝ G p)
  (dW : DifferentiableAt ℝ W p)
  (dL : DifferentiableAt ℝ L p) (dM : DifferentiableAt ℝ M p) (dN : DifferentiableAt ℝ N p) :
  pdS j (fun p => E p * N p - 2 * F p * M p + G p * L p - 2 * h * (W p * W p)) p =
   pdS j E p * N p + E p * pdS j N p - 2 * pdS j F p * M p -
   2 * F p * pdS j M p + pdS j G p * L p + G p * pdS j L p -
   4 * h * W p * pdS j W p := by
 have hE := dE.hasFDerivAt
 have hF := dF.hasFDerivAt
 have hG := dG.hasFDerivAt
 have hW := dW.hasFDerivAt
 have hL := dL.hasFDerivAt
 have hM := dM.hasFDerivAt
 have hN := dN.hasFDerivAt
 have h1 := (((hE.mul hN).sub ((hF.const_mul 2).mul hM)).add (hG.mul hL)).sub
  ((hW.mul hW).const_mul (2 * h))
 have h2 : HasFDerivAt (fun p => E p * N p - 2 * F p * M p + G p * L p -
  2 * h * (W p * W p)) _ p := h1
 unfold pdS
 rw [h2.fderiv]
 simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
  Pi.smul_apply, smul_eq_mul]
 ring
lemma cod_dW {E F G W : E2 -> ℝ} {p : E2} (j : Fin 2)
  (dE : DifferentiableAt ℝ E p) (dF : DifferentiableAt ℝ F p) (dG : DifferentiableAt ℝ G p)
  (dW : DifferentiableAt ℝ W p) :
  pdS j (fun p => W p * W p - (E p * G p - F p * F p)) p =
   2 * W p * pdS j W p -
   (pdS j E p * G p + E p * pdS j G p - 2 * F p * pdS j F p) := by
 have hE := dE.hasFDerivAt
 have hF := dF.hasFDerivAt
 have hG := dG.hasFDerivAt
 have hW := dW.hasFDerivAt
 have h1 := (hW.mul hW).sub ((hE.mul hG).sub (hF.mul hF))
 have h2 : HasFDerivAt (fun p => W p * W p - (E p * G p - F p * F p)) _ p := h1
 unfold pdS
 rw [h2.fderiv]
 simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
  Pi.smul_apply, smul_eq_mul]
 ring
lemma pdS_eq_zero_on_D2 {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {f : E2 -> ℝ}
  (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ p ∈ D2, f p = 0) (j : Fin 2) :
  ∀ p ∈ D2, pdS j f p = 0 := by
 have hb : EqOn (pdS j f) (fun _ => 0) (Metric.ball (0 : E2) 1) := by
  intro p hp
  have hev : f =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
   filter_upwards [Metric.isOpen_ball.mem_nhds hp] with x hx
   exact h0 x (Metric.ball_subset_closedBall hx)
  simp only [pdS]
  rw [hev.fderiv_eq]
  simp
 have hc : ContinuousOn (pdS j f) D2 := (cdo_pdS hU hf j).continuousOn.mono hDU
 have hcl : D2 ⊆ closure (Metric.ball (0 : E2) 1) := by
  rw [closure_ball (0 : E2) one_ne_zero]
  exact subset_rfl
 exact hb.of_subset_closure hc continuousOn_const Metric.ball_subset_closedBall hcl
lemma contDiffOn_mk {U : Set E2} {a b : E2 -> ℝ} (ha : ContDiffOn ℝ ∞ a U)
  (hb : ContDiffOn ℝ ∞ b U) : ContDiffOn ℝ ∞ (fun p => (⟨a p, b p⟩ : ℂ)) U := by
 have h : (fun p => (⟨a p, b p⟩ : ℂ)) = fun p => (a p : ℂ) + (b p : ℂ) * Complex.I :=
  funext fun p => Complex.mk_eq_add_mul_I _ _
 rw [h]
 exact (Complex.ofRealCLM.contDiff.comp_contDiffOn ha).add
  ((Complex.ofRealCLM.contDiff.comp_contDiffOn hb).mul contDiffOn_const)
lemma continuousOn_mk {S : Set E2} {a b : E2 -> ℝ} (ha : ContinuousOn a S)
  (hb : ContinuousOn b S) : ContinuousOn (fun p => (⟨a p, b p⟩ : ℂ)) S := by
 have h : (fun p => (⟨a p, b p⟩ : ℂ)) = fun p => (a p : ℂ) + (b p : ℂ) * Complex.I :=
  funext fun p => Complex.mk_eq_add_mul_I _ _
 rw [h]
 exact (Complex.continuous_ofReal.comp_continuousOn ha).add
  ((Complex.continuous_ofReal.comp_continuousOn hb).mul continuousOn_const)
lemma fderiv_mk {a b : E2 -> ℝ} {p : E2} (j : Fin 2)
  (hq : DifferentiableAt ℝ (fun p => (⟨a p, b p⟩ : ℂ)) p) :
  fderiv ℝ (fun p => (⟨a p, b p⟩ : ℂ)) p (EuclideanSpace.single j 1) =
   ⟨pdS j a p, pdS j b p⟩ := by
 have h1 : HasFDerivAt a (Complex.reCLM.comp (fderiv ℝ (fun p => (⟨a p, b p⟩ : ℂ)) p)) p :=
  Complex.reCLM.hasFDerivAt.comp p hq.hasFDerivAt
 have h2 : HasFDerivAt b (Complex.imCLM.comp (fderiv ℝ (fun p => (⟨a p, b p⟩ : ℂ)) p)) p :=
  Complex.imCLM.hasFDerivAt.comp p hq.hasFDerivAt
 unfold pdS
 rw [h1.fderiv, h2.fderiv]
 rfl
noncomputable def hopfQ (E F W L M N : E2 -> ℝ) (p : E2) : ℂ :=
 ⟨L p * (F p * F p - W p * W p) - 2 * M p * E p * F p + N p * (E p * E p),
  2 * M p * E p * W p - 2 * L p * F p * W p⟩
lemma hopfQ_contDiffOn {U : Set E2} {E F W L M N : E2 -> ℝ}
  (cE : ContDiffOn ℝ ∞ E U) (cF : ContDiffOn ℝ ∞ F U) (cW : ContDiffOn ℝ ∞ W U)
  (cL : ContDiffOn ℝ ∞ L U) (cM : ContDiffOn ℝ ∞ M U) (cN : ContDiffOn ℝ ∞ N U) :
  ContDiffOn ℝ ∞ (hopfQ E F W L M N) U :=
 contDiffOn_mk
  (((cL.mul ((cF.mul cF).sub (cW.mul cW))).sub
   (((contDiffOn_const.mul cM).mul cE).mul cF)).add (cN.mul (cE.mul cE)))
  ((((contDiffOn_const.mul cM).mul cE).mul cW).sub
   (((contDiffOn_const.mul cL).mul cF).mul cW))
lemma cod_bound {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U)
  {E F G W L M N : E2 -> ℝ} {h : ℝ}
  (cE : ContDiffOn ℝ ∞ E U) (cF : ContDiffOn ℝ ∞ F U) (cG : ContDiffOn ℝ ∞ G U)
  (cW : ContDiffOn ℝ ∞ W U) (cL : ContDiffOn ℝ ∞ L U) (cM : ContDiffOn ℝ ∞ M U)
  (cN : ContDiffOn ℝ ∞ N U)
  (hE : ∀ p ∈ D2, 0 < E p) (hW : ∀ p ∈ D2, 0 < W p)
  (hWq : ∀ p ∈ D2, W p ^ 2 = E p * G p - F p ^ 2)
  (hH : ∀ p ∈ D2, E p * N p - 2 * F p * M p + G p * L p = 2 * h * W p ^ 2)
  (hC1 : ∀ p ∈ D2, W p ^ 2 * (pdS 1 L p - pdS 0 M p) =
   (-M p * G p + N p * F p) * pdS 0 E p / 2 +
   (-N p * E p + M p * F p) * (pdS 0 F p - pdS 1 E p / 2) -
   (-L p * G p + M p * F p) * pdS 1 E p / 2 -
   (-M p * E p + L p * F p) * pdS 0 G p / 2)
  (hC2 : ∀ p ∈ D2, W p ^ 2 * (pdS 1 M p - pdS 0 N p) =
   (-M p * G p + N p * F p) * pdS 1 E p / 2 +
   (-N p * E p + M p * F p) * pdS 0 G p / 2 -
   (-L p * G p + M p * F p) * (pdS 1 F p - pdS 0 G p / 2) -
   (-M p * E p + L p * F p) * pdS 1 G p / 2) :
  ∃ K : ℝ, ∀ p ∈ D2,
   ‖(⟨-F p, -W p⟩ : ℂ) * fderiv ℝ (hopfQ E F W L M N) p (EuclideanSpace.single 0 1) +
    (⟨E p, 0⟩ : ℂ) * fderiv ℝ (hopfQ E F W L M N) p (EuclideanSpace.single 1 1)‖ <=
   K * ‖hopfQ E F W L M N p‖ := by
 have hz1 : ∀ j, ∀ p ∈ D2, pdS j (fun p => E p * N p - 2 * F p * M p + G p * L p -
   2 * h * (W p * W p)) p = 0 := fun j =>
  pdS_eq_zero_on_D2 hU hDU
   ((((cE.mul cN).sub ((contDiffOn_const.mul cF).mul cM)).add (cG.mul cL)).sub
    (contDiffOn_const.mul (cW.mul cW)))
   (fun p hp => by linear_combination hH p hp) j
 have hz2 : ∀ j, ∀ p ∈ D2, pdS j (fun p => W p * W p - (E p * G p - F p * F p)) p = 0 :=
  fun j => pdS_eq_zero_on_D2 hU hDU
   ((cW.mul cW).sub ((cE.mul cG).sub (cF.mul cF)))
   (fun p hp => by linear_combination hWq p hp) j
 have c : ∀ f : E2 -> ℝ, ContDiffOn ℝ ∞ f U -> ContinuousOn f D2 := fun f hf =>
  hf.continuousOn.mono hDU
 have c' : ∀ f : E2 -> ℝ, ContDiffOn ℝ ∞ f U -> ∀ j, ContinuousOn (pdS j f) D2 :=
  fun f hf j => (cdo_pdS hU hf j).continuousOn.mono hDU
 have kE := c E cE
 have kF := c F cF
 have kG := c G cG
 have kW := c W cW
 have kE0 := c' E cE 0
 have kE1 := c' E cE 1
 have kF0 := c' F cF 0
 have kF1 := c' F cF 1
 have kG0 := c' G cG 0
 have kG1 := c' G cG 1
 have hne : ∀ p ∈ D2, E p * W p ^ 2 ≠ 0 := fun p hp =>
  (mul_pos (hE p hp) (pow_pos (hW p hp) 2)).ne'
 have kr : ContinuousOn (fun p => (E p ^ 3 * pdS 1 G p - 2 * E p ^ 2 * F p * pdS 1 F p - E p ^ 2 * F p * pdS 0 G p + E p * pdS 1 E p * F p ^ 2 + E p * pdS 1 E p * W p ^ 2 + 2 * E p * F p ^ 2 * pdS 0 F p + 2 * E p * pdS 0 F p * W p ^ 2 - pdS 0 E p * F p ^ 3 - 3 * pdS 0 E p * F p * W p ^ 2) / (E p * W p ^ 2)) D2 :=
  ContinuousOn.div (by fun_prop) (by fun_prop) hne
 have ki : ContinuousOn (fun p => (-2 * pdS 0 E p * W p ^ 3) / (E p * W p ^ 2)) D2 :=
  ContinuousOn.div (by fun_prop) (by fun_prop) hne
 have hcomp : IsCompact D2 := isCompact_closedBall 0 1
 obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn (continuousOn_mk kr ki)
 refine ⟨K, fun p hp => ?_⟩
 have dd : ∀ f : E2 -> ℝ, ContDiffOn ℝ ∞ f U -> DifferentiableAt ℝ f p := fun f hf =>
  (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hDU hp))
 have dE := dd E cE
 have dF := dd F cF
 have dG := dd G cG
 have dW := dd W cW
 have dL := dd L cL
 have dM := dd M cM
 have dN := dd N cN
 have dq : DifferentiableAt ℝ (hopfQ E F W L M N) p :=
  ((hopfQ_contDiffOn cE cF cW cL cM cN).differentiableOn (by simp)).differentiableAt
   (hU.mem_nhds (hDU hp))
 have a0 := hz1 0 p hp
 have a1 := hz1 1 p hp
 have b0 := hz2 0 p hp
 have b1 := hz2 1 p hp
 rw [cod_dH _ h dE dF dG dW dL dM dN] at a0 a1
 rw [cod_dW _ dE dF dG dW] at b0 b1
 obtain ⟨r1, r2⟩ := cod_alg _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _
  (hC1 p hp) (hC2 p hp) (hH p hp) (by linear_combination a0) (by linear_combination a1)
  (hWq p hp) (by linear_combination b0) (by linear_combination b1) _ _ _ _
  (cod_dr 0 dE dF dW dL dM dN) (cod_dr 1 dE dF dW dL dM dN)
  (cod_di 0 dE dF dW dL dM) (cod_di 1 dE dF dW dL dM)
 have hq : ∀ j, fderiv ℝ (hopfQ E F W L M N) p (EuclideanSpace.single j 1) = _ :=
  fun j => fderiv_mk j dq
 have key : (⟨-F p, -W p⟩ : ℂ) * fderiv ℝ (hopfQ E F W L M N) p (EuclideanSpace.single 0 1) +
    (⟨E p, 0⟩ : ℂ) * fderiv ℝ (hopfQ E F W L M N) p (EuclideanSpace.single 1 1) =
   (⟨(E p ^ 3 * pdS 1 G p - 2 * E p ^ 2 * F p * pdS 1 F p - E p ^ 2 * F p * pdS 0 G p + E p * pdS 1 E p * F p ^ 2 + E p * pdS 1 E p * W p ^ 2 + 2 * E p * F p ^ 2 * pdS 0 F p + 2 * E p * pdS 0 F p * W p ^ 2 - pdS 0 E p * F p ^ 3 - 3 * pdS 0 E p * F p * W p ^ 2) / (E p * W p ^ 2), (-2 * pdS 0 E p * W p ^ 3) / (E p * W p ^ 2)⟩ : ℂ) *
    hopfQ E F W L M N p := by
  have hn := hne p hp
  rw [hq 0, hq 1]
  apply Complex.ext
  ·simp only [Complex.add_re, Complex.mul_re, hopfQ]
   rw [div_mul_eq_mul_div, div_mul_eq_mul_div, <- sub_div, eq_div_iff hn]
   linear_combination r1
  ·simp only [Complex.add_im, Complex.mul_im, hopfQ]
   rw [div_mul_eq_mul_div, div_mul_eq_mul_div, <- add_div, eq_div_iff hn]
   linear_combination r2
 rw [key, norm_mul]
 exact mul_le_mul_of_nonneg_right (hK p hp) (norm_nonneg _)
noncomputable def gE (u : E2 -> E3) (p : E2) : ℝ :=
 inner ℝ (pderiv2 0 u p) (pderiv2 0 u p)
noncomputable def gF (u : E2 -> E3) (p : E2) : ℝ :=
 inner ℝ (pderiv2 0 u p) (pderiv2 1 u p)
noncomputable def gG (u : E2 -> E3) (p : E2) : ℝ :=
 inner ℝ (pderiv2 1 u p) (pderiv2 1 u p)
noncomputable def gW (u : E2 -> E3) (p : E2) : ℝ :=
 Real.sqrt (gE u p * gG u p - gF u p ^ 2)
noncomputable def gNu (u : E2 -> E3) (p : E2) : E3 :=
 (1 / gW u p) • cross3 (pderiv2 0 u p) (pderiv2 1 u p)
noncomputable def gL (u : E2 -> E3) (p : E2) : ℝ :=
 inner ℝ (pderiv2 0 (pderiv2 0 u) p) (gNu u p)
noncomputable def gM (u : E2 -> E3) (p : E2) : ℝ :=
 inner ℝ (pderiv2 0 (pderiv2 1 u) p) (gNu u p)
noncomputable def gN (u : E2 -> E3) (p : E2) : ℝ :=
 inner ℝ (pderiv2 1 (pderiv2 1 u) p) (gNu u p)
lemma cross3_contDiffOn {U : Set E2} {f g : E2 -> E3} (hf : ContDiffOn ℝ ∞ f U)
  (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (fun p => cross3 (f p) (g p)) U := by
 have f0 := cdo_co hf 0
 have f1 := cdo_co hf 1
 have f2 := cdo_co hf 2
 have g0 := cdo_co hg 0
 have g1 := cdo_co hg 1
 have g2 := cdo_co hg 2
 rw [contDiffOn_euclidean]
 intro i
 fin_cases i
 ·exact ((f1.mul g2).sub (f2.mul g1)).congr fun p _ => c3_a0 _ _
 ·exact ((f2.mul g0).sub (f0.mul g2)).congr fun p _ => c3_a1 _ _
 ·exact ((f0.mul g1).sub (f1.mul g0)).congr fun p _ => c3_a2 _ _
lemma gram_id (a b X Y : E3) :
  (inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2) * inner ℝ X Y =
   (inner ℝ b b * inner ℝ a Y - inner ℝ a b * inner ℝ b Y) * inner ℝ X a +
   (inner ℝ a a * inner ℝ b Y - inner ℝ a b * inner ℝ a Y) * inner ℝ X b +
   inner ℝ X (cross3 a b) * inner ℝ Y (cross3 a b) := by
 simp only [in3_eq, c3_a0, c3_a1, c3_a2]
 ring
lemma geo_smooth {V : Set E2} (hV : IsOpen V) {u : E2 -> E3} (hu : ContDiffOn ℝ ∞ u V)
  (hpos : ∀ p ∈ V, 0 < gE u p * gG u p - gF u p ^ 2) :
  ContDiffOn ℝ ∞ (gE u) V /\ ContDiffOn ℝ ∞ (gF u) V /\ ContDiffOn ℝ ∞ (gG u) V /\
  ContDiffOn ℝ ∞ (gW u) V /\ ContDiffOn ℝ ∞ (gNu u) V /\ ContDiffOn ℝ ∞ (gL u) V /\
  ContDiffOn ℝ ∞ (gM u) V /\ ContDiffOn ℝ ∞ (gN u) V := by
 have c0 := cdo_p2 hV hu 0
 have c1 := cdo_p2 hV hu 1
 have sE : ContDiffOn ℝ ∞ (gE u) V := c0.inner ℝ c0
 have sF : ContDiffOn ℝ ∞ (gF u) V := c0.inner ℝ c1
 have sG : ContDiffOn ℝ ∞ (gG u) V := c1.inner ℝ c1
 have sW : ContDiffOn ℝ ∞ (gW u) V :=
  ((sE.mul sG).sub (sF.pow 2)).sqrt fun p hp => (hpos p hp).ne'
 have sn : ContDiffOn ℝ ∞ (gNu u) V :=
  (contDiffOn_const.div sW fun p hp => (Real.sqrt_pos.mpr (hpos p hp)).ne').smul
   (cross3_contDiffOn c0 c1)
 exact ⟨sE, sF, sG, sW, sn, (cdo_p2 hV c0 0).inner ℝ sn,
  (cdo_p2 hV c1 0).inner ℝ sn, (cdo_p2 hV c1 1).inner ℝ sn⟩
lemma pdS_of_const_on {V : Set E2} (hV : IsOpen V) {f : E2 -> ℝ} {c : ℝ}
  (hf : ∀ p ∈ V, f p = c) {p : E2} (hp : p ∈ V) (j : Fin 2) : pdS j f p = 0 := by
 have hev : f =ᶠ[𝓝 p] fun _ => c := by
  filter_upwards [hV.mem_nhds hp] with x hx
  exact hf x hx
 simp only [pdS]
 rw [hev.fderiv_eq]
 simp
lemma geo_codazzi {V : Set E2} (hV : IsOpen V) {u : E2 -> E3} (hu : ContDiffOn ℝ ∞ u V)
  (hpos : ∀ p ∈ V, 0 < gE u p * gG u p - gF u p ^ 2) {p : E2} (hp : p ∈ V) :
  gW u p ^ 2 * (pdS 1 (gL u) p - pdS 0 (gM u) p) =
   (-gM u p * gG u p + gN u p * gF u p) * pdS 0 (gE u) p / 2 +
   (-gN u p * gE u p + gM u p * gF u p) * (pdS 0 (gF u) p - pdS 1 (gE u) p / 2) -
   (-gL u p * gG u p + gM u p * gF u p) * pdS 1 (gE u) p / 2 -
   (-gM u p * gE u p + gL u p * gF u p) * pdS 0 (gG u) p / 2 /\
  gW u p ^ 2 * (pdS 1 (gM u) p - pdS 0 (gN u) p) =
   (-gM u p * gG u p + gN u p * gF u p) * pdS 1 (gE u) p / 2 +
   (-gN u p * gE u p + gM u p * gF u p) * pdS 0 (gG u) p / 2 -
   (-gL u p * gG u p + gM u p * gF u p) * (pdS 1 (gF u) p - pdS 0 (gG u) p / 2) -
   (-gM u p * gE u p + gL u p * gF u p) * pdS 1 (gG u) p / 2 := by
 obtain ⟨-, -, -, -, sn, -, -, -⟩ := geo_smooth hV hu hpos
 have c0 := cdo_p2 hV hu 0
 have c1 := cdo_p2 hV hu 1
 have dd : ∀ f : E2 -> E3, ContDiffOn ℝ ∞ f V -> DifferentiableAt ℝ f p := fun f hf =>
  (hf.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
 have d0 := dd _ c0
 have d1 := dd _ c1
 have dn := dd _ sn
 have d00 := dd _ (cdo_p2 hV c0 0)
 have d01 := dd _ (cdo_p2 hV c1 0)
 have d11 := dd _ (cdo_p2 hV c1 1)
 have hsym : pderiv2 1 (pderiv2 0 u) p = pderiv2 0 (pderiv2 1 u) p := p2_symm hV hu hp
 have t1 : pderiv2 1 (pderiv2 0 (pderiv2 0 u)) p = pderiv2 0 (pderiv2 0 (pderiv2 1 u)) p := by
  rw [p2_symm hV c0 hp]
  have hev : pderiv2 1 (pderiv2 0 u) =ᶠ[𝓝 p] pderiv2 0 (pderiv2 1 u) := by
   filter_upwards [hV.mem_nhds hp] with x hx
   exact p2_symm hV hu hx
  change fderiv ℝ (pderiv2 1 (pderiv2 0 u)) p _ = fderiv ℝ (pderiv2 0 (pderiv2 1 u)) p _
  rw [hev.fderiv_eq]
 have t2 : pderiv2 1 (pderiv2 0 (pderiv2 1 u)) p = pderiv2 0 (pderiv2 1 (pderiv2 1 u)) p :=
  p2_symm hV c1 hp
 have hWpos : ∀ x ∈ V, 0 < gW u x := fun x hx => Real.sqrt_pos.mpr (hpos x hx)
 have hW2 : ∀ x ∈ V, gW u x ^ 2 = gE u x * gG u x - gF u x ^ 2 := fun x hx =>
  Real.sq_sqrt (hpos x hx).le
 have hcr : ∀ x ∈ V, cross3 (pderiv2 0 u x) (pderiv2 1 u x) = gW u x • gNu u x := by
  intro x hx
  rw [gNu, smul_smul, mul_one_div_cancel (hWpos x hx).ne', one_smul]
 have n0a : ∀ x ∈ V, inner ℝ (pderiv2 0 u x) (gNu u x) = 0 := by
  intro x _
  rw [gNu, real_inner_smul_right]
  have h : inner ℝ (pderiv2 0 u x) (cross3 (pderiv2 0 u x) (pderiv2 1 u x)) = 0 := by
   simp only [in3_eq, c3_a0, c3_a1, c3_a2]
   ring
  rw [h, mul_zero]
 have n1a : ∀ x ∈ V, inner ℝ (pderiv2 1 u x) (gNu u x) = 0 := by
  intro x _
  rw [gNu, real_inner_smul_right]
  have h : inner ℝ (pderiv2 1 u x) (cross3 (pderiv2 0 u x) (pderiv2 1 u x)) = 0 := by
   simp only [in3_eq, c3_a0, c3_a1, c3_a2]
   ring
  rw [h, mul_zero]
 have nn : ∀ x ∈ V, inner ℝ (gNu u x) (gNu u x) = 1 := by
  intro x hx
  have h1 : ‖cross3 (pderiv2 0 u x) (pderiv2 1 u x)‖ ^ 2 = gW u x ^ 2 := by
   rw [hW2 x hx, <- det1_c3]
   rfl
  have h2 := (hWpos x hx).ne'
  rw [gNu, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h1]
  field_simp
 have o0 : ∀ j, inner ℝ (pderiv2 j (pderiv2 0 u) p) (gNu u p) +
   inner ℝ (pderiv2 0 u p) (pderiv2 j (gNu u) p) = 0 := fun j => by
  rw [<- pdS_inner j d0 dn]
  exact pdS_of_const_on hV n0a hp j
 have o1 : ∀ j, inner ℝ (pderiv2 j (pderiv2 1 u) p) (gNu u p) +
   inner ℝ (pderiv2 1 u p) (pderiv2 j (gNu u) p) = 0 := fun j => by
  rw [<- pdS_inner j d1 dn]
  exact pdS_of_const_on hV n1a hp j
 have o2 : ∀ j, inner ℝ (pderiv2 j (gNu u) p)
   (cross3 (pderiv2 0 u p) (pderiv2 1 u p)) = 0 := fun j => by
  have h : inner ℝ (pderiv2 j (gNu u) p) (gNu u p) +
    inner ℝ (gNu u p) (pderiv2 j (gNu u) p) = 0 := by
   rw [<- pdS_inner j dn dn]
   exact pdS_of_const_on hV nn hp j
  have h' := real_inner_comm (gNu u p) (pderiv2 j (gNu u) p)
  rw [hcr p hp, real_inner_smul_right]
  have h3 : inner ℝ (pderiv2 j (gNu u) p) (gNu u p) = 0 := by linarith
  rw [h3, mul_zero]
 have v3 : inner ℝ (pderiv2 0 u p) (pderiv2 0 (gNu u) p) = -gL u p := by
  have h := o0 0
  unfold gL
  linarith
 have v1 : inner ℝ (pderiv2 0 u p) (pderiv2 1 (gNu u) p) = -gM u p := by
  have h := o0 1
  rw [hsym] at h
  unfold gM
  linarith
 have v4 : inner ℝ (pderiv2 1 u p) (pderiv2 0 (gNu u) p) = -gM u p := by
  have h := o1 0
  unfold gM
  linarith
 have v2 : inner ℝ (pderiv2 1 u p) (pderiv2 1 (gNu u) p) = -gN u p := by
  have h := o1 1
  unfold gN
  linarith
 have eE0 : pdS 0 (gE u) p =
   2 * inner ℝ (pderiv2 0 (pderiv2 0 u) p) (pderiv2 0 u p) := by
  have h : pdS 0 (gE u) p = _ := pdS_inner 0 d0 d0
  have h' := real_inner_comm (pderiv2 0 (pderiv2 0 u) p) (pderiv2 0 u p)
  linarith
 have eE1 : pdS 1 (gE u) p =
   2 * inner ℝ (pderiv2 0 (pderiv2 1 u) p) (pderiv2 0 u p) := by
  have h : pdS 1 (gE u) p = _ := pdS_inner 1 d0 d0
  rw [hsym] at h
  have h' := real_inner_comm (pderiv2 0 (pderiv2 1 u) p) (pderiv2 0 u p)
  linarith
 have eF0 : pdS 0 (gF u) p = inner ℝ (pderiv2 0 (pderiv2 0 u) p) (pderiv2 1 u p) +
   inner ℝ (pderiv2 0 (pderiv2 1 u) p) (pderiv2 0 u p) := by
  have h : pdS 0 (gF u) p = _ := pdS_inner 0 d0 d1
  have h' := real_inner_comm (pderiv2 0 (pderiv2 1 u) p) (pderiv2 0 u p)
  linarith
 have eF1 : pdS 1 (gF u) p = inner ℝ (pderiv2 0 (pderiv2 1 u) p) (pderiv2 1 u p) +
   inner ℝ (pderiv2 1 (pderiv2 1 u) p) (pderiv2 0 u p) := by
  have h : pdS 1 (gF u) p = _ := pdS_inner 1 d0 d1
  rw [hsym] at h
  have h' := real_inner_comm (pderiv2 1 (pderiv2 1 u) p) (pderiv2 0 u p)
  linarith
 have eG0 : pdS 0 (gG u) p =
   2 * inner ℝ (pderiv2 0 (pderiv2 1 u) p) (pderiv2 1 u p) := by
  have h : pdS 0 (gG u) p = _ := pdS_inner 0 d1 d1
  have h' := real_inner_comm (pderiv2 0 (pderiv2 1 u) p) (pderiv2 1 u p)
  linarith
 have eG1 : pdS 1 (gG u) p =
   2 * inner ℝ (pderiv2 1 (pderiv2 1 u) p) (pderiv2 1 u p) := by
  have h : pdS 1 (gG u) p = _ := pdS_inner 1 d1 d1
  have h' := real_inner_comm (pderiv2 1 (pderiv2 1 u) p) (pderiv2 1 u p)
  linarith
 have eL1 : pdS 1 (gL u) p = _ := pdS_inner 1 d00 dn
 have eM0 : pdS 0 (gM u) p = _ := pdS_inner 0 d01 dn
 have eM1 : pdS 1 (gM u) p = _ := pdS_inner 1 d01 dn
 have eN0 : pdS 0 (gN u) p = _ := pdS_inner 0 d11 dn
 have key : ∀ (X : E3) (j : Fin 2),
   (gE u p * gG u p - gF u p ^ 2) * inner ℝ X (pderiv2 j (gNu u) p) =
   (gG u p * inner ℝ (pderiv2 0 u p) (pderiv2 j (gNu u) p) -
    gF u p * inner ℝ (pderiv2 1 u p) (pderiv2 j (gNu u) p)) * inner ℝ X (pderiv2 0 u p) +
   (gE u p * inner ℝ (pderiv2 1 u p) (pderiv2 j (gNu u) p) -
    gF u p * inner ℝ (pderiv2 0 u p) (pderiv2 j (gNu u) p)) * inner ℝ X (pderiv2 1 u p) := by
  intro X j
  have h := gram_id (pderiv2 0 u p) (pderiv2 1 u p) X (pderiv2 j (gNu u) p)
  rw [o2 j, mul_zero, add_zero] at h
  exact h
 constructor
 ·have g1 := key (pderiv2 0 (pderiv2 0 u) p) 1
  have g2 := key (pderiv2 0 (pderiv2 1 u) p) 0
  rw [v1, v2] at g1
  rw [v3, v4] at g2
  rw [hW2 p hp, eL1, eM0, t1, eE0, eE1, eF0, eG0]
  linear_combination g1 - g2
 ·have g1 := key (pderiv2 0 (pderiv2 1 u) p) 1
  have g2 := key (pderiv2 1 (pderiv2 1 u) p) 0
  rw [v1, v2] at g1
  rw [v3, v4] at g2
  rw [hW2 p hp, eM1, eN0, t2, eE1, eF1, eG0, eG1]
  linear_combination g1 - g2
lemma signed_const {V : Set E2} (hV : IsOpen V) (hDV : D2 ⊆ V) {u : E2 -> E3}
  (hu : ContDiffOn ℝ ∞ u V) (hpos : ∀ p ∈ V, 0 < gE u p * gG u p - gF u p ^ 2)
  {H : ℝ} (hH0 : 0 < H) (hH : ∀ p ∈ D2, absMeanCurv u p = H) :
  ∃ h : ℝ, |h| = H /\ ∀ p ∈ D2,
   gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p = 2 * h * gW u p ^ 2 := by
 obtain ⟨sE, sF, sG, sW, -, sL, sM, sN⟩ := geo_smooth hV hu hpos
 have hW2 : ∀ x ∈ V, gW u x ^ 2 = gE u x * gG u x - gF u x ^ 2 := fun x hx =>
  Real.sq_sqrt (hpos x hx).le
 have kE := sE.continuousOn.mono hDV
 have kF := sF.continuousOn.mono hDV
 have kG := sG.continuousOn.mono hDV
 have kL := sL.continuousOn.mono hDV
 have kM := sM.continuousOn.mono hDV
 have kN := sN.continuousOn.mono hDV
 have hne : ∀ p ∈ D2, 2 * (gE u p * gG u p - gF u p ^ 2) ≠ 0 := fun p hp =>
  (mul_pos two_pos (hpos p (hDV hp))).ne'
 have hc : ContinuousOn (fun p => (gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p) /
   (2 * (gE u p * gG u p - gF u p ^ 2))) D2 :=
  ContinuousOn.div (by fun_prop) (by fun_prop) hne
 have habs : ∀ p ∈ D2, |(gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p) /
   (2 * (gE u p * gG u p - gF u p ^ 2))| = H := fun p hp => hH p hp
 have hconn : IsPreconnected D2 := (convex_closedBall (0 : E2) 1).isPreconnected
 have hsq : EqOn ((fun p => (gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p) /
   (2 * (gE u p * gG u p - gF u p ^ 2))) ^ 2) ((fun _ => H) ^ 2) D2 := by
  intro p hp
  have h := habs p hp
  simp only [Pi.pow_apply]
  rw [<- sq_abs, h]
 rcases hconn.eq_or_eq_neg_of_sq_eq hc continuousOn_const hsq (fun _ => hH0.ne') with h | h
 ·refine ⟨H, abs_of_pos hH0, fun p hp => ?_⟩
  have h1 := h hp
  beta_reduce at h1
  rw [div_eq_iff (hne p hp)] at h1
  rw [h1, hW2 p (hDV hp)]
  ring
 ·refine ⟨-H, by rw [abs_neg, abs_of_pos hH0], fun p hp => ?_⟩
  have h1 := h hp
  simp only [Pi.neg_apply] at h1
  rw [div_eq_iff (hne p hp)] at h1
  rw [h1, hW2 p (hDV hp)]
  ring
lemma geo_nbhd {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {u : E2 -> E3}
  (hu : ContDiffOn ℝ ∞ u U) (himm : ∀ p ∈ D2, Function.Injective (fderiv ℝ u p)) :
  ∃ V : Set E2, IsOpen V /\ D2 ⊆ V /\ V ⊆ U /\
   ∀ p ∈ V, 0 < gE u p * gG u p - gF u p ^ 2 := by
 have c0 := cdo_p2 hU hu 0
 have c1 := cdo_p2 hU hu 1
 have kE : ContDiffOn ℝ ∞ (gE u) U := c0.inner ℝ c0
 have kF : ContDiffOn ℝ ∞ (gF u) U := c0.inner ℝ c1
 have kG : ContDiffOn ℝ ∞ (gG u) U := c1.inner ℝ c1
 have hcont : ContinuousOn (fun p => gE u p * gG u p - gF u p ^ 2) U :=
  ((kE.mul kG).sub (kF.pow 2)).continuousOn
 exact ⟨U ∩ (fun p => gE u p * gG u p - gF u p ^ 2) ⁻¹' Ioi 0,
  hcont.isOpen_inter_preimage hU isOpen_Ioi,
  fun p hp => ⟨hDU hp, det1_pos_of_inj (himm p hp)⟩, inter_subset_left, fun p hp => hp.2⟩
noncomputable def hopf (u : E2 -> E3) : E2 -> ℂ :=
 hopfQ (gE u) (gF u) (gW u) (gL u) (gM u) (gN u)
theorem cmc_hopf_winding {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {u : E2 -> E3}
  (hu : ContDiffOn ℝ ∞ u U) (himm : ∀ p ∈ D2, Function.Injective (fderiv ℝ u p))
  {H : ℝ} (hH0 : 0 < H) (hH : ∀ p ∈ D2, absMeanCurv u p = H)
  (hS : ∀ p ∈ S1, hopf u p ≠ 0) :
  0 <= ∫ θ in (0 : ℝ)..(2 * π),
   ((starRingEnd ℂ) (hopf u (polar 1 θ)) * deriv (fun t => hopf u (polar 1 t)) θ).im /
    ‖hopf u (polar 1 θ)‖ ^ 2 := by
 obtain ⟨V, hV, hDV, hVU, hpos⟩ := geo_nbhd hU hDU hu himm
 have hu' := hu.mono hVU
 obtain ⟨sE, sF, sG, sW, -, sL, sM, sN⟩ := geo_smooth hV hu' hpos
 obtain ⟨h, -, hh⟩ := signed_const hV hDV hu' hpos hH0 hH
 have hEpos : ∀ p ∈ D2, 0 < gE u p := by
  intro p hp
  have h1 := hpos p (hDV hp)
  have h2 : 0 <= gE u p := real_inner_self_nonneg
  rcases h2.eq_or_lt with h3 | h3
  ·rw [<- h3] at h1
   nlinarith [sq_nonneg (gF u p)]
  ·exact h3
 have hWpos : ∀ p ∈ D2, 0 < gW u p := fun p hp => Real.sqrt_pos.mpr (hpos p (hDV hp))
 obtain ⟨K, hK⟩ := cod_bound hV hDV sE sF sG sW sL sM sN hEpos hWpos
  (fun p hp => Real.sq_sqrt (hpos p (hDV hp)).le) hh
  (fun p hp => (geo_codazzi hV hu' hpos (hDV hp)).1)
  (fun p hp => (geo_codazzi hV hu' hpos (hDV hp)).2)
 refine lemmaW hV hDV (A := fun p => (⟨-gF u p, -gW u p⟩ : ℂ)) (B := fun p => (⟨gE u p, 0⟩ : ℂ))
  (hopfQ_contDiffOn sE sF sW sL sM sN) (contDiffOn_mk sF.neg sW.neg).continuousOn
  (contDiffOn_mk sE contDiffOn_const).continuousOn ?_ hK hS
 intro p hp
 have h1 := mul_pos (hWpos p hp) (hEpos p hp)
 simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
 linarith
lemma im_conj_mul_div (z w : ℂ) :
  ((starRingEnd ℂ) z * w).im / ‖z‖ ^ 2 = (w / z).im := by
 rw [Complex.div_im, Complex.sq_norm, Complex.mul_im, Complex.conj_re, Complex.conj_im]
 ring
lemma wind_zero {f g : ℝ -> ℂ} (hf : ∀ θ, HasDerivAt f (g θ * f θ) θ)
  (hg : Continuous g) (hs : ∀ θ, f θ ∈ Complex.slitPlane) (hper : f (2 * π) = f 0) :
  ∫ θ in (0 : ℝ)..(2 * π), (g θ).im = 0 := by
 have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
   HasDerivAt (fun t => (Complex.log (f t)).im) (g θ).im θ := by
  intro θ _
  have h1 := (hf θ).clog_real (hs θ)
  rw [mul_div_assoc, div_self (Complex.slitPlane_ne_zero (hs θ)), mul_one] at h1
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ h1
 have hi : IntervalIntegrable (fun θ => (g θ).im) volume 0 (2 * π) :=
  (Complex.continuous_im.comp hg).intervalIntegrable _ _
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hper, sub_self]
lemma mu_wind {τ τ' : ℝ -> ℂ} (hτ : ∀ θ, HasDerivAt τ (τ' θ) θ) (hc : Continuous τ')
  (him : ∀ θ, 0 < (τ θ).im) (hper : τ (2 * π) = τ 0) :
  (∀ θ : ℝ, -(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ ≠ 0) /\
  Continuous (fun θ : ℝ => (-(Real.cos θ : ℂ) + (-(Real.sin θ : ℂ) * τ θ +
   (Real.cos θ : ℂ) * τ' θ)) / (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ)) /\
  ∫ θ in (0 : ℝ)..(2 * π), ((-(Real.cos θ : ℂ) + (-(Real.sin θ : ℂ) * τ θ +
   (Real.cos θ : ℂ) * τ' θ)) / (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ)).im = 2 * π := by
 have hτc : Continuous τ := continuous_iff_continuousAt.mpr fun θ => (hτ θ).continuousAt
 have hsc : Continuous fun θ : ℝ => (Real.sin θ : ℂ) :=
  Complex.continuous_ofReal.comp Real.continuous_sin
 have hcc : Continuous fun θ : ℝ => (Real.cos θ : ℂ) :=
  Complex.continuous_ofReal.comp Real.continuous_cos
 have hne : ∀ θ : ℝ, -(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ ≠ 0 := by
  intro θ h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
   Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
   Complex.zero_im] at h1 h2
  have hcos : Real.cos θ = 0 := by
   have h3 : Real.cos θ * (τ θ).im = 0 := by linarith
   exact (mul_eq_zero.mp h3).resolve_right (him θ).ne'
  have hsin : Real.sin θ = 0 := by
   rw [hcos] at h1
   linarith
  have := Real.sin_sq_add_cos_sq θ
  rw [hcos, hsin] at this
  norm_num at this
 have hne2 : ∀ θ : ℝ, τ θ + Complex.I ≠ 0 := by
  intro θ h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h2
  linarith [him θ]
 have hne3 : ∀ θ : ℝ, (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I ≠ 0 := by
  intro θ h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
   Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
   Complex.zero_im] at h1 h2
  have h3 := Real.sin_sq_add_cos_sq θ
  have h4 : Real.cos θ = 0 := by linarith
  have h5 : Real.sin θ = 0 := by linarith
  rw [h4, h5] at h3
  norm_num at h3
 have hm : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => -(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t)
   (-(Real.cos θ : ℂ) + (-(Real.sin θ : ℂ) * τ θ + (Real.cos θ : ℂ) * τ' θ)) θ := by
  intro θ
  have hs := (Real.hasDerivAt_sin θ).ofReal_comp
  have hk := (Real.hasDerivAt_cos θ).ofReal_comp
  have h := hs.neg.add (hk.mul (hτ θ))
  refine (h : HasDerivAt (fun t : ℝ => -(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t) _ θ).congr_deriv ?_
  push_cast
  ring
 have he : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I)
   (-Complex.I * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)) θ := by
  intro θ
  have hs := (Real.hasDerivAt_sin θ).ofReal_comp
  have hk := (Real.hasDerivAt_cos θ).ofReal_comp
  have h := hk.sub (hs.mul_const Complex.I)
  refine (h : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I) _ θ).congr_deriv ?_
  rw [Complex.ofReal_neg]
  linear_combination (-(Real.sin θ : ℂ)) * Complex.I_mul_I
 have c1 : Continuous (fun θ : ℝ => (-(Real.cos θ : ℂ) + (-(Real.sin θ : ℂ) * τ θ +
   (Real.cos θ : ℂ) * τ' θ)) / (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ)) :=
  (hcc.neg.add ((hsc.neg.mul hτc).add (hcc.mul hc))).div (hsc.neg.add (hcc.mul hτc)) hne
 have c2 : Continuous (fun θ : ℝ => τ' θ / (τ θ + Complex.I)) :=
  hc.div (hτc.add continuous_const) hne2
 have z1 : ∫ θ in (0 : ℝ)..(2 * π), (τ' θ / (τ θ + Complex.I)).im = 0 := by
  refine wind_zero (f := fun θ => τ θ + Complex.I) (fun θ => ?_) c2 (fun θ => ?_) ?_
  ·exact ((hτ θ).add_const Complex.I).congr_deriv (div_mul_cancel₀ _ (hne2 θ)).symm
  ·rw [Complex.mem_slitPlane_iff]
   right
   simp only [Complex.add_im, Complex.I_im]
   linarith [him θ]
  ·simp only [hper]
 have z2 : ∫ θ in (0 : ℝ)..(2 * π), ((-(Real.cos θ : ℂ) + (-(Real.sin θ : ℂ) * τ θ +
   (Real.cos θ : ℂ) * τ' θ)) / (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ) - Complex.I -
   τ' θ / (τ θ + Complex.I)).im = 0 := by
  refine wind_zero (f := fun θ : ℝ => (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ) *
   ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) / (τ θ + Complex.I)) (fun θ => ?_)
   ((c1.sub continuous_const).sub c2) (fun θ => ?_) ?_
  ·have h := ((hm θ).mul (he θ)).div ((hτ θ).add_const Complex.I) (hne2 θ)
   refine (h : HasDerivAt (fun θ : ℝ => (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ) *
    ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) / (τ θ + Complex.I)) _ θ).congr_deriv ?_
   have k1 := hne θ
   have k2 := hne2 θ
   simp only [Pi.mul_apply]
   generalize (-(Real.cos θ : ℂ) + (-(Real.sin θ : ℂ) * τ θ + (Real.cos θ : ℂ) * τ' θ)) = m' at *
   generalize (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ) = m at *
   generalize ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) = e at *
   field_simp
   ring
  ·rw [Complex.mem_slitPlane_iff]
   left
   rw [Complex.div_re, <- add_div]
   refine div_pos ?_ (Complex.normSq_pos.mpr (hne2 θ))
   simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
   have h3 := Real.sin_sq_add_cos_sq θ
   have h4 : 0 < (τ θ).im * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
    rw [h3, mul_one]
    exact him θ
   nlinarith only [h4, sq_nonneg (Real.cos θ * (τ θ).re - Real.sin θ),
    sq_nonneg (Real.cos θ * (τ θ).im)]
  ·simp only [hper, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
 refine ⟨hne, c1, ?_⟩
 have i1 : IntervalIntegrable (fun θ : ℝ => ((-(Real.cos θ : ℂ) + (-(Real.sin θ : ℂ) * τ θ +
   (Real.cos θ : ℂ) * τ' θ)) / (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ)).im)
   volume 0 (2 * π) := (Complex.continuous_im.comp c1).intervalIntegrable _ _
 have i2 : IntervalIntegrable (fun θ : ℝ => (τ' θ / (τ θ + Complex.I)).im) volume 0 (2 * π) :=
  (Complex.continuous_im.comp c2).intervalIntegrable _ _
 simp only [Complex.sub_im, Complex.I_im] at z2
 rw [intervalIntegral.integral_sub (i1.sub intervalIntegrable_const) i2,
  intervalIntegral.integral_sub i1 intervalIntegrable_const, z1,
  intervalIntegral.integral_const, smul_eq_mul] at z2
 linarith
lemma wind_combine {q q' τ τ' : ℝ -> ℂ} (hq : ∀ θ, HasDerivAt q (q' θ) θ)
  (hqc : Continuous q') (hq0 : ∀ θ, q θ ≠ 0)
  (hτ : ∀ θ, HasDerivAt τ (τ' θ) θ) (hc : Continuous τ')
  (him : ∀ θ, 0 < (τ θ).im) (hper : τ (2 * π) = τ 0) :
  ∫ θ in (0 : ℝ)..(2 * π), ((starRingEnd ℂ)
    ((-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ) ^ 2 * q θ) *
    deriv (fun t : ℝ => (-(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t) ^ 2 * q t) θ).im /
    ‖(-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ) ^ 2 * q θ‖ ^ 2 =
   4 * π + ∫ θ in (0 : ℝ)..(2 * π), ((starRingEnd ℂ) (q θ) * deriv q θ).im / ‖q θ‖ ^ 2 := by
 obtain ⟨hne, c1, hw⟩ := mu_wind hτ hc him hper
 have hqcont : Continuous q := continuous_iff_continuousAt.mpr fun θ => (hq θ).continuousAt
 have c2 : Continuous fun θ => q' θ / q θ := hqc.div hqcont hq0
 have hpt : ∀ θ : ℝ, ((starRingEnd ℂ)
    ((-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ) ^ 2 * q θ) *
    deriv (fun t : ℝ => (-(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t) ^ 2 * q t) θ).im /
    ‖(-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ) ^ 2 * q θ‖ ^ 2 =
   2 * ((-(Real.cos θ : ℂ) + (-(Real.sin θ : ℂ) * τ θ +
    (Real.cos θ : ℂ) * τ' θ)) / (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ)).im +
   (q' θ / q θ).im := by
  intro θ
  have hs := (Real.hasDerivAt_sin θ).ofReal_comp
  have hk := (Real.hasDerivAt_cos θ).ofReal_comp
  have h := hs.neg.add (hk.mul (hτ θ))
  have hm : HasDerivAt (fun t : ℝ => -(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t)
    (-(Real.cos θ : ℂ) + (-(Real.sin θ : ℂ) * τ θ + (Real.cos θ : ℂ) * τ' θ)) θ := by
   refine (h : HasDerivAt (fun t : ℝ => -(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t) _ θ).congr_deriv ?_
   push_cast
   ring
  have h2 : HasDerivAt (fun t : ℝ => (-(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t) *
    (-(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t) * q t) _ θ := (hm.mul hm).mul (hq θ)
  have h3 : (fun t : ℝ => (-(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t) ^ 2 * q t) =
    fun t : ℝ => (-(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t) *
    (-(Real.sin t : ℂ) + (Real.cos t : ℂ) * τ t) * q t := funext fun t => by ring
  rw [im_conj_mul_div, h3, h2.deriv]
  have k1 := hne θ
  have k2 := hq0 θ
  simp only [Pi.mul_apply]
  have h4 : ∀ m m' : ℂ, m ≠ 0 -> ((m' * m + m * m') * q θ + m * m * q' θ) / (m ^ 2 * q θ) =
    ((2 : ℝ) : ℂ) * (m' / m) + q' θ / q θ := by
   intro m m' hm0
   push_cast
   field_simp
   ring
  rw [h4 _ _ k1, Complex.add_im, Complex.im_ofReal_mul]
 rw [intervalIntegral.integral_congr fun θ _ => hpt θ]
 have i1 : IntervalIntegrable (fun θ : ℝ => 2 * ((-(Real.cos θ : ℂ) + (-(Real.sin θ : ℂ) * τ θ +
   (Real.cos θ : ℂ) * τ' θ)) / (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * τ θ)).im)
   volume 0 (2 * π) :=
  (continuous_const.mul (Complex.continuous_im.comp c1)).intervalIntegrable _ _
 have i2 : IntervalIntegrable (fun θ : ℝ => (q' θ / q θ).im) volume 0 (2 * π) :=
  (Complex.continuous_im.comp c2).intervalIntegrable _ _
 rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, hw]
 have h5 : ∫ θ in (0 : ℝ)..(2 * π), ((starRingEnd ℂ) (q θ) * deriv q θ).im / ‖q θ‖ ^ 2 =
   ∫ θ in (0 : ℝ)..(2 * π), (q' θ / q θ).im :=
  intervalIntegral.integral_congr fun θ _ => by
   rw [im_conj_mul_div, (hq θ).deriv]
 rw [h5]
 ring
lemma wind_scale {ρ : ℝ -> ℝ} {f g : ℝ -> ℂ} {ρ' : ℝ} {f' : ℂ} {θ : ℝ}
  (hρ : HasDerivAt ρ ρ' θ) (hf : HasDerivAt f f' θ) (hρ0 : ρ θ ≠ 0) (hf0 : f θ ≠ 0)
  (hg : ∀ t, g t = (ρ t : ℂ) * f t) :
  ((starRingEnd ℂ) (g θ) * deriv g θ).im / ‖g θ‖ ^ 2 =
   ((starRingEnd ℂ) (f θ) * deriv f θ).im / ‖f θ‖ ^ 2 := by
 have hgf : g = fun t => (ρ t : ℂ) * f t := funext hg
 have hgd : HasDerivAt g ((ρ' : ℂ) * f θ + (ρ θ : ℂ) * f') θ := by
  rw [hgf]
  exact hρ.ofReal_comp.mul hf
 have hρc : (ρ θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0
 have h : ((ρ' : ℂ) * f θ + (ρ θ : ℂ) * f') / ((ρ θ : ℂ) * f θ) =
   ((ρ' / ρ θ : ℝ) : ℂ) + f' / f θ := by
  push_cast
  field_simp
 rw [im_conj_mul_div, im_conj_mul_div, hgd.deriv, hf.deriv, hg θ, h, Complex.add_im,
  Complex.ofReal_im, zero_add]
lemma tan_alg (E F G W L M N h s c : ℝ) (hE : E ≠ 0) (hW : W ≠ 0)
  (hWq : W ^ 2 = E * G - F ^ 2) (hH : E * N - 2 * F * M + G * L = 2 * h * W ^ 2) :
  (⟨(L - h * E) * s ^ 2 - 2 * (M - h * F) * s * c + (N - h * G) * c ^ 2,
   -((L - h * E) * (-s) * ((s * F - c * G) / W) +
    (M - h * F) * (-s * ((c * F - s * E) / W) + c * ((s * F - c * G) / W)) +
    (N - h * G) * c * ((c * F - s * E) / W))⟩ : ℂ) =
   ((-(1 / (2 * W ^ 2)) : ℝ) : ℂ) * ((-(s : ℂ) + (c : ℂ) * (⟨F / E, W / E⟩ : ℂ)) ^ 2 *
    (⟨L * (F * F - W * W) - 2 * M * E * F + N * (E * E),
     2 * M * E * W - 2 * L * F * W⟩ : ℂ)) := by
 have hWW : W * W⁻¹ = 1 := mul_inv_cancel₀ hW
 have hk : 2 * E ^ 2 * W ^ 2 * (2 * E ^ 2 * W ^ 2)⁻¹ = 1 :=
  mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hE)) (pow_ne_zero 2 hW))
 have hμ : (-(s : ℂ) + (c : ℂ) * (⟨F / E, W / E⟩ : ℂ)) =
   (⟨(c * F - s * E) / E, c * W / E⟩ : ℂ) := by
  apply Complex.ext
  ·simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
   rw [eq_div_iff hE]
   linear_combination c * div_mul_cancel₀ F hE
  ·simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
   ring
 have r1 : 2 * E ^ 2 * W ^ 2 * ((L - h * E) * s ^ 2 - 2 * (M - h * F) * s * c + (N - h * G) * c ^ 2) =
   -(((c * F - s * E) ^ 2 - (c * W) ^ 2) * (L * (F * F - W * W) - 2 * M * E * F + N * (E * E)) -
    2 * (c * F - s * E) * (c * W) * (2 * M * E * W - 2 * L * F * W)) := by
  linear_combination (E ^ 2 * (E * s ^ 2 - 2 * F * c * s + G * c ^ 2)) * hH +
   (E ^ 2 * L * s ^ 2 + E ^ 2 * N * c ^ 2 - 2 * E * F * L * c * s - 2 * E * F * M * c ^ 2 +
    E * G * L * c ^ 2 + F ^ 2 * L * c ^ 2 + L * W ^ 2 * c ^ 2) * hWq
 have r2 : 2 * E ^ 2 * W * (-((L - h * E) * (-s) * (s * F - c * G) + (M - h * F) * (-s * (c * F - s * E) + c * (s * F - c * G)) + (N - h * G) * c * (c * F - s * E))) =
   -(((c * F - s * E) ^ 2 - (c * W) ^ 2) * (2 * M * E * W - 2 * L * F * W) +
    2 * (c * F - s * E) * (c * W) * (L * (F * F - W * W) - 2 * M * E * F + N * (E * E))) := by
  linear_combination (2 * E * W * c * (L * s - M * c)) * hWq
 have hA : (-((L - h * E) * (-s) * ((s * F - c * G) / W) + (M - h * F) * (-s * ((c * F - s * E) / W) + c * ((s * F - c * G) / W)) + (N - h * G) * c * ((c * F - s * E) / W))) * W = (-((L - h * E) * (-s) * (s * F - c * G) + (M - h * F) * (-s * (c * F - s * E) + c * (s * F - c * G)) + (N - h * G) * c * (c * F - s * E))) := by
  linear_combination (-((L - h * E) * (-s) * (s * F - c * G) + (M - h * F) * (-s * (c * F - s * E) + c * (s * F - c * G)) + (N - h * G) * c * (c * F - s * E))) * hWW
 have r3 : 2 * E ^ 2 * W ^ 2 * (-((L - h * E) * (-s) * ((s * F - c * G) / W) + (M - h * F) * (-s * ((c * F - s * E) / W) + c * ((s * F - c * G) / W)) + (N - h * G) * c * ((c * F - s * E) / W))) =
   -(((c * F - s * E) ^ 2 - (c * W) ^ 2) * (2 * M * E * W - 2 * L * F * W) +
    2 * (c * F - s * E) * (c * W) * (L * (F * F - W * W) - 2 * M * E * F + N * (E * E))) := by
  linear_combination (2 * E ^ 2 * W) * hA + r2
 rw [hμ]
 apply Complex.ext
 ·rw [Complex.re_ofReal_mul]
  simp only [pow_two, Complex.mul_re, Complex.mul_im]
  linear_combination (2 * E ^ 2 * W ^ 2)⁻¹ * r1 - ((L - h * E) * s ^ 2 - 2 * (M - h * F) * s * c + (N - h * G) * c ^ 2) * hk
 ·rw [Complex.im_ofReal_mul]
  simp only [pow_two, Complex.mul_re, Complex.mul_im]
  linear_combination (2 * E ^ 2 * W ^ 2)⁻¹ * r3 - (-((L - h * E) * (-s) * ((s * F - c * G) / W) + (M - h * F) * (-s * ((c * F - s * E) / W) + c * ((s * F - c * G) / W)) + (N - h * G) * c * ((c * F - s * E) / W))) * hk
lemma polar_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E2}
  (hU : IsOpen U) (hDU : D2 ⊆ U) {f : E2 -> F} (hf : ContDiffOn ℝ ∞ f U) :
  ∃ f' : ℝ -> F, Continuous f' /\ ∀ θ, HasDerivAt (fun t => f (polar 1 t)) (f' θ) θ := by
 have hfd : ContinuousOn (fderiv ℝ f) U := by
  have h1 := hf.continuousOn_fderivWithin hU.uniqueDiffOn (by simp)
  refine h1.congr fun p hp => ?_
  exact (fderivWithin_of_isOpen hU hp).symm
 have hp1 : Continuous fun θ : ℝ => polar 1 θ :=
  cont_pol.comp (by fun_prop : Continuous fun θ : ℝ => ((1 : ℝ), θ))
 have hm : ∀ θ, polar 1 θ ∈ D2 := fun θ => pol_D2 zero_le_one le_rfl θ
 have hk : Continuous fun θ => fderiv ℝ f (polar 1 θ) := (hfd.mono hDU).comp_continuous hp1 hm
 have cs : Continuous fun θ : ℝ => -(1 * Real.sin θ) :=
  (continuous_const.mul Real.continuous_sin).neg
 have cc : Continuous fun θ : ℝ => 1 * Real.cos θ := continuous_const.mul Real.continuous_cos
 exact ⟨fun θ => (-(1 * Real.sin θ)) • fderiv ℝ f (polar 1 θ) e0 +
   (1 * Real.cos θ) • fderiv ℝ f (polar 1 θ) e1,
  (cs.smul (hk.clm_apply continuous_const)).add (cc.smul (hk.clm_apply continuous_const)),
  fun θ => hd_pol_th
   ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hDU (hm θ))))⟩
noncomputable def tanQ (u : E2 -> E3) (h s c : ℝ) (p : E2) : ℂ :=
 ⟨(gL u p - h * gE u p) * s ^ 2 - 2 * (gM u p - h * gF u p) * s * c +
   (gN u p - h * gG u p) * c ^ 2,
  -((gL u p - h * gE u p) * (-s) * ((s * gF u p - c * gG u p) / gW u p) +
   (gM u p - h * gF u p) * (-s * ((c * gF u p - s * gE u p) / gW u p) +
    c * ((s * gF u p - c * gG u p) / gW u p)) +
   (gN u p - h * gG u p) * c * ((c * gF u p - s * gE u p) / gW u p))⟩
theorem cmc_tangent_winding {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {u : E2 -> E3}
  (hu : ContDiffOn ℝ ∞ u U) (himm : ∀ p ∈ D2, Function.Injective (fderiv ℝ u p))
  {H : ℝ} (hH0 : 0 < H) (hH : ∀ p ∈ D2, absMeanCurv u p = H) {h : ℝ}
  (hh : ∀ p ∈ D2,
   gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p = 2 * h * gW u p ^ 2)
  (hS : ∀ p ∈ S1, hopf u p ≠ 0) :
  4 * π <= ∫ θ in (0 : ℝ)..(2 * π),
   ((starRingEnd ℂ) (tanQ u h (Real.sin θ) (Real.cos θ) (polar 1 θ)) *
    deriv (fun t => tanQ u h (Real.sin t) (Real.cos t) (polar 1 t)) θ).im /
    ‖tanQ u h (Real.sin θ) (Real.cos θ) (polar 1 θ)‖ ^ 2 := by
 have hw := cmc_hopf_winding hU hDU hu himm hH0 hH hS
 obtain ⟨V, hV, hDV, hVU, hpos⟩ := geo_nbhd hU hDU hu himm
 obtain ⟨sE, sF, sG, sW, -, sL, sM, sN⟩ := geo_smooth hV (hu.mono hVU) hpos
 have hEpos : ∀ p ∈ V, 0 < gE u p := by
  intro p hp
  have h1 := hpos p hp
  have h2 : 0 <= gE u p := real_inner_self_nonneg
  rcases h2.eq_or_lt with h3 | h3
  ·rw [<- h3] at h1
   nlinarith [sq_nonneg (gF u p)]
  ·exact h3
 have hWpos : ∀ p ∈ V, 0 < gW u p := fun p hp => Real.sqrt_pos.mpr (hpos p hp)
 have hm : ∀ θ, polar 1 θ ∈ V := fun θ => hDV (pol_D2 zero_le_one le_rfl θ)
 have sq : ContDiffOn ℝ ∞ (hopf u) V := hopfQ_contDiffOn sE sF sW sL sM sN
 have sτ : ContDiffOn ℝ ∞ (fun p => (⟨gF u p / gE u p, gW u p / gE u p⟩ : ℂ)) V :=
  contDiffOn_mk (sF.div sE fun p hp => (hEpos p hp).ne')
   (sW.div sE fun p hp => (hEpos p hp).ne')
 have sρ : ContDiffOn ℝ ∞ (fun p => -(1 / (2 * gW u p ^ 2))) V :=
  (contDiffOn_const.div (contDiffOn_const.mul (sW.pow 2)) fun p hp =>
   (mul_pos two_pos (pow_pos (hWpos p hp) 2)).ne').neg
 obtain ⟨q', hqc, hq⟩ := polar_deriv hV hDV sq
 obtain ⟨τ', hτc, hτ⟩ := polar_deriv hV hDV sτ
 obtain ⟨ρ', -, hρ⟩ := polar_deriv hV hDV sρ
 have hq0 : ∀ θ, hopf u (polar 1 θ) ≠ 0 := fun θ => hS _ (pol1_S1 θ)
 have him : ∀ θ : ℝ, 0 < ((⟨gF u (polar 1 θ) / gE u (polar 1 θ),
   gW u (polar 1 θ) / gE u (polar 1 θ)⟩ : ℂ)).im := fun θ =>
  div_pos (hWpos _ (hm θ)) (hEpos _ (hm θ))
 obtain ⟨hne, -, -⟩ := mu_wind hτ hτc him (by simp only [polar_periodic])
 obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ -> ℂ, Ψ = fun t : ℝ => (-(Real.sin t : ℂ) + (Real.cos t : ℂ) *
   (⟨gF u (polar 1 t) / gE u (polar 1 t), gW u (polar 1 t) / gE u (polar 1 t)⟩ : ℂ)) ^ 2 *
   hopf u (polar 1 t) := ⟨_, rfl⟩
 have hc : ∫ θ in (0 : ℝ)..(2 * π),
   ((starRingEnd ℂ) (Ψ θ) * deriv Ψ θ).im / ‖Ψ θ‖ ^ 2 =
   4 * π + ∫ θ in (0 : ℝ)..(2 * π),
    ((starRingEnd ℂ) (hopf u (polar 1 θ)) * deriv (fun t => hopf u (polar 1 t)) θ).im /
     ‖hopf u (polar 1 θ)‖ ^ 2 := by
  rw [hΨ]
  exact wind_combine hq hqc hq0 hτ hτc him (by simp only [polar_periodic])
 have hT : ∀ t : ℝ, tanQ u h (Real.sin t) (Real.cos t) (polar 1 t) =
   ((-(1 / (2 * gW u (polar 1 t) ^ 2)) : ℝ) : ℂ) * Ψ t := by
  intro t
  rw [hΨ]
  exact tan_alg _ _ _ _ _ _ _ h _ _ (hEpos _ (hm t)).ne' (hWpos _ (hm t)).ne'
   (Real.sq_sqrt (hpos _ (hm t)).le) (hh _ (pol_D2 zero_le_one le_rfl t))
 have hΨd : ∀ θ, DifferentiableAt ℝ Ψ θ := by
  intro θ
  have d1 := ((Real.hasDerivAt_sin θ).ofReal_comp).differentiableAt
  have d2 := ((Real.hasDerivAt_cos θ).ofReal_comp).differentiableAt
  have d3 := (hτ θ).differentiableAt
  have d4 := (hq θ).differentiableAt
  rw [hΨ]
  exact ((d1.neg.add (d2.mul d3)).pow 2).mul d4
 have hΨ0 : ∀ θ, Ψ θ ≠ 0 := by
  intro θ
  rw [hΨ]
  exact mul_ne_zero (pow_ne_zero 2 (hne θ)) (hq0 θ)
 have hcongr : ∫ θ in (0 : ℝ)..(2 * π),
   ((starRingEnd ℂ) (tanQ u h (Real.sin θ) (Real.cos θ) (polar 1 θ)) *
    deriv (fun t => tanQ u h (Real.sin t) (Real.cos t) (polar 1 t)) θ).im /
    ‖tanQ u h (Real.sin θ) (Real.cos θ) (polar 1 θ)‖ ^ 2 =
   ∫ θ in (0 : ℝ)..(2 * π), ((starRingEnd ℂ) (Ψ θ) * deriv Ψ θ).im / ‖Ψ θ‖ ^ 2 :=
  intervalIntegral.integral_congr fun θ _ =>
   wind_scale (g := fun t => tanQ u h (Real.sin t) (Real.cos t) (polar 1 t)) (hρ θ)
    (hΨd θ).hasDerivAt
    (neg_ne_zero.mpr (one_div_pos.mpr (mul_pos two_pos (pow_pos (hWpos _ (hm θ)) 2))).ne')
    (hΨ0 θ) hT
 rw [hcongr, hc]
 linarith
end OMA.P_mo_510794_H3
namespace H3
abbrev L (ι : Type) := lp (fun _ : ι => ℝ) 1
noncomputable def e {ι : Type} [DecidableEq ι] (i : ι) : L ι := lp.single 1 i (1 : ℝ)
theorem L_summable {ι : Type} (f : L ι) : Summable (fun i => ‖f i‖) := by
 simpa using f.2.summable (by simp)
theorem L_norm {ι : Type} (f : L ι) : ‖f‖ = ∑' i, ‖f i‖ := by
 rw [lp.norm_eq_tsum_rpow (by simp)]
 simp
section lift
variable {ι κ : Type} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem lift_summable [CompleteSpace F] (v : ι -> F) (C : ℝ) (hv : ∀ i, ‖v i‖ <= C) (f : L ι) :
  Summable (fun i => f i • v i) := by
 refine Summable.of_norm_bounded (g := fun i => ‖f i‖ * C) ((L_summable f).mul_right C)
  (fun i => ?_)
 rw [norm_smul]
 exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)
noncomputable def lift [CompleteSpace F] (v : ι -> F) (C : ℝ) (hv : ∀ i, ‖v i‖ <= C) :
  L ι →L[ℝ] F :=
 LinearMap.mkContinuous
  {toFun := fun f => ∑' i, f i • v i
   map_add' := fun f g => by
    rw [<- (lift_summable v C hv f).tsum_add (lift_summable v C hv g)]
    exact tsum_congr fun i => by rw [lp.coeFn_add, Pi.add_apply, add_smul]
   map_smul' := fun c f => by
    rw [RingHom.id_apply, <- (lift_summable v C hv f).tsum_const_smul c]
    exact tsum_congr fun i => by rw [lp.coeFn_smul, Pi.smul_apply, smul_assoc] }
  C (fun f => by
   change ‖∑' i, f i • v i‖ <= C * ‖f‖
   rw [L_norm, <- tsum_mul_left]
   refine tsum_of_norm_bounded ((L_summable f).mul_left C).hasSum (fun i => ?_)
   rw [norm_smul, mul_comm]
   exact mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _))
theorem lift_norm_le [CompleteSpace F] (v : ι -> F) (C : ℝ) (hC : 0 <= C) (hv : ∀ i, ‖v i‖ <= C) :
  ‖lift v C hv‖ <= C :=
 LinearMap.mkContinuous_norm_le _ hC _
theorem lift_e [DecidableEq ι] [CompleteSpace F] (v : ι -> F) (C : ℝ) (hv : ∀ i, ‖v i‖ <= C)
  (i : ι) : lift v C hv (e i) = v i := by
 change ∑' j, (e i : L ι) j • v j = v i
 rw [tsum_eq_single i]
 ·rw [e, lp.single_apply_self, one_smul]
 ·intro j hj
  rw [e, lp.single_apply_ne _ _ _ hj, zero_smul]
theorem ext_e [DecidableEq ι] {A B : L ι →L[ℝ] F} (h : ∀ i, A (e i) = B (e i)) : A = B := by
 ext f
 have hf := lp.hasSum_single (E := fun _ : ι => ℝ) (p := 1) (by simp) f
 have h1 := A.hasSum hf
 have h2 := B.hasSum hf
 have h3 : (fun i => A (lp.single 1 i (f i))) = fun i => B (lp.single 1 i (f i)) := by
  funext i
  have : (lp.single 1 i (f i) : L ι) = f i • e i := by
   rw [e, <- lp.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, map_smul, h]
 rw [h3] at h1
 exact h1.unique h2
noncomputable def lift2 [CompleteSpace F] (v : ι -> κ -> F) (C : ℝ) (hC : 0 <= C)
  (hv : ∀ i k, ‖v i k‖ <= C) : L ι →L[ℝ] L κ →L[ℝ] F :=
 lift (fun i => lift (v i) C (hv i)) C (fun i => lift_norm_le _ C hC _)
theorem lift2_norm_le [CompleteSpace F] (v : ι -> κ -> F) (C : ℝ) (hC : 0 <= C)
  (hv : ∀ i k, ‖v i k‖ <= C) : ‖lift2 v C hC hv‖ <= C :=
 lift_norm_le _ C hC _
theorem lift2_e [DecidableEq ι] [DecidableEq κ] [CompleteSpace F] (v : ι -> κ -> F) (C : ℝ)
  (hC : 0 <= C) (hv : ∀ i k, ‖v i k‖ <= C) (i : ι) (k : κ) :
  lift2 v C hC hv (e i) (e k) = v i k := by
 rw [lift2, lift_e, lift_e]
theorem ext2_e [DecidableEq ι] [DecidableEq κ] {A B : L ι →L[ℝ] L κ →L[ℝ] F}
  (h : ∀ i k, A (e i) (e k) = B (e i) (e k)) : A = B :=
 ext_e fun i => ext_e fun k => h i k
end lift
theorem e_norm {ι : Type} [DecidableEq ι] (i : ι) : ‖(e i : L ι)‖ = 1 := by
 rw [e, lp.norm_single (by simp)]
 simp
theorem smul_e_norm_le {ι : Type} [DecidableEq ι] (i : ι) (c C : ℝ) (h : |c| <= C) :
  ‖(c • e i : L ι)‖ <= C := by
 rw [norm_smul, e_norm, mul_one]
 exact h
end H3
namespace H3
open Topology
abbrev A := L (ℕ × ℕ)
abbrev Du := A →L[ℝ] ℂ
theorem half_le {q : ℂ × ℂ} (h : ‖q‖ <= 2) : ‖q.1 / 2‖ <= 1 /\ ‖q.2 / 2‖ <= 1 := by
 have h1 := (norm_fst_le q).trans h
 have h2 := (norm_snd_le q).trans h
 constructor
 ·rw [norm_div, Complex.norm_two]
  linarith
 ·rw [norm_div, Complex.norm_two]
  linarith
theorem half_lt {q : ℂ × ℂ} (h : ‖q‖ < 2) : ‖q.1 / 2‖ < 1 /\ ‖q.2 / 2‖ < 1 := by
 have h1 := (norm_fst_le q).trans_lt h
 have h2 := (norm_snd_le q).trans_lt h
 constructor
 ·rw [norm_div, Complex.norm_two]
  linarith
 ·rw [norm_div, Complex.norm_two]
  linarith
theorem mono_le {q : ℂ × ℂ} (h : ‖q‖ <= 2) (p : ℕ × ℕ) :
  ‖(q.1 / 2) ^ p.1 * (q.2 / 2) ^ p.2‖ <= 1 := by
 rw [norm_mul, norm_pow, norm_pow]
 exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (half_le h).1) (pow_nonneg (norm_nonneg _) _)
  (pow_le_one₀ (norm_nonneg _) (half_le h).2)
open Classical in
noncomputable def ev (q : ℂ × ℂ) : Du :=
 if h : ‖q‖ <= 2 then lift (fun p : ℕ × ℕ => (q.1 / 2) ^ p.1 * (q.2 / 2) ^ p.2) 1 (mono_le h) else 0
theorem ev_e {q : ℂ × ℂ} (h : ‖q‖ <= 2) (a b : ℕ) :
  ev q (e (a, b)) = (q.1 / 2) ^ a * (q.2 / 2) ^ b := by
 rw [ev, dif_pos h, lift_e]
noncomputable def shz : A →L[ℝ] A :=
 lift (fun p : ℕ × ℕ => if p.1 = 0 then 0 else e (p.1 - 1, p.2)) 1 (by
  intro p
  by_cases h : p.1 = 0
  ·simp [h]
  ·rw [if_neg h, e_norm])
noncomputable def shw : A →L[ℝ] A :=
 lift (fun p : ℕ × ℕ => if p.2 = 0 then 0 else e (p.1, p.2 - 1)) 1 (by
  intro p
  by_cases h : p.2 = 0
  ·simp [h]
  ·rw [if_neg h, e_norm])
theorem shz_zero (b : ℕ) : shz (e (0, b)) = 0 := by
 rw [shz, lift_e, if_pos rfl]
theorem shz_succ (a b : ℕ) : shz (e (a + 1, b)) = e (a, b) := by
 rw [shz, lift_e, if_neg (Nat.succ_ne_zero a)]
 rfl
theorem shw_zero (a : ℕ) : shw (e (a, 0)) = 0 := by
 rw [shw, lift_e, if_pos rfl]
theorem shw_succ (a b : ℕ) : shw (e (a, b + 1)) = e (a, b) := by
 rw [shw, lift_e, if_neg (Nat.succ_ne_zero b)]
 rfl
theorem shz_norm : ‖shz‖ <= 1 := lift_norm_le _ 1 zero_le_one _
theorem shw_norm : ‖shw‖ <= 1 := lift_norm_le _ 1 zero_le_one _
noncomputable def pre (S : A →L[ℝ] A) : Du →L[ℂ] Du :=
 LinearMap.mkContinuous
  {toFun := fun φ => φ.comp S
   map_add' := fun φ ψ => ContinuousLinearMap.add_comp φ ψ S
   map_smul' := fun c φ => ContinuousLinearMap.smul_comp c φ S }
  ‖S‖ (fun φ => by
   rw [mul_comm]
   exact φ.opNorm_comp_le S)
theorem pre_norm (S : A →L[ℝ] A) : ‖pre S‖ <= ‖S‖ :=
 LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
theorem resolvent_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (S1 S2 : V →L[ℂ] V) (h1 : ‖S1‖ <= 1) (h2 : ‖S2‖ <= 1) (v0 : V) (E : ℂ × ℂ -> V)
  (hE : ∀ q : ℂ × ℂ, ‖q‖ < 2 ->
   (1 - (q.2 / 2) • S2) ((1 - (q.1 / 2) • S1) (E q)) = v0)
  {n : WithTop ℕ∞} {q : ℂ × ℂ} (h : ‖q‖ < 2) : ContDiffAt ℂ n E q := by
 have unit : ∀ (c : ℂ) (S : V →L[ℂ] V), ‖c‖ < 1 -> ‖S‖ <= 1 -> IsUnit (1 - c • S) := by
  intro c S hc hS
  have h3 : ‖c • S‖ < 1 := by
   rw [norm_smul]
   nlinarith [norm_nonneg c, norm_nonneg S]
  exact isUnit_one_sub_of_norm_lt_one h3
 have u1 : ∀ q : ℂ × ℂ, ‖q‖ < 2 -> IsUnit (1 - (q.1 / 2) • S1) :=
  fun q hq => unit _ _ (half_lt hq).1 h1
 have u2 : ∀ q : ℂ × ℂ, ‖q‖ < 2 -> IsUnit (1 - (q.2 / 2) • S2) :=
  fun q hq => unit _ _ (half_lt hq).2 h2
 have eq : ∀ q : ℂ × ℂ, ‖q‖ < 2 -> E q =
   Ring.inverse (1 - (q.1 / 2) • S1) (Ring.inverse (1 - (q.2 / 2) • S2) v0) := by
  intro q hq
  have k1 := Ring.inverse_mul_cancel _ (u1 q hq)
  have k2 := Ring.inverse_mul_cancel _ (u2 q hq)
  have k3 : Ring.inverse (1 - (q.2 / 2) • S2) ((1 - (q.2 / 2) • S2) ((1 - (q.1 / 2) • S1) (E q)))
    = (1 - (q.1 / 2) • S1) (E q) := DFunLike.congr_fun k2 _
  have k4 : Ring.inverse (1 - (q.1 / 2) • S1) ((1 - (q.1 / 2) • S1) (E q)) = E q :=
   DFunLike.congr_fun k1 _
  rw [<- hE q hq, k3, k4]
 have hopen : ∀ᶠ p in 𝓝 q, ‖p‖ < 2 := (isOpen_lt continuous_norm continuous_const).mem_nhds h
 have l1 : ContDiff ℂ n (fun q : ℂ × ℂ => q.1 / 2) := contDiff_fst.div_const 2
 have l2 : ContDiff ℂ n (fun q : ℂ × ℂ => q.2 / 2) := contDiff_snd.div_const 2
 have c1 : ContDiffAt ℂ n (fun q : ℂ × ℂ => (1 : V →L[ℂ] V) - (q.1 / 2) • S1) q := by
  fun_prop
 have c2 : ContDiffAt ℂ n (fun q : ℂ × ℂ => (1 : V →L[ℂ] V) - (q.2 / 2) • S2) q := by
  fun_prop
 have i1 : ContDiffAt ℂ n (Ring.inverse : (V →L[ℂ] V) -> (V →L[ℂ] V)) (1 - (q.1 / 2) • S1) := by
  obtain ⟨u, hu⟩ := u1 q h
  rw [<- hu]
  exact contDiffAt_ringInverse ℂ u
 have i2 : ContDiffAt ℂ n (Ring.inverse : (V →L[ℂ] V) -> (V →L[ℂ] V)) (1 - (q.2 / 2) • S2) := by
  obtain ⟨u, hu⟩ := u2 q h
  rw [<- hu]
  exact contDiffAt_ringInverse ℂ u
 have d1 := ContDiffAt.comp (f := fun q : ℂ × ℂ => (1 : V →L[ℂ] V) - (q.1 / 2) • S1) q i1 c1
 have d2 := ContDiffAt.comp (f := fun q : ℂ × ℂ => (1 : V →L[ℂ] V) - (q.2 / 2) • S2) q i2 c2
 refine (d1.clm_apply (d2.clm_apply (contDiffAt_const (c := v0)))).congr_of_eventuallyEq ?_
 filter_upwards [hopen] with p hp
 exact eq p hp
noncomputable def ev0 : Du :=
 lift (fun p : ℕ × ℕ => if p = (0, 0) then (1 : ℂ) else 0) 1 (by
  intro p
  by_cases h : p = (0, 0)
  ·simp [h]
  ·simp [h])
noncomputable def V1 (q : ℂ × ℂ) : Du := ev q - (q.1 / 2) • (ev q).comp shz
theorem V1_e {q : ℂ × ℂ} (h : ‖q‖ <= 2) (a b : ℕ) :
  V1 q (e (a, b)) = if a = 0 then (q.2 / 2) ^ b else 0 := by
 change ev q (e (a, b)) - (q.1 / 2) * ev q (shz (e (a, b))) = _
 cases a with
 | zero => rw [shz_zero, map_zero, ev_e h, if_pos rfl]; ring
 | succ a => rw [shz_succ, ev_e h, ev_e h, if_neg (Nat.succ_ne_zero a)]; ring
theorem V2_ev {q : ℂ × ℂ} (h : ‖q‖ <= 2) : V1 q - (q.2 / 2) • (V1 q).comp shw = ev0 := by
 refine ext_e ?_
 rintro ⟨a, b⟩
 change V1 q (e (a, b)) - (q.2 / 2) * V1 q (shw (e (a, b))) = _
 rw [ev0, lift_e]
 cases b with
 | zero =>
  rw [shw_zero, map_zero, V1_e h]
  by_cases ha : a = 0 <;> simp [ha]
 | succ b =>
  rw [shw_succ, V1_e h, V1_e h]
  by_cases ha : a = 0
  ·simp only [ha, if_true, Prod.mk.injEq, Nat.succ_ne_zero, and_false, if_false]
   ring
  ·simp [ha]
theorem ev_contDiffAt {n : WithTop ℕ∞} {q : ℂ × ℂ} (h : ‖q‖ < 2) : ContDiffAt ℂ n ev q :=
 resolvent_smooth (pre shz) (pre shw) ((pre_norm shz).trans shz_norm)
  ((pre_norm shw).trans shw_norm) ev0 ev (fun _ hq => V2_ev hq.le) h
noncomputable def mulA : A →L[ℝ] A →L[ℝ] A :=
 lift2 (fun p q : ℕ × ℕ => e (p.1 + q.1, p.2 + q.2)) 1 zero_le_one
  (fun _ _ => (e_norm _).le)
theorem ev_mul {q : ℂ × ℂ} (h : ‖q‖ <= 2) (f g : A) : ev q (mulA f g) = ev q f * ev q g := by
 have key : (ContinuousLinearMap.compL ℝ A A ℂ (ev q)).comp mulA =
   (ContinuousLinearMap.mul ℝ ℂ).bilinearComp (ev q) (ev q) := by
  refine ext2_e ?_
  rintro ⟨a, b⟩ ⟨c, d⟩
  change ev q (mulA (e (a, b)) (e (c, d))) = ev q (e (a, b)) * ev q (e (c, d))
  rw [mulA, lift2_e, ev_e h, ev_e h, ev_e h]
  ring
 exact DFunLike.congr_fun (DFunLike.congr_fun key f) g
end H3
namespace H3
open Topology
noncomputable def atf (f : A) : Du →L[ℂ] ℂ :=
 LinearMap.mkContinuous
  {toFun := fun φ => φ f
   map_add' := fun _ _ => rfl
   map_smul' := fun _ _ => rfl }
  ‖f‖ (fun φ => by
   rw [mul_comm]
   exact φ.le_opNorm f)
noncomputable def Dz (E : ℂ × ℂ -> Du) (q : ℂ × ℂ) : Du := fderiv ℂ E q (1, 0)
noncomputable def Dw (E : ℂ × ℂ -> Du) (q : ℂ × ℂ) : Du := fderiv ℂ E q (0, 1)
theorem hasDerivAt_z {E : ℂ × ℂ -> Du} {z w : ℂ} (hE : DifferentiableAt ℂ E (z, w)) (f : A) :
  HasDerivAt (fun x => E (x, w) f) (Dz E (z, w) f) z := by
 have hp : HasDerivAt (fun x : ℂ => (x, w)) ((1 : ℂ), (0 : ℂ)) z :=
  (hasDerivAt_id z).prodMk (hasDerivAt_const z w)
 have h1 : HasDerivAt (fun x : ℂ => E (x, w)) (fderiv ℂ E (z, w) (1, 0)) z :=
  HasFDerivAt.comp_hasDerivAt (f := fun x : ℂ => (x, w)) z hE.hasFDerivAt hp
 exact (atf f).hasFDerivAt.comp_hasDerivAt z h1
theorem hasDerivAt_w {E : ℂ × ℂ -> Du} {z w : ℂ} (hE : DifferentiableAt ℂ E (z, w)) (f : A) :
  HasDerivAt (fun y => E (z, y) f) (Dw E (z, w) f) w := by
 have hp : HasDerivAt (fun y : ℂ => (z, y)) ((0 : ℂ), (1 : ℂ)) w :=
  (hasDerivAt_const w z).prodMk (hasDerivAt_id w)
 have h1 : HasDerivAt (fun y : ℂ => E (z, y)) (fderiv ℂ E (z, w) (0, 1)) w :=
  HasFDerivAt.comp_hasDerivAt (f := fun y : ℂ => (z, y)) w hE.hasFDerivAt hp
 exact (atf f).hasFDerivAt.comp_hasDerivAt w h1
theorem ev_diff {q : ℂ × ℂ} (h : ‖q‖ < 2) : DifferentiableAt ℂ ev q :=
 (ev_contDiffAt (n := 1) h).differentiableAt one_ne_zero
theorem near_z {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) :
  ∀ᶠ x in 𝓝 z, ‖((x, w) : ℂ × ℂ)‖ < 2 :=
 (isOpen_lt (f := fun x : ℂ => ‖((x, w) : ℂ × ℂ)‖) (by fun_prop) continuous_const).mem_nhds h
theorem near_w {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) :
  ∀ᶠ y in 𝓝 w, ‖((z, y) : ℂ × ℂ)‖ < 2 :=
 (isOpen_lt (f := fun y : ℂ => ‖((z, y) : ℂ × ℂ)‖) (by fun_prop) continuous_const).mem_nhds h
theorem hasDerivAt_mono (z : ℂ) (a : ℕ) :
  HasDerivAt (fun x : ℂ => (x / 2) ^ a) (a * (z / 2) ^ (a - 1) * (1 / 2)) z :=
 ((hasDerivAt_id z).div_const (2 : ℂ)).pow a
theorem Dz_ev_e {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (a b : ℕ) :
  Dz ev (z, w) (e (a, b)) = a * (z / 2) ^ (a - 1) * (1 / 2) * (w / 2) ^ b := by
 have h1 := hasDerivAt_z (ev_diff h) (e (a, b))
 have h2 := (hasDerivAt_mono z a).mul_const ((w / 2) ^ b)
 have h4 : (fun x => ev (x, w) (e (a, b))) =ᶠ[𝓝 z] fun x => (x / 2) ^ a * (w / 2) ^ b := by
  filter_upwards [near_z h] with x hx using ev_e hx.le a b
 exact h1.unique (h2.congr_of_eventuallyEq h4)
theorem Dw_ev_e {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (a b : ℕ) :
  Dw ev (z, w) (e (a, b)) = (z / 2) ^ a * (b * (w / 2) ^ (b - 1) * (1 / 2)) := by
 have h1 := hasDerivAt_w (ev_diff h) (e (a, b))
 have h2 := (hasDerivAt_mono w b).const_mul ((z / 2) ^ a)
 have h4 : (fun y => ev (z, y) (e (a, b))) =ᶠ[𝓝 w] fun y => (z / 2) ^ a * (y / 2) ^ b := by
  filter_upwards [near_w h] with y hy using ev_e hy.le a b
 exact h1.unique (h2.congr_of_eventuallyEq h4)
theorem bi_ext {T : A →L[ℝ] A →L[ℝ] A} {φ α β : Du}
  (h : ∀ i j, φ (T (e i) (e j)) = α (e i) * β (e j)) (f g : A) :
  φ (T f g) = α f * β g := by
 have s1 : ∀ i x, φ (T (e i) x) = α (e i) * β x := by
  intro i x
  have : φ.comp (T (e i)) = α (e i) • β := ext_e fun j => h i j
  exact DFunLike.congr_fun this x
 have : φ.comp (T.flip g) = β g • α := ext_e fun i => by
  change φ (T (e i) g) = β g * α (e i)
  rw [s1, mul_comm]
 have h2 : φ (T f g) = β g * α f := DFunLike.congr_fun this f
 rw [h2, mul_comm]
theorem tri_ext {T : A →L[ℝ] A →L[ℝ] A →L[ℝ] A} {φ α β γ : Du}
  (h : ∀ i j k, φ (T (e i) (e j) (e k)) = α (e i) * β (e j) * γ (e k)) (f g k : A) :
  φ (T f g k) = α f * β g * γ k := by
 have s1 : ∀ i y x, φ (T (e i) y x) = α (e i) * β y * γ x := by
  intro i y x
  have := bi_ext (T := T (e i)) (φ := φ) (α := α (e i) • β) (β := γ) (fun j k => h i j k) y x
  exact this
 have : φ.comp ((T.flip g).flip k) = (β g * γ k) • α := ext_e fun i => by
  change φ (T (e i) g k) = β g * γ k * α (e i)
  rw [s1]
  ring
 have h2 : φ (T f g k) = β g * γ k * α f := DFunLike.congr_fun this f
 rw [h2]
 ring
theorem halg (c X Y : ℂ) (hc : c ≠ 0) : 2 / c * (c * X * (1 / 2) * Y) = X * Y := by
 field_simp
noncomputable def sw : A →L[ℝ] A :=
 lift (fun p : ℕ × ℕ => e (p.2, p.1)) 1 (fun _ => (e_norm _).le)
theorem norm_swap (z w : ℂ) : ‖((w, z) : ℂ × ℂ)‖ = ‖((z, w) : ℂ × ℂ)‖ := by
 rw [Prod.norm_def, Prod.norm_def, max_comm]
theorem ev_sw {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ <= 2) (f : A) :
  ev (z, w) (sw f) = ev (w, z) f := by
 have key : (ev (z, w)).comp sw = ev (w, z) := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change ev (z, w) (sw (e (a, b))) = _
  rw [sw, lift_e, ev_e h, ev_e ((norm_swap z w).trans_le h)]
  exact mul_comm _ _
 exact DFunLike.congr_fun key f
theorem ev_conj {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ <= 2) (f : A) :
  ev (starRingEnd ℂ z, starRingEnd ℂ w) f = starRingEnd ℂ (ev (z, w) f) := by
 have h' : ‖((starRingEnd ℂ z, starRingEnd ℂ w) : ℂ × ℂ)‖ <= 2 := by
  rw [Prod.norm_def] at h ⊢
  simpa using h
 have key : ev (starRingEnd ℂ z, starRingEnd ℂ w) =
   (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ev (z, w)) := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change _ = starRingEnd ℂ (ev (z, w) (e (a, b)))
  rw [ev_e h, ev_e h', map_mul, map_pow, map_pow, map_div₀, map_div₀, Complex.conj_ofNat]
 exact DFunLike.congr_fun key f
end H3
namespace H3
open Topology
noncomputable def Mz : A →L[ℝ] A :=
 lift (fun p : ℕ × ℕ => (2 : ℝ) • e (p.1 + 1, p.2)) 2
  (fun _ => smul_e_norm_le _ _ _ (by norm_num))
noncomputable def evB (q : ℂ × ℂ) : Du := pre Mz (Dz ev q)
theorem evB_e {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (a b : ℕ) :
  evB (z, w) (e (a, b)) = (a + 1) * (z / 2) ^ a * (w / 2) ^ b := by
 change Dz ev (z, w) (Mz (e (a, b))) = _
 rw [Mz, lift_e, map_smul, Dz_ev_e h, Complex.real_smul]
 dsimp only
 rw [Nat.add_sub_cancel]
 push_cast
 ring
theorem Dz_ev_contDiffAt {n : WithTop ℕ∞} {q : ℂ × ℂ} (h : ‖q‖ < 2) :
  ContDiffAt ℂ n (Dz ev) q :=
 ((ev_contDiffAt (n := ⊤) h).fderiv_right (m := n) le_top).clm_apply contDiffAt_const
theorem Dw_ev_contDiffAt {n : WithTop ℕ∞} {q : ℂ × ℂ} (h : ‖q‖ < 2) :
  ContDiffAt ℂ n (Dw ev) q :=
 ((ev_contDiffAt (n := ⊤) h).fderiv_right (m := n) le_top).clm_apply contDiffAt_const
theorem evB_contDiffAt {n : WithTop ℕ∞} {q : ℂ × ℂ} (h : ‖q‖ < 2) : ContDiffAt ℂ n evB q :=
 (pre Mz).contDiff.contDiffAt.comp q (Dz_ev_contDiffAt h)
theorem evB_diff {q : ℂ × ℂ} (h : ‖q‖ < 2) : DifferentiableAt ℂ evB q :=
 (evB_contDiffAt (n := 1) h).differentiableAt one_ne_zero
theorem Dw_evB_e {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (a b : ℕ) :
  Dw evB (z, w) (e (a, b)) =
   (a + 1) * (z / 2) ^ a * (b * (w / 2) ^ (b - 1) * (1 / 2)) := by
 have h1 := hasDerivAt_w (evB_diff h) (e (a, b))
 have h2 := (hasDerivAt_mono w b).const_mul (((a : ℂ) + 1) * (z / 2) ^ a)
 have h4 : (fun y => evB (z, y) (e (a, b))) =ᶠ[𝓝 w]
   fun y => ((a : ℂ) + 1) * (z / 2) ^ a * (y / 2) ^ b := by
  filter_upwards [near_w h] with y hy using evB_e hy a b
 exact h1.unique (h2.congr_of_eventuallyEq h4)
theorem ratio_le (a d : ℕ) : ((a : ℝ) + 1) / (a + d + 1) <= 1 := by
 have h1 : (0 : ℝ) <= a := a.cast_nonneg
 have h2 : (0 : ℝ) <= d := d.cast_nonneg
 rw [div_le_one (by positivity)]
 linarith
theorem ratio_nonneg (a d : ℕ) : 0 <= ((a : ℝ) + 1) / (a + d + 1) := by positivity
noncomputable def P1 : A →L[ℝ] A →L[ℝ] A :=
 lift2 (fun p q : ℕ × ℕ =>
   (2 * (((p.1 : ℝ) + 1) / (p.1 + q.2 + 1))) • e (p.2 + q.1, p.1 + q.2 + 1)) 2 zero_le_two
  (fun p q => smul_e_norm_le _ _ _ (by
   have h1 := ratio_le p.1 q.2
   have h2 := ratio_nonneg p.1 q.2
   rw [abs_of_nonneg (by linarith)]
   linarith))
theorem Dw_P1 {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (b G : A) :
  Dw ev (z, w) (P1 b G) = evB (w, z) b * ev (z, w) G := by
 have h' : ‖((w, z) : ℂ × ℂ)‖ < 2 := (norm_swap z w).trans_lt h
 refine bi_ext (T := P1) (φ := Dw ev (z, w)) (α := evB (w, z)) (β := ev (z, w)) ?_ b G
 rintro ⟨a, b⟩ ⟨c, d⟩
 rw [P1, lift2_e, map_smul, Dw_ev_e h, evB_e h', ev_e h.le, Complex.real_smul]
 dsimp only
 rw [Nat.add_sub_cancel]
 have hne : ((a : ℂ) + d + 1) ≠ 0 := by
  have := Nat.cast_add_one_ne_zero (R := ℂ) (a + d)
  push_cast at this
  exact this
 push_cast
 field_simp
 ring
noncomputable def P3 : A →L[ℝ] A →L[ℝ] A →L[ℝ] A :=
 lift (fun g : ℕ × ℕ => lift2 (fun p q : ℕ × ℕ =>
   (2 * (((p.1 : ℝ) + 1) / (p.1 + (g.1 + q.2 : ℕ) + 1)) *
    (((q.1 : ℝ) + 1) / (q.1 + (g.2 + p.2 : ℕ) + 1))) •
    e (p.1 + (g.1 + q.2), q.1 + (g.2 + p.2) + 1)) 2 zero_le_two
  (fun p q => smul_e_norm_le _ _ _ (by
   have h1 := ratio_le p.1 (g.1 + q.2)
   have h2 := ratio_nonneg p.1 (g.1 + q.2)
   have h3 := ratio_le q.1 (g.2 + p.2)
   have h4 := ratio_nonneg q.1 (g.2 + p.2)
   rw [abs_of_nonneg (mul_nonneg (by linarith) h4)]
   nlinarith))) 2 (fun _ => lift2_norm_le _ 2 zero_le_two _)
theorem Dw_P3 {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (G b1 b2 : A) :
  Dw evB (z, w) (P3 G b1 b2) = ev (z, w) G * evB (z, w) b1 * evB (w, z) b2 := by
 have h' : ‖((w, z) : ℂ × ℂ)‖ < 2 := (norm_swap z w).trans_lt h
 refine tri_ext (T := P3) (φ := Dw evB (z, w)) (α := ev (z, w)) (β := evB (z, w))
  (γ := evB (w, z)) ?_ G b1 b2
 rintro ⟨c, d⟩ ⟨a, b⟩ ⟨a', b'⟩
 rw [P3, lift_e, lift2_e, map_smul, Dw_evB_e h, evB_e h', evB_e h, ev_e h.le, Complex.real_smul]
 dsimp only
 rw [Nat.add_sub_cancel]
 have n1 : ((a : ℂ) + (c + b') + 1) ≠ 0 := by
  have := Nat.cast_add_one_ne_zero (R := ℂ) (a + (c + b'))
  push_cast at this
  exact this
 have n2 : ((a' : ℂ) + (d + b) + 1) ≠ 0 := by
  have := Nat.cast_add_one_ne_zero (R := ℂ) (a' + (d + b))
  push_cast at this
  exact this
 push_cast
 field_simp
 ring
theorem evB_conj {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (f : A) :
  evB (starRingEnd ℂ z, starRingEnd ℂ w) f = starRingEnd ℂ (evB (z, w) f) := by
 have h' : ‖((starRingEnd ℂ z, starRingEnd ℂ w) : ℂ × ℂ)‖ < 2 := by
  rw [Prod.norm_def] at h ⊢
  simpa using h
 have key : evB (starRingEnd ℂ z, starRingEnd ℂ w) =
   (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (evB (z, w)) := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change _ = starRingEnd ℂ (evB (z, w) (e (a, b)))
  rw [evB_e h, evB_e h', map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀, map_add,
   map_one, Complex.conj_natCast, Complex.conj_ofNat]
 exact DFunLike.congr_fun key f
theorem evB_one {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) : evB (z, w) (e (0, 0)) = 1 := by
 rw [evB_e h]
 simp
noncomputable def P2 (b G : A) : A := sw (P1 b (sw G))
end H3
namespace H3
open Topology
theorem P1_e (a b c d : ℕ) : P1 (e (a, b)) (e (c, d)) =
  (2 * (((a : ℝ) + 1) / (a + d + 1))) • e (b + c, a + d + 1) := by
 rw [P1, lift2_e]
theorem mulA_e (a b c d : ℕ) : mulA (e (a, b)) (e (c, d)) = e (a + c, b + d) := by
 rw [mulA, lift2_e]
theorem sw_e (a b : ℕ) : sw (e (a, b)) = e (b, a) := by
 rw [sw, lift_e]
noncomputable def hz : A →L[ℝ] A :=
 lift (fun p : ℕ × ℕ => if p.2 = 0 then e (p.1, 0) else 0) 1 (by
  intro p
  by_cases h : p.2 = 0
  ·rw [if_pos h, e_norm]
  ·simp [h])
noncomputable def hz1 : A →L[ℝ] A :=
 lift (fun p : ℕ × ℕ => if p.2 = 0 /\ p.1 ≠ 0 then e (p.1, 0) else 0) 1 (by
  intro p
  by_cases h : p.2 = 0 /\ p.1 ≠ 0
  ·rw [if_pos h, e_norm]
  ·rw [if_neg h, norm_zero]
   exact zero_le_one)
theorem hz_e (a b : ℕ) : hz (e (a, b)) = if b = 0 then e (a, 0) else 0 := by
 rw [hz, lift_e]
theorem hz1_e (a b : ℕ) : hz1 (e (a, b)) = if b = 0 /\ a ≠ 0 then e (a, 0) else 0 := by
 rw [hz1, lift_e]
noncomputable def rho : A →L[ℝ] L ℕ :=
 lift (fun p : ℕ × ℕ => if p.2 <= p.1 then ((1 / 4 : ℝ) ^ p.2) • e (p.1 - p.2) else 0) 1 (by
  intro p
  by_cases h : p.2 <= p.1
  ·rw [if_pos h]
   refine smul_e_norm_le _ _ _ ?_
   rw [abs_of_nonneg (by positivity)]
   exact pow_le_one₀ (by norm_num) (by norm_num)
  ·rw [if_neg h, norm_zero]
   exact zero_le_one)
theorem rho_e (a b : ℕ) :
  rho (e (a, b)) = if b <= a then ((1 / 4 : ℝ) ^ b) • e (a - b) else 0 := by
 rw [rho, lift_e]
noncomputable def Lam : L ℕ →L[ℝ] A :=
 lift (fun k : ℕ => if k = 0 then e (1, 0) else (2 : ℝ) • e (k + 1, 0)) 2 (by
  intro k
  by_cases h : k = 0
  ·rw [if_pos h, e_norm]
   exact one_le_two
  ·rw [if_neg h]
   exact smul_e_norm_le _ _ _ (by norm_num))
theorem Lam_e (k : ℕ) : Lam (e k) = if k = 0 then e (1, 0) else (2 : ℝ) • e (k + 1, 0) := by
 rw [Lam, lift_e]
noncomputable def mbc (k : ℕ) : ℝ := 3 * (k + 3) * (k + 4) / (16 * (k + 1) * (2 * k + 7))
theorem mbc_le (k : ℕ) : |mbc k| <= 1 := by
 have h : (0 : ℝ) <= k := k.cast_nonneg
 unfold mbc
 rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
 nlinarith
noncomputable def mbv : ℕ -> A
 | 0 => 0
 | 1 => 0
 | 2 => 0
 | (k + 3) => mbc k • e (k + 1, 0)
noncomputable def MB : L ℕ →L[ℝ] A :=
 lift mbv 1 (by
  rintro (_ | _ | _ | k)
  ·simp [mbv]
  ·simp [mbv]
  ·simp [mbv]
  ·exact smul_e_norm_le _ _ _ (mbc_le k))
theorem MB_e (k : ℕ) : MB (e k) = mbv k := by
 rw [MB, lift_e]
noncomputable def cf2 : L ℕ →L[ℝ] ℝ :=
 lift (fun k : ℕ => if k = 2 then (1 : ℝ) else 0) 1 (by
  intro k
  by_cases h : k = 2 <;> simp [h])
theorem cf2_e (k : ℕ) : cf2 (e k) = if k = 2 then 1 else 0 := by
 rw [cf2, lift_e]
noncomputable def one : A := e (0, 0)
noncomputable def zA : A := (2 : ℝ) • e (1, 0)
noncomputable def wA : A := (2 : ℝ) • e (0, 1)
noncomputable def GG (n : A) : A := one + mulA n (sw n)
noncomputable def JJ (n b : A) : A := P1 b (mulA (GG n) (GG n))
noncomputable def T1 (ε : ℝ) (ν a : A) : A :=
 JJ (zA + ε • ν) (one + ε • a) -
  Lam (rho (mulA zA (sw (JJ (zA + ε • ν) (one + ε • a))) +
   mulA wA (JJ (zA + ε • ν) (one + ε • a)) + ε • mulA ν (sw ν)))
noncomputable def T2 (ε : ℝ) (ν a : A) : A :=
 (-2 : ℝ) • P3 (mulA (sw (zA + ε • ν)) (GG (zA + ε • ν))) (one + ε • a) (one + ε • a)
noncomputable def c0 : A := (2 : ℝ) • P2 one (mulA zA zA) - (2 : ℝ) • P1 one one
noncomputable def c1 (ε : ℝ) (ν a : A) : A :=
 (2 : ℝ) • P2 a (mulA (zA + ε • ν) (zA + ε • ν)) +
  (2 : ℝ) • P2 one ((2 : ℝ) • mulA zA ν + ε • mulA ν ν) - (2 : ℝ) • P1 (hz a) one
noncomputable def c30 : A := (2 : ℝ) • P2 one zA + (2 : ℝ) • P1 one wA
noncomputable def k31 (ε : ℝ) (ν a : A) : A :=
 (2 : ℝ) • P2 a (zA + ε • ν) + (2 : ℝ) • P2 one ν +
  (2 : ℝ) • P1 (hz a) (sw (hz (zA + ε • ν))) + (2 : ℝ) • P1 one (sw (hz ν))
noncomputable def c31 (ε : ℝ) (ν a : A) : A := (1 / 2 : ℝ) • (k31 ε ν a + sw (k31 ε ν a))
noncomputable def RR (ε : ℝ) (ν a : A) (s : ℝ) : A :=
 mulA (sw ν) (c0 + ε • c1 ε ν a) + mulA ν (sw (c0 + ε • c1 ε ν a)) +
  mulA wA (c1 ε ν a) + mulA zA (sw (c1 ε ν a)) +
  mulA (c0 + ε • c1 ε ν a) (sw (c0 + ε • c1 ε ν a)) + (4 / 3 : ℝ) • c31 ε ν a +
  mulA (s • one + c30 + ε • c31 ε ν a) (s • one + c30 + ε • c31 ε ν a)
abbrev X := A × A × ℝ
noncomputable def rr (ε : ℝ) (ν a : A) (s : ℝ) : L ℕ :=
 rho (RR ε (T1 ε ν a) (hz1 a + T2 ε ν a) s)
noncomputable def TT (p : ℝ × X) : X :=
 (T1 p.1 p.2.1 p.2.2.1,
  hz1 p.2.2.1 + T2 p.1 p.2.1 p.2.2.1 - MB (rr p.1 p.2.1 p.2.2.1 p.2.2.2),
  p.2.2.2 - (1 / 8 : ℝ) * cf2 (rr p.1 p.2.1 p.2.2.1 p.2.2.2))
section smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f s : E -> ℝ} {g h : E -> A}
theorem T1_cd (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) :
  ContDiff ℝ 1 (fun x => T1 (f x) (g x) (h x)) := by
 unfold T1 JJ GG
 fun_prop
theorem T2_cd (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) :
  ContDiff ℝ 1 (fun x => T2 (f x) (g x) (h x)) := by
 unfold T2 GG
 fun_prop
theorem c1_cd (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) :
  ContDiff ℝ 1 (fun x => c1 (f x) (g x) (h x)) := by
 unfold c1 P2
 fun_prop
theorem c31_cd (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) :
  ContDiff ℝ 1 (fun x => c31 (f x) (g x) (h x)) := by
 unfold c31 k31 P2
 fun_prop
theorem RR_cd (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
  (hs : ContDiff ℝ 1 s) : ContDiff ℝ 1 (fun x => RR (f x) (g x) (h x) (s x)) := by
 have h1 := c1_cd hf hg hh
 have h2 := c31_cd hf hg hh
 unfold RR
 fun_prop
theorem rr_cd (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
  (hs : ContDiff ℝ 1 s) : ContDiff ℝ 1 (fun x => rr (f x) (g x) (h x) (s x)) := by
 have h1 := T1_cd hf hg hh
 have h2 := T2_cd hf hg hh
 have h3 : ContDiff ℝ 1 (fun x => hz1 (h x) + T2 (f x) (g x) (h x)) := by fun_prop
 have h4 := RR_cd hf h1 h3 hs
 unfold rr
 fun_prop
theorem TT_contDiff : ContDiff ℝ 1 TT := by
 have h0 : ContDiff ℝ 1 (fun p : ℝ × X => p.1) := by fun_prop
 have h1 : ContDiff ℝ 1 (fun p : ℝ × X => p.2.1) := by fun_prop
 have h2 : ContDiff ℝ 1 (fun p : ℝ × X => p.2.2.1) := by fun_prop
 have h3 : ContDiff ℝ 1 (fun p : ℝ × X => p.2.2.2) := by fun_prop
 have k1 := T1_cd h0 h1 h2
 have k2 := T2_cd h0 h1 h2
 have k3 := rr_cd h0 h1 h2 h3
 unfold TT
 fun_prop
end smooth
theorem smul_e_congr {ι : Type} [DecidableEq ι] {c d : ℝ} {p q : ι} (h1 : c = d) (h2 : p = q) :
  (c • e p : L ι) = d • e q := by
 rw [h1, h2]
theorem zz_eq : mulA zA zA = (4 : ℝ) • e (2, 0) := by
 rw [zA, map_smul, map_smul, ContinuousLinearMap.smul_apply, mulA_e, smul_smul]
 exact smul_e_congr (by norm_num) rfl
theorem c30_eq : c30 = (4 : ℝ) • e (2, 0) + (4 : ℝ) • e (0, 2) := by
 have h1 : P1 one wA = (2 : ℝ) • e (0, 2) := by
  rw [one, wA, map_smul, P1_e, smul_smul]
  exact smul_e_congr (by norm_num) rfl
 have h2 : sw zA = wA := by rw [zA, map_smul, sw_e, wA]
 rw [c30, P2, h2, h1, map_smul, sw_e, smul_smul, smul_smul]
 norm_num
noncomputable def c1L : A →L[ℝ] A :=
 (2 : ℝ) • (sw.comp (P1.flip (sw (mulA zA zA)))) - (2 : ℝ) • ((P1.flip one).comp hz)
noncomputable def k31L : A →L[ℝ] A :=
 (2 : ℝ) • (sw.comp (P1.flip (sw zA))) + (2 : ℝ) • ((P1.flip (sw (hz zA))).comp hz)
noncomputable def c31L : A →L[ℝ] A := (1 / 2 : ℝ) • (k31L + sw.comp k31L)
noncomputable def Lin : A →L[ℝ] A :=
 (mulA wA).comp c1L + (mulA zA).comp (sw.comp c1L) + (4 / 3 : ℝ) • c31L
theorem RR_zero (ν x y : A) (s : ℝ) : RR 0 ν (x + y) s = RR 0 ν y 0 + Lin x +
  ((s * s) • mulA one one + s • (mulA one c30 + mulA c30 one)) := by
 simp only [RR, c1, c31, k31, Lin, c1L, c31L, k31L, P2, zero_smul, add_zero, zero_add, map_add, map_sub,
  map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
  ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
  ContinuousLinearMap.flip_apply]
 module
end H3
namespace H3
open Topology
theorem sw_zz : sw (mulA zA zA) = (4 : ℝ) • e (0, 2) := by
 rw [zz_eq, map_smul, sw_e]
theorem sw_zA : sw zA = wA := by
 rw [zA, map_smul, sw_e, wA]
theorem hz_zA : hz zA = zA := by
 rw [zA, map_smul, hz_e, if_pos rfl]
theorem c1L_e (k : ℕ) : c1L (e (k + 1, 0)) =
  (16 * (k + 2) / (k + 4) : ℝ) • e (k + 4, 0) - (4 : ℝ) • e (0, k + 2) := by
 change (2 : ℝ) • sw (P1 (e (k + 1, 0)) (sw (mulA zA zA))) -
  (2 : ℝ) • P1 (hz (e (k + 1, 0))) one = _
 rw [sw_zz, hz_e, if_pos rfl, one, map_smul, P1_e, P1_e, map_smul, map_smul, sw_e]
 simp only [smul_smul]
 refine congrArg₂ (· - ·) (smul_e_congr ?_ rfl) (smul_e_congr ?_ rfl)
 ·push_cast
  ring
 ·have h : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
  push_cast
  rw [add_zero, div_self h]
  norm_num
theorem k31L_e (k : ℕ) : k31L (e (k + 1, 0)) =
  (8 * (k + 2) / (k + 3) : ℝ) • e (k + 3, 0) + (8 * (k + 2) / (k + 3) : ℝ) • e (0, k + 3) := by
 change (2 : ℝ) • sw (P1 (e (k + 1, 0)) (sw zA)) +
  (2 : ℝ) • P1 (hz (e (k + 1, 0))) (sw (hz zA)) = _
 rw [hz_zA, sw_zA, hz_e, if_pos rfl, wA, map_smul, P1_e, map_smul, map_smul, sw_e]
 simp only [smul_smul]
 refine congrArg₂ (· + ·) (smul_e_congr ?_ rfl) (smul_e_congr ?_ rfl)
 ·push_cast
  ring
 ·push_cast
  ring
theorem c31L_e (k : ℕ) : c31L (e (k + 1, 0)) =
  (8 * (k + 2) / (k + 3) : ℝ) • e (k + 3, 0) + (8 * (k + 2) / (k + 3) : ℝ) • e (0, k + 3) := by
 change (1 / 2 : ℝ) • (k31L (e (k + 1, 0)) + sw (k31L (e (k + 1, 0)))) = _
 rw [k31L_e, map_add, map_smul, map_smul, sw_e, sw_e]
 module
theorem mbc_pos (k : ℕ) : 0 < mbc k := by
 unfold mbc
 positivity
theorem scal (k : ℕ) : (8 * (k + 2) / (k + 4) - 8 + 4 / 3 * (8 * (k + 2) / (k + 3)) : ℝ) =
  (mbc k)⁻¹ := by
 have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
 have h4 : (k : ℝ) + 4 ≠ 0 := by positivity
 have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
 have h7 : 2 * (k : ℝ) + 7 ≠ 0 := by positivity
 unfold mbc
 rw [inv_div]
 field_simp
 ring
theorem rho_Lin (k : ℕ) : rho (Lin (e (k + 1, 0))) = (mbc k)⁻¹ • e (k + 3) := by
 change rho (mulA wA (c1L (e (k + 1, 0))) + mulA zA (sw (c1L (e (k + 1, 0)))) +
  (4 / 3 : ℝ) • c31L (e (k + 1, 0))) = _
 have r1 : rho (e (0 + (k + 4), 1 + 0)) = ((1 / 4 : ℝ) ^ (1 + 0)) • e (k + 3) := by
  rw [rho_e, if_pos (by omega), show 0 + (k + 4) - (1 + 0) = k + 3 by omega]
 have r2 : rho (e (0 + 0, 1 + (k + 2))) = 0 := by
  rw [rho_e, if_neg (by omega)]
 have r3 : rho (e (1 + 0, 0 + (k + 4))) = 0 := by
  rw [rho_e, if_neg (by omega)]
 have r4 : rho (e (1 + (k + 2), 0 + 0)) = ((1 / 4 : ℝ) ^ (0 + 0)) • e (k + 3) := by
  rw [rho_e, if_pos (by omega), show 1 + (k + 2) - (0 + 0) = k + 3 by omega]
 have r5 : rho (e (k + 3, 0)) = ((1 / 4 : ℝ) ^ 0) • e (k + 3) := by
  rw [rho_e, if_pos (by omega), show k + 3 - 0 = k + 3 by omega]
 have r6 : rho (e (0, k + 3)) = 0 := by
  rw [rho_e, if_neg (by omega)]
 rw [c1L_e, c31L_e, wA, zA, <- scal]
 simp only [map_add, map_sub, map_smul, ContinuousLinearMap.smul_apply, mulA_e, sw_e,
  r1, r2, r3, r4, r5, r6]
 module
theorem MB_rho_Lin (x : A) : MB (rho (Lin (hz1 x))) = hz1 x := by
 have key : MB.comp (rho.comp (Lin.comp hz1)) = hz1 := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change MB (rho (Lin (hz1 (e (a, b))))) = hz1 (e (a, b))
  rw [hz1_e]
  by_cases h : b = 0 /\ a ≠ 0
  ·rw [if_pos h]
   cases a with
   | zero => exact absurd rfl h.2
   | succ k =>
    rw [rho_Lin, map_smul, MB_e]
    change (mbc k)⁻¹ • mbc k • e (k + 1, 0) = _
    rw [smul_smul, inv_mul_cancel₀ (mbc_pos k).ne', one_smul]
  ·rw [if_neg h, map_zero, map_zero, map_zero]
 exact DFunLike.congr_fun key x
theorem cf2_rho_Lin (x : A) : cf2 (rho (Lin (hz1 x))) = 0 := by
 have key : cf2.comp (rho.comp (Lin.comp hz1)) = 0 := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change cf2 (rho (Lin (hz1 (e (a, b))))) = 0
  rw [hz1_e]
  by_cases h : b = 0 /\ a ≠ 0
  ·rw [if_pos h]
   cases a with
   | zero => exact absurd rfl h.2
   | succ k => rw [rho_Lin, map_smul, cf2_e, if_neg (by omega), smul_zero]
  ·rw [if_neg h, map_zero, map_zero, map_zero]
 exact DFunLike.congr_fun key x
theorem rho_oo : rho (mulA one one) = e 0 := by
 rw [one, mulA_e, rho_e, if_pos le_rfl, pow_zero, one_smul]
theorem rho_oc : rho (mulA one c30 + mulA c30 one) = (8 : ℝ) • e 2 := by
 have r1 : rho (e (0 + 2, 0 + 0)) = e 2 := by
  rw [rho_e, if_pos (by omega), pow_zero, one_smul]
 have r2 : rho (e (0 + 0, 0 + 2)) = 0 := by rw [rho_e, if_neg (by omega)]
 have r3 : rho (e (2 + 0, 0 + 0)) = e 2 := by
  rw [rho_e, if_pos (by omega), pow_zero, one_smul]
 have r4 : rho (e (0 + 0, 2 + 0)) = 0 := by rw [rho_e, if_neg (by omega)]
 rw [c30_eq, one]
 simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
  mulA_e, r1, r2, r3, r4]
 module
theorem T1_zero (ν a : A) : T1 0 ν a = T1 0 0 0 := by
 simp only [T1, zero_smul]
theorem T2_zero (ν a : A) : T2 0 ν a = T2 0 0 0 := by
 simp only [T2, zero_smul]
theorem rr_zero (ν a : A) (s : ℝ) : rr 0 ν a s =
  rho (RR 0 (T1 0 0 0) (T2 0 0 0) 0) + rho (Lin (hz1 a)) + ((s * s) • e 0 + s • (8 : ℝ) • e 2) := by
 rw [rr, T1_zero, T2_zero, RR_zero, map_add, map_add, map_add, map_smul, map_smul, rho_oo, rho_oc]
theorem TT_zero (V : X) : TT (0, V) = TT (0, 0) := by
 obtain ⟨ν, a, s⟩ := V
 have m0 : MB (e 0) = 0 := MB_e 0
 have m2 : MB (e 2) = 0 := MB_e 2
 have c0' : cf2 (e 0) = 0 := by rw [cf2_e, if_neg (by omega)]
 have c2' : cf2 (e 2) = 1 := by rw [cf2_e, if_pos rfl]
 have g : ∀ (ν a : A) (s : ℝ), TT (0, (ν, a, s)) =
   (T1 0 0 0, T2 0 0 0 - MB (rho (RR 0 (T1 0 0 0) (T2 0 0 0) 0)),
    -(1 / 8 : ℝ) * cf2 (rho (RR 0 (T1 0 0 0) (T2 0 0 0) 0))) := by
  intro ν a s
  change (T1 0 ν a, hz1 a + T2 0 ν a - MB (rr 0 ν a s), s - (1 / 8 : ℝ) * cf2 (rr 0 ν a s)) = _
  refine Prod.ext (T1_zero ν a) (Prod.ext ?_ ?_)
  ·change hz1 a + T2 0 ν a - MB (rr 0 ν a s) = _
   rw [rr_zero, T2_zero]
   simp only [map_add, map_smul, m0, m2, MB_rho_Lin, smul_zero, add_zero]
   abel
  ·change s - (1 / 8 : ℝ) * cf2 (rr 0 ν a s) = _
   rw [rr_zero]
   simp only [map_add, map_smul, c0', c2', cf2_rho_Lin, smul_eq_mul]
   ring
 rw [g ν a s]
 exact (g 0 0 0).symm
end H3
namespace H3
open Topology
theorem sgn_le (n : ℕ) : |((-1 : ℝ) ^ n)| <= 1 := by
 rw [abs_pow, abs_neg, abs_one, one_pow]
noncomputable def sg : A →L[ℝ] A :=
 lift (fun p : ℕ × ℕ => ((-1 : ℝ) ^ (p.1 + p.2)) • e p) 1
  (fun p => smul_e_norm_le _ _ _ (sgn_le _))
theorem sg_e (a b : ℕ) : sg (e (a, b)) = ((-1 : ℝ) ^ (a + b)) • e (a, b) := by
 rw [sg, lift_e]
noncomputable def sgN : L ℕ →L[ℝ] L ℕ :=
 lift (fun k : ℕ => ((-1 : ℝ) ^ k) • e k) 1 (fun _ => smul_e_norm_le _ _ _ (sgn_le _))
theorem sgN_e (k : ℕ) : sgN (e k) = ((-1 : ℝ) ^ k) • e k := by
 rw [sgN, lift_e]
theorem P3_e (c d a b a' b' : ℕ) : P3 (e (c, d)) (e (a, b)) (e (a', b')) =
  (2 * (((a : ℝ) + 1) / (a + (c + b' : ℕ) + 1)) * (((a' : ℝ) + 1) / (a' + (d + b : ℕ) + 1))) •
   e (a + (c + b'), a' + (d + b) + 1) := by
 rw [P3, lift_e, lift2_e]
theorem sg_mulA (f g : A) : sg (mulA f g) = mulA (sg f) (sg g) := by
 have key : (ContinuousLinearMap.compL ℝ A A A sg).comp mulA = mulA.bilinearComp sg sg := by
  refine ext2_e ?_
  rintro ⟨a, b⟩ ⟨c, d⟩
  change sg (mulA (e (a, b)) (e (c, d))) = mulA (sg (e (a, b))) (sg (e (c, d)))
  simp only [mulA_e, sg_e, map_smul, ContinuousLinearMap.smul_apply, smul_smul]
  refine smul_e_congr ?_ rfl
  ring
 exact DFunLike.congr_fun (DFunLike.congr_fun key f) g
theorem sg_P1 (f g : A) : sg (P1 f g) = -P1 (sg f) (sg g) := by
 have key : (ContinuousLinearMap.compL ℝ A A A sg).comp P1 = -(P1.bilinearComp sg sg) := by
  refine ext2_e ?_
  rintro ⟨a, b⟩ ⟨c, d⟩
  change sg (P1 (e (a, b)) (e (c, d))) = -P1 (sg (e (a, b))) (sg (e (c, d)))
  simp only [P1_e, sg_e, map_smul, ContinuousLinearMap.smul_apply, smul_smul, <- neg_smul]
  refine smul_e_congr ?_ rfl
  ring
 exact DFunLike.congr_fun (DFunLike.congr_fun key f) g
theorem sg_P3 (G x y : A) : sg (P3 G x y) = -P3 (sg G) (sg x) (sg y) := by
 have s1 : ∀ i j y, sg (P3 (e i) (e j) y) = -P3 (sg (e i)) (sg (e j)) (sg y) := by
  rintro ⟨c, d⟩ ⟨a, b⟩ y
  have key : sg.comp (P3 (e (c, d)) (e (a, b))) =
    -((P3 (sg (e (c, d))) (sg (e (a, b)))).comp sg) := by
   refine ext_e ?_
   rintro ⟨a', b'⟩
   change sg (P3 (e (c, d)) (e (a, b)) (e (a', b'))) =
    -P3 (sg (e (c, d))) (sg (e (a, b))) (sg (e (a', b')))
   simp only [P3_e, sg_e, map_smul, ContinuousLinearMap.smul_apply, smul_smul, <- neg_smul]
   refine smul_e_congr ?_ rfl
   ring
  exact DFunLike.congr_fun key y
 have s2 : ∀ i x y, sg (P3 (e i) x y) = -P3 (sg (e i)) (sg x) (sg y) := by
  intro i x y
  have key : sg.comp ((P3 (e i)).flip y) = -(((P3 (sg (e i))).flip (sg y)).comp sg) :=
   ext_e fun j => s1 i j y
  exact DFunLike.congr_fun key x
 have key : sg.comp ((P3.flip x).flip y) = -(((P3.flip (sg x)).flip (sg y)).comp sg) :=
  ext_e fun i => s2 i x y
 exact DFunLike.congr_fun key G
theorem sg_sw (f : A) : sg (sw f) = sw (sg f) := by
 have key : sg.comp sw = sw.comp sg := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change sg (sw (e (a, b))) = sw (sg (e (a, b)))
  rw [sw_e, sg_e, sg_e, map_smul, sw_e, add_comm]
 exact DFunLike.congr_fun key f
theorem sg_sg (f : A) : sg (sg f) = f := by
 have key : sg.comp sg = ContinuousLinearMap.id ℝ A := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change sg (sg (e (a, b))) = e (a, b)
  rw [sg_e, map_smul, sg_e, smul_smul, <- mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
 exact DFunLike.congr_fun key f
theorem sg_hz (f : A) : sg (hz f) = hz (sg f) := by
 have key : sg.comp hz = hz.comp sg := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change sg (hz (e (a, b))) = hz (sg (e (a, b)))
  rw [sg_e, map_smul, hz_e]
  by_cases h : b = 0
  ·rw [if_pos h, sg_e, h]
  ·rw [if_neg h, map_zero, smul_zero]
 exact DFunLike.congr_fun key f
theorem sg_hz1 (f : A) : sg (hz1 f) = hz1 (sg f) := by
 have key : sg.comp hz1 = hz1.comp sg := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change sg (hz1 (e (a, b))) = hz1 (sg (e (a, b)))
  rw [sg_e, map_smul, hz1_e]
  by_cases h : b = 0 /\ a ≠ 0
  ·rw [if_pos h, sg_e, h.1]
  ·rw [if_neg h, map_zero, smul_zero]
 exact DFunLike.congr_fun key f
theorem sgN_rho (f : A) : sgN (rho f) = rho (sg f) := by
 have key : sgN.comp rho = rho.comp sg := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change sgN (rho (e (a, b))) = rho (sg (e (a, b)))
  rw [sg_e, map_smul, rho_e]
  by_cases h : b <= a
  ·obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
   rw [if_pos h, map_smul, sgN_e, smul_smul, smul_smul, Nat.add_sub_cancel_left]
   refine smul_e_congr ?_ rfl
   have h2 : ((-1 : ℝ)) ^ (b + c + b) = (-1) ^ c := by
    rw [show b + c + b = 2 * b + c by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
   rw [h2, mul_comm]
  ·rw [if_neg h, map_zero, smul_zero]
 exact DFunLike.congr_fun key f
theorem sg_Lam (r : L ℕ) : sg (Lam r) = -Lam (sgN r) := by
 have key : sg.comp Lam = -(Lam.comp sgN) := by
  refine ext_e ?_
  intro k
  change sg (Lam (e k)) = -Lam (sgN (e k))
  rw [sgN_e, map_smul, Lam_e]
  by_cases h : k = 0
  ·rw [if_pos h, sg_e, h, <- neg_smul]
   refine smul_e_congr ?_ rfl
   norm_num
  ·rw [if_neg h, map_smul, sg_e, smul_smul, smul_smul, <- neg_smul]
   refine smul_e_congr ?_ rfl
   ring
 exact DFunLike.congr_fun key r
theorem sg_MB (r : L ℕ) : sg (MB r) = MB (sgN r) := by
 have key : sg.comp MB = MB.comp sgN := by
  refine ext_e ?_
  intro k
  change sg (MB (e k)) = MB (sgN (e k))
  rw [sgN_e, map_smul, MB_e]
  rcases k with _ | _ | _ | k
  ·change sg 0 = _ • (0 : A)
   rw [map_zero, smul_zero]
  ·change sg 0 = _ • (0 : A)
   rw [map_zero, smul_zero]
  ·change sg 0 = _ • (0 : A)
   rw [map_zero, smul_zero]
  ·change sg (mbc k • e (k + 1, 0)) = ((-1 : ℝ) ^ (k + 3)) • mbc k • e (k + 1, 0)
   rw [map_smul, sg_e, smul_smul, smul_smul]
   refine smul_e_congr ?_ rfl
   ring
 exact DFunLike.congr_fun key r
theorem sg_one : sg one = one := by
 rw [one, sg_e, pow_zero, one_smul]
theorem sg_zA : sg zA = -zA := by
 rw [zA, map_smul, sg_e, <- smul_neg, <- neg_one_smul ℝ (e (1, 0) : A)]
 norm_num
theorem sg_wA : sg wA = -wA := by
 rw [<- sw_zA, sg_sw, sg_zA, map_neg]
theorem sg_c0 : sg c0 = -c0 := by
 simp only [c0, P2, map_sub, map_smul, sg_sw, sg_P1, sg_mulA, sg_one, sg_zA, map_neg,
  ContinuousLinearMap.neg_apply, neg_neg]
 module
theorem sg_c30 : sg c30 = c30 := by
 simp only [c30, P2, map_add, map_smul, sg_sw, sg_P1, sg_one, sg_zA, sg_wA, map_neg,
  ContinuousLinearMap.neg_apply, neg_neg]
section parity
variable {ε s : ℝ} {ν a : A}
theorem sg_n (hν : sg ν = -ν) : sg (zA + ε • ν) = -(zA + ε • ν) := by
 rw [map_add, map_smul, hν, sg_zA]
 module
theorem sg_b (ha : sg a = a) : sg (one + ε • a) = one + ε • a := by
 rw [map_add, map_smul, ha, sg_one]
theorem sg_GG {n : A} (hn : sg n = -n) : sg (GG n) = GG n := by
 simp only [GG, map_add, sg_one, sg_mulA, sg_sw, hn, map_neg, ContinuousLinearMap.neg_apply,
  neg_neg]
theorem sg_JJ {n b : A} (hn : sg n = -n) (hb : sg b = b) : sg (JJ n b) = -JJ n b := by
 simp only [JJ, sg_P1, sg_mulA, sg_GG hn, hb]
theorem sg_T1 (hν : sg ν = -ν) (ha : sg a = a) : sg (T1 ε ν a) = -T1 ε ν a := by
 have hJ := sg_JJ (sg_n (ε := ε) hν) (sg_b (ε := ε) ha)
 simp only [T1, map_sub, sg_Lam, sgN_rho, map_add, map_smul, sg_mulA, sg_sw, hJ, hν, sg_zA, sg_wA,
  map_neg, ContinuousLinearMap.neg_apply, neg_neg]
 module
theorem sg_T2 (hν : sg ν = -ν) (ha : sg a = a) : sg (T2 ε ν a) = T2 ε ν a := by
 have hn := sg_n (ε := ε) hν
 simp only [T2, map_smul, sg_P3, sg_mulA, sg_sw, hn, sg_GG hn, sg_b (ε := ε) ha, map_neg,
  ContinuousLinearMap.neg_apply, neg_neg]
theorem sg_c1_aux {n : A} (hn : sg n = -n) (hν : sg ν = -ν) (ha : sg a = a) :
  sg ((2 : ℝ) • P2 a (mulA n n) + (2 : ℝ) • P2 one ((2 : ℝ) • mulA zA ν + ε • mulA ν ν) -
   (2 : ℝ) • P1 (hz a) one) =
  -((2 : ℝ) • P2 a (mulA n n) + (2 : ℝ) • P2 one ((2 : ℝ) • mulA zA ν + ε • mulA ν ν) -
   (2 : ℝ) • P1 (hz a) one) := by
 simp only [P2, map_add, map_sub, map_smul, sg_sw, sg_P1, sg_mulA, sg_hz, sg_one, hn, hν, ha,
  sg_zA, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
 module
theorem sg_c1 (hν : sg ν = -ν) (ha : sg a = a) : sg (c1 ε ν a) = -c1 ε ν a :=
 sg_c1_aux (sg_n hν) hν ha
theorem sg_c31_aux {n : A} (hn : sg n = -n) (hν : sg ν = -ν) (ha : sg a = a) :
  sg ((2 : ℝ) • P2 a n + (2 : ℝ) • P2 one ν + (2 : ℝ) • P1 (hz a) (sw (hz n)) +
   (2 : ℝ) • P1 one (sw (hz ν))) =
  (2 : ℝ) • P2 a n + (2 : ℝ) • P2 one ν + (2 : ℝ) • P1 (hz a) (sw (hz n)) +
   (2 : ℝ) • P1 one (sw (hz ν)) := by
 simp only [P2, map_add, map_smul, sg_sw, sg_P1, sg_hz, sg_one, hn, hν, ha,
  map_neg, neg_neg]
theorem sg_c31 (hν : sg ν = -ν) (ha : sg a = a) : sg (c31 ε ν a) = c31 ε ν a := by
 have h : sg (k31 ε ν a) = k31 ε ν a := sg_c31_aux (sg_n hν) hν ha
 rw [c31, map_smul, map_add, sg_sw, h]
theorem sg_RR_aux {C K1 K2 D : A} (hν : sg ν = -ν) (hC : sg C = -C) (h1 : sg K1 = -K1)
  (h2 : sg K2 = K2) (h4 : sg D = D) :
  sg (mulA (sw ν) C + mulA ν (sw C) + mulA wA K1 + mulA zA (sw K1) + mulA C (sw C) +
   (4 / 3 : ℝ) • K2 + mulA D D) =
  mulA (sw ν) C + mulA ν (sw C) + mulA wA K1 + mulA zA (sw K1) + mulA C (sw C) +
   (4 / 3 : ℝ) • K2 + mulA D D := by
 simp only [map_add, map_smul, sg_mulA, sg_sw, h1, h2, hC, h4, hν, sg_zA,
  sg_wA, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
theorem sg_RR (hν : sg ν = -ν) (ha : sg a = a) : sg (RR ε ν a s) = RR ε ν a s := by
 have h1 := sg_c1 (ε := ε) hν ha
 have h2 := sg_c31 (ε := ε) hν ha
 refine sg_RR_aux hν ?_ h1 h2 ?_
 ·rw [map_add, map_smul, h1, sg_c0]
  module
 ·rw [map_add, map_add, map_smul, map_smul, h2, sg_c30, sg_one]
end parity
end H3
namespace H3
open Topology
theorem small_fixed_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (T : ℝ × X -> X) (hT : ContDiff ℝ 1 T) (V0 : X) (h0 : ∀ V, T (0, V) = V0)
  (s : Set X) (hs : s ∈ 𝓝 V0) :
  ∃ δ > 0, ∀ ε : ℝ, |ε| < δ -> ∃ V ∈ s, T (ε, V) = V := by
 have hd : HasStrictFDerivAt T (fderiv ℝ T (0, V0)) (0, V0) :=
  hT.contDiffAt.hasStrictFDerivAt one_ne_zero
 set D := fderiv ℝ T (0, V0) with hD
 have hz : ∀ v : X, D (0, v) = 0 := by
  intro v
  have h2 : HasFDerivAt (fun V : X => ((0 : ℝ), V)) (ContinuousLinearMap.inr ℝ ℝ X) V0 :=
   hasFDerivAt_prodMk_right 0 V0
  have h1 := HasFDerivAt.comp V0 (g := T) (f := fun V : X => ((0 : ℝ), V)) hd.hasFDerivAt h2
  have h3 : (T ∘ fun V : X => ((0 : ℝ), V)) = fun _ => V0 := funext h0
  rw [h3] at h1
  have h4 := h1.unique (hasFDerivAt_const V0 V0)
  have h5 := DFunLike.congr_fun h4 v
  simpa using h5
 let Ψ : ℝ × X -> ℝ × X := fun p => (p.1, p.2 - T p)
 let A : ℝ × X →L[ℝ] ℝ × X :=
  (ContinuousLinearMap.fst ℝ ℝ X).prod (ContinuousLinearMap.snd ℝ ℝ X - D)
 have hΨ : HasStrictFDerivAt Ψ A (0, V0) :=
  hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_snd.sub hd)
 have hsurj : Function.Surjective A := by
  rintro ⟨a, v⟩
  refine ⟨(a, v + D (a, 0)), ?_⟩
  have h6 : D (a, v + D (a, 0)) = D (a, 0) := by
   have : ((a, v + D (a, 0)) : ℝ × X) = (a, 0) + (0, v + D (a, 0)) := by simp
   rw [this, map_add, hz, add_zero]
  change (a, (v + D (a, 0)) - D (a, v + D (a, 0))) = (a, v)
  rw [h6, add_sub_cancel_right]
 have hmap := hΨ.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)
 have hΨ0 : Ψ (0, V0) = (0, 0) := by simp [Ψ, h0]
 rw [hΨ0] at hmap
 have hU : Ψ '' (Set.univ ×ˢ s) ∈ 𝓝 ((0 : ℝ), (0 : X)) := by
  rw [<- hmap]
  exact Filter.image_mem_map (prod_mem_nhds Filter.univ_mem hs)
 have hcont : Continuous (fun a : ℝ => (a, (0 : X))) := by fun_prop
 have hc : Filter.Tendsto (fun a : ℝ => (a, (0 : X))) (𝓝 0) (𝓝 (0, 0)) := hcont.tendsto' _ _ rfl
 obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (hc hU)
 refine ⟨δ, hδ, fun a ha => ?_⟩
 obtain ⟨⟨a', V⟩, hm, hEq⟩ := hb (show a ∈ Metric.ball (0 : ℝ) δ by simpa [Real.dist_eq] using ha)
 simp only [Ψ, Prod.mk.injEq] at hEq
 obtain ⟨rfl, h2⟩ := hEq
 exact ⟨V, hm.2, (sub_eq_zero.1 h2).symm⟩
noncomputable def PP (V : X) : X :=
 ((1 / 2 : ℝ) • (V.1 - sg V.1), (1 / 2 : ℝ) • (V.2.1 + sg V.2.1), V.2.2)
theorem PP_contDiff : ContDiff ℝ 1 PP := by
 unfold PP
 fun_prop
theorem PP_fst (V : X) : sg (PP V).1 = -(PP V).1 := by
 change sg ((1 / 2 : ℝ) • (V.1 - sg V.1)) = -((1 / 2 : ℝ) • (V.1 - sg V.1))
 rw [map_smul, map_sub, sg_sg]
 module
theorem PP_snd (V : X) : sg (PP V).2.1 = (PP V).2.1 := by
 change sg ((1 / 2 : ℝ) • (V.2.1 + sg V.2.1)) = (1 / 2 : ℝ) • (V.2.1 + sg V.2.1)
 rw [map_smul, map_add, sg_sg, add_comm]
theorem PP_of {V : X} (h1 : sg V.1 = -V.1) (h2 : sg V.2.1 = V.2.1) : PP V = V := by
 refine Prod.ext ?_ (Prod.ext ?_ rfl)
 ·change (1 / 2 : ℝ) • (V.1 - sg V.1) = V.1
  rw [h1]
  module
 ·change (1 / 2 : ℝ) • (V.2.1 + sg V.2.1) = V.2.1
  rw [h2]
  module
theorem TT_parity {ε s : ℝ} {ν a : A} (hν : sg ν = -ν) (ha : sg a = a) :
  sg (TT (ε, (ν, a, s))).1 = -(TT (ε, (ν, a, s))).1 /\
   sg (TT (ε, (ν, a, s))).2.1 = (TT (ε, (ν, a, s))).2.1 := by
 have h1 := sg_T1 (ε := ε) hν ha
 have h2 := sg_T2 (ε := ε) hν ha
 have h3 : sg (hz1 a + T2 ε ν a) = hz1 a + T2 ε ν a := by
  rw [map_add, h2, sg_hz1, ha]
 refine ⟨h1, ?_⟩
 change sg (hz1 a + T2 ε ν a - MB (rr ε ν a s)) = hz1 a + T2 ε ν a - MB (rr ε ν a s)
 rw [map_sub, h3, sg_MB, rr, sgN_rho, sg_RR h1 h3]
noncomputable def Vb : X := PP (TT (0, 0))
theorem exists_fixed (S : Set X) (hS : S ∈ 𝓝 Vb) :
  ∃ δ > 0, ∀ ε : ℝ, |ε| < δ -> ∃ (ν a : A) (s : ℝ),
  ((ν, a, s) : X) ∈ S /\ sg ν = -ν /\ sg a = a /\ TT (ε, (ν, a, s)) = (ν, a, s) := by
 obtain ⟨δ, hδ, H⟩ := small_fixed_point (fun p : ℝ × X => PP (TT p))
  (PP_contDiff.comp TT_contDiff) Vb (fun V => by rw [Vb, TT_zero V]) S hS
 refine ⟨δ, hδ, fun ε hε => ?_⟩
 obtain ⟨⟨ν, a, s⟩, hV, hfix⟩ := H ε hε
 have p1 : sg ν = -ν := by
  have := PP_fst (TT (ε, (ν, a, s)))
  rw [hfix] at this
  exact this
 have p2 : sg a = a := by
  have := PP_snd (TT (ε, (ν, a, s)))
  rw [hfix] at this
  exact this
 refine ⟨ν, a, s, hV, p1, p2, ?_⟩
 have h := TT_parity (ε := ε) (s := s) p1 p2
 rw [<- PP_of h.1 h.2]
 exact hfix
theorem hz1_hz1 (f : A) : hz1 (hz1 f) = hz1 f := by
 have key : hz1.comp hz1 = hz1 := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change hz1 (hz1 (e (a, b))) = hz1 (e (a, b))
  rw [hz1_e]
  by_cases h : b = 0 /\ a ≠ 0
  ·rw [if_pos h, hz1_e, if_pos ⟨rfl, h.2⟩]
  ·rw [if_neg h, map_zero]
 exact DFunLike.congr_fun key f
theorem hz1_MB (r : L ℕ) : hz1 (MB r) = MB r := by
 have key : hz1.comp MB = MB := by
  refine ext_e ?_
  intro k
  change hz1 (MB (e k)) = MB (e k)
  rw [MB_e]
  rcases k with _ | _ | _ | k
  ·exact map_zero hz1
  ·exact map_zero hz1
  ·exact map_zero hz1
  ·change hz1 (mbc k • e (k + 1, 0)) = mbc k • e (k + 1, 0)
   rw [map_smul, hz1_e, if_pos ⟨rfl, Nat.succ_ne_zero k⟩]
 exact DFunLike.congr_fun key r
theorem hz1_P3 (G x y : A) : hz1 (P3 G x y) = 0 := by
 have s1 : ∀ i j y, hz1 (P3 (e i) (e j) y) = 0 := by
  rintro ⟨c, d⟩ ⟨a, b⟩ y
  have key : hz1.comp (P3 (e (c, d)) (e (a, b))) = 0 := by
   refine ext_e ?_
   rintro ⟨a', b'⟩
   change hz1 (P3 (e (c, d)) (e (a, b)) (e (a', b'))) = 0
   rw [P3_e, map_smul, hz1_e, if_neg (fun h => Nat.succ_ne_zero _ h.1), smul_zero]
  exact DFunLike.congr_fun key y
 have s2 : ∀ i x y, hz1 (P3 (e i) x y) = 0 := by
  intro i x y
  have key : hz1.comp ((P3 (e i)).flip y) = 0 := ext_e fun j => s1 i j y
  exact DFunLike.congr_fun key x
 have key : hz1.comp ((P3.flip x).flip y) = 0 := ext_e fun i => s2 i x y
 exact DFunLike.congr_fun key G
noncomputable def cfn (m : ℕ) : L ℕ →L[ℝ] ℝ :=
 lift (fun k : ℕ => if k = m then (1 : ℝ) else 0) 1 (by
  intro k
  by_cases h : k = m <;> simp [h])
theorem cfn_e (m k : ℕ) : cfn m (e k) = if k = m then 1 else 0 := by
 rw [cfn, lift_e]
theorem circle_split (r : L ℕ) :
  r = rho (Lin (MB r)) + cf2 r • e 2 + cfn 1 r • e 1 + cfn 0 r • e 0 := by
 have key : ContinuousLinearMap.id ℝ (L ℕ) = rho.comp (Lin.comp MB) + cf2.smulRight (e 2) +
   (cfn 1).smulRight (e 1) + (cfn 0).smulRight (e 0) := by
  refine ext_e ?_
  intro k
  change e k = rho (Lin (MB (e k))) + cf2 (e k) • e 2 + cfn 1 (e k) • e 1 + cfn 0 (e k) • e 0
  rw [MB_e, cf2_e, cfn_e, cfn_e]
  rcases k with _ | _ | _ | k
  ·simp [mbv]
  ·simp [mbv]
  ·simp [mbv]
  ·change _ = rho (Lin (mbc k • e (k + 1, 0))) + _ + _ + _
   rw [map_smul, map_smul, rho_Lin, smul_smul, mul_inv_cancel₀ (mbc_pos k).ne', one_smul,
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]
   simp
 exact DFunLike.congr_fun key r
theorem cfn_one_sgN (r : L ℕ) : cfn 1 (sgN r) = -cfn 1 r := by
 have key : (cfn 1).comp sgN = -cfn 1 := by
  refine ext_e ?_
  intro k
  change cfn 1 (sgN (e k)) = -cfn 1 (e k)
  rw [sgN_e, map_smul, cfn_e]
  by_cases h : k = 1
  ·rw [if_pos h, h]
   norm_num
  ·rw [if_neg h, smul_zero, neg_zero]
 exact DFunLike.congr_fun key r
theorem fixed_solves {ε s : ℝ} {ν a : A} (hν : sg ν = -ν) (ha : sg a = a)
  (h : TT (ε, (ν, a, s)) = (ν, a, s)) :
  ν = T1 ε ν a /\ a = hz1 a + T2 ε ν a /\ ∃ c : ℝ, rho (RR ε ν a s) = c • e 0 := by
 have h1 : T1 ε ν a = ν := congrArg Prod.fst h
 have h2 : hz1 a + T2 ε ν a - MB (rr ε ν a s) = a := congrArg (fun V : X => V.2.1) h
 have h3 : s - (1 / 8 : ℝ) * cf2 (rr ε ν a s) = s := congrArg (fun V : X => V.2.2) h
 have h4 : cf2 (rr ε ν a s) = 0 := by linarith
 have h5 : MB (rr ε ν a s) = 0 := by
  have h6 := congrArg hz1 h2
  rw [map_sub, map_add, hz1_hz1, hz1_MB, T2, map_smul, hz1_P3, smul_zero, add_zero] at h6
  exact sub_eq_self.1 h6
 have h7 : hz1 a + T2 ε ν a = a := by rw [h5, sub_zero] at h2; exact h2
 have h8 : rr ε ν a s = rho (RR ε ν a s) := by rw [rr, h1, h7]
 refine ⟨h1.symm, h7.symm, cfn 0 (rr ε ν a s), ?_⟩
 have h9 : cfn 1 (rr ε ν a s) = 0 := by
  have h10 : sgN (rr ε ν a s) = rr ε ν a s := by rw [h8, sgN_rho, sg_RR hν ha]
  have h11 := cfn_one_sgN (rr ε ν a s)
  rw [h10] at h11
  linarith
 rw [<- h8]
 conv_lhs => rw [circle_split (rr ε ν a s), h4, h5, h9]
 simp
end H3
namespace H3
open Topology
theorem pl {z w : ℂ} (h1 : ‖z‖ < 2) (h2 : ‖w‖ < 2) : ‖((z, w) : ℂ × ℂ)‖ < 2 := by
 rw [Prod.norm_def]
 exact max_lt h1 h2
theorem ev_one {q : ℂ × ℂ} (h : ‖q‖ <= 2) : ev q one = 1 := by
 rw [one, ev_e h, pow_zero, pow_zero, one_mul]
theorem ev_zA {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ <= 2) : ev (z, w) zA = z := by
 rw [zA, map_smul, ev_e h, Complex.real_smul]
 push_cast
 ring
theorem ev_GG {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ <= 2) (n : A) :
  ev (z, w) (GG n) = 1 + ev (z, w) n * ev (w, z) n := by
 rw [GG, map_add, ev_mul h, ev_sw h, ev_one h]
theorem Dw_hz {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (f : A) : Dw ev (z, w) (hz f) = 0 := by
 have key : (Dw ev (z, w)).comp hz = 0 := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change Dw ev (z, w) (hz (e (a, b))) = 0
  rw [hz_e]
  by_cases hb : b = 0
  ·rw [if_pos hb, Dw_ev_e h]
   simp
  ·rw [if_neg hb, map_zero]
 exact DFunLike.congr_fun key f
theorem hz_Lam (r : L ℕ) : hz (Lam r) = Lam r := by
 have key : hz.comp Lam = Lam := by
  refine ext_e ?_
  intro k
  change hz (Lam (e k)) = Lam (e k)
  rw [Lam_e]
  by_cases hk : k = 0
  ·rw [if_pos hk, hz_e, if_pos rfl]
  ·rw [if_neg hk, map_smul, hz_e, if_pos rfl]
 exact DFunLike.congr_fun key r
theorem hz_one : hz one = one := by
 rw [one, hz_e, if_pos rfl]
theorem DwB_hz1 {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (f : A) : Dw evB (z, w) (hz1 f) = 0 := by
 have key : (Dw evB (z, w)).comp hz1 = 0 := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change Dw evB (z, w) (hz1 (e (a, b))) = 0
  rw [hz1_e]
  by_cases hb : b = 0 /\ a ≠ 0
  ·rw [if_pos hb, Dw_evB_e h]
   simp
  ·rw [if_neg hb, map_zero]
 exact DFunLike.congr_fun key f
theorem DwB_one {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) : Dw evB (z, w) one = 0 := by
 rw [one, Dw_evB_e h]
 simp
theorem eq_n {ε : ℝ} {ν a : A} (hν : ν = T1 ε ν a) {z w : ℂ}
  (h : ‖((z, w) : ℂ × ℂ)‖ < 2) : Dw ev (z, w) (zA + ε • ν) =
   ε * (evB (w, z) (one + ε • a) *
    (1 + ev (z, w) (zA + ε • ν) * ev (w, z) (zA + ε • ν)) ^ 2) := by
 have h1 : Dw ev (z, w) (T1 ε ν a) = evB (w, z) (one + ε • a) *
   (1 + ev (z, w) (zA + ε • ν) * ev (w, z) (zA + ε • ν)) ^ 2 := by
  rw [T1, map_sub, <- hz_Lam, Dw_hz h, sub_zero, JJ, Dw_P1 h, ev_mul h.le, ev_GG h.le, sq]
 rw [<- hν] at h1
 have h2 : Dw ev (z, w) zA = 0 := by rw [<- hz_zA, Dw_hz h]
 rw [map_add, map_smul, h1, h2, zero_add, Complex.real_smul]
theorem eq_b {ε : ℝ} {ν a : A} (ha : a = hz1 a + T2 ε ν a) {z w : ℂ}
  (h : ‖((z, w) : ℂ × ℂ)‖ < 2) : Dw evB (z, w) (one + ε • a) =
   -2 * ε * (ev (w, z) (zA + ε • ν) *
    (1 + ev (z, w) (zA + ε • ν) * ev (w, z) (zA + ε • ν)) *
    evB (z, w) (one + ε • a) * evB (w, z) (one + ε • a)) := by
 have h1 : Dw evB (z, w) (hz1 a + T2 ε ν a) = -2 * (ev (w, z) (zA + ε • ν) *
    (1 + ev (z, w) (zA + ε • ν) * ev (w, z) (zA + ε • ν)) *
    evB (z, w) (one + ε • a) * evB (w, z) (one + ε • a)) := by
  rw [map_add, DwB_hz1 h, zero_add, T2, map_smul, Dw_P3 h, ev_mul h.le, ev_sw h.le, ev_GG h.le,
   Complex.real_smul]
  push_cast
  ring
 rw [<- ha] at h1
 rw [map_add, map_smul, h1, DwB_one h, zero_add, Complex.real_smul]
 ring
theorem Dz_sw {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (f : A) :
  Dz ev (z, w) (sw f) = Dw ev (w, z) f := by
 have key : (Dz ev (z, w)).comp sw = Dw ev (w, z) := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change Dz ev (z, w) (sw (e (a, b))) = Dw ev (w, z) (e (a, b))
  rw [sw_e, Dz_ev_e h, Dw_ev_e ((norm_swap z w).trans_lt h)]
  ring
 exact DFunLike.congr_fun key f
theorem Dz_P2 {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (b G : A) :
  Dz ev (z, w) (P2 b G) = evB (z, w) b * ev (z, w) G := by
 have h' : ‖((w, z) : ℂ × ℂ)‖ < 2 := (norm_swap z w).trans_lt h
 rw [P2, Dz_sw h, Dw_P1 h', ev_sw h'.le]
theorem Dz_P1w {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) (b g : A) :
  Dz ev (z, w) (P1 (hz b) (sw (hz g))) = 0 := by
 have := bi_ext (T := P1.bilinearComp hz (sw.comp hz)) (φ := Dz ev (z, w)) (α := 0) (β := 0) (by
  rintro ⟨a, b⟩ ⟨c, d⟩
  change Dz ev (z, w) (P1 (hz (e (a, b))) (sw (hz (e (c, d))))) = 0 * 0
  rw [hz_e, hz_e, mul_zero]
  by_cases hb : b = 0
  ·by_cases hd : d = 0
   ·rw [if_pos hb, if_pos hd, sw_e, P1_e, map_smul, Dz_ev_e h]
    simp
   ·rw [if_neg hd, map_zero, map_zero, map_zero]
  ·rw [if_neg hb, map_zero, ContinuousLinearMap.zero_apply, map_zero]) b g
 exact this.trans (mul_zero _)
theorem P2_e (a b c d : ℕ) : P2 (e (a, b)) (e (c, d)) =
  (2 * (((a : ℝ) + 1) / (a + c + 1))) • e (a + c + 1, b + d) := by
 rw [P2, sw_e, P1_e, map_smul, sw_e]
theorem Dw0_P2 {w : ℂ} (h : ‖((0, w) : ℂ × ℂ)‖ < 2) (b G : A) :
  Dw ev (0, w) (P2 b G) = 0 := by
 have := bi_ext (T := (ContinuousLinearMap.compL ℝ A A A sw).comp
   (P1.bilinearComp (ContinuousLinearMap.id ℝ A) sw))
   (φ := Dw ev (0, w)) (α := 0) (β := 0) (by
  rintro ⟨a, b⟩ ⟨c, d⟩
  change Dw ev (0, w) (P2 (e (a, b)) (e (c, d))) = 0 * 0
  rw [P2_e, map_smul, Dw_ev_e h]
  simp) b G
 exact this.trans (mul_zero _)
theorem evB_hz0 {w : ℂ} (h : ‖((w, 0) : ℂ × ℂ)‖ < 2) (b : A) : evB (w, 0) (hz b) = evB (w, 0) b := by
 have key : (evB (w, 0)).comp hz = evB (w, 0) := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change evB (w, 0) (hz (e (a, b))) = _
  rw [hz_e]
  by_cases hb : b = 0
  ·rw [if_pos hb, hb]
  ·rw [if_neg hb, map_zero, evB_e h, zero_div, zero_pow hb, mul_zero]
 exact DFunLike.congr_fun key b
theorem ev_hz0 {w : ℂ} (h : ‖((w, 0) : ℂ × ℂ)‖ <= 2) (b : A) : ev (w, 0) (hz b) = ev (w, 0) b := by
 have key : (ev (w, 0)).comp hz = ev (w, 0) := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change ev (w, 0) (hz (e (a, b))) = _
  rw [hz_e]
  by_cases hb : b = 0
  ·rw [if_pos hb, hb]
  ·rw [if_neg hb, map_zero, ev_e h]
   change 0 = (w / 2) ^ a * ((0 : ℂ) / 2) ^ b
   rw [zero_div, zero_pow hb, mul_zero]
 exact DFunLike.congr_fun key b
theorem Dz_ev_diff {q : ℂ × ℂ} (h : ‖q‖ < 2) : DifferentiableAt ℂ (Dz ev) q :=
 (Dz_ev_contDiffAt (n := 1) h).differentiableAt one_ne_zero
theorem Dw_ev_diff {q : ℂ × ℂ} (h : ‖q‖ < 2) : DifferentiableAt ℂ (Dw ev) q :=
 (Dw_ev_contDiffAt (n := 1) h).differentiableAt one_ne_zero
theorem Dz_Dw {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) :
  Dz (Dw ev) (z, w) = Dw (Dz ev) (z, w) := by
 refine ext_e ?_
 rintro ⟨a, b⟩
 have h1 := hasDerivAt_z (Dw_ev_diff h) (e (a, b))
 have h2 := (hasDerivAt_mono z a).mul_const ((b : ℂ) * (w / 2) ^ (b - 1) * (1 / 2))
 have h3 := h1.unique (h2.congr_of_eventuallyEq (by
  filter_upwards [near_z h] with x hx using Dw_ev_e hx a b))
 have k1 := hasDerivAt_w (Dz_ev_diff h) (e (a, b))
 have k2 := (hasDerivAt_mono w b).const_mul ((a : ℂ) * (z / 2) ^ (a - 1) * (1 / 2))
 have k3 := k1.unique (k2.congr_of_eventuallyEq (by
  filter_upwards [near_w h] with y hy using Dz_ev_e hy a b))
 rw [h3, k3]
theorem zero_of_deriv {F : ℂ -> ℂ} (hF : ∀ z : ℂ, ‖z‖ < 2 -> HasDerivAt F 0 z) (h0 : F 0 = 0)
  {z : ℂ} (h : ‖z‖ < 2) : F z = 0 := by
 have hm : ∀ x : ℂ, x ∈ Metric.ball (0 : ℂ) 2 -> ‖x‖ < 2 := fun x hx => by simpa using hx
 rw [<- h0]
 exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 2).isPreconnected
  (fun x hx => (hF x (hm x hx)).differentiableAt.differentiableWithinAt)
  (fun x hx => (hF x (hm x hx)).deriv) (by simpa using h) (by simp)
noncomputable def Cc (n b : A) : A := (2 : ℝ) • P2 b (mulA n n) - (2 : ℝ) • P1 (hz b) one
noncomputable def Ct (n b : A) : A := (2 : ℝ) • P2 b n + (2 : ℝ) • P1 (hz b) (sw (hz n))
theorem sw_one : sw one = one := by rw [one, sw_e]
section system
variable {ε : ℝ} {n b : A}
 (e1 : ∀ z w : ℂ, ‖((z, w) : ℂ × ℂ)‖ < 2 -> Dw ev (z, w) n =
  ε * (evB (w, z) b * (1 + ev (z, w) n * ev (w, z) n) ^ 2))
 (e2 : ∀ z w : ℂ, ‖((z, w) : ℂ × ℂ)‖ < 2 -> Dw evB (z, w) b =
  -2 * ε * (ev (w, z) n * (1 + ev (z, w) n * ev (w, z) n) * evB (z, w) b * evB (w, z) b))
theorem Dz_Cc {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) :
  Dz ev (z, w) (Cc n b) = 2 * (evB (z, w) b * (ev (z, w) n * ev (z, w) n)) := by
 have h1 := Dz_P1w h b one
 rw [hz_one, sw_one] at h1
 rw [Cc, map_sub, map_smul, map_smul, h1, Dz_P2 h, ev_mul h.le, smul_zero, sub_zero,
  Complex.real_smul]
 push_cast
 ring
theorem Dz_Ct {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) :
  Dz ev (z, w) (Ct n b) = 2 * (evB (z, w) b * ev (z, w) n) := by
 rw [Ct, map_add, map_smul, map_smul, Dz_P1w h, Dz_P2 h, smul_zero, add_zero,
  Complex.real_smul]
 push_cast
 ring
include e1 e2
theorem Dw_Cc {z w : ℂ} (hz' : ‖z‖ < 2) (hw : ‖w‖ < 2) :
  Dw ev (z, w) (Cc n b) = -2 * evB (w, z) b := by
 have key := zero_of_deriv (F := fun x => Dw ev (x, w) (Cc n b) + 2 * evB (w, x) b) (by
  intro x hx
  have h := pl hx hw
  have h' := pl hw hx
  have d1 := hasDerivAt_z (Dw_ev_diff h) (Cc n b)
  have d2 := (hasDerivAt_w (evB_diff h') b).const_mul 2
  have dB := hasDerivAt_w (evB_diff h) b
  have dN := hasDerivAt_w (ev_diff h) n
  have k1 := hasDerivAt_w (Dz_ev_diff h) (Cc n b)
  have k3 := k1.unique (((dB.mul (dN.mul dN)).const_mul 2).congr_of_eventuallyEq (by
   filter_upwards [near_w h] with y hy using Dz_Cc hy))
  refine (d1.add d2).congr_deriv ?_
  rw [Dz_Dw h, k3]
  simp only [Pi.mul_apply]
  rw [e1 _ _ h, e2 _ _ h, e2 _ _ h']
  ring) (by
  have h := pl (z := 0) (by simp) hw
  have h' := pl hw (w := 0) (by simp)
  change Dw ev (0, w) (Cc n b) + 2 * evB (w, 0) b = 0
  rw [Cc, map_sub, map_smul, map_smul, Dw0_P2 h, Dw_P1 h, ev_one h.le, evB_hz0 h', smul_zero,
   zero_sub, mul_one, Complex.real_smul]
  push_cast
  ring) hz'
 have key2 : Dw ev (z, w) (Cc n b) + 2 * evB (w, z) b = 0 := key
 linear_combination key2
theorem Dw_Ct {z w : ℂ} (hz' : ‖z‖ < 2) (hw : ‖w‖ < 2) :
  Dw ev (z, w) (Ct n b) = 2 * (evB (w, z) b * ev (w, z) n) := by
 have key := zero_of_deriv
  (F := fun x => Dw ev (x, w) (Ct n b) + (-2) * (evB (w, x) b * ev (w, x) n)) (by
  intro x hx
  have h := pl hx hw
  have h' := pl hw hx
  have d1 := hasDerivAt_z (Dw_ev_diff h) (Ct n b)
  have d2 := ((hasDerivAt_w (evB_diff h') b).mul (hasDerivAt_w (ev_diff h') n)).const_mul (-2)
  have dB := hasDerivAt_w (evB_diff h) b
  have dN := hasDerivAt_w (ev_diff h) n
  have k1 := hasDerivAt_w (Dz_ev_diff h) (Ct n b)
  have k3 := k1.unique (((dB.mul dN).const_mul 2).congr_of_eventuallyEq (by
   filter_upwards [near_w h] with y hy using Dz_Ct hy))
  refine (d1.add d2).congr_deriv ?_
  rw [Dz_Dw h, k3, e1 _ _ h, e2 _ _ h, e2 _ _ h', e1 _ _ h']
  ring) (by
  have h := pl (z := 0) (by simp) hw
  have h' := pl hw (w := 0) (by simp)
  change Dw ev (0, w) (Ct n b) + (-2) * (evB (w, 0) b * ev (w, 0) n) = 0
  rw [Ct, map_add, map_smul, map_smul, Dw0_P2 h, Dw_P1 h, ev_sw h.le, evB_hz0 h',
   ev_hz0 h'.le, smul_zero, zero_add, Complex.real_smul]
  push_cast
  ring) hz'
 have key2 : Dw ev (z, w) (Ct n b) + (-2) * (evB (w, z) b * ev (w, z) n) = 0 := key
 linear_combination key2
end system
end H3
namespace H3
open Topology
theorem sw_sw (f : A) : sw (sw f) = f := by
 have key : sw.comp sw = ContinuousLinearMap.id ℝ A := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change sw (sw (e (a, b))) = e (a, b)
  rw [sw_e, sw_e]
 exact DFunLike.congr_fun key f
theorem mulA_comm (f g : A) : mulA f g = mulA g f := by
 have key : mulA = mulA.flip := by
  refine ext2_e ?_
  rintro ⟨a, b⟩ ⟨c, d⟩
  change mulA (e (a, b)) (e (c, d)) = mulA (e (c, d)) (e (a, b))
  rw [mulA_e, mulA_e, add_comm a, add_comm b]
 exact DFunLike.congr_fun (DFunLike.congr_fun key f) g
theorem sw_mulA (f g : A) : sw (mulA f g) = mulA (sw f) (sw g) := by
 have key : (ContinuousLinearMap.compL ℝ A A A sw).comp mulA = mulA.bilinearComp sw sw := by
  refine ext2_e ?_
  rintro ⟨a, b⟩ ⟨c, d⟩
  change sw (mulA (e (a, b)) (e (c, d))) = mulA (sw (e (a, b))) (sw (e (c, d)))
  rw [mulA_e, sw_e, sw_e, sw_e, mulA_e]
 exact DFunLike.congr_fun (DFunLike.congr_fun key f) g
theorem one_mulA (f : A) : mulA one f = f := by
 have key : mulA one = ContinuousLinearMap.id ℝ A := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change mulA one (e (a, b)) = e (a, b)
  rw [one, mulA_e, zero_add, zero_add]
 exact DFunLike.congr_fun key f
theorem mulA_one (f : A) : mulA f one = f := by rw [mulA_comm, one_mulA]
noncomputable def Pc (z : ℂ) (h : ‖z‖ <= 1) : L ℕ →L[ℝ] ℂ :=
 lift (fun k : ℕ => (z / 2) ^ k) 1 (by
  intro k
  rw [norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  rw [norm_div, Complex.norm_two]
  linarith)
theorem Pc_e (z : ℂ) (h : ‖z‖ <= 1) (k : ℕ) : Pc z h (e k) = (z / 2) ^ k := by
 rw [Pc, lift_e]
theorem norm_pair (z : ℂ) : ‖((z, starRingEnd ℂ z) : ℂ × ℂ)‖ = ‖z‖ := by
 rw [Prod.norm_def]
 simp
theorem circle_eval {z : ℂ} (h : ‖z‖ = 1) (f : A) : ev (z, starRingEnd ℂ z) f =
  Pc z h.le (rho f) + starRingEnd ℂ (Pc z h.le (rho (sw f))) -
   ((cfn 0 (rho f) : ℝ) : ℂ) := by
 have hq : ‖((z, starRingEnd ℂ z) : ℂ × ℂ)‖ <= 2 := by
  rw [norm_pair, h]
  exact one_le_two
 have hz1 : z * starRingEnd ℂ z = 1 := by
  rw [Complex.mul_conj', h]
  norm_num
 have hzz : (z / 2) * (starRingEnd ℂ z / 2) = 1 / 4 := by linear_combination (1 / 4) * hz1
 have key : ev (z, starRingEnd ℂ z) = (Pc z h.le).comp rho +
   (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((Pc z h.le).comp (rho.comp sw)) -
   Complex.ofRealCLM.comp ((cfn 0).comp rho) := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change ev (z, starRingEnd ℂ z) (e (a, b)) =
   Pc z h.le (rho (e (a, b))) + starRingEnd ℂ (Pc z h.le (rho (sw (e (a, b))))) -
    ((cfn 0 (rho (e (a, b))) : ℝ) : ℂ)
  rw [ev_e hq, sw_e]
  simp only [rho_e]
  rcases lt_trichotomy a b with hab | rfl | hab
  ·obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab.le
   have e1 : (z / 2) ^ a * (starRingEnd ℂ z / 2) ^ (a + c) =
     (1 / 4) ^ a * (starRingEnd ℂ z / 2) ^ c := by
    rw [<- hzz, mul_pow, pow_add]
    ring
   rw [if_neg (by omega), if_pos (by omega), map_zero, map_zero, map_smul,
    Nat.add_sub_cancel_left, Pc_e, Complex.real_smul, map_mul, Complex.conj_ofReal, map_pow,
    map_div₀, Complex.conj_ofNat, e1]
   push_cast
   ring
  ·have e1 : (z / 2) ^ a * (starRingEnd ℂ z / 2) ^ a = (1 / 4) ^ a := by
    rw [<- hzz, mul_pow]
   rw [if_pos le_rfl, map_smul (Pc z h.le), map_smul (cfn 0), Nat.sub_self, Pc_e, cfn_e, if_pos rfl,
    Complex.real_smul, map_mul, Complex.conj_ofReal, pow_zero, map_one, e1, smul_eq_mul]
   push_cast
   ring
  ·obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab.le
   have e1 : (z / 2) ^ (b + c) * (starRingEnd ℂ z / 2) ^ b = (1 / 4) ^ b * (z / 2) ^ c := by
    rw [<- hzz, mul_pow, pow_add]
    ring
   rw [if_pos (by omega), if_neg (by omega), map_zero, map_zero, map_smul, map_smul,
    Nat.add_sub_cancel_left, Pc_e, cfn_e, if_neg (by omega), Complex.real_smul, e1]
   push_cast
   simp
 exact DFunLike.congr_fun key f
theorem circle_const {z : ℂ} (h : ‖z‖ = 1) {f : A} {c : ℝ} (hs : sw f = f)
  (hr : rho f = c • e 0) : ev (z, starRingEnd ℂ z) f = c := by
 rw [circle_eval h, hs, hr, map_smul (Pc z h.le), map_smul (cfn 0), Pc_e, cfn_e, if_pos rfl, pow_zero,
  Complex.real_smul, mul_one, Complex.conj_ofReal, smul_eq_mul, mul_one]
 ring
theorem rho_Lam (r : L ℕ) : rho (mulA zA (sw (Lam r)) + mulA wA (Lam r)) = r := by
 have key : rho.comp ((mulA zA).comp (sw.comp Lam) + (mulA wA).comp Lam) =
   ContinuousLinearMap.id ℝ (L ℕ) := by
  refine ext_e ?_
  intro k
  change rho (mulA zA (sw (Lam (e k))) + mulA wA (Lam (e k))) = e k
  rw [Lam_e, zA, wA]
  rcases k with _ | k
  ·have r1 : rho (e (1 + 0, 0 + 1)) = (1 / 4 : ℝ) • e 0 := by
    rw [rho_e, if_pos (by omega)]
    norm_num
   have r2 : rho (e (0 + 1, 1 + 0)) = (1 / 4 : ℝ) • e 0 := by
    rw [rho_e, if_pos (by omega)]
    norm_num
   rw [if_pos rfl, sw_e]
   simp only [map_add, map_smul, ContinuousLinearMap.smul_apply, mulA_e, r1, r2]
   module
  ·have r1 : rho (e (1 + 0, 0 + (k + 1 + 1))) = 0 := by
    rw [rho_e, if_neg (by omega)]
   have r2 : rho (e (0 + (k + 1 + 1), 1 + 0)) = (1 / 4 : ℝ) • e (k + 1) := by
    rw [rho_e, if_pos (by omega), show 0 + (k + 1 + 1) - (1 + 0) = k + 1 by omega, pow_add,
     pow_one, pow_zero, mul_one]
   rw [if_neg (Nat.succ_ne_zero k)]
   simp only [map_add, map_smul, ContinuousLinearMap.smul_apply, sw_e, mulA_e, r1, r2]
   module
 exact DFunLike.congr_fun key r
theorem rho_zw : rho (mulA zA wA) = e 0 := by
 have r1 : rho (e (1 + 0, 0 + 1)) = (1 / 4 : ℝ) • e 0 := by
  rw [rho_e, if_pos (by omega)]
  norm_num
 rw [zA, wA]
 simp only [map_smul, ContinuousLinearMap.smul_apply, mulA_e, r1]
 module
theorem bd1 {ε : ℝ} {ν a : A} (hν : ν = T1 ε ν a) :
  rho (mulA (zA + ε • ν) (sw (zA + ε • ν))) = (1 : ℝ) • e 0 := by
 obtain ⟨J, r, hr, h⟩ : ∃ (J : A) (r : L ℕ),
   r = rho (mulA zA (sw J) + mulA wA J + ε • mulA ν (sw ν)) /\ ν = J - Lam r :=
  ⟨_, _, rfl, hν⟩
 have h3 : mulA zA (sw ν) = mulA zA (sw J) - mulA zA (sw (Lam r)) := by
  rw [<- map_sub, <- map_sub, <- h]
 have h4 : mulA wA ν = mulA wA J - mulA wA (Lam r) := by
  rw [<- map_sub, <- h]
 have h5 := rho_Lam r
 have h6 : mulA zA (sw ν) + mulA wA ν + ε • mulA ν (sw ν) =
   (mulA zA (sw J) + mulA wA J + ε • mulA ν (sw ν)) -
    (mulA zA (sw (Lam r)) + mulA wA (Lam r)) := by
  rw [h3, h4]
  abel
 have h7 : rho (mulA zA (sw ν) + mulA wA ν + ε • mulA ν (sw ν)) = 0 := by
  rw [h6, map_sub, h5, <- hr, sub_self]
 have h8 : mulA (zA + ε • ν) (sw (zA + ε • ν)) = mulA zA wA +
   ε • (mulA zA (sw ν) + mulA wA ν + ε • mulA ν (sw ν)) := by
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
   sw_zA, mulA_comm ν wA]
  module
 rw [h8, map_add, map_smul, h7, rho_zw, smul_zero, add_zero, one_smul]
theorem rho_Z0 : rho (mulA wA c0 + mulA zA (sw c0) + (4 / 3 : ℝ) • c30) = 0 := by
 have hc : c0 = (16 / 3 : ℝ) • e (3, 0) - (4 : ℝ) • e (0, 1) := by
  have h1 : P2 one (mulA zA zA) = (8 / 3 : ℝ) • e (3, 0) := by
   rw [zz_eq, P2, map_smul, map_smul, map_smul, sw_e, one, P1_e, map_smul, sw_e, smul_smul]
   exact smul_e_congr (by norm_num) rfl
  have h2 : P1 one one = (2 : ℝ) • e (0, 1) := by
   rw [one, P1_e]
   exact smul_e_congr (by norm_num) rfl
  rw [c0, h1, h2]
  module
 have r1 : rho (e (0 + 3, 1 + 0)) = (1 / 4 : ℝ) • e 2 := by
  rw [rho_e, if_pos (by omega)]
  norm_num
 have r2 : rho (e (0 + 0, 1 + 1)) = 0 := by rw [rho_e, if_neg (by omega)]
 have r3 : rho (e (1 + 0, 0 + 3)) = 0 := by rw [rho_e, if_neg (by omega)]
 have r4 : rho (e (1 + 1, 0 + 0)) = e 2 := by
  rw [rho_e, if_pos (by omega)]
  norm_num
 have r5 : rho (e (2, 0)) = e 2 := by
  rw [rho_e, if_pos (by omega)]
  norm_num
 have r6 : rho (e (0, 2)) = 0 := by rw [rho_e, if_neg (by omega)]
 rw [hc, c30_eq, zA, wA]
 simp only [map_add, map_sub, map_smul, ContinuousLinearMap.smul_apply, sw_e, mulA_e, r1, r2, r3,
  r4, r5, r6]
 module
noncomputable def Cs (ε : ℝ) (ν a : A) : A := ε • (c0 + ε • c1 ε ν a)
noncomputable def Ds (ε s : ℝ) (ν a : A) : A :=
 (2 / 3 + ε * s) • one + ε • (c30 + ε • c31 ε ν a)
noncomputable def Bq (ε s : ℝ) (ν a : A) : A :=
 mulA (sw (zA + ε • ν)) (Cs ε ν a) + mulA (zA + ε • ν) (sw (Cs ε ν a)) +
  mulA (Cs ε ν a) (sw (Cs ε ν a)) + mulA (Ds ε s ν a) (Ds ε s ν a)
theorem bd2 {ε s c : ℝ} {ν a : A} (hR : rho (RR ε ν a s) = c • e 0) :
  rho (Bq ε s ν a) = (4 / 9 + 4 / 3 * ε * s + ε ^ 2 * c) • e 0 := by
 have h : Bq ε s ν a = (4 / 9 + 4 / 3 * ε * s) • mulA one one +
   ε • (mulA wA c0 + mulA zA (sw c0) + (4 / 3 : ℝ) • c30) + (ε ^ 2) • RR ε ν a s := by
  simp only [Bq, Cs, Ds, RR, map_add, map_smul, ContinuousLinearMap.add_apply,
   ContinuousLinearMap.smul_apply, sw_zA, one_mulA, mulA_one]
  module
 rw [h, map_add, map_add, map_smul, map_smul, map_smul, rho_oo, rho_Z0, hR]
 module
theorem sw_Bq (ε s : ℝ) (ν a : A) : sw (Bq ε s ν a) = Bq ε s ν a := by
 have h1 : sw c30 = c30 := by
  rw [c30_eq, map_add, map_smul, map_smul, sw_e, sw_e, add_comm]
 have h2 : sw (c31 ε ν a) = c31 ε ν a := by
  rw [c31, map_smul, map_add, sw_sw, add_comm]
 have h3 : sw (Ds ε s ν a) = Ds ε s ν a := by
  simp only [Ds, map_add, map_smul, h1, h2, sw_one]
 rw [Bq, map_add, map_add, map_add, sw_mulA, sw_mulA, sw_mulA, sw_mulA, sw_sw, sw_sw, h3,
  mulA_comm (sw (Cs ε ν a)) (Cs ε ν a), add_comm (mulA (zA + ε • ν) (sw (Cs ε ν a)))]
theorem Cs_eq (ε : ℝ) (ν a : A) : Cs ε ν a = ε • Cc (zA + ε • ν) (one + ε • a) := by
 rw [Cs]
 congr 1
 simp only [c0, c1, Cc, P2, map_add, map_smul, ContinuousLinearMap.add_apply,
  ContinuousLinearMap.smul_apply, mulA_comm ν zA, hz_one]
 module
theorem Ct_eq (ε : ℝ) (ν a : A) : c30 + ε • k31 ε ν a = Ct (zA + ε • ν) (one + ε • a) := by
 simp only [c30, k31, Ct, P2, map_add, map_smul, ContinuousLinearMap.add_apply,
  ContinuousLinearMap.smul_apply, hz_one, hz_zA, sw_zA]
 module
end H3
namespace H3
open Topology
open scoped ContDiff
section system2
variable {ε : ℝ} {n b : A}
 (e1 : ∀ z w : ℂ, ‖((z, w) : ℂ × ℂ)‖ < 2 -> Dw ev (z, w) n =
  ε * (evB (w, z) b * (1 + ev (z, w) n * ev (w, z) n) ^ 2))
 (e2 : ∀ z w : ℂ, ‖((z, w) : ℂ × ℂ)‖ < 2 -> Dw evB (z, w) b =
  -2 * ε * (ev (w, z) n * (1 + ev (z, w) n * ev (w, z) n) * evB (z, w) b * evB (w, z) b))
include e1 e2
theorem Ct_sym {z w : ℂ} (hz' : ‖z‖ < 2) (hw : ‖w‖ < 2) :
  ev (z, w) (Ct n b) = ev (w, z) (Ct n b) := by
 have h0 : ‖(0 : ℂ)‖ < 2 := by simp
 have k : ev (0, w) (Ct n b) - ev (w, 0) (Ct n b) = 0 :=
  zero_of_deriv (F := fun y => ev (0, y) (Ct n b) - ev (y, 0) (Ct n b)) (by
   intro y hy
   have h := pl h0 hy
   have h' := pl hy h0
   refine ((hasDerivAt_w (ev_diff h) (Ct n b)).sub
    (hasDerivAt_z (ev_diff h') (Ct n b))).congr_deriv ?_
   rw [Dw_Ct e1 e2 h0 hy, Dz_Ct h', sub_self]) (sub_self _) hw
 have k2 := zero_of_deriv (F := fun x => ev (x, w) (Ct n b) - ev (w, x) (Ct n b)) (by
   intro x hx
   have h := pl hx hw
   have h' := pl hw hx
   refine ((hasDerivAt_z (ev_diff h) (Ct n b)).sub
    (hasDerivAt_w (ev_diff h') (Ct n b))).congr_deriv ?_
   rw [Dz_Ct h, Dw_Ct e1 e2 hw hx, sub_self]) k hz'
 exact sub_eq_zero.1 k2
end system2
noncomputable def wir (α β : ℂ) : ℂ →L[ℝ] ℂ :=
 ContinuousLinearMap.mul ℝ ℂ α +
  (ContinuousLinearMap.mul ℝ ℂ β).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
theorem plane_deriv {E : ℂ × ℂ -> Du} {z : ℂ} (hE : DifferentiableAt ℂ E (z, starRingEnd ℂ z))
  (f : A) : HasFDerivAt (fun x : ℂ => E (x, starRingEnd ℂ x) f)
   (wir (Dz E (z, starRingEnd ℂ z) f) (Dw E (z, starRingEnd ℂ z) f)) z := by
 have h1 : HasFDerivAt (fun q : ℂ × ℂ => E q f)
   ((atf f).comp (fderiv ℂ E (z, starRingEnd ℂ z))) (z, starRingEnd ℂ z) :=
  (atf f).hasFDerivAt.comp _ hE.hasFDerivAt
 have h2 := h1.restrictScalars ℝ
 have h3 : HasFDerivAt (fun x : ℂ => (x, starRingEnd ℂ x))
   ((ContinuousLinearMap.id ℝ ℂ).prod (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
  ((ContinuousLinearMap.id ℝ ℂ).prod (Complex.conjCLE : ℂ →L[ℝ] ℂ)).hasFDerivAt
 have h4 := HasFDerivAt.comp (g := fun q : ℂ × ℂ => E q f)
  (f := fun x : ℂ => (x, starRingEnd ℂ x)) z h2 h3
 refine h4.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
 change fderiv ℂ E (z, starRingEnd ℂ z) (v, starRingEnd ℂ v) f =
  fderiv ℂ E (z, starRingEnd ℂ z) (1, 0) f * v +
   fderiv ℂ E (z, starRingEnd ℂ z) (0, 1) f * starRingEnd ℂ v
 have h5 : ((v, starRingEnd ℂ v) : ℂ × ℂ) =
   v • ((1, 0) : ℂ × ℂ) + starRingEnd ℂ v • ((0, 1) : ℂ × ℂ) := by simp
 rw [h5, map_add, map_smul, map_smul]
 change v * fderiv ℂ E (z, starRingEnd ℂ z) (1, 0) f +
  starRingEnd ℂ v * fderiv ℂ E (z, starRingEnd ℂ z) (0, 1) f = _
 ring
theorem plane_smooth {E : ℂ × ℂ -> Du} {z : ℂ} {m : WithTop ℕ∞}
  (hE : ContDiffAt ℂ m E (z, starRingEnd ℂ z)) (f : A) :
  ContDiffAt ℝ m (fun x : ℂ => E (x, starRingEnd ℂ x) f) z := by
 have h1 : ContDiffAt ℂ m (fun q : ℂ × ℂ => E q f) (z, starRingEnd ℂ z) :=
  (atf f).contDiff.contDiffAt.comp _ hE
 have h2 := h1.restrict_scalars ℝ
 have h3 : ContDiffAt ℝ m (fun x : ℂ => (x, starRingEnd ℂ x)) z :=
  ((ContinuousLinearMap.id ℝ ℂ).prod (Complex.conjCLE : ℂ →L[ℝ] ℂ)).contDiff.contDiffAt
 exact ContDiffAt.comp (g := fun q : ℂ × ℂ => E q f) z h2 h3
theorem k31_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E -> ℝ} {g h : E -> A}
  (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) :
  ContDiff ℝ 1 (fun x => k31 (f x) (g x) (h x)) := by
 unfold k31 P2
 fun_prop
theorem sw_c30 : sw c30 = c30 := by
 rw [c30_eq, map_add, map_smul, map_smul, sw_e, sw_e, add_comm]
theorem Ds_eq (ε s : ℝ) (ν a : A) : Ds ε s ν a = (2 / 3 + ε * s) • one + ε • (1 / 2 : ℝ) •
  (Ct (zA + ε • ν) (one + ε • a) + sw (Ct (zA + ε • ν) (one + ε • a))) := by
 rw [Ds, <- Ct_eq, c31, map_add, map_smul, sw_c30]
 module
theorem ev_norm_le {q : ℂ × ℂ} (h : ‖q‖ <= 2) (f : A) : ‖ev q f‖ <= ‖f‖ := by
 have h1 : ‖ev q‖ <= 1 := by
  rw [ev, dif_pos h]
  exact lift_norm_le _ 1 zero_le_one _
 calc ‖ev q f‖ <= ‖ev q‖ * ‖f‖ := (ev q).le_opNorm f
  _ <= 1 * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  _ = ‖f‖ := one_mul _
theorem Dz_one {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) : Dz ev (z, w) one = 0 := by
 rw [one, Dz_ev_e h]
 simp
theorem Dw_one {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) : Dw ev (z, w) one = 0 := by
 rw [one, Dw_ev_e h]
 simp
theorem Dz_zA {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ < 2) : Dz ev (z, w) zA = 1 := by
 rw [zA, map_smul, Dz_ev_e h, Complex.real_smul]
 simp
theorem ev_c30 {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ <= 2) : ev (z, w) c30 = z ^ 2 + w ^ 2 := by
 rw [c30_eq, map_add, map_smul, map_smul, ev_e h, ev_e h, Complex.real_smul, Complex.real_smul]
 push_cast
 ring
theorem Cc_eq (ε : ℝ) (ν a : A) :
  Cc (zA + ε • ν) (one + ε • a) = c0 + ε • c1 ε ν a := by
 simp only [c0, c1, Cc, P2, map_add, map_smul, ContinuousLinearMap.add_apply,
  ContinuousLinearMap.smul_apply, mulA_comm ν zA, hz_one]
 module
set_option maxHeartbeats 4000000 in
theorem exists_solution (η : ℝ) (hη : 0 < η) : ∃ (ε s c : ℝ) (ν a : A), 0 < ε /\ ε <= η /\
  sg ν = -ν /\ sg a = a /\
  ν = T1 ε ν a /\ a = hz1 a + T2 ε ν a /\ rho (RR ε ν a s) = c • e 0 /\
  ε * ‖ν‖ <= η /\ ε * ‖k31 ε ν a‖ <= η /\ ε * |s| <= η /\
  ε * ‖Cc (zA + ε • ν) (one + ε • a)‖ <= η /\ ε * ‖Ct (zA + ε • ν) (one + ε • a)‖ <= η /\
  ∀ q : ℂ × ℂ, ‖q‖ <= 3 / 2 -> ε * ‖Dz ev q ν‖ <= η /\ ε * ‖evB q a‖ <= η := by
 have small : ∀ q ∈ Metric.closedBall (0 : ℂ × ℂ) (3 / 2), ‖q‖ < 2 := by
  intro q hq
  have : ‖q‖ <= 3 / 2 := by simpa using hq
  linarith
 obtain ⟨D1, hD1⟩ : ∃ D : ℝ, ∀ q ∈ Metric.closedBall (0 : ℂ × ℂ) (3 / 2), ‖Dz ev q‖ <= D :=
  (isCompact_closedBall (0 : ℂ × ℂ) (3 / 2)).exists_bound_of_continuousOn
   fun q hq => (Dz_ev_diff (small q hq)).continuousAt.continuousWithinAt
 obtain ⟨D2, hD2⟩ : ∃ D : ℝ, ∀ q ∈ Metric.closedBall (0 : ℂ × ℂ) (3 / 2), ‖evB q‖ <= D :=
  (isCompact_closedBall (0 : ℂ × ℂ) (3 / 2)).exists_bound_of_continuousOn
   fun q hq => (evB_diff (small q hq)).continuousAt.continuousWithinAt
 have hD10 : 0 <= D1 := (norm_nonneg _).trans (hD1 0 (Metric.mem_closedBall_self (by norm_num)))
 have hD20 : 0 <= D2 := (norm_nonneg _).trans (hD2 0 (Metric.mem_closedBall_self (by norm_num)))
 let g : ℝ × X -> ℝ := fun p => ‖p.2.1‖ + ‖k31 p.1 p.2.1 p.2.2.1‖ + ‖p.2.2.1‖ + ‖p.2.2.2‖ +
  ‖c0 + p.1 • c1 p.1 p.2.1 p.2.2.1‖ + ‖c30 + p.1 • k31 p.1 p.2.1 p.2.2.1‖
 have hk' : ContDiff ℝ 1 (fun p : ℝ × X => k31 p.1 p.2.1 p.2.2.1) :=
  k31_cd (by fun_prop) (by fun_prop) (by fun_prop)
 have hc' : ContDiff ℝ 1 (fun p : ℝ × X => c1 p.1 p.2.1 p.2.2.1) :=
  c1_cd (by fun_prop) (by fun_prop) (by fun_prop)
 have hk := hk'.continuous
 have hc := hc'.continuous
 have hg : Continuous g := by
  have t1 : Continuous (fun p : ℝ × X => p.2.1) := by fun_prop
  have t2 : Continuous (fun p : ℝ × X => p.2.2.1) := by fun_prop
  have t3 : Continuous (fun p : ℝ × X => p.2.2.2) := by fun_prop
  have t4 : Continuous (fun p : ℝ × X => p.1) := by fun_prop
  exact ((((t1.norm.add hk.norm).add t2.norm).add t3.norm).add
   (continuous_const.add (t4.smul hc)).norm).add (continuous_const.add (t4.smul hk)).norm
 set M : ℝ := g (0, Vb) + 1 with hM
 have g0 : ∀ p, 0 <= g p := fun p => by
  change 0 <= ‖p.2.1‖ + ‖k31 p.1 p.2.1 p.2.2.1‖ + ‖p.2.2.1‖ + ‖p.2.2.2‖ +
   ‖c0 + p.1 • c1 p.1 p.2.1 p.2.2.1‖ + ‖c30 + p.1 • k31 p.1 p.2.1 p.2.2.1‖
  positivity
 have hM1 : 1 <= M := by
  have := g0 (0, Vb)
  linarith
 have hnb : {p : ℝ × X | g p < M} ∈ 𝓝 ((0 : ℝ), Vb) :=
  (isOpen_lt hg continuous_const).mem_nhds (by
   change g (0, Vb) < M
   linarith)
 obtain ⟨u, hu, S, hS, huS⟩ := mem_nhds_prod_iff.1 hnb
 obtain ⟨δ', hδ', hb⟩ := Metric.mem_nhds_iff.1 hu
 obtain ⟨δ, hδ, H⟩ := exists_fixed S hS
 have hMD : 0 < M * (D1 + D2 + 1) := by positivity
 set ε : ℝ := min (min η (δ / 2)) (min (δ' / 2) (η / (M * (D1 + D2 + 1)))) with hε
 have ε0 : 0 < ε :=
  lt_min (lt_min hη (by linarith)) (lt_min (by linarith) (by positivity))
 have ε1 : ε <= δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
 have ε2 : ε <= δ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
 have ε3 : ε <= η / (M * (D1 + D2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
 have ε4 : ε * (M * (D1 + D2 + 1)) <= η := (le_div_iff₀ hMD).1 ε3
 obtain ⟨ν, a, s, hV, p1, p2, hfix⟩ := H ε (by rw [abs_of_pos ε0]; linarith)
 obtain ⟨f1, f2, c, f3⟩ := fixed_solves p1 p2 hfix
 have hm : ‖ν‖ + ‖k31 ε ν a‖ + ‖a‖ + ‖s‖ + ‖c0 + ε • c1 ε ν a‖ + ‖c30 + ε • k31 ε ν a‖ < M :=
  huS (Set.mk_mem_prod (a := ε) (b := ((ν, a, s) : X))
   (hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ε0]; linarith)) hV)
 have n1 := norm_nonneg ν
 have n2 := norm_nonneg (k31 ε ν a)
 have n3 := norm_nonneg a
 have n4 := norm_nonneg s
 have n5 := norm_nonneg (c0 + ε • c1 ε ν a)
 have n6 := norm_nonneg (c30 + ε • k31 ε ν a)
 have M0 : 0 <= M := by linarith
 have key : ∀ t d : ℝ, 0 <= d -> d <= D1 + D2 + 1 -> t <= d * M -> ε * t <= η := by
  intro t d _ h2 h3
  refine (mul_le_mul_of_nonneg_left (h3.trans ?_) ε0.le).trans ε4
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_right h2 M0
 have key1 : ∀ t : ℝ, t <= M -> ε * t <= η := fun t h =>
  key t 1 zero_le_one (by linarith) (by linarith)
 refine ⟨ε, s, c, ν, a, ε0, (min_le_left _ _).trans (min_le_left _ _), p1, p2, f1, f2, f3,
  key1 _ (by linarith), key1 _ (by linarith), key1 _ (by rw [<- Real.norm_eq_abs]; linarith),
  key1 _ (by rw [Cc_eq]; linarith), key1 _ (by rw [<- Ct_eq]; linarith), ?_⟩
 intro q hq
 have hq' : q ∈ Metric.closedBall (0 : ℂ × ℂ) (3 / 2) := by simpa using hq
 exact ⟨key _ D1 hD10 (by linarith) (((Dz ev q).le_opNorm ν).trans
   (mul_le_mul (hD1 q hq') (by linarith) n1 hD10)),
  key _ D2 hD20 (by linarith) (((evB q).le_opNorm a).trans
   (mul_le_mul (hD2 q hq') (by linarith) n3 hD20))⟩
theorem ev_neg {z w : ℂ} (h : ‖((z, w) : ℂ × ℂ)‖ <= 2) (f : A) :
  ev (-z, -w) f = ev (z, w) (sg f) := by
 have h' : ‖((-z, -w) : ℂ × ℂ)‖ <= 2 := by
  rw [Prod.norm_def] at h ⊢
  simpa using h
 have key : ev (-z, -w) = (ev (z, w)).comp sg := by
  refine ext_e ?_
  rintro ⟨a, b⟩
  change _ = ev (z, w) (sg (e (a, b)))
  rw [sg_e, map_smul, ev_e h, ev_e h', Complex.real_smul]
  change (-z / 2) ^ a * (-w / 2) ^ b = _
  rw [neg_div, neg_div, neg_pow (z / 2), neg_pow (w / 2), pow_add]
  push_cast
  ring
 exact DFunLike.congr_fun key f
theorem M1_output (η₀ : ℝ) (hη₀ : 0 < η₀) :
  ∃ (ε K : ℝ) (n b Cp p r : ℂ -> ℂ) (C3 : ℂ -> ℝ), 0 < ε /\ ε <= η₀ /\
  (∀ z : ℂ, ‖z‖ < 2 -> ContDiffAt ℝ ∞ n z /\ ContDiffAt ℝ ∞ b z /\ ContDiffAt ℝ ∞ Cp z /\
   ContDiffAt ℝ ∞ C3 z) /\
  (∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (wir (p z)
   (ε * (starRingEnd ℂ (b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2))) z) /\
  (∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt b (wir (r z)
   (-2 * ε * (starRingEnd ℂ (n z) * (1 + n z * starRingEnd ℂ (n z)) * b z *
    starRingEnd ℂ (b z)))) z) /\
  (∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt Cp (wir (2 * ε * (b z * (n z * n z)))
   (-2 * ε * starRingEnd ℂ (b z))) z) /\
  (∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt (fun x => (C3 x : ℂ)) (wir (2 * ε * (b z * n z))
   (2 * ε * (starRingEnd ℂ (b z) * starRingEnd ℂ (n z)))) z) /\
  (∀ z : ℂ, ‖z‖ = 1 -> n z * starRingEnd ℂ (n z) = 1) /\
  (∀ z : ℂ, ‖z‖ = 1 -> starRingEnd ℂ (n z) * Cp z + n z * starRingEnd ℂ (Cp z) +
   Cp z * starRingEnd ℂ (Cp z) + (C3 z : ℂ) * C3 z = K) /\
  C3 1 ≠ C3 Complex.I /\
  (∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖n z - z‖ <= η₀ /\ ‖p z - 1‖ <= η₀ /\ ‖b z - 1‖ <= η₀ /\ ‖Cp z‖ <= η₀ /\
   |C3 z - 2 / 3| <= 2 * η₀) /\
  (∀ z : ℂ, ‖z‖ < 2 -> n (-z) = -n z /\ Cp (-z) = -Cp z /\ C3 (-z) = C3 z) := by
 obtain ⟨η, hη, hη1, hηle⟩ : ∃ η : ℝ, 0 < η /\ η <= 1 /\ η <= η₀ :=
  ⟨min 1 η₀, lt_min one_pos hη₀, min_le_left _ _, min_le_right _ _⟩
 obtain ⟨ε, s, c, ν, a, ε0, εη, p1, p2, hν, ha, hR, b1, b2, b4, b5, b6, b3⟩ := exists_solution η hη
 set nh : A := zA + ε • ν with hnh
 set bh : A := one + ε • a with hbh
 have e1 : ∀ z w : ℂ, ‖((z, w) : ℂ × ℂ)‖ < 2 -> Dw ev (z, w) nh =
   ε * (evB (w, z) bh * (1 + ev (z, w) nh * ev (w, z) nh) ^ 2) := fun z w h => eq_n hν h
 have e2 : ∀ z w : ℂ, ‖((z, w) : ℂ × ℂ)‖ < 2 -> Dw evB (z, w) bh =
   -2 * ε * (ev (w, z) nh * (1 + ev (z, w) nh * ev (w, z) nh) * evB (z, w) bh *
    evB (w, z) bh) := fun z w h => eq_b ha h
 have hq : ∀ z : ℂ, ‖z‖ < 2 -> ‖((z, starRingEnd ℂ z) : ℂ × ℂ)‖ < 2 := fun z h => by
  rwa [norm_pair]
 have hc : ∀ z : ℂ, ‖z‖ < 2 -> ‖starRingEnd ℂ z‖ < 2 := fun z h => by simpa using h
 have cE : ∀ (z : ℂ), ‖z‖ < 2 -> ∀ f : A,
   ev (starRingEnd ℂ z, z) f = starRingEnd ℂ (ev (z, starRingEnd ℂ z) f) := by
  intro z h f
  have := ev_conj (hq z h).le f
  rwa [Complex.conj_conj] at this
 have cB : ∀ (z : ℂ), ‖z‖ < 2 -> ∀ f : A,
   evB (starRingEnd ℂ z, z) f = starRingEnd ℂ (evB (z, starRingEnd ℂ z) f) := by
  intro z h f
  have := evB_conj (hq z h) f
  rwa [Complex.conj_conj] at this
 set Dh : A := (2 / 3 + ε * s) • one + ε • Ct nh bh with hDh
 have sym : ∀ z : ℂ, ‖z‖ < 2 ->
   ev (starRingEnd ℂ z, z) (Ct nh bh) = ev (z, starRingEnd ℂ z) (Ct nh bh) :=
  fun z h => Ct_sym e1 e2 (hc z h) h
 have real : ∀ z : ℂ, ‖z‖ < 2 ->
   (((ev (z, starRingEnd ℂ z) Dh).re : ℝ) : ℂ) = ev (z, starRingEnd ℂ z) Dh := by
  intro z h
  refine Complex.conj_eq_iff_re.1 ?_
  rw [<- cE z h, hDh, map_add, map_add, map_smul, map_smul, map_smul, map_smul, sym z h,
   ev_one (hq z h).le, ev_one ((norm_swap z _).trans_le (hq z h).le)]
 have dD : ∀ z : ℂ, ‖z‖ < 2 -> ev (z, starRingEnd ℂ z) (Ds ε s ν a) =
   ev (z, starRingEnd ℂ z) Dh := by
  intro z h
  rw [Ds_eq, <- hnh, <- hbh, hDh]
  simp only [map_add, map_smul, ev_sw (hq z h).le, sym z h]
  module
 refine ⟨ε, 4 / 9 + 4 / 3 * ε * s + ε ^ 2 * c, fun z => ev (z, starRingEnd ℂ z) nh,
  fun z => evB (z, starRingEnd ℂ z) bh, fun z => ev (z, starRingEnd ℂ z) (ε • Cc nh bh),
  fun z => Dz ev (z, starRingEnd ℂ z) nh, fun z => Dz evB (z, starRingEnd ℂ z) bh,
  fun z => (ev (z, starRingEnd ℂ z) Dh).re, ε0, εη.trans hηle, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·intro z h
  exact ⟨plane_smooth (ev_contDiffAt (hq z h)) _, plane_smooth (evB_contDiffAt (hq z h)) _,
   plane_smooth (ev_contDiffAt (hq z h)) _,
   Complex.reCLM.contDiff.contDiffAt.comp z (plane_smooth (ev_contDiffAt (hq z h)) _)⟩
 ·intro z h
  have h1 := plane_deriv (ev_diff (hq z h)) nh
  rw [e1 _ _ (hq z h), cB z h, cE z h] at h1
  exact h1
 ·intro z h
  have h1 := plane_deriv (evB_diff (hq z h)) bh
  rw [e2 _ _ (hq z h), cB z h, cE z h] at h1
  exact h1
 ·intro z h
  refine (plane_deriv (ev_diff (hq z h)) (ε • Cc nh bh)).congr_fderiv ?_
  rw [map_smul, map_smul, Dz_Cc (hq z h), Dw_Cc e1 e2 h (hc z h), cB z h, Complex.real_smul,
   Complex.real_smul]
  congr 1 <;> ring
 ·intro z h
  have h1 : HasFDerivAt (fun x : ℂ => ev (x, starRingEnd ℂ x) Dh)
    (wir (2 * ε * (evB (z, starRingEnd ℂ z) bh * ev (z, starRingEnd ℂ z) nh))
     (2 * ε * (starRingEnd ℂ (evB (z, starRingEnd ℂ z) bh) *
      starRingEnd ℂ (ev (z, starRingEnd ℂ z) nh)))) z := by
   refine (plane_deriv (ev_diff (hq z h)) Dh).congr_fderiv ?_
   rw [hDh, map_add, map_add, map_smul, map_smul, map_smul, map_smul, Dz_one (hq z h),
    Dw_one (hq z h), Dz_Ct (hq z h), Dw_Ct e1 e2 h (hc z h), cB z h, cE z h, smul_zero,
    zero_add, zero_add, Complex.real_smul, Complex.real_smul]
   congr 1 <;> ring
  refine h1.congr_of_eventuallyEq ?_
  have ho : ∀ᶠ x in 𝓝 z, ‖x‖ < 2 := (isOpen_lt continuous_norm continuous_const).mem_nhds h
  filter_upwards [ho] with x hx using real x hx
 ·intro z h
  have h2 : ‖z‖ < 2 := by rw [h]; exact one_lt_two
  have h1 := circle_const h (f := mulA nh (sw nh)) (by rw [sw_mulA, sw_sw, mulA_comm])
   (bd1 hν)
  rw [ev_mul (hq z h2).le, ev_sw (hq z h2).le, cE z h2, Complex.ofReal_one] at h1
  exact h1
 ·intro z h
  have h2 : ‖z‖ < 2 := by rw [h]; exact one_lt_two
  have h1 := circle_const h (sw_Bq ε s ν a) (bd2 hR)
  have h3 := (hq z h2).le
  rw [Bq, map_add, map_add, map_add, ev_mul h3, ev_mul h3, ev_mul h3, ev_mul h3, ev_sw h3,
   ev_sw h3, cE z h2, cE z h2, dD z h2, Cs_eq] at h1
  change starRingEnd ℂ (ev (z, starRingEnd ℂ z) nh) * _ + _ + _ +
   (((ev (z, starRingEnd ℂ z) Dh).re : ℝ) : ℂ) * (((ev (z, starRingEnd ℂ z) Dh).re : ℝ) : ℂ) = _
  rw [real z h2]
  exact h1
 ·intro h
  have o1 : ‖(1 : ℂ)‖ < 2 := by rw [norm_one]; exact one_lt_two
  have o2 : ‖Complex.I‖ < 2 := by rw [Complex.norm_I]; exact one_lt_two
  have h1 : ev (1, starRingEnd ℂ 1) Dh = ev (Complex.I, starRingEnd ℂ Complex.I) Dh := by
   rw [<- real 1 o1, <- real Complex.I o2]
   exact congrArg _ h
  have h3 : Dh = (2 / 3 + ε * s) • one + ε • c30 + ε • ε • k31 ε ν a := by
   rw [hDh, <- Ct_eq, smul_add, add_assoc]
  rw [h3] at h1
  have q1 : ‖((1, 1) : ℂ × ℂ)‖ <= 2 := by simpa using (hq _ o1).le
  have q2 : ‖((Complex.I, -Complex.I) : ℂ × ℂ)‖ <= 2 := by simpa using (hq _ o2).le
  simp only [map_add, map_smul, Complex.real_smul, map_one, Complex.conj_I, ev_one q1, ev_one q2,
   ev_c30 q1, ev_c30 q2] at h1
  have h4 : (ε : ℂ) * (4 + ε * (ev (1, 1) (k31 ε ν a) -
    ev (Complex.I, -Complex.I) (k31 ε ν a))) = 0 := by
   linear_combination h1 + 2 * (ε : ℂ) * Complex.I_sq
  have h5 : (ε : ℂ) ≠ 0 := by exact_mod_cast ε0.ne'
  have h6 := (mul_eq_zero.1 h4).resolve_left h5
  have h7 := ev_norm_le q1 (k31 ε ν a)
  have h8 := ev_norm_le q2 (k31 ε ν a)
  have h9 : (4 : ℂ) = -(ε * (ev (1, 1) (k31 ε ν a) -
    ev (Complex.I, -Complex.I) (k31 ε ν a))) := by linear_combination h6
  have h10 : (4 : ℝ) = ε * ‖ev (1, 1) (k31 ε ν a) -
    ev (Complex.I, -Complex.I) (k31 ε ν a)‖ := by
   have := congrArg norm h9
   rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ε0] at this
   simpa using this
  have h11 := norm_sub_le (ev (1, 1) (k31 ε ν a)) (ev (Complex.I, -Complex.I) (k31 ε ν a))
  have h12 : ε * ‖ev (1, 1) (k31 ε ν a) - ev (Complex.I, -Complex.I) (k31 ε ν a)‖ <=
    ε * (‖k31 ε ν a‖ + ‖k31 ε ν a‖) := mul_le_mul_of_nonneg_left (by linarith) ε0.le
  linarith
 ·intro z h
  have h2 : ‖z‖ < 2 := by linarith
  have h3 := hq z h2
  have hr : ∀ x : ℂ, ‖(ε : ℂ) * x‖ = ε * ‖x‖ := fun x => by
   rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ε0]
  have h4 : ‖((z, starRingEnd ℂ z) : ℂ × ℂ)‖ <= 3 / 2 := by rwa [norm_pair]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·change ‖ev (z, starRingEnd ℂ z) nh - z‖ <= η₀
   rw [hnh, map_add, map_smul, ev_zA h3.le, add_sub_cancel_left, Complex.real_smul, hr]
   exact ((mul_le_mul_of_nonneg_left (ev_norm_le h3.le ν) ε0.le).trans b1).trans hηle
  ·change ‖Dz ev (z, starRingEnd ℂ z) nh - 1‖ <= η₀
   rw [hnh, map_add, map_smul, Dz_zA h3, add_sub_cancel_left, Complex.real_smul, hr]
   exact (b3 _ h4).1.trans hηle
  ·change ‖evB (z, starRingEnd ℂ z) bh - 1‖ <= η₀
   have h5 : evB (z, starRingEnd ℂ z) one = 1 := evB_one h3
   rw [hbh, map_add, map_smul, h5, add_sub_cancel_left, Complex.real_smul, hr]
   exact (b3 _ h4).2.trans hηle
  ·change ‖ev (z, starRingEnd ℂ z) (ε • Cc nh bh)‖ <= η₀
   rw [map_smul, Complex.real_smul, hr]
   exact ((mul_le_mul_of_nonneg_left (ev_norm_le h3.le _) ε0.le).trans b5).trans hηle
  ·have h5 : (((ev (z, starRingEnd ℂ z) Dh).re - 2 / 3 : ℝ) : ℂ) =
     ε * s + ε * ev (z, starRingEnd ℂ z) (Ct nh bh) := by
    rw [Complex.ofReal_sub, real z h2, hDh, map_add, map_smul, map_smul, ev_one h3.le,
     Complex.real_smul, Complex.real_smul]
    push_cast
    ring
   change |(ev (z, starRingEnd ℂ z) Dh).re - 2 / 3| <= 2 * η₀
   rw [<- Real.norm_eq_abs, <- Complex.norm_real, h5]
   refine (norm_add_le _ _).trans ?_
   rw [hr, hr, Complex.norm_real, Real.norm_eq_abs]
   have h6 := (mul_le_mul_of_nonneg_left (ev_norm_le h3.le (Ct nh bh)) ε0.le).trans b6
   linarith
 ·intro z h
  have h3 := (hq z h).le
  have s1 : sg nh = -nh := sg_n p1
  have s2 : sg (Cc nh bh) = -Cc nh bh := by
   rw [hnh, hbh, Cc_eq, map_add, map_smul, sg_c0, sg_c1 p1 p2]
   module
  have s3 : sg Dh = Dh := by
   have hk : sg (k31 ε ν a) = k31 ε ν a := sg_c31_aux (sg_n p1) p1 p2
   rw [hDh, hnh, hbh, <- Ct_eq, map_add, map_smul, map_smul, map_add, map_smul, sg_one, sg_c30, hk]
  refine ⟨?_, ?_, ?_⟩
  ·change ev (-z, starRingEnd ℂ (-z)) nh = -ev (z, starRingEnd ℂ z) nh
   rw [map_neg, ev_neg h3, s1, map_neg]
  ·change ev (-z, starRingEnd ℂ (-z)) (ε • Cc nh bh) = -ev (z, starRingEnd ℂ z) (ε • Cc nh bh)
   rw [map_neg, ev_neg h3, map_smul, s2, smul_neg, map_neg]
  ·change (ev (-z, starRingEnd ℂ (-z)) Dh).re = (ev (z, starRingEnd ℂ z) Dh).re
   rw [map_neg, ev_neg h3, s3]
end H3
namespace OMA.P_mo_510794_Geo
open OMA.S_mo_510794 Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable def vec (x y z : ℝ) : E3 :=
 (WithLp.equiv 2 (Fin 3 -> ℝ)).symm ![x,y,z]
@[simp] theorem vec0 (x y z : ℝ) : vec x y z 0 = x := rfl
@[simp] theorem vec1 (x y z : ℝ) : vec x y z 1 = y := rfl
@[simp] theorem vec2 (x y z : ℝ) : vec x y z 2 = z := rfl
theorem inner3 (v w : E3) :
  inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
 simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, add_assoc,
  mul_comm]
theorem pcoord {u : E2 -> E3} {p : E2} (hu : DifferentiableAt ℝ u p)
  (i : Fin 3) (j : Fin 2) :
  pderiv2 j u p i = fderiv ℝ (fun q => u q i) p (EuclideanSpace.single j 1) := by
 change _ = fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u) p _
 rw [((EuclideanSpace.proj i).hasFDerivAt.comp p hu.hasFDerivAt).fderiv]
 rfl
theorem dcoord {u : E2 -> E3} {p : E2} (hu : DifferentiableAt ℝ u p) (i : Fin 3) :
  DifferentiableAt ℝ (fun q => u q i) p :=
 ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hu.hasFDerivAt).differentiableAt
theorem pderiv2_eq_vec {u : E2 -> E3} {p : E2} (hu : DifferentiableAt ℝ u p) (j : Fin 2)
  {a b c : ℝ} (h0 : HasLineDerivAt ℝ (fun q => u q 0) a p (EuclideanSpace.single j 1))
  (h1 : HasLineDerivAt ℝ (fun q => u q 1) b p (EuclideanSpace.single j 1))
  (h2 : HasLineDerivAt ℝ (fun q => u q 2) c p (EuclideanSpace.single j 1)) :
  pderiv2 j u p = vec a b c := by
 ext i
 fin_cases i
 ·exact (pcoord hu 0 j).trans (((dcoord hu 0).hasFDerivAt.hasLineDerivAt _).unique h0)
 ·exact (pcoord hu 1 j).trans (((dcoord hu 1).hasFDerivAt.hasLineDerivAt _).unique h1)
 ·exact (pcoord hu 2 j).trans (((dcoord hu 2).hasFDerivAt.hasLineDerivAt _).unique h2)
theorem line_vals {A B C D Z : E2 -> ℝ} {x v : E2} {A' B' C' D' Z' : ℝ}
  (hA : HasLineDerivAt ℝ A A' x v) (hB : HasLineDerivAt ℝ B B' x v)
  (hC : HasLineDerivAt ℝ C C' x v) (hD : HasLineDerivAt ℝ D D' x v)
  (hZ : HasLineDerivAt ℝ Z Z' x v) (H : ℝ) :
  HasLineDerivAt ℝ (fun y => (2 * A y / (1 + A y ^ 2 + B y ^ 2) + C y) / H)
   (((2 * A' * (1 + A x ^ 2 + B x ^ 2) - 2 * A x * (2 * (A x * A' + B x * B'))) /
    (1 + A x ^ 2 + B x ^ 2) ^ 2 + C') / H) x v /\
  HasLineDerivAt ℝ (fun y => (2 * B y / (1 + A y ^ 2 + B y ^ 2) + D y) / H)
   (((2 * B' * (1 + A x ^ 2 + B x ^ 2) - 2 * B x * (2 * (A x * A' + B x * B'))) /
    (1 + A x ^ 2 + B x ^ 2) ^ 2 + D') / H) x v /\
  HasLineDerivAt ℝ (fun y => -((1 - A y ^ 2 - B y ^ 2) / (1 + A y ^ 2 + B y ^ 2) + Z y) / H)
   (-(-(4 * (A x * A' + B x * B')) / (1 + A x ^ 2 + B x ^ 2) ^ 2 + Z') / H) x v := by
 have hA1 : HasDerivAt (fun t : ℝ => A (x + t • v)) A' 0 := hA
 have hB1 : HasDerivAt (fun t : ℝ => B (x + t • v)) B' 0 := hB
 have hC1 : HasDerivAt (fun t : ℝ => C (x + t • v)) C' 0 := hC
 have hD1 : HasDerivAt (fun t : ℝ => D (x + t • v)) D' 0 := hD
 have hZ1 : HasDerivAt (fun t : ℝ => Z (x + t • v)) Z' 0 := hZ
 have hA2 : HasDerivAt (fun t : ℝ => A (x + t • v) ^ 2) (2 * A x * A') 0 := by
  have h : HasDerivAt (fun t : ℝ => A (x + t • v) ^ 2) _ 0 := hA1.fun_pow 2
  exact h.congr_deriv (by simp)
 have hB2 : HasDerivAt (fun t : ℝ => B (x + t • v) ^ 2) (2 * B x * B') 0 := by
  have h : HasDerivAt (fun t : ℝ => B (x + t • v) ^ 2) _ 0 := hB1.fun_pow 2
  exact h.congr_deriv (by simp)
 have hS1 : HasDerivAt (fun t : ℝ => 1 + A (x + t • v) ^ 2 + B (x + t • v) ^ 2)
   (2 * A x * A' + 2 * B x * B') 0 := (hA2.const_add 1).add hB2
 have hne : (1 : ℝ) + A (x + (0 : ℝ) • v) ^ 2 + B (x + (0 : ℝ) • v) ^ 2 ≠ 0 := by positivity
 have hS : (1 : ℝ) + A x ^ 2 + B x ^ 2 ≠ 0 := by positivity
 have hT1 : HasDerivAt (fun t : ℝ => 1 - A (x + t • v) ^ 2 - B (x + t • v) ^ 2)
   (-(2 * A x * A') - 2 * B x * B') 0 := (hA2.const_sub 1).sub hB2
 refine ⟨?_, ?_, ?_⟩
 ·have h := (((hA1.const_mul 2).div hS1 hne).add hC1).div_const H
  refine HasDerivAt.congr_deriv h ?_
  simp only [zero_smul, add_zero]
  congr 3
  ring
 ·have h := (((hB1.const_mul 2).div hS1 hne).add hD1).div_const H
  refine HasDerivAt.congr_deriv h ?_
  simp only [zero_smul, add_zero]
  congr 3
  ring
 ·have h := (((hT1.div hS1 hne).add hZ1).neg).div_const H
  refine HasDerivAt.congr_deriv h ?_
  simp only [zero_smul, add_zero]
  congr 4
  ring
end OMA.P_mo_510794_Geo
namespace OMA.P_mo_510794_Geo
open OMA.S_mo_510794 Filter Topology
open scoped ContDiff RealInnerProductSpace
theorem second {f m : E2 -> E3} {x : E2} (hf : DifferentiableAt ℝ f x)
  (hm : DifferentiableAt ℝ m x) (h : ∀ᶠ y in 𝓝 x, inner ℝ (f y) (m y) = 0) (j : Fin 2) :
  inner ℝ (pderiv2 j f x) (m x) = -inner ℝ (f x) (pderiv2 j m x) := by
 have h1 := (hf.hasFDerivAt.inner ℝ hm.hasFDerivAt).fderiv
 have h2 : (fun y => (inner ℝ (f y) (m y) : ℝ)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := h
 have h3 := h2.fderiv_eq (𝕜 := ℝ)
 rw [h1] at h3
 have h4 := congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h3
 simp [real_inner_comm] at h4
 unfold pderiv2
 rw [real_inner_comm (m x)]
 linarith [real_inner_comm (f x) ((fderiv ℝ m x) (EuclideanSpace.single j 1)),
  real_inner_comm (m x) ((fderiv ℝ f x) (EuclideanSpace.single j 1))]
theorem curv_of_normal {u m : E2 -> E3} {x : E2} {g k : ℝ} (hg : 0 < g)
  (hu0 : DifferentiableAt ℝ (pderiv2 0 u) x) (hu1 : DifferentiableAt ℝ (pderiv2 1 u) x)
  (hm : DifferentiableAt ℝ m x)
  (h0 : ∀ᶠ y in 𝓝 x, inner ℝ (pderiv2 0 u y) (m y) = 0)
  (h1 : ∀ᶠ y in 𝓝 x, inner ℝ (pderiv2 1 u y) (m y) = 0)
  (hE : inner ℝ (pderiv2 0 u x) (pderiv2 0 u x) = g)
  (hF : inner ℝ (pderiv2 0 u x) (pderiv2 1 u x) = (0 : ℝ))
  (hG : inner ℝ (pderiv2 1 u x) (pderiv2 1 u x) = g)
  (hc : cross3 (pderiv2 0 u x) (pderiv2 1 u x) = (-g) • m x)
  (hK : inner ℝ (pderiv2 0 u x) (pderiv2 0 m x) +
   inner ℝ (pderiv2 1 u x) (pderiv2 1 m x) = k) :
  absMeanCurv u x = |k| / (2 * g) := by
 have s0 := second hu0 hm h0 0
 have s1 := second hu1 hm h1 1
 have hsq : Real.sqrt (g * g - 0 ^ 2) = g := by
  rw [show g * g - 0 ^ 2 = g ^ 2 by ring]
  exact Real.sqrt_sq hg.le
 have hn : (1 / g) • ((-g) • m x) = -m x := by
  rw [smul_smul, show 1 / g * -g = -1 by field_simp, neg_one_smul]
 unfold absMeanCurv
 dsimp only
 rw [hE, hF, hG, hc, hsq, hn, inner_neg_right, inner_neg_right, inner_neg_right, s0, s1]
 have h2 : (g * -(-inner ℝ (pderiv2 1 u x) (pderiv2 1 m x)) -
   2 * 0 * -inner ℝ (pderiv2 0 (pderiv2 1 u) x) (m x) +
   g * -(-inner ℝ (pderiv2 0 u x) (pderiv2 0 m x))) / (2 * (g * g - 0 ^ 2)) = k / (2 * g) := by
  rw [<- hK]
  field_simp
  ring
 rw [h2, abs_div, abs_of_pos (by positivity : 0 < 2 * g)]
section algebra
variable (a b p1 p2 : ℝ)
noncomputable def ux (a b p1 p2 H : ℝ) : E3 :=
 vec (2 * ((1 - a ^ 2 + b ^ 2) * p1 - 2 * a * b * p2) / ((1 + a ^ 2 + b ^ 2) ^ 2 * H))
  (2 * ((1 + a ^ 2 - b ^ 2) * p2 - 2 * a * b * p1) / ((1 + a ^ 2 + b ^ 2) ^ 2 * H))
  (4 * (a * p1 + b * p2) / ((1 + a ^ 2 + b ^ 2) ^ 2 * H))
noncomputable def nm (a b : ℝ) : E3 :=
 vec (2 * a / (1 + a ^ 2 + b ^ 2)) (2 * b / (1 + a ^ 2 + b ^ 2))
  (-((1 - a ^ 2 - b ^ 2) / (1 + a ^ 2 + b ^ 2)))
noncomputable def dnm (a b A' B' : ℝ) : E3 :=
 vec ((2 * A' * (1 + a ^ 2 + b ^ 2) - 2 * a * (2 * (a * A' + b * B'))) / (1 + a ^ 2 + b ^ 2) ^ 2)
  ((2 * B' * (1 + a ^ 2 + b ^ 2) - 2 * b * (2 * (a * A' + b * B'))) / (1 + a ^ 2 + b ^ 2) ^ 2)
  (4 * (a * A' + b * B') / (1 + a ^ 2 + b ^ 2) ^ 2)
theorem ux_nm (H : ℝ) : inner ℝ (ux a b p1 p2 H) (nm a b) = (0 : ℝ) := by
 rw [inner3]
 simp only [ux, nm, vec0, vec1, vec2]
 generalize ((1 + a ^ 2 + b ^ 2) ^ 2 * H) = D
 generalize (1 + a ^ 2 + b ^ 2) = S
 ring
theorem ux_ux {H : ℝ} (hH : H ≠ 0) (q1 q2 : ℝ) :
  inner ℝ (ux a b p1 p2 H) (ux a b q1 q2 H) =
   4 * (p1 * q1 + p2 * q2) / ((1 + a ^ 2 + b ^ 2) * H) ^ 2 := by
 have hS : (1 : ℝ) + a ^ 2 + b ^ 2 ≠ 0 := by positivity
 have key : (2 * ((1 - a ^ 2 + b ^ 2) * p1 - 2 * a * b * p2)) *
   (2 * ((1 - a ^ 2 + b ^ 2) * q1 - 2 * a * b * q2)) +
   (2 * ((1 + a ^ 2 - b ^ 2) * p2 - 2 * a * b * p1)) *
   (2 * ((1 + a ^ 2 - b ^ 2) * q2 - 2 * a * b * q1)) +
   (4 * (a * p1 + b * p2)) * (4 * (a * q1 + b * q2)) =
   4 * (p1 * q1 + p2 * q2) * (1 + a ^ 2 + b ^ 2) ^ 2 := by ring
 rw [inner3]
 simp only [ux, vec0, vec1, vec2]
 rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, <- add_div, <- add_div, key]
 generalize (1 + a ^ 2 + b ^ 2) = S at hS ⊢
 generalize 4 * (p1 * q1 + p2 * q2) = T
 field_simp
theorem cross_uv {H : ℝ} (hH : H ≠ 0) : cross3 (ux a b p1 p2 H) (ux a b (-p2) p1 H) =
  (-(4 * (p1 * p1 + p2 * p2) / ((1 + a ^ 2 + b ^ 2) * H) ^ 2)) • nm a b := by
 have hS : (1 : ℝ) + a ^ 2 + b ^ 2 ≠ 0 := by positivity
 have fin : ∀ X Y Z T c S : ℝ, S ≠ 0 -> X * Y - Z * T = -(4 * (p1 * p1 + p2 * p2)) * c * S ->
   X / (S ^ 2 * H) * (Y / (S ^ 2 * H)) - Z / (S ^ 2 * H) * (T / (S ^ 2 * H)) =
    -(4 * (p1 * p1 + p2 * p2) / (S * H) ^ 2) * (c / S) := by
  intro X Y Z T c S h0 h
  rw [div_mul_div_comm, div_mul_div_comm, <- sub_div, h]
  generalize 4 * (p1 * p1 + p2 * p2) = q
  field_simp
 ext i
 fin_cases i
 ·exact fin _ _ _ _ (2 * a) _ hS (by ring)
 ·exact fin _ _ _ _ (2 * b) _ hS (by ring)
 ·refine (fin _ _ _ _ (-(1 - a ^ 2 - b ^ 2)) _ hS (by ring)).trans ?_
  rw [neg_div]
  rfl
theorem ux_dnm {H : ℝ} (hH : H ≠ 0) (A' B' : ℝ) :
  inner ℝ (ux a b p1 p2 H) (dnm a b A' B') =
   4 * (p1 * A' + p2 * B') / ((1 + a ^ 2 + b ^ 2) ^ 2 * H) := by
 have hS : (1 : ℝ) + a ^ 2 + b ^ 2 ≠ 0 := by positivity
 have key : (2 * ((1 - a ^ 2 + b ^ 2) * p1 - 2 * a * b * p2)) *
   (2 * A' * (1 + a ^ 2 + b ^ 2) - 2 * a * (2 * (a * A' + b * B'))) +
   (2 * ((1 + a ^ 2 - b ^ 2) * p2 - 2 * a * b * p1)) *
   (2 * B' * (1 + a ^ 2 + b ^ 2) - 2 * b * (2 * (a * A' + b * B'))) +
   (4 * (a * p1 + b * p2)) * (4 * (a * A' + b * B')) =
   4 * (p1 * A' + p2 * B') * (1 + a ^ 2 + b ^ 2) ^ 2 := by ring
 rw [inner3]
 simp only [ux, dnm, vec0, vec1, vec2]
 rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, <- add_div, <- add_div, key]
 generalize (1 + a ^ 2 + b ^ 2) = S at hS ⊢
 generalize 4 * (p1 * A' + p2 * B') = T
 field_simp
theorem trace_k {H : ℝ} (hH : H ≠ 0) (t1 t2 : ℝ) :
  inner ℝ (ux a b p1 p2 H) (dnm a b (p1 + t1 * (1 + a ^ 2 + b ^ 2) ^ 2)
   (p2 - t2 * (1 + a ^ 2 + b ^ 2) ^ 2)) +
  inner ℝ (ux a b (-p2) p1 H) (dnm a b (-(p2 + t2 * (1 + a ^ 2 + b ^ 2) ^ 2))
   (p1 - t1 * (1 + a ^ 2 + b ^ 2) ^ 2)) =
  8 * (p1 * p1 + p2 * p2) / ((1 + a ^ 2 + b ^ 2) ^ 2 * H) := by
 rw [ux_dnm a b p1 p2 hH, ux_dnm a b (-p2) p1 hH, <- add_div]
 generalize (1 + a ^ 2 + b ^ 2) = S
 congr 1
 ring
theorem hopf_vals {H : ℝ} (hH : H ≠ 0) (t1 t2 : ℝ) :
  inner ℝ (ux a b (-p2) p1 H) (dnm a b (-(p2 + t2 * (1 + a ^ 2 + b ^ 2) ^ 2))
   (p1 - t1 * (1 + a ^ 2 + b ^ 2) ^ 2)) -
  inner ℝ (ux a b p1 p2 H) (dnm a b (p1 + t1 * (1 + a ^ 2 + b ^ 2) ^ 2)
   (p2 - t2 * (1 + a ^ 2 + b ^ 2) ^ 2)) = -(8 * (p1 * t1 - p2 * t2) / H) /\
  inner ℝ (ux a b (-p2) p1 H) (dnm a b (p1 + t1 * (1 + a ^ 2 + b ^ 2) ^ 2)
   (p2 - t2 * (1 + a ^ 2 + b ^ 2) ^ 2)) = -(4 * (p1 * t2 + p2 * t1) / H) := by
 have hS : (1 : ℝ) + a ^ 2 + b ^ 2 ≠ 0 := by positivity
 rw [ux_dnm a b p1 p2 hH, ux_dnm a b (-p2) p1 hH, ux_dnm a b (-p2) p1 hH]
 generalize (1 + a ^ 2 + b ^ 2) = S at hS ⊢
 constructor <;> field_simp <;> ring
end algebra
end OMA.P_mo_510794_Geo
namespace OMA.P_mo_510794_Geo
open OMA.S_mo_510794 Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable def cz : E2 →L[ℝ] ℂ :=
 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (1 : ℂ) +
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight Complex.I
theorem cz_apply (x : E2) : cz x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
 simp [cz]
theorem cz_re (x : E2) : (cz x).re = x 0 := by simp [cz_apply]
theorem cz_im (x : E2) : (cz x).im = x 1 := by simp [cz_apply]
theorem cz_e0 : cz (EuclideanSpace.single 0 1) = 1 := by
 apply Complex.ext
 ·simp [cz_re]
 ·simp [cz_im]
theorem cz_e1 : cz (EuclideanSpace.single 1 1) = Complex.I := by
 apply Complex.ext
 ·simp [cz_re]
 ·simp [cz_im]
theorem norm_cz (x : E2) : ‖cz x‖ = ‖x‖ := by
 have h : ‖cz x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, cz_re, cz_im, EuclideanSpace.real_norm_sq_eq,
   Fin.sum_univ_two]
  ring
 exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
noncomputable def surf (H : ℝ) (n Cp : ℂ -> ℂ) (C3 : ℂ -> ℝ) (x : E2) : E3 :=
 vec ((2 * (n (cz x)).re / (1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) + (Cp (cz x)).re) / H)
  ((2 * (n (cz x)).im / (1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) + (Cp (cz x)).im) / H)
  (-((1 - (n (cz x)).re ^ 2 - (n (cz x)).im ^ 2) /
   (1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) + C3 (cz x)) / H)
theorem contDiffAt_vec {f g h : E2 -> ℝ} {x : E2} (hf : ContDiffAt ℝ ∞ f x)
  (hg : ContDiffAt ℝ ∞ g x) (hh : ContDiffAt ℝ ∞ h x) :
  ContDiffAt ℝ ∞ (fun p => vec (f p) (g p) (h p)) x := by
 apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp
 apply contDiffAt_pi.mpr
 intro i
 fin_cases i
 ·exact hf
 ·exact hg
 ·exact hh
theorem surf_smooth {H : ℝ} {n Cp : ℂ -> ℂ} {C3 : ℂ -> ℝ} {x : E2}
  (hn : ContDiffAt ℝ ∞ n (cz x)) (hC : ContDiffAt ℝ ∞ Cp (cz x))
  (h3 : ContDiffAt ℝ ∞ C3 (cz x)) : ContDiffAt ℝ ∞ (surf H n Cp C3) x := by
 have hz : ContDiffAt ℝ ∞ cz x := cz.contDiff.contDiffAt
 have hn' := hn.comp x hz
 have hC' := hC.comp x hz
 have h3' := h3.comp x hz
 have a1 : ContDiffAt ℝ ∞ (fun y => (n (cz y)).re) x := Complex.reCLM.contDiff.contDiffAt.comp x hn'
 have a2 : ContDiffAt ℝ ∞ (fun y => (n (cz y)).im) x := Complex.imCLM.contDiff.contDiffAt.comp x hn'
 have a3 : ContDiffAt ℝ ∞ (fun y => (Cp (cz y)).re) x := Complex.reCLM.contDiff.contDiffAt.comp x hC'
 have a4 : ContDiffAt ℝ ∞ (fun y => (Cp (cz y)).im) x := Complex.imCLM.contDiff.contDiffAt.comp x hC'
 have a5 : ContDiffAt ℝ ∞ (fun y => C3 (cz y)) x := h3'
 have hS : ContDiffAt ℝ ∞ (fun y => 1 + (n (cz y)).re ^ 2 + (n (cz y)).im ^ 2) x :=
  (contDiffAt_const.add (a1.pow 2)).add (a2.pow 2)
 have hne : (1 : ℝ) + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2 ≠ 0 := by positivity
 exact contDiffAt_vec ((((contDiffAt_const.mul a1).div hS hne).add a3).div_const H)
  ((((contDiffAt_const.mul a2).div hS hne).add a4).div_const H)
  ((((((contDiffAt_const.sub (a1.pow 2)).sub (a2.pow 2)).div hS hne).add a5).neg).div_const H)
theorem nm_smooth {n : ℂ -> ℂ} {x : E2} (hn : ContDiffAt ℝ ∞ n (cz x)) :
  ContDiffAt ℝ ∞ (fun y => nm (n (cz y)).re (n (cz y)).im) x := by
 have hn' := hn.comp x (cz.contDiff.contDiffAt)
 have a1 : ContDiffAt ℝ ∞ (fun y => (n (cz y)).re) x := Complex.reCLM.contDiff.contDiffAt.comp x hn'
 have a2 : ContDiffAt ℝ ∞ (fun y => (n (cz y)).im) x := Complex.imCLM.contDiff.contDiffAt.comp x hn'
 have hS : ContDiffAt ℝ ∞ (fun y => 1 + (n (cz y)).re ^ 2 + (n (cz y)).im ^ 2) x :=
  (contDiffAt_const.add (a1.pow 2)).add (a2.pow 2)
 have hne : (1 : ℝ) + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2 ≠ 0 := by positivity
 exact contDiffAt_vec ((contDiffAt_const.mul a1).div hS hne)
  ((contDiffAt_const.mul a2).div hS hne)
  ((((contDiffAt_const.sub (a1.pow 2)).sub (a2.pow 2)).div hS hne).neg)
theorem sq_real (w : ℂ) : (1 + w * starRingEnd ℂ w) ^ 2 =
  (((1 + w.re ^ 2 + w.im ^ 2) ^ 2 : ℝ) : ℂ) := by
 rw [Complex.mul_conj, Complex.normSq_apply]
 push_cast
 ring
theorem div_form {N D C H : ℝ} (hD : D ≠ 0) : (N / D + C) / H = (N + C * D) / (D * H) := by
 rw [div_add' _ _ _ hD, div_div]
section point
variable {n Cp : ℂ -> ℂ} {C3 : ℂ -> ℝ} {x : E2} {P t : ℂ} {H : ℝ}
theorem line_re {f : ℂ -> ℂ} {α β : ℂ} (hf : HasFDerivAt f (H3.wir α β) (cz x)) (v : E2) :
  HasLineDerivAt ℝ (fun y => (f (cz y)).re) (α * cz v + β * starRingEnd ℂ (cz v)).re x v :=
 (Complex.reCLM.hasFDerivAt.comp x (hf.comp x cz.hasFDerivAt)).hasLineDerivAt v
theorem line_im {f : ℂ -> ℂ} {α β : ℂ} (hf : HasFDerivAt f (H3.wir α β) (cz x)) (v : E2) :
  HasLineDerivAt ℝ (fun y => (f (cz y)).im) (α * cz v + β * starRingEnd ℂ (cz v)).im x v :=
 (Complex.imCLM.hasFDerivAt.comp x (hf.comp x cz.hasFDerivAt)).hasLineDerivAt v
theorem nm_partials (hs : DifferentiableAt ℝ (fun y => nm (n (cz y)).re (n (cz y)).im) x)
  (hn : HasFDerivAt n (H3.wir P (starRingEnd ℂ t * (1 + n (cz x) * starRingEnd ℂ (n (cz x))) ^ 2))
   (cz x)) :
  pderiv2 0 (fun y => nm (n (cz y)).re (n (cz y)).im) x =
   dnm (n (cz x)).re (n (cz x)).im
    (P.re + t.re * (1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) ^ 2)
    (P.im - t.im * (1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) ^ 2) /\
  pderiv2 1 (fun y => nm (n (cz y)).re (n (cz y)).im) x =
   dnm (n (cz x)).re (n (cz x)).im
    (-(P.im + t.im * (1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) ^ 2))
    (P.re - t.re * (1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) ^ 2) := by
 rw [sq_real] at hn
 have hz : ∀ v, HasLineDerivAt ℝ (fun _ : E2 => (0 : ℝ)) 0 x v := fun v =>
  (hasFDerivAt_const (0 : ℝ) x).hasLineDerivAt v
 constructor
 ·obtain ⟨l0, l1, l2⟩ := line_vals (line_re hn (EuclideanSpace.single 0 1))
   (line_im hn (EuclideanSpace.single 0 1)) (hz _) (hz _) (hz _) 1
  simp only [add_zero, div_one] at l0 l1 l2
  refine (pderiv2_eq_vec hs 0 l0 l1 l2).trans ?_
  rw [cz_e0]
  unfold dnm
  congr 1 <;> simp [-Complex.ofReal_pow, -Complex.ofReal_add] <;> ring
 ·obtain ⟨l0, l1, l2⟩ := line_vals (line_re hn (EuclideanSpace.single 1 1))
   (line_im hn (EuclideanSpace.single 1 1)) (hz _) (hz _) (hz _) 1
  simp only [add_zero, div_one] at l0 l1 l2
  refine (pderiv2_eq_vec hs 1 l0 l1 l2).trans ?_
  rw [cz_e1]
  unfold dnm
  congr 1 <;> simp [-Complex.ofReal_pow, -Complex.ofReal_add] <;> ring
theorem surf_partials (hH : H ≠ 0) (hs : DifferentiableAt ℝ (surf H n Cp C3) x)
  (hn : HasFDerivAt n (H3.wir P (starRingEnd ℂ t * (1 + n (cz x) * starRingEnd ℂ (n (cz x))) ^ 2))
   (cz x))
  (hc : HasFDerivAt Cp (H3.wir (2 * t * (n (cz x) * n (cz x))) (-2 * starRingEnd ℂ t)) (cz x))
  (h3 : HasFDerivAt (fun y => (C3 y : ℂ)) (H3.wir (2 * t * n (cz x))
   (2 * (starRingEnd ℂ t * starRingEnd ℂ (n (cz x))))) (cz x)) :
  pderiv2 0 (surf H n Cp C3) x = ux (n (cz x)).re (n (cz x)).im P.re P.im H /\
  pderiv2 1 (surf H n Cp C3) x = ux (n (cz x)).re (n (cz x)).im (-P.im) P.re H := by
 rw [sq_real] at hn
 have hS : (1 : ℝ) + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2 ≠ 0 := by positivity
 constructor
 ·obtain ⟨l0, l1, l2⟩ := line_vals (line_re hn (EuclideanSpace.single 0 1))
   (line_im hn (EuclideanSpace.single 0 1)) (line_re hc (EuclideanSpace.single 0 1))
   (line_im hc (EuclideanSpace.single 0 1)) (line_re h3 (EuclideanSpace.single 0 1)) H
  refine (pderiv2_eq_vec hs 0 l0 l1 l2).trans ?_
  rw [cz_e0]
  unfold ux
  have q := fun N C : ℝ => div_form (N := N) (C := C) (H := H) (pow_ne_zero 2 hS)
  congr 1
  ·rw [q]; congr 1; simp [-Complex.ofReal_pow, -Complex.ofReal_add]; ring
  ·rw [q]; congr 1; simp [-Complex.ofReal_pow, -Complex.ofReal_add]; ring
  ·rw [neg_div, q, <- neg_div]; congr 1; simp [-Complex.ofReal_pow, -Complex.ofReal_add]; ring
 ·obtain ⟨l0, l1, l2⟩ := line_vals (line_re hn (EuclideanSpace.single 1 1))
   (line_im hn (EuclideanSpace.single 1 1)) (line_re hc (EuclideanSpace.single 1 1))
   (line_im hc (EuclideanSpace.single 1 1)) (line_re h3 (EuclideanSpace.single 1 1)) H
  refine (pderiv2_eq_vec hs 1 l0 l1 l2).trans ?_
  rw [cz_e1]
  unfold ux
  have q := fun N C : ℝ => div_form (N := N) (C := C) (H := H) (pow_ne_zero 2 hS)
  congr 1
  ·rw [q]; congr 1; simp [-Complex.ofReal_pow, -Complex.ofReal_add]; ring
  ·rw [q]; congr 1; simp [-Complex.ofReal_pow, -Complex.ofReal_add]; ring
  ·rw [neg_div, q, <- neg_div]; congr 1; simp [-Complex.ofReal_pow, -Complex.ofReal_add]; ring
end point
end OMA.P_mo_510794_Geo
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
def VerticalBoundary (u : E2 -> E3) : Prop :=
 ∀ p ∈ S1, cross3 (pderiv2 0 u p) (pderiv2 1 u p) 2 = 0
def Extremal (H : ℝ) (γ : ℝ -> E3) (u : E2 -> E3) : Prop :=
 IsImmersedSphereCurve γ /\ (∀ s t, γ s = γ t -> ∃ k : ℤ, s = t + k) /\
 (∀ t, (deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2 ≠ 0) /\ IsCMCDisk H γ u /\
 VerticalBoundary u /\ (∀ θ, 0 < flux u θ) /\ ∀ p ∈ S1, hopf u p ≠ 0
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 OMA.P_mo_510794_Geo MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
theorem inj_of_conf {u : E2 -> E3} {x : E2} {g : ℝ} (hg : 0 < g)
  (hE : inner ℝ (pderiv2 0 u x) (pderiv2 0 u x) = g)
  (hF : inner ℝ (pderiv2 0 u x) (pderiv2 1 u x) = (0 : ℝ))
  (hG : inner ℝ (pderiv2 1 u x) (pderiv2 1 u x) = g) :
  Function.Injective (fderiv ℝ u x) := by
 refine (injective_iff_map_eq_zero (fderiv ℝ u x)).2 fun v hv => ?_
 have hd : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
   v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp
 have h : v 0 • pderiv2 0 u x + v 1 • pderiv2 1 u x = 0 := by
  unfold pderiv2
  rw [<- map_smul, <- map_smul, <- map_add, <- hd, hv]
 have h0 := congrArg (fun w => (inner ℝ (pderiv2 0 u x) w : ℝ)) h
 have h1 := congrArg (fun w => (inner ℝ (pderiv2 1 u x) w : ℝ)) h
 simp only [inner_add_right, inner_smul_right, inner_zero_right, hE, hF] at h0
 simp only [inner_add_right, inner_smul_right, inner_zero_right, hG,
  real_inner_comm (pderiv2 0 u x) (pderiv2 1 u x)] at h1
 rw [hF] at h1
 have e0 : v 0 = 0 := by
  have : v 0 * g = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_right hg.ne'
 have e1 : v 1 = 0 := by
  have : v 1 * g = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_right hg.ne'
 rw [hd, e0, e1]
 simp
theorem flux_conf {u : E2 -> E3} {θ g : ℝ} (hg : 0 < g)
  (hE : inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 0 u (polar 1 θ)) = g)
  (hF : inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) = (0 : ℝ))
  (hG : inner ℝ (pderiv2 1 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) = g) :
  flux u θ = pderiv2 0 u (polar 1 θ) 2 * Real.cos θ +
   pderiv2 1 u (polar 1 θ) 2 * Real.sin θ := by
 have hsq : Real.sqrt (g * g - 0 ^ 2) = g := by
  rw [show g * g - 0 ^ 2 = g ^ 2 by ring]
  exact Real.sqrt_sq hg.le
 unfold flux
 rw [hE, hF, hG, hsq]
 field_simp
 ring
theorem hopf_ne {u m : E2 -> E3} {x : E2} {g l μ κ : ℝ} (hg : 0 < g)
  (hE : inner ℝ (pderiv2 0 u x) (pderiv2 0 u x) = g)
  (hF : inner ℝ (pderiv2 0 u x) (pderiv2 1 u x) = (0 : ℝ))
  (hG : inner ℝ (pderiv2 1 u x) (pderiv2 1 u x) = g)
  (hc : cross3 (pderiv2 0 u x) (pderiv2 1 u x) = (-g) • m x)
  (hl : inner ℝ (pderiv2 0 (pderiv2 0 u) x) (m x) = -l)
  (hμ : inner ℝ (pderiv2 0 (pderiv2 1 u) x) (m x) = -μ)
  (hκ : inner ℝ (pderiv2 1 (pderiv2 1 u) x) (m x) = -κ)
  (hne : ¬(κ - l = 0 /\ μ = 0)) : hopf u x ≠ 0 := by
 intro h
 have hsq : Real.sqrt (g * g - 0 ^ 2) = g := by
  rw [show g * g - 0 ^ 2 = g ^ 2 by ring]
  exact Real.sqrt_sq hg.le
 have hn : (1 / g) • ((-g) • m x) = -m x := by
  rw [smul_smul, show 1 / g * -g = -1 by field_simp, neg_one_smul]
 have eE : gE u x = g := hE
 have eF : gF u x = 0 := hF
 have eG : gG u x = g := hG
 have hW : gW u x = g := by unfold gW; rw [eE, eF, eG]; exact hsq
 have eL : gL u x = l := by unfold gL gNu; rw [hW, hc, hn, inner_neg_right, hl, neg_neg]
 have eM : gM u x = μ := by unfold gM gNu; rw [hW, hc, hn, inner_neg_right, hμ, neg_neg]
 have eN : gN u x = κ := by unfold gN gNu; rw [hW, hc, hn, inner_neg_right, hκ, neg_neg]
 have hr := congrArg Complex.re h
 have hi := congrArg Complex.im h
 simp only [hopf, hopfQ, eE, eF, hW, eL, eM, eN, Complex.zero_re, Complex.zero_im] at hr hi
 refine hne ⟨?_, ?_⟩
 ·have : (g * g) * (κ - l) = 0 := by linear_combination hr
  exact (mul_eq_zero.1 this).resolve_left (mul_pos hg hg).ne'
 ·have : (2 * (g * g)) * μ = 0 := by linear_combination hi
  exact (mul_eq_zero.1 this).resolve_left (by positivity)
theorem no_zero {p1 p2 t1 t2 H : ℝ} (hH : H ≠ 0) (hp : 0 < p1 * p1 + p2 * p2)
  (ht : 0 < t1 ^ 2 + t2 ^ 2) :
  ¬(-(8 * (p1 * t1 - p2 * t2) / H) = 0 /\ -(4 * (p1 * t2 + p2 * t1) / H) = 0) := by
 rintro ⟨h1, h2⟩
 have e1 : p1 * t1 - p2 * t2 = 0 := by
  have := neg_eq_zero.1 h1
  rcases div_eq_zero_iff.1 this with h | h
  ·linarith
  ·exact absurd h hH
 have e2 : p1 * t2 + p2 * t1 = 0 := by
  have := neg_eq_zero.1 h2
  rcases div_eq_zero_iff.1 this with h | h
  ·linarith
  ·exact absurd h hH
 have e3 : (p1 * p1 + p2 * p2) * (t1 ^ 2 + t2 ^ 2) =
   (p1 * t1 - p2 * t2) ^ 2 + (p1 * t2 + p2 * t1) ^ 2 := by ring
 rw [e1, e2] at e3
 have := mul_pos hp ht
 norm_num at e3
 rcases e3 with h | h <;> linarith
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
lemma hasDerivAt_mk {a b : ℝ -> ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
  (hb : HasDerivAt b b' t) :
  HasDerivAt (fun t => (⟨a t, b t⟩ : ℂ)) (⟨a', b'⟩ : ℂ) t := by
 have h : (fun t => (⟨a t, b t⟩ : ℂ)) = fun t => (a t : ℂ) + (b t : ℂ) * Complex.I :=
  funext fun t => Complex.mk_eq_add_mul_I _ _
 rw [h, Complex.mk_eq_add_mul_I]
 exact ha.ofReal_comp.add (hb.ofReal_comp.mul_const Complex.I)
lemma continuous_mk {a b : ℝ -> ℝ} (ha : Continuous a) (hb : Continuous b) :
  Continuous (fun t => (⟨a t, b t⟩ : ℂ)) := by
 have h : (fun t => (⟨a t, b t⟩ : ℂ)) = fun t => (a t : ℂ) + (b t : ℂ) * Complex.I :=
  funext fun t => Complex.mk_eq_add_mul_I _ _
 rw [h]
 exact (Complex.continuous_ofReal.comp ha).add
  ((Complex.continuous_ofReal.comp hb).mul continuous_const)
lemma deriv_periodic {f : ℝ -> ℝ} (hp : ∀ t, f (t + 1) = f t) (t : ℝ) :
  deriv f (t + 1) = deriv f t := by
 rw [<- deriv_comp_add_const]
 congr 1
 exact funext hp
lemma wind_lift {Φ Φ' : ℝ -> ℂ} (hΦ : ∀ t, HasDerivAt Φ (Φ' t) t) (hΦc : Continuous Φ')
  (hΦ0 : ∀ t, Φ t ≠ 0) (hp : ∀ t, Φ (t + 1) = Φ t) (hp' : ∀ t, Φ' (t + 1) = Φ' t)
  {τ τ' : ℝ -> ℝ} {n : ℤ} (hτ'c : Continuous τ') (hτ : ∀ θ, HasDerivAt τ (τ' θ) θ)
  (hn : ∀ θ, τ (θ + 2 * π) = τ θ + n) {ρ ρ' : ℝ -> ℝ} (hρ : ∀ θ, HasDerivAt ρ (ρ' θ) θ)
  (hρ0 : ∀ θ, ρ θ ≠ 0) {g : ℝ -> ℂ} (hg : ∀ θ, g θ = (ρ θ : ℂ) * Φ (τ θ)) :
  ∫ θ in (0 : ℝ)..(2 * π), ((starRingEnd ℂ) (g θ) * deriv g θ).im / ‖g θ‖ ^ 2 =
   n * ∫ t in (0 : ℝ)..1, (Φ' t / Φ t).im := by
 have hΦcont : Continuous Φ := continuous_iff_continuousAt.mpr fun t => (hΦ t).continuousAt
 have hG : Continuous fun t => (Φ' t / Φ t).im :=
  Complex.continuous_im.comp (hΦc.div hΦcont hΦ0)
 rw [<- integral_lift hG (fun t => by simp only [hp, hp']) hτ'c hτ hn]
 refine intervalIntegral.integral_congr fun θ _ => ?_
 have h1 : HasDerivAt (fun t => Φ (τ t)) ((τ' θ : ℝ) • Φ' (τ θ)) θ :=
  (hΦ (τ θ)).scomp θ (hτ θ)
 have h2 := wind_scale (g := g) (f := fun t => Φ (τ t)) (hρ θ) h1 (hρ0 θ) (hΦ0 _) hg
 refine h2.trans ?_
 rw [im_conj_mul_div, h1.deriv, Complex.real_smul, mul_div_assoc, Complex.im_ofReal_mul,
  mul_comm]
lemma opp_core {K P g : ℝ -> ℝ} (hK : ContDiff ℝ 1 K) (hP : ContDiff ℝ 1 P)
  (hg : ContDiff ℝ 1 g) (pK : ∀ t, K (t + 1) = K t) (pP : ∀ t, P (t + 1) = P t)
  (pg : ∀ t, g (t + 1) = g t) {a₁ h₁ a₂ h₂ : ℝ} {n₁ n₂ : ℤ}
  (hcase : (a₂ = a₁ /\ h₂ = h₁ /\ (n₁ : ℝ) * n₂ < 0) ∨
   (a₂ = -a₁ /\ h₂ = -h₁ /\ 0 < (n₁ : ℝ) * n₂))
  (h0 : ∀ t, (⟨-(a₁ * K t) - h₁ * P t, g t⟩ : ℂ) ≠ 0)
  {τ₁ τ₁' ρ₁ ρ₁' : ℝ -> ℝ} {q₁ : ℝ -> ℂ} (c₁ : Continuous τ₁')
  (d₁ : ∀ θ, HasDerivAt τ₁ (τ₁' θ) θ) (e₁ : ∀ θ, τ₁ (θ + 2 * π) = τ₁ θ + n₁)
  (r₁ : ∀ θ, HasDerivAt ρ₁ (ρ₁' θ) θ) (s₁ : ∀ θ, ρ₁ θ ≠ 0)
  (f₁ : ∀ θ, q₁ θ = (ρ₁ θ : ℂ) * (⟨-(a₁ * K (τ₁ θ)) - h₁ * P (τ₁ θ), g (τ₁ θ)⟩ : ℂ))
  (w₁ : 4 * π <= ∫ θ in (0 : ℝ)..(2 * π),
   ((starRingEnd ℂ) (q₁ θ) * deriv q₁ θ).im / ‖q₁ θ‖ ^ 2)
  {τ₂ τ₂' ρ₂ ρ₂' : ℝ -> ℝ} {q₂ : ℝ -> ℂ} (c₂ : Continuous τ₂')
  (d₂ : ∀ θ, HasDerivAt τ₂ (τ₂' θ) θ) (e₂ : ∀ θ, τ₂ (θ + 2 * π) = τ₂ θ + n₂)
  (r₂ : ∀ θ, HasDerivAt ρ₂ (ρ₂' θ) θ) (s₂ : ∀ θ, ρ₂ θ ≠ 0)
  (f₂ : ∀ θ, q₂ θ = (ρ₂ θ : ℂ) * (⟨-(a₂ * K (τ₂ θ)) - h₂ * P (τ₂ θ), g (τ₂ θ)⟩ : ℂ))
  (w₂ : 4 * π <= ∫ θ in (0 : ℝ)..(2 * π),
   ((starRingEnd ℂ) (q₂ θ) * deriv q₂ θ).im / ‖q₂ θ‖ ^ 2) : False := by
 have dd : ∀ f : ℝ -> ℝ, ContDiff ℝ 1 f -> ∀ t, HasDerivAt f (deriv f t) t := fun f hf t =>
  (hf.differentiable one_ne_zero t).hasDerivAt
 have cd : ∀ f : ℝ -> ℝ, ContDiff ℝ 1 f -> Continuous (deriv f) := fun f hf =>
  hf.continuous_deriv le_rfl
 have hder : ∀ a h t : ℝ, HasDerivAt (fun t => (⟨-(a * K t) - h * P t, g t⟩ : ℂ))
   (⟨-(a * deriv K t) - h * deriv P t, deriv g t⟩ : ℂ) t := fun a h t =>
  hasDerivAt_mk ((((dd K hK t).const_mul a).neg).sub ((dd P hP t).const_mul h)) (dd g hg t)
 have hcon : ∀ a h : ℝ, Continuous
   (fun t => (⟨-(a * deriv K t) - h * deriv P t, deriv g t⟩ : ℂ)) := fun a h =>
  continuous_mk (((continuous_const.mul (cd K hK)).neg).sub (continuous_const.mul (cd P hP)))
   (cd g hg)
 have i₁ := wind_lift (hder a₁ h₁) (hcon a₁ h₁) h0 (fun t => by simp only [pK, pP, pg])
  (fun t => by simp only [deriv_periodic pK, deriv_periodic pP, deriv_periodic pg])
  c₁ d₁ e₁ r₁ s₁ f₁
 rw [i₁] at w₁
 have hpi := Real.pi_pos
 rcases hcase with ⟨ha, hh, hn⟩ | ⟨ha, hh, hn⟩
 ·subst ha hh
  have i₂ := wind_lift (hder a₂ h₂) (hcon a₂ h₂) h0 (fun t => by simp only [pK, pP, pg])
   (fun t => by simp only [deriv_periodic pK, deriv_periodic pP, deriv_periodic pg])
   c₂ d₂ e₂ r₂ s₂ f₂
  rw [i₂] at w₂
  generalize (∫ t in (0 : ℝ)..1, ((⟨-(a₂ * deriv K t) - h₂ * deriv P t, deriv g t⟩ : ℂ) /
   (⟨-(a₂ * K t) - h₂ * P t, g t⟩ : ℂ)).im) = I at w₁ w₂
  have h1 : 0 < (n₁ : ℝ) * I := by linarith
  have h2 : 0 < (n₂ : ℝ) * I := by linarith
  nlinarith [mul_pos h1 h2, mul_nonneg (neg_nonneg.mpr hn.le) (mul_self_nonneg I)]
 ·subst ha hh
  have hneg : ∀ t, (⟨-(-a₁ * K t) - -h₁ * P t, g t⟩ : ℂ) ≠ 0 := by
   intro t h
   apply h0 t
   have h1 := congrArg Complex.re h
   have h2 := congrArg Complex.im h
   simp only [Complex.zero_re, Complex.zero_im] at h1 h2
   apply Complex.ext
   ·simp only [Complex.zero_re]
    linarith
   ·simpa using h2
  have i₂ := wind_lift (hder (-a₁) (-h₁)) (hcon (-a₁) (-h₁)) hneg
   (fun t => by simp only [pK, pP, pg])
   (fun t => by simp only [deriv_periodic pK, deriv_periodic pP, deriv_periodic pg])
   c₂ d₂ e₂ r₂ s₂ f₂
  have hflip : (∫ t in (0 : ℝ)..1,
    ((⟨-(-a₁ * deriv K t) - -h₁ * deriv P t, deriv g t⟩ : ℂ) /
     (⟨-(-a₁ * K t) - -h₁ * P t, g t⟩ : ℂ)).im) =
    -∫ t in (0 : ℝ)..1, ((⟨-(a₁ * deriv K t) - h₁ * deriv P t, deriv g t⟩ : ℂ) /
     (⟨-(a₁ * K t) - h₁ * P t, g t⟩ : ℂ)).im := by
   rw [<- intervalIntegral.integral_neg]
   refine intervalIntegral.integral_congr fun t _ => ?_
   simp only [Complex.div_im, Complex.normSq_apply]
   ring
  rw [i₂, hflip] at w₂
  generalize (∫ t in (0 : ℝ)..1, ((⟨-(a₁ * deriv K t) - h₁ * deriv P t, deriv g t⟩ : ℂ) /
   (⟨-(a₁ * K t) - h₁ * P t, g t⟩ : ℂ)).im) = I at w₁ w₂
  have h1 : 0 < (n₁ : ℝ) * I := by linarith
  have h2 : 0 < (n₂ : ℝ) * -I := by linarith
  nlinarith [mul_pos h1 h2, mul_nonneg hn.le (mul_self_nonneg I)]
lemma bac_id (a b X : E3) (k s c : ℝ) :
  inner ℝ X (cross3 (k • cross3 a b) (-s • a + c • b)) =
   k * ((s * inner ℝ a b - c * inner ℝ b b) * inner ℝ a X +
    (c * inner ℝ a b - s * inner ℝ a a) * inner ℝ b X) := by
 simp only [in3_eq, c3_a0, c3_a1, c3_a2,
  PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
 ring
lemma weingarten {V : Set E2} (hV : IsOpen V) {u : E2 -> E3} (hu : ContDiffOn ℝ ∞ u V)
  (hpos : ∀ p ∈ V, 0 < gE u p * gG u p - gF u p ^ 2) {p : E2} (hp : p ∈ V) :
  inner ℝ (pderiv2 0 u p) (pderiv2 0 (gNu u) p) = -gL u p /\
  inner ℝ (pderiv2 0 u p) (pderiv2 1 (gNu u) p) = -gM u p /\
  inner ℝ (pderiv2 1 u p) (pderiv2 0 (gNu u) p) = -gM u p /\
  inner ℝ (pderiv2 1 u p) (pderiv2 1 (gNu u) p) = -gN u p /\
  inner ℝ (gNu u p) (gNu u p) = 1 := by
 obtain ⟨-, -, -, -, sn, -, -, -⟩ := geo_smooth hV hu hpos
 have dd : ∀ f : E2 -> E3, ContDiffOn ℝ ∞ f V -> DifferentiableAt ℝ f p := fun f hf =>
  (hf.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
 have d0 := dd _ (cdo_p2 hV hu 0)
 have d1 := dd _ (cdo_p2 hV hu 1)
 have dn := dd _ sn
 have hsym : pderiv2 1 (pderiv2 0 u) p = pderiv2 0 (pderiv2 1 u) p := p2_symm hV hu hp
 have n0a : ∀ x ∈ V, inner ℝ (pderiv2 0 u x) (gNu u x) = 0 := by
  intro x _
  rw [gNu, real_inner_smul_right]
  have h : inner ℝ (pderiv2 0 u x) (cross3 (pderiv2 0 u x) (pderiv2 1 u x)) = 0 := by
   simp only [in3_eq, c3_a0, c3_a1, c3_a2]
   ring
  rw [h, mul_zero]
 have n1a : ∀ x ∈ V, inner ℝ (pderiv2 1 u x) (gNu u x) = 0 := by
  intro x _
  rw [gNu, real_inner_smul_right]
  have h : inner ℝ (pderiv2 1 u x) (cross3 (pderiv2 0 u x) (pderiv2 1 u x)) = 0 := by
   simp only [in3_eq, c3_a0, c3_a1, c3_a2]
   ring
  rw [h, mul_zero]
 have o0 : ∀ j, inner ℝ (pderiv2 j (pderiv2 0 u) p) (gNu u p) +
   inner ℝ (pderiv2 0 u p) (pderiv2 j (gNu u) p) = 0 := fun j => by
  rw [<- pdS_inner j d0 dn]
  exact pdS_of_const_on hV n0a hp j
 have o1 : ∀ j, inner ℝ (pderiv2 j (pderiv2 1 u) p) (gNu u p) +
   inner ℝ (pderiv2 1 u p) (pderiv2 j (gNu u) p) = 0 := fun j => by
  rw [<- pdS_inner j d1 dn]
  exact pdS_of_const_on hV n1a hp j
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 ·have h := o0 0
  unfold gL
  linarith
 ·have h := o0 1
  rw [hsym] at h
  unfold gM
  linarith
 ·have h := o1 0
  unfold gM
  linarith
 ·have h := o1 1
  unfold gN
  linarith
 ·have h2 : 0 < gW u p := Real.sqrt_pos.mpr (hpos p hp)
  have h1 : ‖cross3 (pderiv2 0 u p) (pderiv2 1 u p)‖ ^ 2 = gW u p ^ 2 := by
   rw [gW, Real.sq_sqrt (hpos p hp).le, <- det1_c3]
   rfl
  have h3 := h2.ne'
  rw [gNu, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h1]
  field_simp
lemma boundary_normal {V : Set E2} (hV : IsOpen V) (hDV : D2 ⊆ V) {u : E2 -> E3}
  (hu : ContDiffOn ℝ ∞ u V) (hpos : ∀ p ∈ V, 0 < gE u p * gG u p - gF u p ^ 2) (h : ℝ) :
  ∃ N' : ℝ -> E3, ∀ θ, HasDerivAt (fun t => gNu u (polar 1 t)) (N' θ) θ /\
   inner ℝ (gNu u (polar 1 θ)) (gNu u (polar 1 θ)) = 1 /\
   inner ℝ (bvel u θ) (gNu u (polar 1 θ)) = 0 /\
   gNu u (polar 1 θ) 2 =
    1 / gW u (polar 1 θ) * cross3 (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) 2 /\
   flux u θ = bvel u θ 0 * gNu u (polar 1 θ) 1 - bvel u θ 1 * gNu u (polar 1 θ) 0 /\
   tanQ u h (Real.sin θ) (Real.cos θ) (polar 1 θ) =
    ⟨-inner ℝ (bvel u θ) (N' θ) - h * inner ℝ (bvel u θ) (bvel u θ),
     inner ℝ (N' θ) (cross3 (gNu u (polar 1 θ)) (bvel u θ))⟩ := by
 obtain ⟨-, -, -, -, sn, -, -, -⟩ := geo_smooth hV hu hpos
 have hm : ∀ θ, polar 1 θ ∈ V := fun θ => hDV (pol_D2 zero_le_one le_rfl θ)
 refine ⟨fun θ => (-(1 * Real.sin θ)) • pderiv2 0 (gNu u) (polar 1 θ) +
  (1 * Real.cos θ) • pderiv2 1 (gNu u) (polar 1 θ), fun θ => ?_⟩
 obtain ⟨w1, w2, w3, w4, w5⟩ := weingarten hV hu hpos (hm θ)
 have hWpos : 0 < gW u (polar 1 θ) := Real.sqrt_pos.mpr (hpos _ (hm θ))
 have hW2 : gW u (polar 1 θ) ^ 2 =
   gE u (polar 1 θ) * gG u (polar 1 θ) - gF u (polar 1 θ) ^ 2 :=
  Real.sq_sqrt (hpos _ (hm θ)).le
 have eE : inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 0 u (polar 1 θ)) = gE u (polar 1 θ) := rfl
 have eF : inner ℝ (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) = gF u (polar 1 θ) := rfl
 have eG : inner ℝ (pderiv2 1 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ)) = gG u (polar 1 θ) := rfl
 have eF' : inner ℝ (pderiv2 1 u (polar 1 θ)) (pderiv2 0 u (polar 1 θ)) = gF u (polar 1 θ) :=
  real_inner_comm _ _
 refine ⟨hd_pol_th
  ((sn.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hm θ))), w5, ?_, ?_, ?_, ?_⟩
 ·rw [bvel, gNu]
  simp only [in3_eq, c3_a0, c3_a1, c3_a2,
   PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
 ·rw [gNu, PiLp.smul_apply, smul_eq_mul]
 ·have hf : flux u θ =
    ((gG u (polar 1 θ) * pderiv2 0 u (polar 1 θ) 2 -
     gF u (polar 1 θ) * pderiv2 1 u (polar 1 θ) 2) / gW u (polar 1 θ)) * Real.cos θ +
    ((gE u (polar 1 θ) * pderiv2 1 u (polar 1 θ) 2 -
     gF u (polar 1 θ) * pderiv2 0 u (polar 1 θ) 2) / gW u (polar 1 θ)) * Real.sin θ := rfl
  rw [hf, bvel, gNu, <- eE, <- eF, <- eG]
  simp only [in3_eq, c3_a0, c3_a1, c3_a2,
   PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
 ·have b1 := bac_id (pderiv2 0 u (polar 1 θ)) (pderiv2 1 u (polar 1 θ))
   ((-(1 * Real.sin θ)) • pderiv2 0 (gNu u) (polar 1 θ) +
    (1 * Real.cos θ) • pderiv2 1 (gNu u) (polar 1 θ))
   (1 / gW u (polar 1 θ)) (Real.sin θ) (Real.cos θ)
  have hWW : gW u (polar 1 θ) * (gW u (polar 1 θ))⁻¹ = 1 := mul_inv_cancel₀ hWpos.ne'
  apply Complex.ext
  ·simp only [tanQ, bvel, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, w1, w2, w3, w4, eE, eF, eF', eG]
   ring
  ·refine Eq.trans ?_ b1.symm
   simp only [tanQ, inner_add_right, real_inner_smul_right, w1, w2, w3, w4, eE, eF, eG]
   ring
theorem flux_identity_signed {H : ℝ} (hH : 0 < H) {u : E2 -> E3} {U : Set E2} (hUopen : IsOpen U)
  (hDU : D2 ⊆ U) (huSmooth : ContDiffOn ℝ ∞ u U)
  (huInj : ∀ p ∈ D2, Function.Injective (fderiv ℝ u p))
  (huH : ∀ p ∈ D2, absMeanCurv u p = H) :
  (∀ θ, HasDerivAt (fun t => u (polar 1 t)) (bvel u θ) θ) /\ Continuous (bvel u) /\
  Continuous (flux u) /\
  ∃ s : ℝ, |s| = H /\ (∀ p ∈ D2,
   gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p = 2 * s * gW u p ^ 2) /\
   (∫ θ in (0 : ℝ)..(2 * π), flux u θ) =
    s * ∫ θ in (0 : ℝ)..(2 * π),
     (u (polar 1 θ) 0 * bvel u θ 1 - u (polar 1 θ) 1 * bvel u θ 0) := by
 let u0 : E2 -> E3 := pderiv2 0 u
 let u1 : E2 -> E3 := pderiv2 1 u
 let u00 : E2 -> E3 := pderiv2 0 u0
 let u01 : E2 -> E3 := pderiv2 0 u1
 let u11 : E2 -> E3 := pderiv2 1 u1
 have hu0S : ContDiffOn ℝ ∞ u0 U := cdo_p2 hUopen huSmooth 0
 have hu1S : ContDiffOn ℝ ∞ u1 U := cdo_p2 hUopen huSmooth 1
 have hu00S : ContDiffOn ℝ ∞ u00 U := cdo_p2 hUopen hu0S 0
 have hu01S : ContDiffOn ℝ ∞ u01 U := cdo_p2 hUopen hu1S 0
 have hu11S : ContDiffOn ℝ ∞ u11 U := cdo_p2 hUopen hu1S 1
 let E : E2 -> ℝ := fun p => inner ℝ (u0 p) (u0 p)
 let F : E2 -> ℝ := fun p => inner ℝ (u0 p) (u1 p)
 let G : E2 -> ℝ := fun p => inner ℝ (u1 p) (u1 p)
 let det1 : E2 -> ℝ := fun p => E p * G p - (F p) ^ 2
 let W : E2 -> ℝ := fun p => Real.sqrt (det1 p)
 have hdet_pos : ∀ p ∈ D2, 0 < det1 p := fun p hp => det1_pos_of_inj (huInj p hp)
 have hES : ContDiffOn ℝ ∞ E U := hu0S.inner ℝ hu0S
 have hFS : ContDiffOn ℝ ∞ F U := hu0S.inner ℝ hu1S
 have hGS : ContDiffOn ℝ ∞ G U := hu1S.inner ℝ hu1S
 have hdetS : ContDiffOn ℝ ∞ det1 U := (hES.mul hGS).sub (hFS.pow 2)
 let V : Set E2 := U ∩ {p | 0 < det1 p}
 have hVopen : IsOpen V := hdetS.continuousOn.isOpen_inter_preimage hUopen isOpen_Ioi
 have hDV : D2 ⊆ V := fun p hp => ⟨hDU hp, hdet_pos p hp⟩
 have hVU : V ⊆ U := Set.inter_subset_left
 have hWS : ContDiffOn ℝ ∞ W V := by
  refine ContDiffOn.sqrt (hdetS.mono hVU) fun p hp => hp.2.ne'
 let hSigned : E2 -> ℝ := fun p =>
  let ν := (1 / W p) • cross3 (u0 p) (u1 p)
  (E p * inner ℝ (u11 p) ν - 2 * F p * inner ℝ (u01 p) ν + G p * inner ℝ (u00 p) ν) /
   (2 * det1 p)
 have hhAbs : ∀ p ∈ D2, |hSigned p| = H := fun p hp => huH p hp
 have hhCont : ContinuousOn hSigned D2 := by
  have hcrCont : ContinuousOn (fun p => cross3 (u0 p) (u1 p)) D2 := by
   have hc0 := (hu0S.continuousOn.mono hDU)
   have hc1 := (hu1S.continuousOn.mono hDU)
   have hcoord : ∀ j : Fin 3, ContinuousOn (fun p => cross3 (u0 p) (u1 p) j) D2 := by
    intro j
    fin_cases j
    ·exact (((EuclideanSpace.proj 1).continuous.comp_continuousOn hc0).mul
      ((EuclideanSpace.proj 2).continuous.comp_continuousOn hc1)).sub
      (((EuclideanSpace.proj 2).continuous.comp_continuousOn hc0).mul
       ((EuclideanSpace.proj 1).continuous.comp_continuousOn hc1))
    ·exact (((EuclideanSpace.proj 2).continuous.comp_continuousOn hc0).mul
      ((EuclideanSpace.proj 0).continuous.comp_continuousOn hc1)).sub
      (((EuclideanSpace.proj 0).continuous.comp_continuousOn hc0).mul
       ((EuclideanSpace.proj 2).continuous.comp_continuousOn hc1))
    ·exact (((EuclideanSpace.proj 0).continuous.comp_continuousOn hc0).mul
      ((EuclideanSpace.proj 1).continuous.comp_continuousOn hc1)).sub
      (((EuclideanSpace.proj 1).continuous.comp_continuousOn hc0).mul
       ((EuclideanSpace.proj 0).continuous.comp_continuousOn hc1))
   have hpi : ContinuousOn (fun p => (EuclideanSpace.equiv (Fin 3) ℝ) (cross3 (u0 p) (u1 p))) D2 :=
    continuousOn_pi.mpr hcoord
   exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hpi
  have hνCont : ContinuousOn (fun p => (1 / W p) • cross3 (u0 p) (u1 p)) D2 := by
   refine (continuousOn_const.div (hWS.continuousOn.mono hDV)
    fun p hp => (Real.sqrt_pos.mpr (hdet_pos p hp)).ne').smul hcrCont
  have hL : ContinuousOn (fun p => inner ℝ (u00 p) ((1 / W p) • cross3 (u0 p) (u1 p))) D2 :=
   (hu00S.continuousOn.mono hDU).inner hνCont
  have hM : ContinuousOn (fun p => inner ℝ (u01 p) ((1 / W p) • cross3 (u0 p) (u1 p))) D2 :=
   (hu01S.continuousOn.mono hDU).inner hνCont
  have hN : ContinuousOn (fun p => inner ℝ (u11 p) ((1 / W p) • cross3 (u0 p) (u1 p))) D2 :=
   (hu11S.continuousOn.mono hDU).inner hνCont
  refine ((((hES.continuousOn.mono hDU).mul hN).sub
   ((continuousOn_const.mul (hFS.continuousOn.mono hDU)).mul hM)).add
   ((hGS.continuousOn.mono hDU).mul hL)).div
   (continuousOn_const.mul (hdetS.continuousOn.mono hDU))
   fun p hp => mul_ne_zero two_ne_zero (hdet_pos p hp).ne'
 have hD2conn : IsPreconnected D2 := (convex_closedBall (0 : E2) 1).isPreconnected
 have hconstH : ∃ s : ℝ, |s| = H /\ ∀ p ∈ D2, hSigned p = s := by
  have h0D2 : (0 : E2) ∈ D2 := Metric.mem_closedBall_self (by norm_num)
  refine ⟨hSigned 0, hhAbs 0 h0D2, ?_⟩
  intro p hp
  by_contra hne
  have h1 := eq_or_eq_neg_of_abs_eq (hhAbs 0 h0D2)
  have h2 := eq_or_eq_neg_of_abs_eq (hhAbs p hp)
  have hopp : hSigned p = -hSigned 0 := by
   rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
   ·exact absurd (h2.trans h1.symm) hne
   ·linarith
   ·linarith
   ·exact absurd (h2.trans h1.symm) hne
  rcases le_total (hSigned 0) (hSigned p) with hle | hle
  ·have h0in : (0 : ℝ) ∈ Set.Icc (hSigned 0) (hSigned p) := ⟨by linarith, by linarith⟩
   obtain ⟨q, hqD, hq0⟩ := hD2conn.intermediate_value h0D2 hp hhCont h0in
   have := hhAbs q hqD
   rw [hq0, abs_zero] at this
   linarith
  ·have h0in : (0 : ℝ) ∈ Set.Icc (hSigned p) (hSigned 0) := ⟨by linarith, by linarith⟩
   obtain ⟨q, hqD, hq0⟩ := hD2conn.intermediate_value hp h0D2 hhCont h0in
   have := hhAbs q hqD
   rw [hq0, abs_zero] at this
   linarith
 obtain ⟨sH, hsH_abs, hsH_eq⟩ := hconstH
 let P : E2 -> ℝ := fun p => (G p * u0 p 2 - F p * u1 p 2) / W p
 let Q : E2 -> ℝ := fun p => (E p * u1 p 2 - F p * u0 p 2) / W p
 have hu0_2S : ContDiffOn ℝ ∞ (fun p => u0 p 2) V := cdo_co (hu0S.mono hVU) 2
 have hu1_2S : ContDiffOn ℝ ∞ (fun p => u1 p 2) V := cdo_co (hu1S.mono hVU) 2
 have hPS : ContDiffOn ℝ 1 P V := by
  refine (((((hGS.mono hVU).mul hu0_2S).sub ((hFS.mono hVU).mul hu1_2S)).div hWS
   fun p hp => (Real.sqrt_pos.mpr hp.2).ne')).of_le (by simp)
 have hQS : ContDiffOn ℝ 1 Q V := by
  refine (((((hES.mono hVU).mul hu1_2S).sub ((hFS.mono hVU).mul hu0_2S)).div hWS
   fun p hp => (Real.sqrt_pos.mpr hp.2).ne')).of_le (by simp)
 have hdivPQ : ∀ p ∈ D2,
   pdS 0 P p + pdS 1 Q p = 2 * sH * cross3 (u0 p) (u1 p) 2 := by
  intro p hp
  have hpV : p ∈ V := hDV hp
  have hpU : p ∈ U := hDU hp
  have hnhU : U ∈ 𝓝 p := hUopen.mem_nhds hpU
  have hnhV : V ∈ 𝓝 p := hVopen.mem_nhds hpV
  have du0 : DifferentiableAt ℝ u0 p := (hu0S.differentiableOn (by simp)).differentiableAt hnhU
  have du1 : DifferentiableAt ℝ u1 p := (hu1S.differentiableOn (by simp)).differentiableAt hnhU
  have dE : DifferentiableAt ℝ E p := (hES.differentiableOn (by simp)).differentiableAt hnhU
  have dF : DifferentiableAt ℝ F p := (hFS.differentiableOn (by simp)).differentiableAt hnhU
  have dG : DifferentiableAt ℝ G p := (hGS.differentiableOn (by simp)).differentiableAt hnhU
  have ddet : DifferentiableAt ℝ det1 p := (hdetS.differentiableOn (by simp)).differentiableAt hnhU
  have dW : DifferentiableAt ℝ W p := (hWS.differentiableOn (by simp)).differentiableAt hnhV
  have du0_2 : DifferentiableAt ℝ (fun q => u0 q 2) p :=
   (hu0_2S.differentiableOn (by simp)).differentiableAt hnhV
  have du1_2 : DifferentiableAt ℝ (fun q => u1 q 2) p :=
   (hu1_2S.differentiableOn (by simp)).differentiableAt hnhV
  have hsym : pderiv2 1 u0 p = u01 p := p2_symm hUopen huSmooth hpU
  have hdetp : 0 < det1 p := hdet_pos p hp
  have hWp : 0 < W p := Real.sqrt_pos.mpr hdetp
  have hWsq : (W p) ^ 2 = det1 p := Real.sq_sqrt hdetp.le
  have hE0 : pdS 0 E p = 2 * inner ℝ (u00 p) (u0 p) := by
   dsimp only [E]; rw [pdS_inner 0 du0 du0, real_inner_comm (u0 p)]; ring
  have hE1 : pdS 1 E p = 2 * inner ℝ (u01 p) (u0 p) := by
   dsimp only [E]; rw [pdS_inner 1 du0 du0, hsym, real_inner_comm (u0 p)]; ring
  have hF0 : pdS 0 F p = inner ℝ (u00 p) (u1 p) + inner ℝ (u0 p) (u01 p) := by
   dsimp only [F]; exact pdS_inner 0 du0 du1
  have hF1 : pdS 1 F p = inner ℝ (u01 p) (u1 p) + inner ℝ (u0 p) (u11 p) := by
   dsimp only [F]; rw [pdS_inner 1 du0 du1, hsym]
  have hG0 : pdS 0 G p = 2 * inner ℝ (u01 p) (u1 p) := by
   dsimp only [G]; rw [pdS_inner 0 du1 du1, real_inner_comm (u1 p)]; ring
  have hG1 : pdS 1 G p = 2 * inner ℝ (u11 p) (u1 p) := by
   dsimp only [G]; rw [pdS_inner 1 du1 du1, real_inner_comm (u1 p)]; ring
  have hD0 : pdS 0 det1 p =
    pdS 0 E p * G p + E p * pdS 0 G p - 2 * F p * pdS 0 F p := by
   have ha : pdS 0 (fun q => E q * G q) p = pdS 0 E p * G p + E p * pdS 0 G p :=
    pdS_mul 0 dE dG
   have hb : pdS 0 (fun q => F q * F q) p = pdS 0 F p * F p + F p * pdS 0 F p :=
    pdS_mul 0 dF dF
   have hdet_eq : det1 = fun q => E q * G q - F q * F q := by ext q; dsimp only [det1]; ring
   rw [hdet_eq]
   have hc : pdS 0 (fun q => E q * G q - F q * F q) p =
     (pdS 0 E p * G p + E p * pdS 0 G p) -
      (pdS 0 F p * F p + F p * pdS 0 F p) :=
    (pdS_sub 0 (dE.mul dG) (dF.mul dF)).trans (congrArg₂ (· - ·) ha hb)
   rw [hc]
   ring
  have hD1 : pdS 1 det1 p =
    pdS 1 E p * G p + E p * pdS 1 G p - 2 * F p * pdS 1 F p := by
   have ha : pdS 1 (fun q => E q * G q) p = pdS 1 E p * G p + E p * pdS 1 G p :=
    pdS_mul 1 dE dG
   have hb : pdS 1 (fun q => F q * F q) p = pdS 1 F p * F p + F p * pdS 1 F p :=
    pdS_mul 1 dF dF
   have hdet_eq : det1 = fun q => E q * G q - F q * F q := by ext q; dsimp only [det1]; ring
   rw [hdet_eq]
   have hc : pdS 1 (fun q => E q * G q - F q * F q) p =
     (pdS 1 E p * G p + E p * pdS 1 G p) -
      (pdS 1 F p * F p + F p * pdS 1 F p) :=
    (pdS_sub 1 (dE.mul dG) (dF.mul dF)).trans (congrArg₂ (· - ·) ha hb)
   rw [hc]
   ring
  have hW0 : pdS 0 W p = pdS 0 det1 p / (2 * W p) := pdS_sqrt 0 ddet hdetp.ne'
  have hW1 : pdS 1 W p = pdS 1 det1 p / (2 * W p) := pdS_sqrt 1 ddet hdetp.ne'
  have hP0 : pdS 0 P p =
    ((pdS 0 G p * u0 p 2 + G p * u00 p 2 -
      pdS 0 F p * u1 p 2 - F p * u01 p 2) * W p -
     (G p * u0 p 2 - F p * u1 p 2) * (pdS 0 det1 p / (2 * W p))) / (W p) ^ 2 := by
   have ha : pdS 0 (fun q => G q * u0 q 2) p = pdS 0 G p * u0 p 2 + G p * u00 p 2 := by
    rw [pdS_mul 0 dG du0_2, pdS_coord 0 2 du0]
   have hb : pdS 0 (fun q => F q * u1 q 2) p = pdS 0 F p * u1 p 2 + F p * u01 p 2 := by
    rw [pdS_mul 0 dF du1_2, pdS_coord 0 2 du1]
   have hc : pdS 0 (fun q => G q * u0 q 2 - F q * u1 q 2) p =
     (pdS 0 G p * u0 p 2 + G p * u00 p 2) - (pdS 0 F p * u1 p 2 + F p * u01 p 2) :=
    (pdS_sub 0 (dG.mul du0_2) (dF.mul du1_2)).trans (congrArg₂ (· - ·) ha hb)
   have hd : pdS 0 P p =
     (pdS 0 (fun q => G q * u0 q 2 - F q * u1 q 2) p * W p -
      (G p * u0 p 2 - F p * u1 p 2) * pdS 0 W p) / (W p) ^ 2 :=
    pdS_div 0 ((dG.mul du0_2).sub (dF.mul du1_2)) dW hWp.ne'
   rw [hd, hc, hW0]
   ring
  have hQ1 : pdS 1 Q p =
    ((pdS 1 E p * u1 p 2 + E p * u11 p 2 -
      pdS 1 F p * u0 p 2 - F p * u01 p 2) * W p -
     (E p * u1 p 2 - F p * u0 p 2) * (pdS 1 det1 p / (2 * W p))) / (W p) ^ 2 := by
   have ha : pdS 1 (fun q => E q * u1 q 2) p = pdS 1 E p * u1 p 2 + E p * u11 p 2 := by
    rw [pdS_mul 1 dE du1_2, pdS_coord 1 2 du1]
   have hb : pdS 1 (fun q => F q * u0 q 2) p = pdS 1 F p * u0 p 2 + F p * u01 p 2 := by
    rw [pdS_mul 1 dF du0_2, pdS_coord 1 2 du0, hsym]
   have hc : pdS 1 (fun q => E q * u1 q 2 - F q * u0 q 2) p =
     (pdS 1 E p * u1 p 2 + E p * u11 p 2) - (pdS 1 F p * u0 p 2 + F p * u01 p 2) :=
    (pdS_sub 1 (dE.mul du1_2) (dF.mul du0_2)).trans (congrArg₂ (· - ·) ha hb)
   have hd : pdS 1 Q p =
     (pdS 1 (fun q => E q * u1 q 2 - F q * u0 q 2) p * W p -
      (E p * u1 p 2 - F p * u0 p 2) * pdS 1 W p) / (W p) ^ 2 :=
    pdS_div 1 ((dE.mul du1_2).sub (dF.mul du0_2)) dW hWp.ne'
   rw [hd, hc, hW1]
   ring
  rw [<- hsH_eq p hp]
  dsimp only [hSigned]
  have hcr : ∀ v : E3, inner ℝ v ((1 / W p) • cross3 (u0 p) (u1 p)) =
    (v 0 * cross3 (u0 p) (u1 p) 0 + v 1 * cross3 (u0 p) (u1 p) 1 +
     v 2 * cross3 (u0 p) (u1 p) 2) / W p := by
   intro v
   rw [inner_smul_right, in3_eq]
   ring
  rw [hP0, hQ1, hcr (u11 p), hcr (u01 p), hcr (u00 p)]
  have h2detW : 2 * det1 p * W p ≠ 0 := by positivity
  rw [<- sub_eq_zero]
  have hclr : ∀ X Y : ℝ, (2 * det1 p * W p) * X = (2 * det1 p * W p) * Y -> X - Y = 0 := by
   intro X Y hxy
   have := mul_left_cancel₀ h2detW hxy
   linarith
  apply hclr
  have hLHS : (2 * det1 p * W p) *
    (((pdS 0 G p * u0 p 2 + G p * u00 p 2 -
       pdS 0 F p * u1 p 2 - F p * u01 p 2) * W p -
      (G p * u0 p 2 - F p * u1 p 2) * (pdS 0 det1 p / (2 * W p))) / (W p) ^ 2 +
     ((pdS 1 E p * u1 p 2 + E p * u11 p 2 -
       pdS 1 F p * u0 p 2 - F p * u01 p 2) * W p -
      (E p * u1 p 2 - F p * u0 p 2) * (pdS 1 det1 p / (2 * W p))) / (W p) ^ 2) =
    (2 * det1 p * (pdS 0 G p * u0 p 2 + G p * u00 p 2 -
      pdS 0 F p * u1 p 2 - F p * u01 p 2) -
     (G p * u0 p 2 - F p * u1 p 2) * pdS 0 det1 p) +
    (2 * det1 p * (pdS 1 E p * u1 p 2 + E p * u11 p 2 -
      pdS 1 F p * u0 p 2 - F p * u01 p 2) -
     (E p * u1 p 2 - F p * u0 p 2) * pdS 1 det1 p) := by
   field_simp [hWp.ne']
   rw [hWsq]
   try ring
  have hRHS : (2 * det1 p * W p) *
    (2 * ((E p * ((u11 p 0 * cross3 (u0 p) (u1 p) 0 + u11 p 1 * cross3 (u0 p) (u1 p) 1 +
       u11 p 2 * cross3 (u0 p) (u1 p) 2) / W p) -
      2 * F p * ((u01 p 0 * cross3 (u0 p) (u1 p) 0 + u01 p 1 * cross3 (u0 p) (u1 p) 1 +
       u01 p 2 * cross3 (u0 p) (u1 p) 2) / W p) +
      G p * ((u00 p 0 * cross3 (u0 p) (u1 p) 0 + u00 p 1 * cross3 (u0 p) (u1 p) 1 +
       u00 p 2 * cross3 (u0 p) (u1 p) 2) / W p)) / (2 * det1 p)) *
     cross3 (u0 p) (u1 p) 2) =
    2 * (E p * (u11 p 0 * cross3 (u0 p) (u1 p) 0 + u11 p 1 * cross3 (u0 p) (u1 p) 1 +
       u11 p 2 * cross3 (u0 p) (u1 p) 2) -
      2 * F p * (u01 p 0 * cross3 (u0 p) (u1 p) 0 + u01 p 1 * cross3 (u0 p) (u1 p) 1 +
       u01 p 2 * cross3 (u0 p) (u1 p) 2) +
      G p * (u00 p 0 * cross3 (u0 p) (u1 p) 0 + u00 p 1 * cross3 (u0 p) (u1 p) 1 +
       u00 p 2 * cross3 (u0 p) (u1 p) 2)) *
     cross3 (u0 p) (u1 p) 2 := by
   field_simp [hWp.ne', hdetp.ne']
  rw [hLHS, hRHS, hD0, hD1, hE0, hE1, hF0, hF1, hG0, hG1]
  simp only [E, F, G, det1, in3_eq, c3_a0, c3_a1, c3_a2]
  simpa only [pow_two] using lb_alg
   (u0 p 0) (u0 p 1) (u0 p 2) (u1 p 0) (u1 p 1) (u1 p 2)
   (u00 p 0) (u00 p 1) (u00 p 2) (u01 p 0) (u01 p 1) (u01 p 2)
   (u11 p 0) (u11 p 1) (u11 p 2)
 let P2 : E2 -> ℝ := fun p => (u p 0 * u1 p 1 - u p 1 * u1 p 0) / 2
 let Q2 : E2 -> ℝ := fun p => (u p 1 * u0 p 0 - u p 0 * u0 p 1) / 2
 have hu_0S : ContDiffOn ℝ ∞ (fun p => u p 0) U := cdo_co huSmooth 0
 have hu_1S : ContDiffOn ℝ ∞ (fun p => u p 1) U := cdo_co huSmooth 1
 have hu0_0S : ContDiffOn ℝ ∞ (fun p => u0 p 0) U := cdo_co hu0S 0
 have hu0_1S : ContDiffOn ℝ ∞ (fun p => u0 p 1) U := cdo_co hu0S 1
 have hu1_0S : ContDiffOn ℝ ∞ (fun p => u1 p 0) U := cdo_co hu1S 0
 have hu1_1S : ContDiffOn ℝ ∞ (fun p => u1 p 1) U := cdo_co hu1S 1
 have hP2S : ContDiffOn ℝ 1 P2 U :=
  (((hu_0S.mul hu1_1S).sub (hu_1S.mul hu1_0S)).div_const 2).of_le (by simp)
 have hQ2S : ContDiffOn ℝ 1 Q2 U :=
  (((hu_1S.mul hu0_0S).sub (hu_0S.mul hu0_1S)).div_const 2).of_le (by simp)
 have hdivP2Q2 : ∀ p ∈ D2, pdS 0 P2 p + pdS 1 Q2 p = cross3 (u0 p) (u1 p) 2 := by
  intro p hp
  have hnhU : U ∈ 𝓝 p := hUopen.mem_nhds (hDU hp)
  have du : DifferentiableAt ℝ u p := (huSmooth.differentiableOn (by simp)).differentiableAt hnhU
  have du0 : DifferentiableAt ℝ u0 p := (hu0S.differentiableOn (by simp)).differentiableAt hnhU
  have du1 : DifferentiableAt ℝ u1 p := (hu1S.differentiableOn (by simp)).differentiableAt hnhU
  have du_0 : DifferentiableAt ℝ (fun q => u q 0) p :=
   (hu_0S.differentiableOn (by simp)).differentiableAt hnhU
  have du_1 : DifferentiableAt ℝ (fun q => u q 1) p :=
   (hu_1S.differentiableOn (by simp)).differentiableAt hnhU
  have du0_0 : DifferentiableAt ℝ (fun q => u0 q 0) p :=
   (hu0_0S.differentiableOn (by simp)).differentiableAt hnhU
  have du0_1 : DifferentiableAt ℝ (fun q => u0 q 1) p :=
   (hu0_1S.differentiableOn (by simp)).differentiableAt hnhU
  have du1_0 : DifferentiableAt ℝ (fun q => u1 q 0) p :=
   (hu1_0S.differentiableOn (by simp)).differentiableAt hnhU
  have du1_1 : DifferentiableAt ℝ (fun q => u1 q 1) p :=
   (hu1_1S.differentiableOn (by simp)).differentiableAt hnhU
  have hsym : pderiv2 1 u0 p = u01 p := p2_symm hUopen huSmooth (hDU hp)
  have hP2_0 : pdS 0 P2 p =
    (u0 p 0 * u1 p 1 + u p 0 * u01 p 1 - u0 p 1 * u1 p 0 - u p 1 * u01 p 0) / 2 := by
   have ha : pdS 0 (fun q => u q 0 * u1 q 1) p = u0 p 0 * u1 p 1 + u p 0 * u01 p 1 := by
    rw [pdS_mul 0 du_0 du1_1, pdS_coord 0 0 du, pdS_coord 0 1 du1]
   have hb : pdS 0 (fun q => u q 1 * u1 q 0) p = u0 p 1 * u1 p 0 + u p 1 * u01 p 0 := by
    rw [pdS_mul 0 du_1 du1_0, pdS_coord 0 1 du, pdS_coord 0 0 du1]
   have hc : pdS 0 (fun q => u q 0 * u1 q 1 - u q 1 * u1 q 0) p =
     (u0 p 0 * u1 p 1 + u p 0 * u01 p 1) - (u0 p 1 * u1 p 0 + u p 1 * u01 p 0) :=
    (pdS_sub 0 (du_0.mul du1_1) (du_1.mul du1_0)).trans (congrArg₂ (· - ·) ha hb)
   have hd : pdS 0 P2 p =
     pdS 0 (fun q => u q 0 * u1 q 1 - u q 1 * u1 q 0) p / 2 :=
    pdS_div_const 0 2 ((du_0.mul du1_1).sub (du_1.mul du1_0))
   rw [hd, hc]
   ring
  have hQ2_1 : pdS 1 Q2 p =
    (u1 p 1 * u0 p 0 + u p 1 * u01 p 0 - u1 p 0 * u0 p 1 - u p 0 * u01 p 1) / 2 := by
   have ha : pdS 1 (fun q => u q 1 * u0 q 0) p = u1 p 1 * u0 p 0 + u p 1 * u01 p 0 := by
    rw [pdS_mul 1 du_1 du0_0, pdS_coord 1 1 du, pdS_coord 1 0 du0, hsym]
   have hb : pdS 1 (fun q => u q 0 * u0 q 1) p = u1 p 0 * u0 p 1 + u p 0 * u01 p 1 := by
    rw [pdS_mul 1 du_0 du0_1, pdS_coord 1 0 du, pdS_coord 1 1 du0, hsym]
   have hc : pdS 1 (fun q => u q 1 * u0 q 0 - u q 0 * u0 q 1) p =
     (u1 p 1 * u0 p 0 + u p 1 * u01 p 0) - (u1 p 0 * u0 p 1 + u p 0 * u01 p 1) :=
    (pdS_sub 1 (du_1.mul du0_0) (du_0.mul du0_1)).trans (congrArg₂ (· - ·) ha hb)
   have hd : pdS 1 Q2 p =
     pdS 1 (fun q => u q 1 * u0 q 0 - u q 0 * u0 q 1) p / 2 :=
    pdS_div_const 1 2 ((du_1.mul du0_0).sub (du_0.mul du0_1))
   rw [hd, hc]
   ring
  rw [hP2_0, hQ2_1, c3_a2]
  ring
 have hgreen1 := polar_green hVopen hDV hPS hQS
 have hgreen2 := polar_green hUopen hDU hP2S hQ2S
 have hint_eq :
   (∫ θ in (0 : ℝ)..(2 * π), (P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ)) =
    2 * sH * ∫ θ in (0 : ℝ)..(2 * π),
     (P2 (polar 1 θ) * Real.cos θ + Q2 (polar 1 θ) * Real.sin θ) := by
  rw [<- hgreen1, <- hgreen2, <- intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ρ hρ => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) <= 1)] at hρ
  rw [<- intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hmem : polar ρ θ ∈ D2 := pol_D2 hρ.1 hρ.2 θ
  rw [hdivPQ _ hmem, hdivP2Q2 _ hmem]
  ring
 let c : ℝ -> E3 := fun θ => u (polar 1 θ)
 let w : ℝ -> E3 := fun θ => -(Real.sin θ) • u0 (polar 1 θ) + Real.cos θ • u1 (polar 1 θ)
 have hc_deriv : ∀ θ : ℝ, HasDerivAt c (w θ) θ := by
  intro θ
  have hmem : polar 1 θ ∈ D2 := pol_D2 (by norm_num) le_rfl θ
  have du : DifferentiableAt ℝ u (polar 1 θ) :=
   (huSmooth.differentiableOn (by simp)).differentiableAt (hUopen.mem_nhds (hDU hmem))
  simpa [c, w, u0, u1, pderiv2, e0, e1] using hd_pol_th (r := 1) du
 have hw_cont : Continuous w := by
  have hp1 : Continuous (fun θ : ℝ => polar 1 θ) :=
   cont_pol.comp (continuous_const.prodMk continuous_id)
  have hmaps1 : MapsTo (fun θ : ℝ => polar 1 θ) Set.univ D2 := fun θ _ =>
   pol_D2 (by norm_num) le_rfl θ
  have hu0c : Continuous (fun θ => u0 (polar 1 θ)) :=
   continuousOn_univ.mp ((hu0S.continuousOn.mono hDU).comp hp1.continuousOn hmaps1)
  have hu1c : Continuous (fun θ => u1 (polar 1 θ)) :=
   continuousOn_univ.mp ((hu1S.continuousOn.mono hDU).comp hp1.continuousOn hmaps1)
  exact (Real.continuous_sin.neg.smul hu0c).add (Real.continuous_cos.smul hu1c)
 let ψ : ℝ -> ℝ := fun θ => c θ 0 * w θ 1 - c θ 1 * w θ 0
 have hP2_bdry : ∀ θ : ℝ,
   P2 (polar 1 θ) * Real.cos θ + Q2 (polar 1 θ) * Real.sin θ = ψ θ / 2 := by
  intro θ
  dsimp only [P2, Q2, ψ, c, w]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
 have hPQ_cont : Continuous (fun θ : ℝ =>
   P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ) := by
  have hp1 : Continuous (fun θ : ℝ => polar 1 θ) :=
   cont_pol.comp (continuous_const.prodMk continuous_id)
  have hmaps1 : MapsTo (fun θ : ℝ => polar 1 θ) Set.univ D2 := fun θ _ =>
   pol_D2 (by norm_num) le_rfl θ
  have hPc : Continuous (fun θ => P (polar 1 θ)) :=
   continuousOn_univ.mp ((hPS.continuousOn.mono hDV).comp hp1.continuousOn hmaps1)
  have hQc : Continuous (fun θ => Q (polar 1 θ)) :=
   continuousOn_univ.mp ((hQS.continuousOn.mono hDV).comp hp1.continuousOn hmaps1)
  exact (hPc.mul Real.continuous_cos).add (hQc.mul Real.continuous_sin)
 have hsg : ∀ p ∈ D2,
   gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p = 2 * sH * gW u p ^ 2 := by
  intro p hp
  have h1 := hsH_eq p hp
  have h2 := hdet_pos p hp
  have h3 : Real.sqrt (det1 p) ^ 2 = det1 p := Real.sq_sqrt h2.le
  dsimp only [hSigned, W, det1, E, F, G, u00, u01, u11, u0, u1] at h1 h2 h3
  rw [div_eq_iff (mul_pos two_pos h2).ne'] at h1
  simp only [gE, gF, gG, gL, gM, gN, gNu, gW]
  rw [h3]
  linear_combination h1
 refine ⟨hc_deriv, hw_cont, hPQ_cont, sH, hsH_abs, hsg, ?_⟩
 have hL : (∫ θ in (0 : ℝ)..(2 * π), flux u θ) =
   ∫ θ in (0 : ℝ)..(2 * π),
    (P (polar 1 θ) * Real.cos θ + Q (polar 1 θ) * Real.sin θ) := rfl
 have hR : (∫ θ in (0 : ℝ)..(2 * π),
   (u (polar 1 θ) 0 * bvel u θ 1 - u (polar 1 θ) 1 * bvel u θ 0)) =
   ∫ θ in (0 : ℝ)..(2 * π), ψ θ := rfl
 have h2eq : (∫ θ in (0 : ℝ)..(2 * π),
   (P2 (polar 1 θ) * Real.cos θ + Q2 (polar 1 θ) * Real.sin θ)) =
   (∫ θ in (0 : ℝ)..(2 * π), ψ θ) / 2 := by
  simp_rw [hP2_bdry]
  exact intervalIntegral.integral_div 2 ψ
 rw [hL, hR, hint_eq, h2eq]
 ring
lemma unit_deriv {x y : ℝ -> ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
  (hy : HasDerivAt y y' t) (h0 : 0 < x t ^ 2 + y t ^ 2) :
  HasDerivAt (fun t => y t / Real.sqrt (x t ^ 2 + y t ^ 2))
   (x t * (x t * y' - y t * x') / Real.sqrt (x t ^ 2 + y t ^ 2) ^ 3) t := by
 have hs : HasDerivAt (fun t => x t ^ 2 + y t ^ 2) (2 * x t * x' + 2 * y t * y') t := by
  have h1 : HasDerivAt (fun t => x t ^ 2 + y t ^ 2) _ t := (hx.pow 2).add (hy.pow 2)
  refine h1.congr_deriv ?_
  push_cast
  ring
 have hr := hs.sqrt h0.ne'
 have hpos : 0 < Real.sqrt (x t ^ 2 + y t ^ 2) := Real.sqrt_pos.mpr h0
 have h2 : Real.sqrt (x t ^ 2 + y t ^ 2) ^ 2 = x t ^ 2 + y t ^ 2 := Real.sq_sqrt h0.le
 have hi := mul_inv_cancel₀ hpos.ne'
 have hd : HasDerivAt (fun t => y t / Real.sqrt (x t ^ 2 + y t ^ 2)) _ t := hy.div hr hpos.ne'
 refine hd.congr_deriv ?_
 generalize Real.sqrt (x t ^ 2 + y t ^ 2) = r at h2 hi
 linear_combination (y' * r⁻¹ ^ 3) * h2 - (y' * r⁻¹ ^ 2 * r) * hi
lemma normal_sign {N0 N1 X Y : ℝ -> ℝ} (c0 : Continuous N0) (c1 : Continuous N1)
  (cX : Continuous X) (cY : Continuous Y) (h1 : ∀ θ, N0 θ ^ 2 + N1 θ ^ 2 = 1)
  (h2 : ∀ θ, X θ * N0 θ + Y θ * N1 θ = 0) (h3 : ∀ θ, 0 < X θ ^ 2 + Y θ ^ 2) :
  ∃ a : ℝ, (a = 1 ∨ a = -1) /\ ∀ θ,
   N0 θ = a * (Y θ / Real.sqrt (X θ ^ 2 + Y θ ^ 2)) /\
   N1 θ = -(a * (X θ / Real.sqrt (X θ ^ 2 + Y θ ^ 2))) := by
 have hpos : ∀ θ, 0 < Real.sqrt (X θ ^ 2 + Y θ ^ 2) := fun θ => Real.sqrt_pos.mpr (h3 θ)
 have hsq : ∀ θ, Real.sqrt (X θ ^ 2 + Y θ ^ 2) ^ 2 = X θ ^ 2 + Y θ ^ 2 := fun θ =>
  Real.sq_sqrt (h3 θ).le
 have cS : Continuous fun θ => (N0 θ * Y θ - N1 θ * X θ) / Real.sqrt (X θ ^ 2 + Y θ ^ 2) :=
  ((c0.mul cY).sub (c1.mul cX)).div ((cX.pow 2).add (cY.pow 2)).sqrt fun θ => (hpos θ).ne'
 have hS : EqOn ((fun θ => (N0 θ * Y θ - N1 θ * X θ) / Real.sqrt (X θ ^ 2 + Y θ ^ 2)) ^ 2)
   ((fun _ => (1 : ℝ)) ^ 2) univ := by
  intro θ _
  simp only [Pi.pow_apply]
  rw [div_pow, hsq θ, one_pow, div_eq_one_iff_eq (h3 θ).ne']
  linear_combination (X θ ^ 2 + Y θ ^ 2) * h1 θ - (X θ * N0 θ + Y θ * N1 θ) * h2 θ
 have key : ∀ a : ℝ, a ^ 2 = 1 ->
   (∀ θ, (N0 θ * Y θ - N1 θ * X θ) / Real.sqrt (X θ ^ 2 + Y θ ^ 2) = a) -> ∀ θ,
   N0 θ = a * (Y θ / Real.sqrt (X θ ^ 2 + Y θ ^ 2)) /\
   N1 θ = -(a * (X θ / Real.sqrt (X θ ^ 2 + Y θ ^ 2))) := by
  intro a _ ha θ
  have h4 := ha θ
  have h5 := hsq θ
  have h6 := hpos θ
  rw [div_eq_iff h6.ne'] at h4
  generalize Real.sqrt (X θ ^ 2 + Y θ ^ 2) = r at h4 h5 h6
  constructor
  ·rw [<- mul_div_assoc, eq_div_iff h6.ne']
   have h7 : r * (N0 θ * r - a * Y θ) = 0 := by
    linear_combination N0 θ * h5 + X θ * h2 θ + Y θ * h4
   have h8 := (mul_eq_zero.mp h7).resolve_left h6.ne'
   linarith
  ·rw [<- mul_div_assoc, <- neg_div, eq_div_iff h6.ne']
   have h7 : r * (N1 θ * r + a * X θ) = 0 := by
    linear_combination N1 θ * h5 + Y θ * h2 θ - X θ * h4
   have h8 := (mul_eq_zero.mp h7).resolve_left h6.ne'
   linarith
 rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq cS.continuousOn continuousOn_const hS
  (fun _ => one_ne_zero) with h | h
 ·exact ⟨1, Or.inl rfl, key 1 (by norm_num) fun θ => h (mem_univ θ)⟩
 ·exact ⟨-1, Or.inr rfl, key (-1) (by norm_num) fun θ => h (mem_univ θ)⟩
lemma hasDerivAt_coord {f : ℝ -> E3} {f' : E3} {t : ℝ} (hf : HasDerivAt f f' t)
  (i : Fin 3) : HasDerivAt (fun t => f t i) (f' i) t :=
 (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
lemma boundary_alg {x y z x' y' r a b h : ℝ} (N N' T : E3) (ha : a ^ 2 = 1)
  (hr : r ≠ 0) (hr2 : r ^ 2 = x ^ 2 + y ^ 2)
  (T0 : T 0 = b * x) (T1 : T 1 = b * y) (T2 : T 2 = b * z)
  (N0 : N 0 = a * (y / r)) (N1 : N 1 = -(a * (x / r))) (N2 : N 2 = 0)
  (M0 : N' 0 = a * (x * (x * y' - y * x') / r ^ 3 * b))
  (M1 : N' 1 = a * (y * (x * y' - y * x') / r ^ 3 * b)) (M2 : N' 2 = 0) :
  T 0 * N 1 - T 1 * N 0 = -(a * b * r) /\
  -inner ℝ T N' - h * inner ℝ T T =
   b ^ 2 * (-(a * ((x * y' - y * x') / r)) - h * (x ^ 2 + y ^ 2 + z ^ 2)) /\
  inner ℝ N' (cross3 N T) = b ^ 2 * (-((x * y' - y * x') * z / r ^ 2)) := by
 have hi := mul_inv_cancel₀ hr
 refine ⟨?_, ?_, ?_⟩
 ·rw [T0, T1, N0, N1]
  have h1 : (x ^ 2 + y ^ 2) / r = r := by
   rw [<- hr2, pow_two, mul_div_assoc, div_self hr, mul_one]
  linear_combination (-(a * b)) * h1
 ·simp only [in3_eq]
  rw [T0, T1, T2, M0, M1, M2]
  have h1 : (x ^ 2 + y ^ 2) / r ^ 3 = 1 / r := by
   rw [<- hr2, div_eq_div_iff (pow_ne_zero 3 hr) hr]
   ring
  linear_combination (-(a * b ^ 2 * (x * y' - y * x'))) * h1
 ·simp only [in3_eq, c3_a0, c3_a1, c3_a2]
  rw [T0, T1, T2, N0, N1, N2, M0, M1, M2]
  have h1 : (x ^ 2 + y ^ 2) / (r ^ 3 * r) = 1 / r ^ 2 := by
   rw [<- hr2, div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hr) hr) (pow_ne_zero 2 hr)]
   ring
  linear_combination (-(a ^ 2 * b ^ 2 * (x * y' - y * x') * z)) * h1 -
   (b ^ 2 * (x * y' - y * x') * z / r ^ 2) * ha
noncomputable def bC (γ : ℝ -> E3) (t : ℝ) : ℝ :=
 deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0
noncomputable def bK (γ : ℝ -> E3) (t : ℝ) : ℝ :=
 bC γ t / Real.sqrt (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)
noncomputable def bP (γ : ℝ -> E3) (t : ℝ) : ℝ :=
 deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 + deriv γ t 2 ^ 2
noncomputable def bG (γ : ℝ -> E3) (t : ℝ) : ℝ :=
 -(bC γ t * deriv γ t 2 / Real.sqrt (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 2)
lemma tanQ_eq_zero_iff {u : E2 -> E3} {h : ℝ} {p : E2} (θ : ℝ)
  (hpos : 0 < gE u p * gG u p - gF u p ^ 2)
  (hh : gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p = 2 * h * gW u p ^ 2) :
  tanQ u h (Real.sin θ) (Real.cos θ) p = 0 ↔ hopf u p = 0 := by
 have hE : 0 < gE u p := by
  have h2 : 0 <= gE u p := real_inner_self_nonneg
  rcases h2.eq_or_lt with h3 | h3
  ·rw [<- h3] at hpos
   nlinarith [sq_nonneg (gF u p)]
  ·exact h3
 have hW : 0 < gW u p := Real.sqrt_pos.mpr hpos
 have ht : tanQ u h (Real.sin θ) (Real.cos θ) p =
   ((-(1 / (2 * gW u p ^ 2)) : ℝ) : ℂ) * ((-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) *
    (⟨gF u p / gE u p, gW u p / gE u p⟩ : ℂ)) ^ 2 * hopf u p) :=
  tan_alg _ _ _ _ _ _ _ h _ _ hE.ne' hW.ne' (Real.sq_sqrt hpos.le) hh
 have hμ : -(Real.sin θ : ℂ) + (Real.cos θ : ℂ) *
   (⟨gF u p / gE u p, gW u p / gE u p⟩ : ℂ) ≠ 0 :=
  (mu_wind (τ := fun _ => (⟨gF u p / gE u p, gW u p / gE u p⟩ : ℂ)) (τ' := fun _ => 0)
   (fun θ => hasDerivAt_const θ _) continuous_const (fun _ => div_pos hW hE) rfl).1 θ
 have hc : ((-(1 / (2 * gW u p ^ 2)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
  (neg_ne_zero.mpr (one_div_pos.mpr (mul_pos two_pos (pow_pos hW 2))).ne')
 constructor
 ·intro h0
  rw [ht] at h0
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc)).resolve_left (pow_ne_zero 2 hμ))
 ·intro h0
  rw [ht, h0, mul_zero, mul_zero]
lemma disk_form {H : ℝ} (hH : 0 < H) {γ : ℝ -> E3} (hγ : ContDiff ℝ ∞ γ)
  (hper : ∀ t, γ (t + 1) = γ t) (hinj : ∀ s t, γ s = γ t -> ∃ k : ℤ, s = t + k)
  (hhor : ∀ t, (deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2 ≠ 0)
  {u : E2 -> E3} (hu : IsCMCDisk H γ u)
  (hv : ∀ p ∈ S1, cross3 (pderiv2 0 u p) (pderiv2 1 u p) 2 = 0) :
  ∃ (a h : ℝ) (τ τ' ρ' : ℝ -> ℝ) (n : ℤ), (a = 1 ∨ a = -1) /\ |h| = H /\ Continuous τ' /\
   (∀ θ, HasDerivAt τ (τ' θ) θ) /\ (∀ θ, τ (θ + 2 * π) = τ θ + n) /\
   (∀ θ, 0 < (n : ℝ) * τ' θ) /\ (∀ θ, u (polar 1 θ) = γ (τ θ)) /\
   (∀ p ∈ D2, gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p =
    2 * h * gW u p ^ 2) /\
   (∀ θ, HasDerivAt (fun t => τ' t ^ 2) (ρ' θ) θ) /\ Continuous (flux u) /\
   (∀ θ, flux u θ =
    -(a * τ' θ * Real.sqrt (deriv γ (τ θ) 0 ^ 2 + deriv γ (τ θ) 1 ^ 2))) /\
   (∫ θ in (0 : ℝ)..(2 * π), flux u θ) =
    h * (n * ∫ t in (0 : ℝ)..1, (γ t 0 * deriv γ t 1 - γ t 1 * deriv γ t 0)) /\
   ∀ θ, tanQ u h (Real.sin θ) (Real.cos θ) (polar 1 θ) = ((τ' θ ^ 2 : ℝ) : ℂ) *
    (⟨-(a * bK γ (τ θ)) - h * bP γ (τ θ), bG γ (τ θ)⟩ : ℂ) := by
 obtain ⟨⟨U, hUo, hDU, huS⟩, huI, huH, hub⟩ := hu
 obtain ⟨hcd, hwc, hfc, h, hs, hh, hint⟩ := flux_identity_signed hH hUo hDU huS huI huH
 have hmem : ∀ θ, polar 1 θ ∈ D2 := fun θ => pol_D2 zero_le_one le_rfl θ
 have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by simp)
 have hγ' : ∀ t, deriv γ t ≠ 0 := by
  intro t h0
  apply hhor t
  rw [h0]
  simp
 have hβ : ContDiff ℝ 1 (fun θ => u (polar 1 θ)) :=
  (huS.of_le (by simp)).comp_contDiff contDiff_polar_one (fun θ => hDU (hmem θ))
 have hdβ : ∀ θ, deriv (fun θ => u (polar 1 θ)) θ = bvel u θ := fun θ => (hcd θ).deriv
 have hβr : Set.range (fun θ => u (polar 1 θ)) ⊆ Set.range γ := by
  rintro _ ⟨θ, rfl⟩
  rw [<- hub]
  exact ⟨polar 1 θ, pol1_S1 θ, rfl⟩
 obtain ⟨τ, τ', n, hn0, hτ'c, hd, hlift, hw', hsign, hn⟩ :=
  exists_lift hγ1 hper hinj hγ' hβ (fun θ => by simp only [polar_add_two_pi])
   (fun θ => by rw [hdβ]; exact bvel_ne_zero (huI _ (hmem θ))) hβr
 have hw : ∀ θ, bvel u θ = τ' θ • deriv γ (τ θ) := fun θ => (hdβ θ).symm.trans (hw' θ)
 have hul : ∀ θ, u (polar 1 θ) = γ (τ θ) := hlift
 have hτ'ne : ∀ θ, τ' θ ≠ 0 := by
  intro θ h0
  rcases hsign with h | h
  ·exact (h θ).ne' h0
  ·exact (h θ).ne h0
 have hdS : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
 have hdc : Continuous (deriv γ) := hdS.continuous
 have hdd : ∀ t, HasDerivAt (deriv γ) (deriv (deriv γ) t) t := fun t =>
  (hdS.differentiable (by simp) t).hasDerivAt
 have hdper : ∀ t, deriv γ (t + 1) = deriv γ t := by
  intro t
  have h1 : (fun x => γ (x + 1)) = γ := funext hper
  have h2 := deriv_comp_add_const γ 1 t
  rw [h1] at h2
  exact h2.symm
 have hτc : Continuous τ := continuous_iff_continuousAt.mpr fun θ => (hd θ).continuousAt
 have hq : ∀ t, 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := fun t =>
  lt_of_le_of_ne (by positivity) (hhor t).symm
 have hA := integral_lift (G := fun t => γ t 0 * deriv γ t 1 - γ t 1 * deriv γ t 0)
  (((cont_co hγ1.continuous 0).mul (cont_co hdc 1)).sub
   ((cont_co hγ1.continuous 1).mul (cont_co hdc 0)))
  (fun t => by simp only [hper, hdper]) hτ'c hd hn
 obtain ⟨V, hV, hDV, hVU, hpos⟩ := geo_nbhd hUo hDU huS huI
 have huV := huS.mono hVU
 obtain ⟨N', hN⟩ := boundary_normal hV hDV huV hpos h
 have cN : Continuous fun θ => gNu u (polar 1 θ) :=
  continuous_iff_continuousAt.mpr fun θ => (hN θ).1.continuousAt
 have hN2 : ∀ θ, gNu u (polar 1 θ) 2 = 0 := fun θ => by
  rw [(hN θ).2.2.2.1, hv _ (pol1_S1 θ), mul_zero]
 obtain ⟨a, ha, hNa⟩ := normal_sign (N0 := fun θ => gNu u (polar 1 θ) 0)
  (N1 := fun θ => gNu u (polar 1 θ) 1) (X := fun θ => deriv γ (τ θ) 0)
  (Y := fun θ => deriv γ (τ θ) 1) (cont_co cN 0) (cont_co cN 1)
  (cont_co (hdc.comp hτc) 0) (cont_co (hdc.comp hτc) 1)
  (fun θ => by
   have h1 := (hN θ).2.1
   rw [in3_eq, hN2 θ] at h1
   linarith)
  (fun θ => by
   have h1 := (hN θ).2.2.1
   rw [in3_eq, hN2 θ, hw θ] at h1
   simp only [PiLp.smul_apply, smul_eq_mul] at h1
   have h2 : τ' θ * (deriv γ (τ θ) 0 * gNu u (polar 1 θ) 0 +
    deriv γ (τ θ) 1 * gNu u (polar 1 θ) 1) = 0 := by linarith
   exact (mul_eq_zero.mp h2).resolve_left (hτ'ne θ))
  (fun θ => hq (τ θ))
 have ha2 : a ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num
 have hform := fun θ : ℝ =>
  boundary_alg (x := deriv γ (τ θ) 0) (y := deriv γ (τ θ) 1) (z := deriv γ (τ θ) 2)
   (x' := deriv (deriv γ) (τ θ) 0) (y' := deriv (deriv γ) (τ θ) 1)
   (r := Real.sqrt (deriv γ (τ θ) 0 ^ 2 + deriv γ (τ θ) 1 ^ 2)) (a := a) (b := τ' θ) (h := h)
   (gNu u (polar 1 θ)) (N' θ) (bvel u θ) ha2 (Real.sqrt_pos.mpr (hq (τ θ))).ne'
   (Real.sq_sqrt (hq (τ θ)).le)
   (by rw [hw θ, PiLp.smul_apply, smul_eq_mul]) (by rw [hw θ, PiLp.smul_apply, smul_eq_mul])
   (by rw [hw θ, PiLp.smul_apply, smul_eq_mul]) (hNa θ).1 (hNa θ).2 (hN2 θ)
   (by
    have h1 := hasDerivAt_coord (hN θ).1 0
    have h2 := ((unit_deriv (hasDerivAt_coord (hdd (τ θ)) 0) (hasDerivAt_coord (hdd (τ θ)) 1)
     (hq (τ θ))).comp θ (hd θ)).const_mul a
    have h3 : (fun t => gNu u (polar 1 t) 0) = fun t => a * (deriv γ (τ t) 1 /
     Real.sqrt (deriv γ (τ t) 0 ^ 2 + deriv γ (τ t) 1 ^ 2)) := funext fun t => (hNa t).1
    rw [h3] at h1
    exact h1.unique h2)
   (by
    have h1 := hasDerivAt_coord (hN θ).1 1
    have h0 : 0 < deriv γ (τ θ) 1 ^ 2 + deriv γ (τ θ) 0 ^ 2 := by
     rw [add_comm]
     exact hq (τ θ)
    have h2 := (((unit_deriv (hasDerivAt_coord (hdd (τ θ)) 1)
     (hasDerivAt_coord (hdd (τ θ)) 0) h0).comp θ (hd θ)).const_mul a).neg
    have h3 : (fun t => gNu u (polar 1 t) 1) = fun t => -(a * (deriv γ (τ t) 0 /
     Real.sqrt (deriv γ (τ t) 1 ^ 2 + deriv γ (τ t) 0 ^ 2))) := funext fun t => by
      rw [add_comm (deriv γ (τ t) 1 ^ 2)]
      exact (hNa t).2
    rw [h3] at h1
    refine (h1.unique h2).trans ?_
    rw [add_comm (deriv γ (τ θ) 1 ^ 2)]
    ring)
   (by
    have h1 := hasDerivAt_coord (hN θ).1 2
    have h3 : (fun t => gNu u (polar 1 t) 2) = fun _ => (0 : ℝ) := funext hN2
    rw [h3] at h1
    exact h1.unique (hasDerivAt_const θ 0))
 have hρ : ∀ θ, DifferentiableAt ℝ (fun t => τ' t ^ 2) θ := by
  intro θ
  have h1 : (fun t => τ' t ^ 2) = fun t =>
    inner ℝ (bvel u t) (bvel u t) / bP γ (τ t) := by
   funext t
   have h2 : 0 < bP γ (τ t) := add_pos_of_pos_of_nonneg (hq (τ t)) (sq_nonneg _)
   rw [eq_div_iff h2.ne', hw t, real_inner_smul_left, real_inner_smul_right, in3_eq, bP]
   ring
  obtain ⟨f0, -, hf0⟩ := polar_deriv hUo hDU (cdo_p2 hUo huS 0)
  obtain ⟨f1, -, hf1⟩ := polar_deriv hUo hDU (cdo_p2 hUo huS 1)
  have h3 : DifferentiableAt ℝ (bvel u) θ :=
   (((Real.hasDerivAt_sin θ).neg.differentiableAt).smul (hf0 θ).differentiableAt).add
    ((Real.hasDerivAt_cos θ).differentiableAt.smul (hf1 θ).differentiableAt)
  have h4 : ∀ i, DifferentiableAt ℝ (fun t => deriv γ (τ t) i) θ := fun i =>
   ((hasDerivAt_coord (hdd (τ θ)) i).comp θ (hd θ)).differentiableAt
  rw [h1]
  exact (h3.inner ℝ h3).div ((((h4 0).pow 2).add ((h4 1).pow 2)).add ((h4 2).pow 2))
   (add_pos_of_pos_of_nonneg (hq (τ θ)) (sq_nonneg _)).ne'
 have hnτ : ∀ θ, 0 < (n : ℝ) * τ' θ := by
  intro θ
  have h2 := hn 0
  have h3 : (0 : ℝ) < 0 + 2 * π := by positivity
  rcases hsign with h1 | h1
  ·have h4 : StrictMono τ := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]
    exact h1 x
   have h5 := h4 h3
   exact mul_pos (by linarith) (h1 θ)
  ·have h4 : StrictAnti τ := strictAnti_of_deriv_neg fun x => by
    rw [(hd x).deriv]
    exact h1 x
   have h5 := h4 h3
   exact mul_pos_of_neg_of_neg (by linarith) (h1 θ)
 refine ⟨a, h, τ, τ', deriv (fun t => τ' t ^ 2), n, ha, hs, hτ'c, hd, hn, hnτ, hul, hh,
  fun θ => (hρ θ).hasDerivAt, hfc, fun θ => ?_, ?_, fun θ => ?_⟩
 ·rw [(hN θ).2.2.2.2.1]
  exact (hform θ).1
 ·rw [hint, <- hA]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  change u (polar 1 θ) 0 * bvel u θ 1 - u (polar 1 θ) 1 * bvel u θ 0 =
   (γ (τ θ) 0 * deriv γ (τ θ) 1 - γ (τ θ) 1 * deriv γ (τ θ) 0) * τ' θ
  rw [hw θ, hul θ]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring
 ·rw [(hN θ).2.2.2.2.2]
  apply Complex.ext
  ·rw [Complex.re_ofReal_mul]
   exact (hform θ).2.1
  ·rw [Complex.im_ofReal_mul]
   exact (hform θ).2.2
lemma sign_case {a₁ a₂ h₁ h₂ n₁ n₂ A : ℝ} (ha₁ : a₁ = 1 ∨ a₁ = -1)
  (ha₂ : a₂ = 1 ∨ a₂ = -1) (hh : |h₂| = |h₁|) (p₁ : a₁ * n₁ < 0) (p₂ : 0 < a₂ * n₂)
  (q₁ : 0 < h₁ * (n₁ * A)) (q₂ : h₂ * (n₂ * A) < 0) :
  (a₂ = a₁ /\ h₂ = h₁ /\ n₁ * n₂ < 0) ∨ (a₂ = -a₁ /\ h₂ = -h₁ /\ 0 < n₁ * n₂) := by
 have e1 : a₁ * a₂ * (n₁ * n₂) < 0 := by nlinarith only [mul_pos (neg_pos.mpr p₁) p₂]
 have e2 : h₁ * h₂ * (n₁ * n₂) * A ^ 2 < 0 := by
  nlinarith only [mul_pos q₁ (neg_pos.mpr q₂)]
 have e3 : h₁ * h₂ * (n₁ * n₂) < 0 := by
  by_contra hc
  have := mul_nonneg (not_lt.mp hc) (sq_nonneg A)
  linarith
 have s1 : ∀ m : ℝ, 0 < m -> ¬ h₁ * h₁ * m < 0 := fun m hm hlt => by
  have := mul_nonneg (mul_self_nonneg h₁) hm.le
  linarith
 have same : a₂ = a₁ -> n₁ * n₂ < 0 := by
  rintro rfl
  have : a₂ * a₂ = 1 := by rcases ha₁ with rfl | rfl <;> norm_num
  rwa [this, one_mul] at e1
 have oppo : a₂ = -a₁ -> 0 < n₁ * n₂ := by
  rintro rfl
  have h1 : a₁ * -a₁ = -1 := by rcases ha₁ with rfl | rfl <;> norm_num
  rw [h1] at e1
  linarith
 have hca : a₂ = a₁ ∨ a₂ = -a₁ := by
  rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> norm_num
 rcases hca with hc | hc
 ·refine Or.inl ⟨hc, ?_, same hc⟩
  rcases abs_eq_abs.mp hh with h | h
  ·exact h
  ·exfalso
   rw [h] at e3
   exact s1 (-(n₁ * n₂)) (by linarith [same hc]) (by
    have := mul_nonneg (mul_self_nonneg h₁) (neg_nonneg.mpr (same hc).le)
    linarith)
 ·refine Or.inr ⟨hc, ?_, oppo hc⟩
  rcases abs_eq_abs.mp hh with h | h
  ·exfalso
   rw [h] at e3
   exact s1 _ (oppo hc) e3
  ·exact h
theorem opposite_sign_false {H : ℝ} (hH : 0 < H) {γ : ℝ -> E3} (hγ : ContDiff ℝ ∞ γ)
  (hper : ∀ t, γ (t + 1) = γ t) (hinj : ∀ s t, γ s = γ t -> ∃ k : ℤ, s = t + k)
  (hhor : ∀ t, (deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2 ≠ 0)
  {u v : E2 -> E3} (hu : IsCMCDisk H γ u) (hv : IsCMCDisk H γ v)
  (vu : ∀ p ∈ S1, cross3 (pderiv2 0 u p) (pderiv2 1 u p) 2 = 0)
  (vv : ∀ p ∈ S1, cross3 (pderiv2 0 v p) (pderiv2 1 v p) 2 = 0)
  (fu : ∀ θ, 0 < flux u θ) (fv : ∀ θ, flux v θ < 0)
  (hS : ∀ p ∈ S1, hopf u p ≠ 0) : False := by
 obtain ⟨a₁, h₁, τ₁, τ₁', ρ₁', n₁, ha₁, hh₁, c₁, d₁, e₁, m₁, l₁, H₁, r₁, k₁, F₁, I₁, Q₁⟩ :=
  disk_form hH hγ hper hinj hhor hu vu
 obtain ⟨a₂, h₂, τ₂, τ₂', ρ₂', n₂, ha₂, hh₂, c₂, d₂, e₂, m₂, l₂, H₂, r₂, k₂, F₂, I₂, Q₂⟩ :=
  disk_form hH hγ hper hinj hhor hv vv
 have hq : ∀ t, 0 < Real.sqrt (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := fun t =>
  Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (hhor t).symm)
 have hpi : (0 : ℝ) < 2 * π := by positivity
 have j₁ : 0 < ∫ θ in (0 : ℝ)..(2 * π), flux u θ :=
  intervalIntegral.intervalIntegral_pos_of_pos (k₁.intervalIntegrable _ _) fu hpi
 have j₂ : 0 < ∫ θ in (0 : ℝ)..(2 * π), -flux v θ :=
  intervalIntegral.intervalIntegral_pos_of_pos (k₂.neg.intervalIntegrable _ _)
   (fun θ => neg_pos.mpr (fv θ)) hpi
 rw [intervalIntegral.integral_neg] at j₂
 rw [I₁] at j₁
 rw [I₂] at j₂
 have p₁ : a₁ * (n₁ : ℝ) < 0 := by
  have x1 := fu 0
  rw [F₁ 0] at x1
  have x2 : a₁ * τ₁' 0 < 0 := by
   by_contra hc
   have := mul_nonneg (not_lt.mp hc) (hq (τ₁ 0)).le
   linarith
  have x3 := mul_pos (neg_pos.mpr x2) (m₁ 0)
  by_contra hc
  have := mul_nonneg (not_lt.mp hc) (sq_nonneg (τ₁' 0))
  nlinarith only [x3, this]
 have p₂ : 0 < a₂ * (n₂ : ℝ) := by
  have x1 := fv 0
  rw [F₂ 0] at x1
  have x2 : 0 < a₂ * τ₂' 0 := by
   by_contra hc
   have := mul_nonneg (neg_nonneg.mpr (not_lt.mp hc)) (hq (τ₂ 0)).le
   linarith
  have x3 := mul_pos x2 (m₂ 0)
  by_contra hc
  have := mul_nonneg (neg_nonneg.mpr (not_lt.mp hc)) (sq_nonneg (τ₂' 0))
  nlinarith only [x3, this]
 have hcase := sign_case ha₁ ha₂ (hh₂.trans hh₁.symm) p₁ p₂ j₁ (by linarith)
 have hdS : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
 have hddS : ContDiff ℝ ∞ (deriv (deriv γ)) := (contDiff_infty_iff_deriv.mp hdS).2
 have hco : ∀ f : ℝ -> E3, ContDiff ℝ ∞ f -> ∀ i, ContDiff ℝ 1 (fun t => f t i) :=
  fun f hf i => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf).of_le (by simp)
 have g0 := hco _ hdS 0
 have g1 := hco _ hdS 1
 have g2 := hco _ hdS 2
 have sr : ContDiff ℝ 1 (fun t => Real.sqrt (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) :=
  ((g0.pow 2).add (g1.pow 2)).sqrt hhor
 have sC : ContDiff ℝ 1 (bC γ) := (g0.mul (hco _ hddS 1)).sub (g1.mul (hco _ hddS 0))
 have sK : ContDiff ℝ 1 (bK γ) := sC.div sr fun t => (hq t).ne'
 have sP : ContDiff ℝ 1 (bP γ) := ((g0.pow 2).add (g1.pow 2)).add (g2.pow 2)
 have sG : ContDiff ℝ 1 (bG γ) :=
  ((sC.mul g2).div (sr.pow 2) fun t => (pow_pos (hq t) 2).ne').neg
 have pd : ∀ f : ℝ -> E3, (∀ t, f (t + 1) = f t) -> ∀ t, deriv f (t + 1) = deriv f t := by
  intro f hf t
  have x1 := deriv_comp_add_const f 1 t
  rw [show (fun x => f (x + 1)) = f from funext hf] at x1
  exact x1.symm
 have pd1 := pd γ hper
 have pd2 := pd _ pd1
 have pK : ∀ t, bK γ (t + 1) = bK γ t := fun t => by simp only [bK, bC, pd1, pd2]
 have pP : ∀ t, bP γ (t + 1) = bP γ t := fun t => by simp only [bP, pd1]
 have pG : ∀ t, bG γ (t + 1) = bG γ t := fun t => by simp only [bG, bC, pd1, pd2]
 have pint : ∀ f : ℝ -> ℝ, (∀ t, f (t + 1) = f t) -> ∀ (k : ℤ) (t : ℝ), f (t + k) = f t := by
  intro f hf k t
  have x1 : Function.Periodic f 1 := hf
  simpa using x1.int_mul k t
 have det : ∀ w : E2 -> E3, IsCMCDisk H γ w -> ∀ p ∈ D2,
   0 < gE w p * gG w p - gF w p ^ 2 := fun w hw p hp => det1_pos_of_inj (hw.2.1 p hp)
 have hm : ∀ θ, polar 1 θ ∈ D2 := fun θ => pol_D2 zero_le_one le_rfl θ
 have hΦ : ∀ t, (⟨-(a₁ * bK γ t) - h₁ * bP γ t, bG γ t⟩ : ℂ) ≠ 0 := by
  intro t h0
  have x1 : γ t ∈ u '' S1 := by
   rw [hu.2.2.2]
   exact ⟨t, rfl⟩
  obtain ⟨p, hp, hpt⟩ := x1
  obtain ⟨θ, rfl⟩ := exists_polar hp
  rw [l₁ θ] at hpt
  obtain ⟨k, hk⟩ := hinj _ _ hpt
  have x2 := Q₁ θ
  rw [hk, pint _ pK, pint _ pP, pint _ pG, h0, mul_zero] at x2
  exact hS _ hp ((tanQ_eq_zero_iff θ (det u hu _ (hm θ)) (H₁ _ (hm θ))).mp x2)
 have t₁ : ∀ θ, τ₁' θ ^ 2 ≠ 0 := fun θ h0 => by
  have := m₁ θ
  rw [pow_eq_zero_iff two_ne_zero] at h0
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this
 have t₂ : ∀ θ, τ₂' θ ^ 2 ≠ 0 := fun θ h0 => by
  have := m₂ θ
  rw [pow_eq_zero_iff two_ne_zero] at h0
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this
 have hS2 : ∀ p ∈ S1, hopf v p ≠ 0 := by
  intro p hp h0
  obtain ⟨θ, rfl⟩ := exists_polar hp
  have x1 := (tanQ_eq_zero_iff θ (det v hv _ (hm θ)) (H₂ _ (hm θ))).mpr h0
  rw [Q₂ θ] at x1
  have x2 := (mul_eq_zero.mp x1).resolve_left (Complex.ofReal_ne_zero.mpr (t₂ θ))
  rcases hcase with ⟨x3, x4, -⟩ | ⟨x3, x4, -⟩
  ·rw [x3, x4] at x2
   exact hΦ _ x2
  ·apply hΦ (τ₂ θ)
   rw [x3, x4] at x2
   have y1 := congrArg Complex.re x2
   have y2 := congrArg Complex.im x2
   simp only [Complex.zero_re, Complex.zero_im] at y1 y2
   apply Complex.ext
   ·simp only [Complex.zero_re]
    linarith
   ·simpa using y2
 obtain ⟨⟨U, hUo, hDU, huS⟩, huI, huH, -⟩ := hu
 obtain ⟨⟨V, hVo, hDV, hvS⟩, hvI, hvH, -⟩ := hv
 exact opp_core sK sP sG pK pP pG hcase hΦ c₁ d₁ e₁ r₁ t₁ Q₁
  (cmc_tangent_winding hUo hDU huS huI hH huH H₁ hS) c₂ d₂ e₂ r₂ t₂ Q₂
  (cmc_tangent_winding hVo hDV hvS hvI hH hvH H₂ hS2)
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
noncomputable def pdC (j : Fin 2) (F : E2 -> ℂ) (p : E2) : ℂ :=
 fderiv ℝ F p (EuclideanSpace.single j 1)
noncomputable def opP (A B F : E2 -> ℂ) (p : E2) : ℂ := A p * pdC 0 F p + B p * pdC 1 F p
noncomputable def symA (A B : E2 -> ℂ) (φ : E2 -> ℝ) (p : E2) : ℂ :=
 A p * (pdS 0 φ p : ℂ) + B p * (pdS 1 φ p : ℂ)
open ComplexConjugate in
noncomputable def jac (A B : E2 -> ℂ) (p : E2) : ℝ := (conj (A p) * B p).im
open ComplexConjugate in
noncomputable def fldX (A B : E2 -> ℂ) (φ : E2 -> ℝ) (p : E2) : ℝ :=
 (conj (symA A B φ p) * A p).re
open ComplexConjugate in
noncomputable def fldY (A B : E2 -> ℂ) (φ : E2 -> ℝ) (p : E2) : ℝ :=
 (conj (symA A B φ p) * B p).re
noncomputable def divX (A B : E2 -> ℂ) (φ : E2 -> ℝ) (p : E2) : ℝ :=
 pdS 0 (fldX A B φ) p + pdS 1 (fldY A B φ) p
structure Known (H : ℝ) (u ν : E2 -> E3) (T : E3 -> E2) (O : Set E3) : Prop where
 hu : ContDiffOn ℝ ∞ u (Metric.ball 0 (3 / 2))
 hν : ContDiffOn ℝ ∞ ν (Metric.ball 0 (3 / 2))
 pos : ∀ z ∈ Metric.ball (0 : E2) (3 / 2), 0 < gE u z
 conf0 : ∀ z ∈ Metric.ball (0 : E2) (3 / 2), gF u z = 0
 conf1 : ∀ z ∈ Metric.ball (0 : E2) (3 / 2), gG u z = gE u z
 unit : ∀ z ∈ Metric.ball (0 : E2) (3 / 2), ‖ν z‖ = 1
 cross : ∀ z ∈ Metric.ball (0 : E2) (3 / 2),
  cross3 (pderiv2 0 u z) (pderiv2 1 u z) = gE u z • ν z
 trace : ∀ z ∈ Metric.ball (0 : E2) (3 / 2),
  inner ℝ (pderiv2 0 u z) (pderiv2 0 ν z) + inner ℝ (pderiv2 1 u z) (pderiv2 1 ν z) =
   -2 * H * gE u z
 gauss : ∀ z ∈ Metric.ball (0 : E2) (3 / 2), cross3 (pderiv2 0 ν z) (pderiv2 1 ν z) ≠ 0
 hO : IsOpen O
 hT : ContDiffOn ℝ ∞ T O
 TV : ∀ y ∈ O, T y ∈ Metric.ball (0 : E2) (3 / 2)
 νT : ∀ y ∈ O, ‖y‖ = 1 -> ν (T y) = y
 Tν : ∀ z ∈ D2, ν z ∈ O /\ T (ν z) = z
 cap : ∀ y : E3, ‖y‖ = 1 -> 0 <= y 2 -> y ∈ O
 third_pos : ∀ y ∈ O, ‖y‖ = 1 -> (0 < y 2 ↔ ‖T y‖ < 1)
 third_zero : ∀ y ∈ O, ‖y‖ = 1 -> (y 2 = 0 ↔ ‖T y‖ = 1)
structure Comp (H : ℝ) (v N : E2 -> E3) (U : Set E2) : Prop where
 hU : IsOpen U
 hDU : D2 ⊆ U
 hv : ContDiffOn ℝ ∞ v U
 hN : ContDiffOn ℝ ∞ N U
 imm : ∀ p ∈ U, 0 < gE v p * gG v p - gF v p ^ 2
 unit : ∀ p ∈ U, ‖N p‖ = 1
 orth0 : ∀ p ∈ U, inner ℝ (pderiv2 0 v p) (N p) = (0 : ℝ)
 orth1 : ∀ p ∈ U, inner ℝ (pderiv2 1 v p) (N p) = (0 : ℝ)
 curv : ∀ p ∈ D2, gE v p * inner ℝ (pderiv2 1 v p) (pderiv2 1 N p) -
   gF v p * (inner ℝ (pderiv2 0 v p) (pderiv2 1 N p) + inner ℝ (pderiv2 1 v p) (pderiv2 0 N p)) +
   gG v p * inner ℝ (pderiv2 0 v p) (pderiv2 0 N p) =
  -2 * H * (gE v p * gG v p - gF v p ^ 2)
def Reg (N : E2 -> E3) (O : Set E3) (U : Set E2) : Set E2 := {p | p ∈ U /\ N p ∈ O}
noncomputable def dif (u v N : E2 -> E3) (T : E3 -> E2) (p : E2) : E3 := v p - u (T (N p))
noncomputable def cA (v : E2 -> E3) (p : E2) : ℂ := ⟨-gF v p, -gW v p⟩
noncomputable def cB (v : E2 -> E3) (p : E2) : ℂ := ⟨gE v p, 0⟩
noncomputable def ww (u v N : E2 -> E3) (T : E3 -> E2) (k : Fin 3) (p : E2) : ℂ :=
 ⟨-gF v p * pderiv2 0 (dif u v N T) p k + gE v p * pderiv2 1 (dif u v N T) p k,
  gW v p * pderiv2 0 (dif u v N T) p k⟩
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 OMA.P_mo_510794_Geo MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
theorem cz_polar (θ : ℝ) : cz (polar 1 θ) = ⟨Real.cos θ, Real.sin θ⟩ := by
 apply Complex.ext
 ·rw [cz_re, polar_apply_zero, one_mul]
 ·rw [cz_im, polar_apply_one, one_mul]
theorem polar_smooth : ContDiff ℝ ∞ (fun t : ℝ => polar 1 (2 * π * t)) := by
 unfold polar
 have h : ContDiff ℝ ∞ (fun t : ℝ => 2 * π * t) := contDiff_const.mul contDiff_id
 exact ((contDiff_const.mul (Real.contDiff_cos.comp h)).smul contDiff_const).add
  ((contDiff_const.mul (Real.contDiff_sin.comp h)).smul contDiff_const)
theorem inj_near_id {f : ℂ -> ℂ} {α β : ℂ -> ℂ}
  (hf : ∀ z : ℂ, ‖z‖ <= 1 -> HasFDerivAt f (H3.wir (α z) (β z)) z)
  (hα : ∀ z : ℂ, ‖z‖ <= 1 -> ‖α z - 1‖ <= 1 / 4) (hβ : ∀ z : ℂ, ‖z‖ <= 1 -> ‖β z‖ <= 1 / 4)
  {z w : ℂ} (hz : ‖z‖ <= 1) (hw : ‖w‖ <= 1) (h : f z = f w) : z = w := by
 have hd : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, HasFDerivWithinAt (fun y => f y - y)
   (H3.wir (α x) (β x) - ContinuousLinearMap.id ℝ ℂ) (Metric.closedBall 0 1) x := fun x hx =>
  ((hf x (by simpa using hx)).sub (hasFDerivAt_id x)).hasFDerivWithinAt
 have hb : ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
   ‖H3.wir (α x) (β x) - ContinuousLinearMap.id ℝ ℂ‖ <= 1 / 2 := by
  intro x hx
  have hx' : ‖x‖ <= 1 := by simpa using hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have e : (H3.wir (α x) (β x) - ContinuousLinearMap.id ℝ ℂ) v =
    (α x - 1) * v + β x * starRingEnd ℂ v := by
   change α x * v + β x * starRingEnd ℂ v - v = _
   ring
  rw [e]
  calc _ <= ‖(α x - 1) * v‖ + ‖β x * starRingEnd ℂ v‖ := norm_add_le _ _
   _ = ‖α x - 1‖ * ‖v‖ + ‖β x‖ * ‖v‖ := by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
   _ <= 1 / 4 * ‖v‖ + 1 / 4 * ‖v‖ :=
    add_le_add (mul_le_mul_of_nonneg_right (hα x hx') (norm_nonneg _))
     (mul_le_mul_of_nonneg_right (hβ x hx') (norm_nonneg _))
   _ = 1 / 2 * ‖v‖ := by ring
 have hl := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
  (x := w) (y := z) (by simpa using hw) (by simpa using hz)
 have e : f z - z - (f w - w) = -(z - w) := by rw [h]; ring
 rw [e, norm_neg] at hl
 have : ‖z - w‖ = 0 := le_antisymm (by linarith [norm_nonneg (z - w)]) (norm_nonneg _)
 exact sub_eq_zero.1 (norm_eq_zero.1 this)
theorem trig_inj {s t : ℝ} (hc : Real.cos (2 * π * s) = Real.cos (2 * π * t))
  (hs : Real.sin (2 * π * s) = Real.sin (2 * π * t)) : ∃ k : ℤ, s = t + k := by
 have h := Real.Angle.cos_sin_inj hc hs
 obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
 refine ⟨k, ?_⟩
 have hp : (2 * π) ≠ 0 := by positivity
 have : 2 * π * (s - t - k) = 0 := by linear_combination hk
 have := (mul_eq_zero.1 this).resolve_left hp
 linarith
theorem small_parts {z w : ℂ} {δ : ℝ} (h : ‖w - z‖ <= δ) : |w.re - z.re| <= δ /\ |w.im - z.im| <= δ := by
 constructor
 ·simpa using (Complex.abs_re_le_norm (w - z)).trans h
 ·simpa using (Complex.abs_im_le_norm (w - z)).trans h
theorem flux_pos_alg {a b p1 p2 c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (ha : |a - c| <= 1 / 100)
  (hb : |b - s| <= 1 / 100) (h1 : |p1 - 1| <= 1 / 100) (h2 : |p2| <= 1 / 100) :
  0 < (a * p1 + b * p2) * c - (a * p2 - b * p1) * s := by
 have hc : |c| <= 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
 have hs : |s| <= 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
 have m : ∀ {x y : ℝ}, |x| <= 1 / 100 -> |y| <= 1 -> |x * y| <= 1 / 100 := fun {x y} hx hy => by
  rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
 have x1 := abs_le.1 (m ha hc)
 have x2 := abs_le.1 (m hb hs)
 have x3 := abs_le.1 (m hb hc)
 have x4 := abs_le.1 (m ha hs)
 have X : 98 / 100 <= a * c + b * s := by nlinarith
 have Y : |b * c - a * s| <= 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
 have x5 := abs_le.1 (m h2 Y)
 have x6 := abs_le.1 h1
 have e : (a * p1 + b * p2) * c - (a * p2 - b * p1) * s =
   (a * c + b * s) * p1 + p2 * (b * c - a * s) := by ring
 rw [e]
 nlinarith
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
lemma mA_smul_deriv {f : E2 -> ℝ} {g : E2 -> E3} {p : E2} (j : Fin 2)
  (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
  pderiv2 j (fun q => f q • g q) p = pdS j f p • g p + f p • pderiv2 j g p := by
 have h := (hf.hasFDerivAt.fun_smul hg.hasFDerivAt).fderiv
 unfold pderiv2 pdS
 rw [h]
 simp [add_comm]
lemma mA_add_deriv {f g : E2 -> E3} {p : E2} (j : Fin 2)
  (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
  pderiv2 j (fun q => f q + g q) p = pderiv2 j f p + pderiv2 j g p := by
 have h := (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv
 unfold pderiv2
 rw [h]
 simp
lemma mA_sub_deriv {f g : E2 -> E3} {p : E2} (j : Fin 2)
  (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
  pderiv2 j (fun q => f q - g q) p = pderiv2 j f p - pderiv2 j g p := by
 have h := (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv
 unfold pderiv2
 rw [h]
 simp
lemma mA_neg_deriv {f : E2 -> ℝ} {p : E2} (j : Fin 2) :
  pdS j (fun q => -f q) p = -pdS j f p := by
 unfold pdS
 rw [fderiv_fun_neg]
 simp
lemma mA_comp {f : E2 -> E3} {φ : E2 -> E2} {p : E2} (j : Fin 2)
  (hf : DifferentiableAt ℝ f (φ p)) (hφ : DifferentiableAt ℝ φ p) :
  pderiv2 j (fun q => f (φ q)) p =
   (fderiv ℝ φ p (EuclideanSpace.single j 1)) 0 • pderiv2 0 f (φ p) +
   (fderiv ℝ φ p (EuclideanSpace.single j 1)) 1 • pderiv2 1 f (φ p) := by
 have h := (hf.hasFDerivAt.comp p hφ.hasFDerivAt).fderiv
 change fderiv ℝ (f ∘ φ) p (EuclideanSpace.single j 1) = _
 rw [h]
 unfold pderiv2
 set w := fderiv ℝ φ p (EuclideanSpace.single j 1) with hw
 have hdec : w = w 0 • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
   w 1 • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  ext i
  fin_cases i <;> simp
 change fderiv ℝ f (φ p) w = _
 conv_lhs => rw [hdec]
 rw [map_add, map_smul, map_smul]
lemma mA_van {R : Set E2} (hR : IsOpen R) {f : E2 -> ℝ} (hf : ContDiffOn ℝ ∞ f R)
  (h0 : ∀ p ∈ R ∩ D2, f p = 0) (j : Fin 2) : ∀ p ∈ R ∩ D2, pdS j f p = 0 := by
 have hb : EqOn (pdS j f) (fun _ => 0) (R ∩ Metric.ball (0 : E2) 1) := by
  intro p hp
  exact pdS_of_const_on (hR.inter Metric.isOpen_ball)
   (fun x hx => h0 x ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩) hp j
 have hc : ContinuousOn (pdS j f) (R ∩ D2) :=
  (cdo_pdS hR hf j).continuousOn.mono inter_subset_left
 have hcl : R ∩ D2 ⊆ closure (R ∩ Metric.ball (0 : E2) 1) := by
  have h := hR.inter_closure (t := Metric.ball (0 : E2) 1)
  rwa [closure_ball (0 : E2) one_ne_zero] at h
 exact hb.of_subset_closure hc continuousOn_const
  (inter_subset_inter_right _ Metric.ball_subset_closedBall) hcl
lemma mA_phi {H : ℝ} {u ν v N : E2 -> E3} {T : E3 -> E2} {O : Set E3} {U : Set E2}
  (hK : Known H u ν T O) (hC : Comp H v N U) :
  IsOpen (Reg N O U) /\ ContDiffOn ℝ ∞ (fun p => T (N p)) (Reg N O U) /\
   MapsTo (fun p => T (N p)) (Reg N O U) (Metric.ball (0 : E2) (3 / 2)) := by
 refine ⟨hC.hN.continuousOn.isOpen_inter_preimage hC.hU hK.hO, ?_, fun p hp => hK.TV _ hp.2⟩
 exact hK.hT.comp (hC.hN.mono fun p hp => hp.1) fun p hp => hp.2
lemma mA_vsm {H : ℝ} {v N : E2 -> E3} {U : Set E2} (hC : Comp H v N U) :
  ContDiffOn ℝ ∞ (gE v) U /\ ContDiffOn ℝ ∞ (gF v) U /\ ContDiffOn ℝ ∞ (gG v) U /\
   ContDiffOn ℝ ∞ (gW v) U := by
 obtain ⟨h1, h2, h3, h4, -⟩ := geo_smooth hC.hU hC.hv hC.imm
 exact ⟨h1, h2, h3, h4⟩
lemma mA_pos {H : ℝ} {v N : E2 -> E3} {U : Set E2} (hC : Comp H v N U) {p : E2} (hp : p ∈ U) :
  0 < gE v p /\ 0 < gW v p := by
 have h := hC.imm p hp
 refine ⟨?_, Real.sqrt_pos.mpr h⟩
 have h1 : 0 <= gE v p := real_inner_self_nonneg
 have h2 : 0 <= gG v p := real_inner_self_nonneg
 rcases h1.lt_or_eq with h3 | h3
 ·exact h3
 ·rw [<- h3] at h
  nlinarith [sq_nonneg (gF v p)]
theorem A_smooth {H : ℝ} {u ν v N : E2 -> E3} {T : E3 -> E2} {O : Set E3} {U : Set E2}
  (hK : Known H u ν T O) (hC : Comp H v N U) :
  IsOpen (Reg N O U) /\ ContDiffOn ℝ ∞ (fun p => T (N p)) (Reg N O U) /\
   ContDiffOn ℝ ∞ (dif u v N T) (Reg N O U) /\ ∀ k, ContDiffOn ℝ ∞ (ww u v N T k) (Reg N O U) := by
 obtain ⟨ho, hφ, hm⟩ := mA_phi hK hC
 have hsub : Reg N O U ⊆ U := fun p hp => hp.1
 have hd : ContDiffOn ℝ ∞ (dif u v N T) (Reg N O U) := (hC.hv.mono hsub).sub (hK.hu.comp hφ hm)
 obtain ⟨hE, hF, -, hW⟩ := mA_vsm hC
 refine ⟨ho, hφ, hd, fun k => ?_⟩
 have h0 := cdo_co (cdo_p2 ho hd 0) k
 have h1 := cdo_co (cdo_p2 ho hd 1) k
 exact contDiffOn_mk (((hF.mono hsub).neg.mul h0).add ((hE.mono hsub).mul h1))
  ((hW.mono hsub).mul h0)
theorem A_zero {H : ℝ} {u ν v N : E2 -> E3} {T : E3 -> E2} {O : Set E3} {U : Set E2}
  (hK : Known H u ν T O) (hC : Comp H v N U) {p : E2} (hp : p ∈ Reg N O U)
  (h : ∀ k, ww u v N T k p = 0) :
  pderiv2 0 (dif u v N T) p = 0 /\ pderiv2 1 (dif u v N T) p = 0 := by
 obtain ⟨hE, hW⟩ := mA_pos hC hp.1
 have h0 : ∀ k, pderiv2 0 (dif u v N T) p k = 0 := fun k => by
  have := congrArg Complex.im (h k)
  simpa [ww, hW.ne'] using this
 have h1 : ∀ k, pderiv2 1 (dif u v N T) p k = 0 := fun k => by
  have := congrArg Complex.re (h k)
  simpa [ww, h0 k, hE.ne'] using this
 exact ⟨by ext k; simpa using h0 k, by ext k; simpa using h1 k⟩
theorem A_coef {H : ℝ} {v N : E2 -> E3} {U : Set E2} (hC : Comp H v N U) :
  ContDiffOn ℝ ∞ (cA v) U /\ ContDiffOn ℝ ∞ (cB v) U /\ ∀ p ∈ U, 0 < jac (cA v) (cB v) p := by
 obtain ⟨hE, hF, -, hW⟩ := mA_vsm hC
 refine ⟨contDiffOn_mk hF.neg hW.neg, contDiffOn_mk hE contDiffOn_const, fun p hp => ?_⟩
 obtain ⟨h1, h2⟩ := mA_pos hC hp
 have : jac (cA v) (cB v) p = gW v p * gE v p := by simp [jac, cA, cB]
 rw [this]
 positivity
lemma mA_span {u0 u1 n x : E3} {g : ℝ} (hg : 0 < g) (h00 : inner ℝ u0 u0 = g)
  (h01 : inner ℝ u0 u1 = (0 : ℝ)) (h11 : inner ℝ u1 u1 = g) (hc : cross3 u0 u1 = g • n)
  (hx : inner ℝ x n = (0 : ℝ)) :
  x = (inner ℝ x u0 / g) • u0 + (inner ℝ x u1 / g) • u1 := by
 refine ext_inner_right ℝ fun y => ?_
 have h := gram_id u0 u1 x y
 rw [h00, h01, h11, hc, inner_smul_right, hx] at h
 rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
 field_simp
 have h2 : g * (g * inner ℝ x y) =
   g * (inner ℝ x u0 * inner ℝ u0 y + inner ℝ x u1 * inner ℝ u1 y) := by
  linear_combination h
 have h3 := mul_left_cancel₀ hg.ne' h2
 linear_combination h3
lemma mA_cross_comb (a b : E3) (r s t w : ℝ) :
  cross3 (r • a + s • b) (t • a + w • b) = (r * w - s * t) • cross3 a b := by
 ext i
 fin_cases i
 ·change cross3 (r • a + s • b) (t • a + w • b) 0 = (r * w - s * t) * cross3 a b 0
  simp only [c3_a0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
 ·change cross3 (r • a + s • b) (t • a + w • b) 1 = (r * w - s * t) * cross3 a b 1
  simp only [c3_a1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
 ·change cross3 (r • a + s • b) (t • a + w • b) 2 = (r * w - s * t) * cross3 a b 2
  simp only [c3_a2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
lemma mA_cramer (a b c x : E3) :
  inner ℝ (cross3 a b) c • x = inner ℝ x a • cross3 b c + inner ℝ x b • cross3 c a +
   inner ℝ x c • cross3 a b := by
 ext i
 fin_cases i
 ·change inner ℝ (cross3 a b) c * x 0 = inner ℝ x a * cross3 b c 0 + inner ℝ x b * cross3 c a 0 +
   inner ℝ x c * cross3 a b 0
  simp only [in3_eq, c3_a0, c3_a1, c3_a2]
  ring
 ·change inner ℝ (cross3 a b) c * x 1 = inner ℝ x a * cross3 b c 1 + inner ℝ x b * cross3 c a 1 +
   inner ℝ x c * cross3 a b 1
  simp only [in3_eq, c3_a0, c3_a1, c3_a2]
  ring
 ·change inner ℝ (cross3 a b) c * x 2 = inner ℝ x a * cross3 b c 2 + inner ℝ x b * cross3 c a 2 +
   inner ℝ x c * cross3 a b 2
  simp only [in3_eq, c3_a0, c3_a1, c3_a2]
  ring
lemma mA_real {a0 b0 a1 b1 c0 d0 c1 d1 l m k g H E F G W p00 p01 p10 p11 : ℝ}
  (hE : E = g * (a0 ^ 2 + b0 ^ 2)) (hF : F = g * (a0 * a1 + b0 * b1))
  (hG : G = g * (a1 ^ 2 + b1 ^ 2)) (hW : W ^ 2 = E * G - F ^ 2) (htr : l + k = -2 * H * g)
  (h00 : p00 = a0 * l + b0 * m) (h01 : p01 = a0 * m + b0 * k)
  (h10 : p10 = a1 * l + b1 * m) (h11 : p11 = a1 * m + b1 * k)
  (hsym : c1 * p00 + d1 * p01 = c0 * p10 + d0 * p11)
  (hcurv : E * (c1 * p10 + d1 * p11) - F * ((c1 * p00 + d1 * p01) + (c0 * p10 + d0 * p11)) +
   G * (c0 * p00 + d0 * p01) = -2 * H * (E * G - F ^ 2)) :
  (-F * p00 + E * p10) * (-F * (a0 - c0) + E * (a1 - c1)) +
   (-F * p01 + E * p11) * (-F * (b0 - d0) + E * (b1 - d1)) +
   W * p00 * (W * (a0 - c0)) + W * p01 * (W * (b0 - d0)) = 0 /\
  (-F * p00 + E * p10) * (W * (a0 - c0)) + (-F * p01 + E * p11) * (W * (b0 - d0)) -
   W * p00 * (-F * (a0 - c0) + E * (a1 - c1)) -
   W * p01 * (-F * (b0 - d0) + E * (b1 - d1)) = 0 := by
 have hq : E * (a1 * p10 + b1 * p11) - F * ((a1 * p00 + b1 * p01) + (a0 * p10 + b0 * p11)) +
   G * (a0 * p00 + b0 * p01) = -2 * H * (E * G - F ^ 2) := by
  have h1 : E * (a1 * p10 + b1 * p11) - F * ((a1 * p00 + b1 * p01) + (a0 * p10 + b0 * p11)) +
    G * (a0 * p00 + b0 * p01) = g * (a0 * b1 - a1 * b0) ^ 2 * (l + k) := by
   subst hE hF hG h00 h01 h10 h11
   ring
  have h2 : E * G - F ^ 2 = g ^ 2 * (a0 * b1 - a1 * b0) ^ 2 := by
   subst hE hF hG
   ring
  rw [h1, h2, htr]
  ring
 have hs : a1 * p00 + b1 * p01 = a0 * p10 + b0 * p11 := by
  subst h00 h01 h10 h11
  ring
 constructor
 ·linear_combination E * hq - E * hcurv + (p00 * (a0 - c0) + p01 * (b0 - d0)) * hW
 ·linear_combination W * E * hsym - W * E * hs
lemma mA_alg {u0 u1 n0 n1 n v0 v1 y0 y1 N0 N1 : E3} {g H E F G W c0 d0 c1 d1 : ℝ}
  (hg : 0 < g) (h00 : inner ℝ u0 u0 = g) (h01 : inner ℝ u0 u1 = (0 : ℝ))
  (h11 : inner ℝ u1 u1 = g) (hc : cross3 u0 u1 = g • n) (hn : inner ℝ n n = (1 : ℝ))
  (hn0 : inner ℝ n0 n = (0 : ℝ)) (hn1 : inner ℝ n1 n = (0 : ℝ))
  (hgs : cross3 n0 n1 ≠ 0)
  (hs : (inner ℝ n0 u1 : ℝ) = inner ℝ n1 u0)
  (htr : (inner ℝ u0 n0 : ℝ) + inner ℝ u1 n1 = -2 * H * g)
  (hu0 : inner ℝ u0 n = (0 : ℝ)) (hu1 : inner ℝ u1 n = (0 : ℝ))
  (hv0 : inner ℝ v0 n = (0 : ℝ)) (hv1 : inner ℝ v1 n = (0 : ℝ))
  (hE : E = inner ℝ v0 v0) (hF : F = inner ℝ v0 v1) (hG : G = inner ℝ v1 v1)
  (hE0 : 0 < E) (hW0 : 0 < W) (hW : W ^ 2 = E * G - F ^ 2)
  (hy0 : y0 = v0 - (c0 • u0 + d0 • u1)) (hy1 : y1 = v1 - (c1 • u0 + d1 • u1))
  (hN0 : N0 = c0 • n0 + d0 • n1) (hN1 : N1 = c1 • n0 + d1 • n1)
  (hsym : (inner ℝ v0 N1 : ℝ) = inner ℝ v1 N0)
  (hcurv : E * inner ℝ v1 N1 - F * (inner ℝ v0 N1 + inner ℝ v1 N0) + G * inner ℝ v0 N0 =
   -2 * H * (E * G - F ^ 2)) {a b X Y M1 M2 : E3}
  (ha : a = -F • v0 + E • v1) (hb : b = W • v0)
  (hX : X = -F • y0 + E • y1) (hY : Y = W • y0)
  (hM1 : M1 = (inner ℝ n0 a : ℝ) • u0 + (inner ℝ n1 a : ℝ) • u1)
  (hM2 : M2 = (inner ℝ n0 b : ℝ) • u0 + (inner ℝ n1 b : ℝ) • u1) :
  (inner ℝ X n = (0 : ℝ) /\ inner ℝ Y n = (0 : ℝ)) /\
  (inner ℝ X M1 + inner ℝ Y M2 = (0 : ℝ) /\ inner ℝ Y M1 - inner ℝ X M2 = (0 : ℝ)) /\
  inner ℝ (cross3 M1 M2) n ≠ (0 : ℝ) := by
 have h10 : inner ℝ u1 u0 = (0 : ℝ) := by rw [real_inner_comm]; exact h01
 obtain ⟨a0, b0, e0'⟩ : ∃ a0 b0 : ℝ, v0 = a0 • u0 + b0 • u1 := ⟨_, _, mA_span hg h00 h01 h11 hc hv0⟩
 obtain ⟨a1, b1, e1'⟩ : ∃ a1 b1 : ℝ, v1 = a1 • u0 + b1 • u1 := ⟨_, _, mA_span hg h00 h01 h11 hc hv1⟩
 have en0 := mA_span hg h00 h01 h11 hc hn0
 have en1 := mA_span hg h00 h01 h11 hc hn1
 obtain ⟨l, hl⟩ : ∃ l : ℝ, l = inner ℝ n0 u0 := ⟨_, rfl⟩
 obtain ⟨m, hm⟩ : ∃ m : ℝ, m = inner ℝ n0 u1 := ⟨_, rfl⟩
 obtain ⟨k, hk⟩ : ∃ k : ℝ, k = inner ℝ n1 u1 := ⟨_, rfl⟩
 have hm' : (inner ℝ n1 u0 : ℝ) = m := by rw [hm, hs]
 have p00 : (inner ℝ n0 v0 : ℝ) = a0 * l + b0 * m := by
  rw [e0', inner_add_right, inner_smul_right, inner_smul_right, hl, hm]
 have p01 : (inner ℝ n1 v0 : ℝ) = a0 * m + b0 * k := by
  rw [e0', inner_add_right, inner_smul_right, inner_smul_right, hm', hk]
 have p10 : (inner ℝ n0 v1 : ℝ) = a1 * l + b1 * m := by
  rw [e1', inner_add_right, inner_smul_right, inner_smul_right, hl, hm]
 have p11 : (inner ℝ n1 v1 : ℝ) = a1 * m + b1 * k := by
  rw [e1', inner_add_right, inner_smul_right, inner_smul_right, hm', hk]
 have hE' : E = g * (a0 ^ 2 + b0 ^ 2) := by
  rw [hE, e0']
  simp only [inner_add_right, inner_add_left, inner_smul_right, real_inner_smul_left, h00, h01,
   h10, h11]
  ring
 have hF' : F = g * (a0 * a1 + b0 * b1) := by
  rw [hF, e0', e1']
  simp only [inner_add_right, inner_add_left, inner_smul_right, real_inner_smul_left, h00, h01,
   h10, h11]
  ring
 have hG' : G = g * (a1 ^ 2 + b1 ^ 2) := by
  rw [hG, e1']
  simp only [inner_add_right, inner_add_left, inner_smul_right, real_inner_smul_left, h00, h01,
   h10, h11]
  ring
 have htr' : l + k = -2 * H * g := by
  rw [<- htr, hl, hk, real_inner_comm u0 n0, real_inner_comm u1 n1]
 have vN : ∀ w : E3, ∀ c d : ℝ, (inner ℝ w (c • n0 + d • n1) : ℝ) =
   c * inner ℝ n0 w + d * inner ℝ n1 w := by
  intro w c d
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm n0 w,
   real_inner_comm n1 w]
 rw [hN0, hN1, vN, vN] at hsym
 rw [hN0, hN1, vN, vN, vN, vN] at hcurv
 obtain ⟨r1, r2⟩ := mA_real hE' hF' hG' hW htr' p00 p01 p10 p11 hsym hcurv
 have hyn : ∀ (w w' : E3) (c d : ℝ), inner ℝ w n = (0 : ℝ) -> w' = w - (c • u0 + d • u1) ->
   inner ℝ w' n = (0 : ℝ) := by
  intro w w' c d h h'
  rw [h', inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h, hu0, hu1]
  ring
 have hy0n := hyn v0 y0 c0 d0 hv0 hy0
 have hy1n := hyn v1 y1 c1 d1 hv1 hy1
 have z00 : (inner ℝ y0 u0 : ℝ) = g * (a0 - c0) := by
  rw [hy0, e0']
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h00, h10]
  ring
 have z01 : (inner ℝ y0 u1 : ℝ) = g * (b0 - d0) := by
  rw [hy0, e0']
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h01, h11]
  ring
 have z10 : (inner ℝ y1 u0 : ℝ) = g * (a1 - c1) := by
  rw [hy1, e1']
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h00, h10]
  ring
 have z11 : (inner ℝ y1 u1 : ℝ) = g * (b1 - d1) := by
  rw [hy1, e1']
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h01, h11]
  ring
 have na0 : (inner ℝ n0 a : ℝ) = -F * inner ℝ n0 v0 + E * inner ℝ n0 v1 := by
  rw [ha, inner_add_right, inner_smul_right, inner_smul_right]
 have na1 : (inner ℝ n1 a : ℝ) = -F * inner ℝ n1 v0 + E * inner ℝ n1 v1 := by
  rw [ha, inner_add_right, inner_smul_right, inner_smul_right]
 have nb0 : (inner ℝ n0 b : ℝ) = W * inner ℝ n0 v0 := by rw [hb, inner_smul_right]
 have nb1 : (inner ℝ n1 b : ℝ) = W * inner ℝ n1 v0 := by rw [hb, inner_smul_right]
 have X0 : (inner ℝ X u0 : ℝ) = g * (-F * (a0 - c0) + E * (a1 - c1)) := by
  rw [hX, inner_add_left, real_inner_smul_left, real_inner_smul_left, z00, z10]; ring
 have X1 : (inner ℝ X u1 : ℝ) = g * (-F * (b0 - d0) + E * (b1 - d1)) := by
  rw [hX, inner_add_left, real_inner_smul_left, real_inner_smul_left, z01, z11]; ring
 have Y0 : (inner ℝ Y u0 : ℝ) = g * (W * (a0 - c0)) := by
  rw [hY, real_inner_smul_left, z00]; ring
 have Y1 : (inner ℝ Y u1 : ℝ) = g * (W * (b0 - d0)) := by
  rw [hY, real_inner_smul_left, z01]; ring
 refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
 ·rw [hX, inner_add_left, real_inner_smul_left, real_inner_smul_left, hy0n, hy1n]; ring
 ·rw [hY, real_inner_smul_left, hy0n]; ring
 ·rw [hM1, hM2]
  simp only [inner_add_right, inner_smul_right, X0, X1, Y0, Y1, na0, na1, nb0, nb1]
  linear_combination g * r1
 ·rw [hM1, hM2]
  simp only [inner_add_right, inner_smul_right, X0, X1, Y0, Y1, na0, na1, nb0, nb1]
  linear_combination g * r2
 ·have hdet : l * k - m * m ≠ 0 := by
   intro h0
   apply hgs
   rw [en0, en1, mA_cross_comb, <- hl, <- hm, hm', <- hk]
   have : l / g * (k / g) - m / g * (m / g) = (l * k - m * m) / g ^ 2 := by
    field_simp
   rw [this, h0, zero_div, zero_smul]
  have hW2 : W ^ 2 = g ^ 2 * (a0 * b1 - a1 * b0) ^ 2 := by
   rw [hW, hE', hF', hG']; ring
  have hD : a0 * b1 - a1 * b0 ≠ 0 := by
   intro h0
   rw [h0] at hW2
   have : 0 < W ^ 2 := by positivity
   rw [hW2] at this
   simp at this
  rw [hM1, hM2, mA_cross_comb, hc, real_inner_smul_left, real_inner_smul_left, hn, na0, na1, nb0,
   nb1, p00, p01, p10, p11]
  have : ((-F * (a0 * l + b0 * m) + E * (a1 * l + b1 * m)) * (W * (a0 * m + b0 * k)) -
    (-F * (a0 * m + b0 * k) + E * (a1 * m + b1 * k)) * (W * (a0 * l + b0 * m))) * (g * 1) =
    -(W * E * g * (a0 * b1 - a1 * b0) * (l * k - m * m)) := by ring
  rw [this]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by positivity) hD) hdet)
noncomputable def mA_a (v : E2 -> E3) (p : E2) : E3 :=
 -gF v p • pderiv2 0 v p + gE v p • pderiv2 1 v p
noncomputable def mA_b (v : E2 -> E3) (p : E2) : E3 := gW v p • pderiv2 0 v p
noncomputable def mA_X (v y : E2 -> E3) (p : E2) : E3 :=
 -gF v p • pderiv2 0 y p + gE v p • pderiv2 1 y p
noncomputable def mA_Y (v y : E2 -> E3) (p : E2) : E3 := gW v p • pderiv2 0 y p
noncomputable def mA_M (u ν N : E2 -> E3) (T : E3 -> E2) (c : E2 -> E3) (p : E2) : E3 :=
 (inner ℝ (pderiv2 0 ν (T (N p))) (c p) : ℝ) • pderiv2 0 u (T (N p)) +
  (inner ℝ (pderiv2 1 ν (T (N p))) (c p) : ℝ) • pderiv2 1 u (T (N p))
lemma mA_diff {S : Set E2} (hS : IsOpen S) {f : E2 -> E3} (hf : ContDiffOn ℝ ∞ f S) {p : E2}
  (hp : p ∈ S) : DifferentiableAt ℝ f p :=
 (hf.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hp)
lemma mA_diffS {S : Set E2} (hS : IsOpen S) {f : E2 -> ℝ} (hf : ContDiffOn ℝ ∞ f S) {p : E2}
  (hp : p ∈ S) : DifferentiableAt ℝ f p :=
 (hf.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hp)
lemma mA_cross_perp (a b : E3) : inner ℝ a (cross3 a b) = (0 : ℝ) /\
  inner ℝ b (cross3 a b) = (0 : ℝ) := by
 simp only [in3_eq, c3_a0, c3_a1, c3_a2]
 constructor <;> ring
lemma mA_ibp {S : Set E2} (hS : IsOpen S) {f g : E2 -> E3} (hf : ContDiffOn ℝ ∞ f S)
  (hg : ContDiffOn ℝ ∞ g S) {c : ℝ} (h : ∀ p ∈ S, inner ℝ (f p) (g p) = c) {p : E2} (hp : p ∈ S)
  (j : Fin 2) : inner ℝ (pderiv2 j f p) (g p) + inner ℝ (f p) (pderiv2 j g p) = (0 : ℝ) := by
 rw [<- pdS_inner j (mA_diff hS hf hp) (mA_diff hS hg hp)]
 exact pdS_of_const_on hS h hp j
lemma mA_known {H : ℝ} {u ν : E2 -> E3} {T : E3 -> E2} {O : Set E3} (hK : Known H u ν T O)
  {z : E2} (hz : z ∈ Metric.ball (0 : E2) (3 / 2)) :
  (inner ℝ (pderiv2 0 u z) (ν z) = (0 : ℝ) /\ inner ℝ (pderiv2 1 u z) (ν z) = (0 : ℝ)) /\
  (inner ℝ (pderiv2 0 ν z) (ν z) = (0 : ℝ) /\ inner ℝ (pderiv2 1 ν z) (ν z) = (0 : ℝ)) /\
  inner ℝ (ν z) (ν z) = (1 : ℝ) /\
  (inner ℝ (pderiv2 0 ν z) (pderiv2 1 u z) : ℝ) = inner ℝ (pderiv2 1 ν z) (pderiv2 0 u z) := by
 have ho : IsOpen (Metric.ball (0 : E2) (3 / 2)) := Metric.isOpen_ball
 have hu : ∀ z ∈ Metric.ball (0 : E2) (3 / 2),
   inner ℝ (pderiv2 0 u z) (ν z) = (0 : ℝ) /\ inner ℝ (pderiv2 1 u z) (ν z) = (0 : ℝ) := by
  intro z hz
  obtain ⟨h0, h1⟩ := mA_cross_perp (pderiv2 0 u z) (pderiv2 1 u z)
  rw [hK.cross z hz, inner_smul_right] at h0 h1
  exact ⟨(mul_eq_zero.mp h0).resolve_left (hK.pos z hz).ne',
   (mul_eq_zero.mp h1).resolve_left (hK.pos z hz).ne'⟩
 have hn : ∀ z ∈ Metric.ball (0 : E2) (3 / 2), inner ℝ (ν z) (ν z) = (1 : ℝ) := by
  intro z hz
  rw [real_inner_self_eq_norm_sq, hK.unit z hz, one_pow]
 have hnj : ∀ j, inner ℝ (pderiv2 j ν z) (ν z) = (0 : ℝ) := by
  intro j
  have h := mA_ibp ho hK.hν hK.hν hn hz j
  rw [real_inner_comm (pderiv2 j ν z) (ν z)] at h
  linarith
 refine ⟨hu z hz, ⟨hnj 0, hnj 1⟩, hn z hz, ?_⟩
 have h01 := mA_ibp ho (cdo_p2 ho hK.hu 0) hK.hν (fun z hz => (hu z hz).1) hz 1
 have h10 := mA_ibp ho (cdo_p2 ho hK.hu 1) hK.hν (fun z hz => (hu z hz).2) hz 0
 rw [p2_symm ho hK.hu hz] at h01
 rw [real_inner_comm (pderiv2 1 u z) (pderiv2 0 ν z), real_inner_comm (pderiv2 0 u z)]
 linarith
lemma mA_chain {H : ℝ} {u ν v N : E2 -> E3} {T : E3 -> E2} {O : Set E3} {U : Set E2}
  (hK : Known H u ν T O) (hC : Comp H v N U) {p : E2} (hp : p ∈ Reg N O U) (j : Fin 2) :
  ∃ c d : ℝ, pderiv2 j (dif u v N T) p = pderiv2 j v p -
    (c • pderiv2 0 u (T (N p)) + d • pderiv2 1 u (T (N p))) /\
   pderiv2 j N p = c • pderiv2 0 ν (T (N p)) + d • pderiv2 1 ν (T (N p)) := by
 obtain ⟨ho, hφ, hm⟩ := mA_phi hK hC
 have hdφ : DifferentiableAt ℝ (fun p => T (N p)) p :=
  (hφ.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hp)
 have hz := hm hp
 have hdu : DifferentiableAt ℝ u (T (N p)) := mA_diff Metric.isOpen_ball hK.hu hz
 have hdν : DifferentiableAt ℝ ν (T (N p)) := mA_diff Metric.isOpen_ball hK.hν hz
 refine ⟨(fderiv ℝ (fun p => T (N p)) p (EuclideanSpace.single j 1)) 0,
  (fderiv ℝ (fun p => T (N p)) p (EuclideanSpace.single j 1)) 1, ?_, ?_⟩
 ·have h1 := mA_sub_deriv j (mA_diff hC.hU hC.hv hp.1)
   (show DifferentiableAt ℝ (fun q => u (T (N q))) p from hdu.comp p hdφ)
  refine h1.trans ?_
  rw [mA_comp (φ := fun p => T (N p)) j hdu hdφ]
 ·have hev : N =ᶠ[𝓝 p] fun q => ν (T (N q)) := by
   filter_upwards [ho.mem_nhds hp] with q hq
   exact (hK.νT _ hq.2 (hC.unit q hq.1)).symm
  rw [<- mA_comp (φ := fun p => T (N p)) j hdν hdφ]
  unfold pderiv2
  rw [hev.fderiv_eq]
lemma mA_constraints {H : ℝ} {u ν v N : E2 -> E3} {T : E3 -> E2} {O : Set E3} {U : Set E2}
  (hK : Known H u ν T O) (hC : Comp H v N U) {p : E2} (hp : p ∈ Reg N O U) (hpD : p ∈ D2) :
  (inner ℝ (mA_X v (dif u v N T) p) (N p) = (0 : ℝ) /\
   inner ℝ (mA_Y v (dif u v N T) p) (N p) = (0 : ℝ)) /\
  (inner ℝ (mA_X v (dif u v N T) p) (mA_M u ν N T (mA_a v) p) +
   inner ℝ (mA_Y v (dif u v N T) p) (mA_M u ν N T (mA_b v) p) = (0 : ℝ) /\
   inner ℝ (mA_Y v (dif u v N T) p) (mA_M u ν N T (mA_a v) p) -
   inner ℝ (mA_X v (dif u v N T) p) (mA_M u ν N T (mA_b v) p) = (0 : ℝ)) /\
  inner ℝ (cross3 (mA_M u ν N T (mA_a v) p) (mA_M u ν N T (mA_b v) p)) (N p) ≠ (0 : ℝ) := by
 obtain ⟨-, -, hm⟩ := mA_phi hK hC
 have hz := hm hp
 have hνN : ν (T (N p)) = N p := hK.νT _ hp.2 (hC.unit p hp.1)
 obtain ⟨⟨hu0, hu1⟩, ⟨hn0, hn1⟩, hn, hs⟩ := mA_known hK hz
 obtain ⟨c0, d0, hy0, hN0⟩ := mA_chain hK hC hp 0
 obtain ⟨c1, d1, hy1, hN1⟩ := mA_chain hK hC hp 1
 obtain ⟨hE0, hW0⟩ := mA_pos hC hp.1
 have hcr := hK.cross _ hz
 simp only [hνN] at hcr hu0 hu1 hn0 hn1 hn
 have h01 := mA_ibp hC.hU (cdo_p2 hC.hU hC.hv 0) hC.hN hC.orth0 hp.1 1
 have h10 := mA_ibp hC.hU (cdo_p2 hC.hU hC.hv 1) hC.hN hC.orth1 hp.1 0
 rw [p2_symm hC.hU hC.hv hp.1] at h01
 have hsym : (inner ℝ (pderiv2 0 v p) (pderiv2 1 N p) : ℝ) =
   inner ℝ (pderiv2 1 v p) (pderiv2 0 N p) := by linarith
 exact mA_alg (hK.pos _ hz) rfl (hK.conf0 _ hz) (hK.conf1 _ hz) hcr hn hn0 hn1 (hK.gauss _ hz) hs
  (hK.trace _ hz) hu0 hu1 (hC.orth0 p hp.1) (hC.orth1 p hp.1) rfl rfl rfl hE0 hW0
  (Real.sq_sqrt (hC.imm p hp.1).le) hy0 hy1 hN0 hN1 hsym (hC.curv p hpD) rfl rfl rfl rfl rfl rfl
lemma mA_zero_of {a b c x : E3} (hD : inner ℝ (cross3 a b) c ≠ (0 : ℝ))
  (ha : inner ℝ x a = (0 : ℝ)) (hb : inner ℝ x b = (0 : ℝ)) (hc : inner ℝ x c = (0 : ℝ)) :
  x = 0 := by
 have h := mA_cramer a b c x
 rw [ha, hb, hc, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at h
 exact (smul_eq_zero.mp h).resolve_left hD
theorem A_boundary {H : ℝ} {u ν v N : E2 -> E3} {T : E3 -> E2} {O : Set E3} {U : Set E2}
  (hK : Known H u ν T O) (hC : Comp H v N U) {p : E2} (hp : p ∈ Reg N O U) (hpD : p ∈ D2)
  {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0)
  (h : a • pderiv2 0 (dif u v N T) p + b • pderiv2 1 (dif u v N T) p = 0) :
  ∀ k, ww u v N T k p = 0 := by
 obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hD⟩ := mA_constraints hK hC hp hpD
 obtain ⟨hE, hW⟩ := mA_pos hC hp.1
 have key : pderiv2 0 (dif u v N T) p = 0 /\ pderiv2 1 (dif u v N T) p = 0 := by
  simp only [mA_X, mA_Y] at h1 h2 h3 h4
  set y0 := pderiv2 0 (dif u v N T) p
  set y1 := pderiv2 1 (dif u v N T) p
  set M1 := mA_M u ν N T (mA_a v) p
  set M2 := mA_M u ν N T (mA_b v) p
  simp only [inner_add_left, real_inner_smul_left] at h1 h2 h3 h4
  have hy0N : inner ℝ y0 (N p) = (0 : ℝ) := (mul_eq_zero.mp h2).resolve_left hW.ne'
  have hy1N : inner ℝ y1 (N p) = (0 : ℝ) := by
   rw [hy0N, mul_zero, zero_add] at h1
   exact (mul_eq_zero.mp h1).resolve_left hE.ne'
  have hq : ∀ w : E3, a * inner ℝ y0 w + b * inner ℝ y1 w = (0 : ℝ) := by
   intro w
   rw [<- real_inner_smul_left, <- real_inner_smul_left, <- inner_add_left, h, inner_zero_left]
  by_cases hb : b = 0
  ·have ha : a ≠ 0 := by
    rintro rfl
    simp [hb] at hab
   have hy0 : y0 = 0 := by
    rw [hb, zero_smul, add_zero] at h
    exact (smul_eq_zero.mp h).resolve_left ha
   rw [hy0] at h3 h4
   simp only [inner_zero_left, mul_zero, zero_add, add_zero, zero_sub, neg_eq_zero] at h3 h4
   exact ⟨hy0, mA_zero_of hD ((mul_eq_zero.mp h3).resolve_left hE.ne')
    ((mul_eq_zero.mp h4).resolve_left hE.ne') hy1N⟩
  ·have q1 := hq M1
   have q2 := hq M2
   set r := gF v p * b + gE v p * a
   have hpos : r ^ 2 + (b * gW v p) ^ 2 ≠ 0 := by positivity
   have s1 : r * inner ℝ y0 M1 - b * gW v p * inner ℝ y0 M2 = 0 := by
    linear_combination gE v p * q1 - b * h3
   have s2 : r * inner ℝ y0 M2 + b * gW v p * inner ℝ y0 M1 = 0 := by
    linear_combination gE v p * q2 + b * h4
   have t1 : (r ^ 2 + (b * gW v p) ^ 2) * inner ℝ y0 M1 = 0 := by
    linear_combination r * s1 + b * gW v p * s2
   have t2 : (r ^ 2 + (b * gW v p) ^ 2) * inner ℝ y0 M2 = 0 := by
    linear_combination r * s2 - b * gW v p * s1
   have hy0 : y0 = 0 := mA_zero_of hD ((mul_eq_zero.mp t1).resolve_left hpos)
    ((mul_eq_zero.mp t2).resolve_left hpos) hy0N
   rw [hy0, smul_zero, zero_add] at h
   exact ⟨hy0, (smul_eq_zero.mp h).resolve_left hb⟩
 intro k
 simp only [ww, key.1, key.2, PiLp.zero_apply, mul_zero, add_zero]
 rfl
def mA_LB {V : Type*} [NormedAddCommGroup V] (S : Set E2) (X Y : E2 -> E3) (f : E2 -> V) : Prop :=
 ∃ K : E2 -> ℝ, ContinuousOn K S /\ ∀ p ∈ S, ‖f p‖ <= K p * (‖X p‖ + ‖Y p‖)
section mA_LBsec
variable {S : Set E2} {X Y : E2 -> E3}
lemma mA_LB_X : mA_LB S X Y X :=
 ⟨fun _ => 1, continuousOn_const, fun p _ => by rw [one_mul]; linarith [norm_nonneg (Y p)]⟩
lemma mA_LB_Y : mA_LB S X Y Y :=
 ⟨fun _ => 1, continuousOn_const, fun p _ => by rw [one_mul]; linarith [norm_nonneg (X p)]⟩
lemma mA_LB_congr {V : Type*} [NormedAddCommGroup V] {f g : E2 -> V} (hf : mA_LB S X Y f)
  (h : ∀ p ∈ S, g p = f p) : mA_LB S X Y g := by
 obtain ⟨K, hK, hb⟩ := hf
 exact ⟨K, hK, fun p hp => by rw [h p hp]; exact hb p hp⟩
lemma mA_LB_add {V : Type*} [NormedAddCommGroup V] {f g : E2 -> V} (hf : mA_LB S X Y f)
  (hg : mA_LB S X Y g) : mA_LB S X Y (fun p => f p + g p) := by
 obtain ⟨K, hK, hb⟩ := hf
 obtain ⟨L, hL, hc⟩ := hg
 refine ⟨fun p => K p + L p, hK.add hL, fun p hp => ?_⟩
 calc ‖f p + g p‖ <= ‖f p‖ + ‖g p‖ := norm_add_le _ _
  _ <= K p * (‖X p‖ + ‖Y p‖) + L p * (‖X p‖ + ‖Y p‖) := add_le_add (hb p hp) (hc p hp)
  _ = (K p + L p) * (‖X p‖ + ‖Y p‖) := by ring
lemma mA_LB_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : E2 -> ℝ} {f : E2 -> V}
  (hc : ContinuousOn c S) (hf : mA_LB S X Y f) : mA_LB S X Y (fun p => c p • f p) := by
 obtain ⟨K, hK, hb⟩ := hf
 refine ⟨fun p => ‖c p‖ * K p, hc.norm.mul hK, fun p hp => ?_⟩
 rw [norm_smul, mul_assoc]
 exact mul_le_mul_of_nonneg_left (hb p hp) (norm_nonneg _)
lemma mA_LB_mul {c f : E2 -> ℝ} (hc : ContinuousOn c S) (hf : mA_LB S X Y f) :
  mA_LB S X Y (fun p => c p * f p) := mA_LB_smul hc hf
lemma mA_LB_inner {f g : E2 -> E3} (hf : mA_LB S X Y f) (hg : ContinuousOn g S) :
  mA_LB S X Y (fun p => (inner ℝ (f p) (g p) : ℝ)) := by
 obtain ⟨K, hK, hb⟩ := hf
 refine ⟨fun p => ‖g p‖ * K p, hg.norm.mul hK, fun p hp => ?_⟩
 calc ‖(inner ℝ (f p) (g p) : ℝ)‖ <= ‖f p‖ * ‖g p‖ := norm_inner_le_norm _ _
  _ = ‖g p‖ * ‖f p‖ := mul_comm _ _
  _ <= ‖g p‖ * (K p * (‖X p‖ + ‖Y p‖)) := mul_le_mul_of_nonneg_left (hb p hp) (norm_nonneg _)
  _ = ‖g p‖ * K p * (‖X p‖ + ‖Y p‖) := by ring
lemma mA_LB_vec {f : E2 -> ℝ} {g : E2 -> E3} (hf : mA_LB S X Y f) (hg : ContinuousOn g S) :
  mA_LB S X Y (fun p => f p • g p) := by
 obtain ⟨K, hK, hb⟩ := hf
 refine ⟨fun p => ‖g p‖ * K p, hg.norm.mul hK, fun p hp => ?_⟩
 rw [norm_smul, mul_comm, mul_assoc]
 exact mul_le_mul_of_nonneg_left (hb p hp) (norm_nonneg _)
end mA_LBsec
lemma mA_opP {v X Y : E2 -> E3} {p : E2} (k : Fin 3) (hX : DifferentiableAt ℝ X p)
  (hY : DifferentiableAt ℝ Y p) :
  opP (cA v) (cB v) (fun q => (⟨X q k, Y q k⟩ : ℂ)) p =
   ⟨(-gF v p • pderiv2 0 X p + gW v p • pderiv2 0 Y p + gE v p • pderiv2 1 X p) k,
    (-gW v p • pderiv2 0 X p + -gF v p • pderiv2 0 Y p + gE v p • pderiv2 1 Y p) k⟩ := by
 have hXk : DifferentiableAt ℝ (fun q => X q k) p :=
  ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp p hX.hasFDerivAt).differentiableAt
 have hYk : DifferentiableAt ℝ (fun q => Y q k) p :=
  ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp p hY.hasFDerivAt).differentiableAt
 have hd : DifferentiableAt ℝ (fun q => (⟨X q k, Y q k⟩ : ℂ)) p := by
  have h : (fun q => (⟨X q k, Y q k⟩ : ℂ)) = fun q => (X q k : ℂ) + (Y q k : ℂ) * Complex.I :=
   funext fun q => Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.ofRealCLM.differentiableAt.comp p hXk).add
   ((Complex.ofRealCLM.differentiableAt.comp p hYk).mul_const _)
 unfold opP pdC
 rw [fderiv_mk 0 hd, fderiv_mk 1 hd, pdS_coord 0 k hX, pdS_coord 0 k hY,
  pdS_coord 1 k hX, pdS_coord 1 k hY]
 apply Complex.ext
 ·simp only [cA, cB, Complex.add_re, Complex.mul_re, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
 ·simp only [cA, cB, Complex.add_im, Complex.mul_im, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
lemma mA_sum_norm (X Y : E3) : ∑ k, ‖(⟨X k, Y k⟩ : ℂ)‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
 rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, <- Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun k _ => ?_
 rw [Complex.sq_norm, Complex.normSq_apply]
 ring
lemma mA_M_smooth {H : ℝ} {u ν v N : E2 -> E3} {T : E3 -> E2} {O : Set E3} {U : Set E2}
  (hK : Known H u ν T O) (hC : Comp H v N U) {c : E2 -> E3}
  (hc : ContDiffOn ℝ ∞ c (Reg N O U)) : ContDiffOn ℝ ∞ (mA_M u ν N T c) (Reg N O U) := by
 obtain ⟨ho, hφ, hm⟩ := mA_phi hK hC
 have hb : IsOpen (Metric.ball (0 : E2) (3 / 2)) := Metric.isOpen_ball
 have u0 := (cdo_p2 hb hK.hu 0).comp hφ hm
 have u1 := (cdo_p2 hb hK.hu 1).comp hφ hm
 have n0 := (cdo_p2 hb hK.hν 0).comp hφ hm
 have n1 := (cdo_p2 hb hK.hν 1).comp hφ hm
 exact ((n0.inner ℝ hc).smul u0).add ((n1.inner ℝ hc).smul u1)
lemma mA_im {R : Set E2} (hR : IsOpen R) {v y : E2 -> E3} (hy : ContDiffOn ℝ ∞ y R)
  (hE : ContDiffOn ℝ ∞ (gE v) R) (hF : ContDiffOn ℝ ∞ (gF v) R) (hW : ContDiffOn ℝ ∞ (gW v) R)
  {p : E2} (hp : p ∈ R) :
  -gW v p • pderiv2 0 (mA_X v y) p + -gF v p • pderiv2 0 (mA_Y v y) p +
    gE v p • pderiv2 1 (mA_Y v y) p =
   (gW v p * pdS 0 (gF v) p - gF v p * pdS 0 (gW v) p + gE v p * pdS 1 (gW v) p) •
    pderiv2 0 y p + (-(gW v p * pdS 0 (gE v) p)) • pderiv2 1 y p := by
 have d0 := mA_diff hR (cdo_p2 hR hy 0) hp
 have d1 := mA_diff hR (cdo_p2 hR hy 1) hp
 have dE := mA_diffS hR hE hp
 have dF := mA_diffS hR hF hp
 have dW := mA_diffS hR hW hp
 have hX : pderiv2 0 (mA_X v y) p = (-pdS 0 (gF v) p • pderiv2 0 y p +
   -gF v p • pderiv2 0 (pderiv2 0 y) p) + (pdS 0 (gE v) p • pderiv2 1 y p +
   gE v p • pderiv2 0 (pderiv2 1 y) p) := by
  have h := mA_add_deriv 0 (dF.fun_neg.fun_smul d0) (dE.fun_smul d1)
  rw [mA_smul_deriv 0 dF.fun_neg d0, mA_smul_deriv 0 dE d1, mA_neg_deriv] at h
  exact h
 have hY : ∀ j, pderiv2 j (mA_Y v y) p = pdS j (gW v) p • pderiv2 0 y p +
   gW v p • pderiv2 j (pderiv2 0 y) p := fun j => mA_smul_deriv j dW d0
 rw [hX, hY, hY, p2_symm hR hy hp]
 module
lemma mA_dinner {R : Set E2} (hR : IsOpen R) {f g : E2 -> E3} (hf : ContDiffOn ℝ ∞ f R)
  (hg : ContDiffOn ℝ ∞ g R) {p : E2} (hp : p ∈ R) (j : Fin 2) :
  pdS j (fun q => (inner ℝ (f q) (g q) : ℝ)) p =
   inner ℝ (pderiv2 j f p) (g p) + inner ℝ (f p) (pderiv2 j g p) :=
 pdS_inner j (mA_diff hR hf hp) (mA_diff hR hg hp)
theorem A_ineq {H : ℝ} {u ν v N : E2 -> E3} {T : E3 -> E2} {O : Set E3} {U : Set E2}
  (hK : Known H u ν T O) (hC : Comp H v N U) :
  ∃ κ : E2 -> ℝ, ContinuousOn κ (Reg N O U ∩ D2) /\ ∀ p ∈ Reg N O U ∩ D2,
   ∑ k, ‖opP (cA v) (cB v) (ww u v N T k) p‖ ^ 2 <= κ p * ∑ k, ‖ww u v N T k p‖ ^ 2 := by
 obtain ⟨ho, -, hy, -⟩ := A_smooth hK hC
 obtain ⟨sE, sF, -, sW⟩ := mA_vsm hC
 have hsub : Reg N O U ⊆ U := fun p hp => hp.1
 have hE := sE.mono hsub
 have hF := sF.mono hsub
 have hW := sW.mono hsub
 have hN := hC.hN.mono hsub
 have hv0 := (cdo_p2 hC.hU hC.hv 0).mono hsub
 have hv1 := (cdo_p2 hC.hU hC.hv 1).mono hsub
 have ha : ContDiffOn ℝ ∞ (mA_a v) (Reg N O U) := (hF.neg.smul hv0).add (hE.smul hv1)
 have hb : ContDiffOn ℝ ∞ (mA_b v) (Reg N O U) := hW.smul hv0
 have hM1 := mA_M_smooth hK hC ha
 have hM2 := mA_M_smooth hK hC hb
 have hy0 := cdo_p2 ho hy 0
 have hy1 := cdo_p2 ho hy 1
 have hX : ContDiffOn ℝ ∞ (mA_X v (dif u v N T)) (Reg N O U) :=
  (hF.neg.smul hy0).add (hE.smul hy1)
 have hY : ContDiffOn ℝ ∞ (mA_Y v (dif u v N T)) (Reg N O U) := hW.smul hy0
 have hcon := fun p (hp : p ∈ Reg N O U ∩ D2) => mA_constraints hK hC hp.1 hp.2
 have him := fun p (hp : p ∈ Reg N O U ∩ D2) => mA_im ho hy hE hF hW hp.1
 have hpos := fun p (hp : p ∈ Reg N O U ∩ D2) => mA_pos hC hp.1.1
 have hww : ∀ k, ww u v N T k = fun q => (⟨mA_X v (dif u v N T) q k, mA_Y v (dif u v N T) q k⟩ : ℂ) :=
  fun k => rfl
 have e0 : ∀ p ∈ Reg N O U ∩ D2, pderiv2 0 (dif u v N T) p =
   (gW v p)⁻¹ • mA_Y v (dif u v N T) p := by
  intro p hp
  rw [mA_Y, smul_smul, inv_mul_cancel₀ (hpos p hp).2.ne', one_smul]
 have e1 : ∀ p ∈ Reg N O U ∩ D2, pderiv2 1 (dif u v N T) p =
   (gE v p)⁻¹ • (mA_X v (dif u v N T) p + gF v p • pderiv2 0 (dif u v N T) p) := by
  intro p hp
  rw [mA_X, neg_smul, neg_add_cancel_comm, smul_smul, inv_mul_cancel₀ (hpos p hp).1.ne', one_smul]
 generalize mA_X v (dif u v N T) = X at *
 generalize mA_Y v (dif u v N T) = Y at *
 generalize mA_M u ν N T (mA_a v) = M1 at *
 generalize mA_M u ν N T (mA_b v) = M2 at *
 generalize dif u v N T = y at *
 have hS : Reg N O U ∩ D2 ⊆ Reg N O U := inter_subset_left
 have cE := hE.continuousOn.mono hS
 have cF := hF.continuousOn.mono hS
 have cW := hW.continuousOn.mono hS
 have dc : ∀ {f : E2 -> E3}, ContDiffOn ℝ ∞ f (Reg N O U) -> ∀ j,
   ContinuousOn (pderiv2 j f) (Reg N O U ∩ D2) :=
  fun hf j => (cdo_p2 ho hf j).continuousOn.mono hS
 have dcs : ∀ {f : E2 -> ℝ}, ContDiffOn ℝ ∞ f (Reg N O U) -> ∀ j,
   ContinuousOn (pdS j f) (Reg N O U ∩ D2) :=
  fun hf j => (cdo_pdS ho hf j).continuousOn.mono hS
 have ly0 : mA_LB (Reg N O U ∩ D2) X Y (pderiv2 0 y) :=
  mA_LB_congr (mA_LB_smul (cW.inv₀ fun p hp => (hpos p hp).2.ne') mA_LB_Y) e0
 have ly1 : mA_LB (Reg N O U ∩ D2) X Y (pderiv2 1 y) :=
  mA_LB_congr (mA_LB_smul (cE.inv₀ fun p hp => (hpos p hp).1.ne')
   (mA_LB_add mA_LB_X (mA_LB_smul cF ly0))) e1
 have lQ : mA_LB (Reg N O U ∩ D2) X Y (fun p => -gW v p • pderiv2 0 X p +
   -gF v p • pderiv2 0 Y p + gE v p • pderiv2 1 Y p) :=
  mA_LB_congr (mA_LB_add
   (mA_LB_smul (((cW.mul (dcs hF 0)).sub (cF.mul (dcs hW 0))).add (cE.mul (dcs hW 1))) ly0)
   (mA_LB_smul (cW.mul (dcs hE 0)).neg ly1)) him
 have z1 : ∀ j, ∀ p ∈ Reg N O U ∩ D2,
   inner ℝ (pderiv2 j X p) (N p) + inner ℝ (X p) (pderiv2 j N p) = (0 : ℝ) := by
  intro j p hp
  rw [<- mA_dinner ho hX hN hp.1 j]
  exact mA_van ho (hX.inner ℝ hN) (fun q hq => (hcon q hq).1.1) j p hp
 have z2 : ∀ j, ∀ p ∈ Reg N O U ∩ D2,
   inner ℝ (pderiv2 j Y p) (N p) + inner ℝ (Y p) (pderiv2 j N p) = (0 : ℝ) := by
  intro j p hp
  rw [<- mA_dinner ho hY hN hp.1 j]
  exact mA_van ho (hY.inner ℝ hN) (fun q hq => (hcon q hq).1.2) j p hp
 have z3 : ∀ j, ∀ p ∈ Reg N O U ∩ D2,
   (inner ℝ (pderiv2 j X p) (M1 p) + inner ℝ (X p) (pderiv2 j M1 p)) +
   (inner ℝ (pderiv2 j Y p) (M2 p) + inner ℝ (Y p) (pderiv2 j M2 p)) = (0 : ℝ) := by
  intro j p hp
  have s1 := hX.inner ℝ hM1
  have s2 := hY.inner ℝ hM2
  rw [<- mA_dinner ho hX hM1 hp.1 j, <- mA_dinner ho hY hM2 hp.1 j,
   <- pdS_add j (mA_diffS ho s1 hp.1) (mA_diffS ho s2 hp.1)]
  exact mA_van ho (s1.add s2) (fun q hq => (hcon q hq).2.1.1) j p hp
 have z4 : ∀ j, ∀ p ∈ Reg N O U ∩ D2,
   (inner ℝ (pderiv2 j Y p) (M1 p) + inner ℝ (Y p) (pderiv2 j M1 p)) -
   (inner ℝ (pderiv2 j X p) (M2 p) + inner ℝ (X p) (pderiv2 j M2 p)) = (0 : ℝ) := by
  intro j p hp
  have s1 := hY.inner ℝ hM1
  have s2 := hX.inner ℝ hM2
  rw [<- mA_dinner ho hY hM1 hp.1 j, <- mA_dinner ho hX hM2 hp.1 j,
   <- pdS_sub j (mA_diffS ho s1 hp.1) (mA_diffS ho s2 hp.1)]
  exact mA_van ho (s1.sub s2) (fun q hq => (hcon q hq).2.1.2) j p hp
 have cM1 := hM1.continuousOn.mono hS
 have cM2 := hM2.continuousOn.mono hS
 have cN := hN.continuousOn.mono hS
 have l1 : mA_LB (Reg N O U ∩ D2) X Y (fun p => (inner ℝ (-gF v p • pderiv2 0 X p +
   gW v p • pderiv2 0 Y p + gE v p • pderiv2 1 X p) (N p) : ℝ)) := by
  refine mA_LB_congr (mA_LB_add (mA_LB_add
   (mA_LB_mul cF (mA_LB_inner mA_LB_X (dc hN 0)))
   (mA_LB_mul cW.neg (mA_LB_inner mA_LB_Y (dc hN 0))))
   (mA_LB_mul cE.neg (mA_LB_inner mA_LB_X (dc hN 1)))) fun p hp => ?_
  simp only [inner_add_left, real_inner_smul_left, Pi.neg_apply]
  linear_combination (-gF v p) * z1 0 p hp + gW v p * z2 0 p hp + gE v p * z1 1 p hp
 have l2 : mA_LB (Reg N O U ∩ D2) X Y (fun p => (inner ℝ (-gF v p • pderiv2 0 X p +
   gW v p • pderiv2 0 Y p + gE v p • pderiv2 1 X p) (M1 p) : ℝ)) := by
  refine mA_LB_congr (mA_LB_add (mA_LB_add
   (mA_LB_mul continuousOn_const (c := fun _ => -1) (mA_LB_inner lQ cM2))
   (mA_LB_inner mA_LB_X (((cF.smul (dc hM1 0)).add (cW.smul (dc hM2 0))).sub
    (cE.smul (dc hM1 1)))))
   (mA_LB_inner mA_LB_Y (((cF.smul (dc hM2 0)).sub (cW.smul (dc hM1 0))).sub
    (cE.smul (dc hM2 1))))) fun p hp => ?_
  simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_right,
   real_inner_smul_left, Pi.smul_apply', Pi.add_apply, Pi.sub_apply]
  linear_combination (-gF v p) * z3 0 p hp + gW v p * z4 0 p hp + gE v p * z3 1 p hp
 have l3 : mA_LB (Reg N O U ∩ D2) X Y (fun p => (inner ℝ (-gF v p • pderiv2 0 X p +
   gW v p • pderiv2 0 Y p + gE v p • pderiv2 1 X p) (M2 p) : ℝ)) := by
  refine mA_LB_congr (mA_LB_add (mA_LB_add
   (mA_LB_inner lQ cM1)
   (mA_LB_inner mA_LB_X (((cF.smul (dc hM2 0)).sub (cW.smul (dc hM1 0))).sub
    (cE.smul (dc hM2 1)))))
   (mA_LB_inner mA_LB_Y (((cE.smul (dc hM1 1)).sub (cW.smul (dc hM2 0))).sub
    (cF.smul (dc hM1 0))))) fun p hp => ?_
  simp only [inner_add_left, inner_sub_right, inner_smul_right,
   real_inner_smul_left, Pi.smul_apply', Pi.sub_apply]
  linear_combination gW v p * z3 0 p hp + gF v p * z4 0 p hp - gE v p * z4 1 p hp
 have sD : ContDiffOn ℝ ∞ (fun p => (inner ℝ (cross3 (M1 p) (M2 p)) (N p) : ℝ)) (Reg N O U) :=
  (cross3_contDiffOn hM1 hM2).inner ℝ hN
 have cD := sD.continuousOn.mono hS
 have lR : mA_LB (Reg N O U ∩ D2) X Y (fun p => -gF v p • pderiv2 0 X p +
   gW v p • pderiv2 0 Y p + gE v p • pderiv2 1 X p) := by
  refine mA_LB_congr (mA_LB_smul (cD.inv₀ fun p hp => (hcon p hp).2.2) (mA_LB_add (mA_LB_add
   (mA_LB_vec l2 ((cross3_contDiffOn hM2 hN).continuousOn.mono hS))
   (mA_LB_vec l3 ((cross3_contDiffOn hN hM1).continuousOn.mono hS)))
   (mA_LB_vec l1 ((cross3_contDiffOn hM1 hM2).continuousOn.mono hS)))) fun p hp => ?_
  rw [<- mA_cramer]
  exact (inv_smul_smul₀ (hcon p hp).2.2 _).symm
 obtain ⟨K1, hK1, hb1⟩ := lR
 obtain ⟨K2, hK2, hb2⟩ := lQ
 refine ⟨fun p => 2 * (K1 p ^ 2 + K2 p ^ 2), continuousOn_const.mul ((hK1.pow 2).add (hK2.pow 2)),
  fun p hp => ?_⟩
 simp only [hww]
 rw [mA_sum_norm (X p) (Y p)]
 have hop := fun k => mA_opP (v := v) (p := p) k (mA_diff ho hX hp.1) (mA_diff ho hY hp.1)
 simp only [hop]
 rw [mA_sum_norm]
 have q1 := pow_le_pow_left₀ (norm_nonneg _) (hb1 p hp) 2
 have q2 := pow_le_pow_left₀ (norm_nonneg _) (hb2 p hp) 2
 have q3 : (‖X p‖ + ‖Y p‖) ^ 2 <= 2 * (‖X p‖ ^ 2 + ‖Y p‖ ^ 2) := by
  nlinarith only [sq_nonneg (‖X p‖ - ‖Y p‖)]
 have q4 := mul_le_mul_of_nonneg_left q3 (by positivity : 0 <= K1 p ^ 2 + K2 p ^ 2)
 calc _ <= (K1 p * (‖X p‖ + ‖Y p‖)) ^ 2 + (K2 p * (‖X p‖ + ‖Y p‖)) ^ 2 := add_le_add q1 q2
  _ = (K1 p ^ 2 + K2 p ^ 2) * (‖X p‖ + ‖Y p‖) ^ 2 := by ring
  _ <= _ := q4
  _ = _ := by ring
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
namespace Carl
open ComplexConjugate in
lemma carl_identity (A B v v0 v1 : ℂ) (φ0 φ1 τ : ℝ) :
  ‖A * v0 + B * v1 - τ * ((A * φ0 + B * φ1) * v)‖ ^ 2 -
   ‖conj A * v0 + conj B * v1 + τ * (conj (A * φ0 + B * φ1) * v)‖ ^ 2 =
  4 * (conj A * B).im * (v0 * conj v1).im -
   2 * τ * ((conj (A * φ0 + B * φ1) * A).re * (2 * (v.re * v0.re + v.im * v0.im)) +
    (conj (A * φ0 + B * φ1) * B).re * (2 * (v.re * v1.re + v.im * v1.im))) := by
 rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
 simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
  Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
 ring
open ComplexConjugate in
lemma carl_key (A B v v0 v1 : ℂ) (J0 J1 : ℝ) :
  (conj A * B).im * (2 * J0 * (v * conj v1).im - 2 * J1 * (v * conj v0).im) =
   (v * conj (conj (J0 * A + J1 * B) * (A * v0 + B * v1) -
    (J0 * A + J1 * B) * (conj A * v0 + conj B * v1))).re := by
 simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
  Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
 ring
open ComplexConjugate in
lemma carl_pointwise (A B v v0 v1 : ℂ) (φ0 φ1 J0 J1 dX τ K : ℝ)
  (hJ : 0 < (conj A * B).im) (hK0 : 0 <= K)
  (hK : ‖(J0 : ℂ) * A + J1 * B‖ <= K * (conj A * B).im)
  (hpc : v ≠ 0 -> 1 + K * ‖A * φ0 + B * φ1‖ <= dX) (hτ : K ^ 2 <= 2 * τ) :
  4 * (conj A * B).im * (v0 * conj v1).im +
    (2 * J0 * (v * conj v1).im - 2 * J1 * (v * conj v0).im) -
   2 * τ * (dX * ‖v‖ ^ 2 +
    ((conj (A * φ0 + B * φ1) * A).re * (2 * (v.re * v0.re + v.im * v0.im)) +
    (conj (A * φ0 + B * φ1) * B).re * (2 * (v.re * v1.re + v.im * v1.im)))) <=
  2 * ‖A * v0 + B * v1 - τ * ((A * φ0 + B * φ1) * v)‖ ^ 2 - τ * ‖v‖ ^ 2 := by
 have hid := carl_identity A B v v0 v1 φ0 φ1 τ
 have hkey := carl_key A B v v0 v1 J0 J1
 generalize (conj (A * φ0 + B * φ1) * A).re * (2 * (v.re * v0.re + v.im * v0.im)) +
    (conj (A * φ0 + B * φ1) * B).re * (2 * (v.re * v1.re + v.im * v1.im)) = X at hid ⊢
 generalize 4 * (conj A * B).im * (v0 * conj v1).im = Y at hid ⊢
 generalize 2 * J0 * (v * conj v1).im - 2 * J1 * (v * conj v0).im = Z at hkey ⊢
 generalize (A * φ0 + B * φ1 : ℂ) = a at hid hpc ⊢
 generalize ((J0 : ℂ) * A + J1 * B) = N at hkey hK
 generalize (conj A * B).im = J at hJ hK hkey
 generalize (A * v0 + B * v1 : ℂ) = R at hid hkey ⊢
 generalize (conj A * v0 + conj B * v1 : ℂ) = S at hid hkey
 have hτ0 : 0 <= τ := by nlinarith [sq_nonneg K]
 have hn : ‖(τ : ℂ) * (a * v)‖ = τ * (‖a‖ * ‖v‖) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0]
 have hn' : ‖(τ : ℂ) * (conj a * v)‖ = τ * (‖a‖ * ‖v‖) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0, Complex.norm_conj]
 have h1 : ‖R‖ <= ‖R - τ * (a * v)‖ + τ * (‖a‖ * ‖v‖) := by
  have h := norm_add_le (R - τ * (a * v)) (τ * (a * v))
  rwa [sub_add_cancel, hn] at h
 have h2 : ‖S‖ <= ‖S + τ * (conj a * v)‖ + τ * (‖a‖ * ‖v‖) := by
  have h := norm_sub_le (S + τ * (conj a * v)) (τ * (conj a * v))
  rwa [add_sub_cancel_right, hn'] at h
 generalize ‖R - τ * (a * v)‖ = l at h1 hid ⊢
 generalize ‖S + τ * (conj a * v)‖ = m at h2 hid
 have h3 : (v * conj (conj N * R - N * S)).re <= ‖v‖ * (‖N‖ * (‖R‖ + ‖S‖)) := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact le_of_eq (by ring)
 have h4 : Z <= K * (‖v‖ * (‖R‖ + ‖S‖)) := by
  refine le_of_mul_le_mul_left ?_ hJ
  rw [hkey]
  refine h3.trans ?_
  have h5 := mul_le_mul_of_nonneg_right hK
   (mul_nonneg (norm_nonneg v) (add_nonneg (norm_nonneg R) (norm_nonneg S)))
  linarith
 have h6 : K * (‖v‖ * (‖R‖ + ‖S‖)) <= K * (‖v‖ * (l + m + 2 * (τ * (‖a‖ * ‖v‖)))) :=
  mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg v)) hK0
 have h7 : (1 + K * ‖a‖) * ‖v‖ ^ 2 <= dX * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  ·simp [hv]
  ·exact mul_le_mul_of_nonneg_right (hpc hv) (sq_nonneg _)
 have h8 := mul_le_mul_of_nonneg_left h7 hτ0
 have h9 := mul_le_mul_of_nonneg_right hτ (sq_nonneg ‖v‖)
 generalize ‖v‖ = n at *
 generalize ‖a‖ = α at *
 linarith [sq_nonneg (l - K * n / 2), sq_nonneg (m - K * n / 2)]
lemma cdo_pdS {U : Set E2} (hU : IsOpen U) {f : E2 -> ℝ}
  (hf : ContDiffOn ℝ ∞ f U) (j : Fin 2) : ContDiffOn ℝ ∞ (pdS j f) U := by
 have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := by
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ f U) U :=
   hf.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
  refine h1.congr fun p hp => ?_
  exact (fderivWithin_of_isOpen hU hp).symm
 exact (ContinuousLinearMap.apply ℝ ℝ
  (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn hfd
lemma pdS_symm {U : Set E2} (hU : IsOpen U) {u : E2 -> ℝ}
  (hu : ContDiffOn ℝ ∞ u U) {p : E2} (hp : p ∈ U) :
  pdS 1 (pdS 0 u) p = pdS 0 (pdS 1 u) p := by
 have hu_at : ContDiffAt ℝ 2 u p :=
  (hu.contDiffAt (hU.mem_nhds hp)).of_le (WithTop.coe_le_coe.mpr le_top)
 have hev : ∀ᶠ q in 𝓝 p, HasFDerivAt u (fderiv ℝ u q) q := by
  filter_upwards [hU.mem_nhds hp] with q hq
  exact ((hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
 have hfd_at : DifferentiableAt ℝ (fderiv ℝ u) p := by
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ u) p := hu_at.fderiv_right (by norm_num)
  exact hfd_cd.differentiableAt one_ne_zero
 have hsymm := second_derivative_symmetric_of_eventually hev hfd_at.hasFDerivAt e1 e0
 have h10 : pdS 1 (pdS 0 u) p = fderiv ℝ (fderiv ℝ u) p e1 e0 := by
  have h := (hfd_at.hasFDerivAt.clm_apply (hasFDerivAt_const e0 p)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ u y e0) p e1 = fderiv ℝ (fderiv ℝ u) p e1 e0
  rw [h]
  simp
 have h01 : pdS 0 (pdS 1 u) p = fderiv ℝ (fderiv ℝ u) p e0 e1 := by
  have h := (hfd_at.hasFDerivAt.clm_apply (hasFDerivAt_const e1 p)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ u y e1) p e0 = fderiv ℝ (fderiv ℝ u) p e0 e1
  rw [h]
  simp
 rw [h10, h01, hsymm]
lemma hasLine (j : Fin 2) {f : E2 -> ℝ} {p : E2} (hf : DifferentiableAt ℝ f p) :
  HasDerivAt (fun t : ℝ => f (p + t • EuclideanSpace.single j (1 : ℝ))) (pdS j f p) 0 := by
 have h1 : HasDerivAt (fun t : ℝ => p + t • (EuclideanSpace.single j (1 : ℝ) : E2))
   (EuclideanSpace.single j (1 : ℝ)) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
   (EuclideanSpace.single j (1 : ℝ) : E2)).const_add p
 have h2 : HasFDerivAt f (fderiv ℝ f p)
   (p + (0 : ℝ) • (EuclideanSpace.single j (1 : ℝ) : E2)) := by
  simpa using hf.hasFDerivAt
 exact h2.comp_hasDerivAt 0 h1
lemma pdS_eq_of_line {j : Fin 2} {f : E2 -> ℝ} {p : E2} {d : ℝ}
  (hf : DifferentiableAt ℝ f p)
  (h : HasDerivAt (fun t : ℝ => f (p + t • EuclideanSpace.single j (1 : ℝ))) d 0) :
  pdS j f p = d := (hasLine j hf).unique h
lemma carl_div_one (j : Fin 2) (c τ : ℝ) {J X f g f' g' : E2 -> ℝ} {p : E2}
  (dJ : DifferentiableAt ℝ J p) (dX : DifferentiableAt ℝ X p) (df : DifferentiableAt ℝ f p)
  (dg : DifferentiableAt ℝ g p) (df' : DifferentiableAt ℝ f' p)
  (dg' : DifferentiableAt ℝ g' p) :
  pdS j (fun q => c * (J q * (g q * f' q - f q * g' q)) -
   2 * τ * (X q * (f q * f q + g q * g q))) p =
  c * (pdS j J p * (g p * f' p - f p * g' p) +
   J p * (pdS j g p * f' p + g p * pdS j f' p -
    (pdS j f p * g' p + f p * pdS j g' p))) -
  2 * τ * (pdS j X p * (f p * f p + g p * g p) +
   X p * (2 * (f p * pdS j f p + g p * pdS j g p))) := by
 have hF : DifferentiableAt ℝ (fun q => c * (J q * (g q * f' q - f q * g' q)) -
   2 * τ * (X q * (f q * f q + g q * g q))) p :=
  ((dJ.mul ((dg.mul df').sub (df.mul dg'))).const_mul c).sub
   ((dX.mul ((df.mul df).add (dg.mul dg))).const_mul (2 * τ))
 refine pdS_eq_of_line hF ?_
 have h := (((hasLine j dJ).mul (((hasLine j dg).mul (hasLine j df')).sub
   ((hasLine j df).mul (hasLine j dg')))).const_mul c).sub
  (((hasLine j dX).mul (((hasLine j df).mul (hasLine j df)).add
   ((hasLine j dg).mul (hasLine j dg)))).const_mul (2 * τ))
 refine HasDerivAt.congr_deriv h ?_
 simp only [zero_smul, add_zero, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
 ring
noncomputable def diskInt (F : E2 -> ℝ) : ℝ :=
 ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π), r * F (polar r θ)
theorem carl_green {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) (τ : ℝ)
  {J X Y f g : E2 -> ℝ} (hJ : ContDiffOn ℝ ∞ J U) (hX : ContDiffOn ℝ ∞ X U)
  (hY : ContDiffOn ℝ ∞ Y U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
  (hf0 : ∀ p ∈ S1, f p = 0) (hg0 : ∀ p ∈ S1, g p = 0) :
  diskInt (fun p =>
   4 * J p * (pdS 0 g p * pdS 1 f p - pdS 0 f p * pdS 1 g p) +
   (2 * pdS 0 J p * (g p * pdS 1 f p - f p * pdS 1 g p) -
    2 * pdS 1 J p * (g p * pdS 0 f p - f p * pdS 0 g p)) -
   2 * τ * ((pdS 0 X p + pdS 1 Y p) * (f p * f p + g p * g p) +
    (X p * (2 * (f p * pdS 0 f p + g p * pdS 0 g p)) +
     Y p * (2 * (f p * pdS 1 f p + g p * pdS 1 g p))))) = 0 := by
 have hf' := fun j => cdo_pdS hU hf j
 have hg' := fun j => cdo_pdS hU hg j
 have hP : ∀ (c : ℝ) (j : Fin 2) (Z : E2 -> ℝ), ContDiffOn ℝ ∞ Z U ->
   ContDiffOn ℝ 1 (fun q => c * (J q * (g q * pdS j f q - f q * pdS j g q)) -
    2 * τ * (Z q * (f q * f q + g q * g q))) U := fun c j Z hZ =>
  ((contDiffOn_const.mul (hJ.mul ((hg.mul (hf' j)).sub (hf.mul (hg' j))))).sub
   (contDiffOn_const.mul (hZ.mul ((hf.mul hf).add (hg.mul hg))))).of_le (by simp)
 have hgr := polar_green hU hDU (hP 2 1 X hX) (hP (-2) 0 Y hY)
 have hzero : (∫ θ in (0 : ℝ)..(2 * π),
   ((2 * (J (polar 1 θ) * (g (polar 1 θ) * pdS 1 f (polar 1 θ) -
     f (polar 1 θ) * pdS 1 g (polar 1 θ))) -
    2 * τ * (X (polar 1 θ) * (f (polar 1 θ) * f (polar 1 θ) +
     g (polar 1 θ) * g (polar 1 θ)))) * Real.cos θ +
   (-2 * (J (polar 1 θ) * (g (polar 1 θ) * pdS 0 f (polar 1 θ) -
     f (polar 1 θ) * pdS 0 g (polar 1 θ))) -
    2 * τ * (Y (polar 1 θ) * (f (polar 1 θ) * f (polar 1 θ) +
     g (polar 1 θ) * g (polar 1 θ)))) * Real.sin θ)) = 0 := by
  simp [hf0 _ (pol1_S1 _), hg0 _ (pol1_S1 _)]
 refine Eq.trans ?_ (hgr.trans hzero)
 refine intervalIntegral.integral_congr fun r hr => ?_
 rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) <= 1)] at hr
 refine intervalIntegral.integral_congr fun θ _ => ?_
 have hmem : polar r θ ∈ U := hDU (pol_D2 hr.1 hr.2 θ)
 have hd : ∀ {F : E2 -> ℝ}, ContDiffOn ℝ ∞ F U -> DifferentiableAt ℝ F (polar r θ) := fun hF =>
  (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hmem)
 beta_reduce
 rw [carl_div_one 0 2 τ (hd hJ) (hd hX) (hd hf) (hd hg) (hd (hf' 1)) (hd (hg' 1)),
  carl_div_one 1 (-2) τ (hd hJ) (hd hY) (hd hf) (hd hg) (hd (hf' 0)) (hd (hg' 0)),
  pdS_symm hU hf hmem, pdS_symm hU hg hmem]
 ring
lemma diskInt_ext {F : E2 -> ℝ} (hF : ContinuousOn F D2) :
  Continuous (fun x : ℝ × ℝ =>
   max 0 (min x.1 1) * F (polar (max 0 (min x.1 1)) x.2)) := by
 have hc : Continuous (fun x : ℝ × ℝ => max (0 : ℝ) (min x.1 1)) :=
  continuous_const.max (continuous_fst.min continuous_const)
 exact hc.mul (hF.comp_continuous (cont_pol.comp (hc.prodMk continuous_snd))
  (fun x => pol_D2 (le_max_left _ _) (max_le zero_le_one (min_le_right _ _)) _))
lemma diskInt_eq (F : E2 -> ℝ) : diskInt F = ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
  max 0 (min r 1) * F (polar (max 0 (min r 1)) θ) := by
 unfold diskInt
 refine intervalIntegral.integral_congr fun r hr => ?_
 rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) <= 1)] at hr
 have h : max 0 (min r 1) = r := by rw [min_eq_left hr.2, max_eq_right hr.1]
 simp only [h]
lemma diskInt_mono {F G : E2 -> ℝ} (hF : ContinuousOn F D2) (hG : ContinuousOn G D2)
  (h : ∀ p ∈ D2, F p <= G p) : diskInt F <= diskInt G := by
 rw [diskInt_eq, diskInt_eq]
 have cF := diskInt_ext hF
 have cG := diskInt_ext hG
 refine intervalIntegral.integral_mono_on zero_le_one
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cF 0
   (2 * π)).intervalIntegrable 0 1)
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cG 0
   (2 * π)).intervalIntegrable 0 1) fun r _ => ?_
 refine intervalIntegral.integral_mono_on (by positivity)
  ((cF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * π))
  ((cG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * π)) fun θ _ => ?_
 exact mul_le_mul_of_nonneg_left (h _ (pol_D2 (le_max_left _ _)
  (max_le zero_le_one (min_le_right _ _)) _)) (le_max_left _ _)
lemma diskInt_comb {F G : E2 -> ℝ} (hF : ContinuousOn F D2) (hG : ContinuousOn G D2)
  (c d : ℝ) : diskInt (fun p => c * F p - d * G p) = c * diskInt F - d * diskInt G := by
 have cF := diskInt_ext hF
 have cG := diskInt_ext hG
 rw [diskInt_eq, diskInt_eq, diskInt_eq, <- intervalIntegral.integral_const_mul c,
  <- intervalIntegral.integral_const_mul d, <- intervalIntegral.integral_sub
   (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cF 0
    (2 * π)).const_mul c).intervalIntegrable 0 1)
   (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cG 0
    (2 * π)).const_mul d).intervalIntegrable 0 1)]
 refine intervalIntegral.integral_congr fun r _ => ?_
 have c1 : Continuous (fun θ : ℝ => ((r, θ) : ℝ × ℝ)) := continuous_const.prodMk continuous_id
 have iF : IntervalIntegrable
   (fun θ => max 0 (min r 1) * F (polar (max 0 (min r 1)) θ)) volume 0 (2 * π) :=
  (cF.comp c1).intervalIntegrable 0 (2 * π)
 have iG : IntervalIntegrable
   (fun θ => max 0 (min r 1) * G (polar (max 0 (min r 1)) θ)) volume 0 (2 * π) :=
  (cG.comp c1).intervalIntegrable 0 (2 * π)
 beta_reduce
 rw [<- intervalIntegral.integral_const_mul c, <- intervalIntegral.integral_const_mul d,
  <- intervalIntegral.integral_sub (iF.const_mul c) (iG.const_mul d)]
 refine intervalIntegral.integral_congr fun θ _ => ?_
 beta_reduce
 ring
lemma pdS_re {F : E2 -> ℂ} {p : E2} (j : Fin 2) (hF : DifferentiableAt ℝ F p) :
  pdS j (fun q => (F q).re) p = (pdC j F p).re := by
 have h := (Complex.reCLM.hasFDerivAt.comp p hF.hasFDerivAt).fderiv
 change fderiv ℝ (Complex.reCLM ∘ F) p (EuclideanSpace.single j 1) =
  Complex.reCLM (fderiv ℝ F p (EuclideanSpace.single j 1))
 rw [h]
 rfl
lemma pdS_im {F : E2 -> ℂ} {p : E2} (j : Fin 2) (hF : DifferentiableAt ℝ F p) :
  pdS j (fun q => (F q).im) p = (pdC j F p).im := by
 have h := (Complex.imCLM.hasFDerivAt.comp p hF.hasFDerivAt).fderiv
 change fderiv ℝ (Complex.imCLM ∘ F) p (EuclideanSpace.single j 1) =
  Complex.imCLM (fderiv ℝ F p (EuclideanSpace.single j 1))
 rw [h]
 rfl
lemma contDiffOn_pdC {U : Set E2} (hU : IsOpen U) {f : E2 -> ℂ}
  (hf : ContDiffOn ℝ ∞ f U) (j : Fin 2) : ContDiffOn ℝ ∞ (pdC j f) U := by
 have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := by
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ f U) U :=
   hf.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
  refine h1.congr fun p hp => ?_
  exact (fderivWithin_of_isOpen hU hp).symm
 exact (ContinuousLinearMap.apply ℝ ℂ
  (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn hfd
lemma cd_re {U : Set E2} {F : E2 -> ℂ} (h : ContDiffOn ℝ ∞ F U) :
  ContDiffOn ℝ ∞ (fun p => (F p).re) U := Complex.reCLM.contDiff.comp_contDiffOn h
lemma cd_im {U : Set E2} {F : E2 -> ℂ} (h : ContDiffOn ℝ ∞ F U) :
  ContDiffOn ℝ ∞ (fun p => (F p).im) U := Complex.imCLM.contDiff.comp_contDiffOn h
open ComplexConjugate in
lemma cd_conj {U : Set E2} {F : E2 -> ℂ} (h : ContDiffOn ℝ ∞ F U) :
  ContDiffOn ℝ ∞ (fun p => conj (F p)) U := Complex.conjCLE.contDiff.comp_contDiffOn h
lemma cd_ofReal {U : Set E2} {F : E2 -> ℝ} (h : ContDiffOn ℝ ∞ F U) :
  ContDiffOn ℝ ∞ (fun p => (F p : ℂ)) U := Complex.ofRealCLM.contDiff.comp_contDiffOn h
lemma carl_cont {s : Set E2} (τ : ℝ) {J J0 J1 X Y D f g f0 f1 g0 g1 : E2 -> ℝ}
  (cJ : ContinuousOn J s) (cJ0 : ContinuousOn J0 s) (cJ1 : ContinuousOn J1 s)
  (cX : ContinuousOn X s) (cY : ContinuousOn Y s) (cD : ContinuousOn D s)
  (cf : ContinuousOn f s) (cg : ContinuousOn g s) (cf0 : ContinuousOn f0 s)
  (cf1 : ContinuousOn f1 s) (cg0 : ContinuousOn g0 s) (cg1 : ContinuousOn g1 s) :
  ContinuousOn (fun p => 4 * J p * (g0 p * f1 p - f0 p * g1 p) +
   (2 * J0 p * (g p * f1 p - f p * g1 p) - 2 * J1 p * (g p * f0 p - f p * g0 p)) -
   2 * τ * (D p * (f p * f p + g p * g p) +
    (X p * (2 * (f p * f0 p + g p * g0 p)) +
     Y p * (2 * (f p * f1 p + g p * g1 p))))) s :=
 (((continuousOn_const.mul cJ).mul ((cg0.mul cf1).sub (cf0.mul cg1))).add
  (((continuousOn_const.mul cJ0).mul ((cg.mul cf1).sub (cf.mul cg1))).sub
   ((continuousOn_const.mul cJ1).mul ((cg.mul cf0).sub (cf.mul cg0))))).sub
  (continuousOn_const.mul ((cD.mul ((cf.mul cf).add (cg.mul cg))).add
   ((cX.mul (continuousOn_const.mul ((cf.mul cf0).add (cg.mul cg0)))).add
    (cY.mul (continuousOn_const.mul ((cf.mul cf1).add (cg.mul cg1)))))))
open ComplexConjugate in
theorem carleman {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {A B : E2 -> ℂ}
  (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hJ : ∀ p ∈ D2, 0 < jac A B p) :
  ∃ K : ℝ, 0 <= K /\ ∀ φ : E2 -> ℝ, ContDiffOn ℝ ∞ φ U -> ∀ v : E2 -> ℂ, ContDiffOn ℝ ∞ v U ->
   (∀ p ∈ S1, v p = 0) ->
   (∀ p ∈ D2, v p ≠ 0 -> 1 + K * ‖symA A B φ p‖ <= divX A B φ p) ->
   ∀ τ : ℝ, K ^ 2 <= 2 * τ ->
    τ * diskInt (fun p => ‖v p‖ ^ 2) <=
     2 * diskInt (fun p => ‖opP A B v p - τ * (symA A B φ p * v p)‖ ^ 2) := by
 have hJS : ContDiffOn ℝ ∞ (jac A B) U := cd_im ((cd_conj hA).mul hB)
 have hJ0 := cdo_pdS hU hJS 0
 have hJ1 := cdo_pdS hU hJS 1
 have hNc : ContinuousOn (fun p => ‖(pdS 0 (jac A B) p : ℂ) * A p +
   (pdS 1 (jac A B) p : ℂ) * B p‖ / jac A B p) D2 :=
  ((((cd_ofReal hJ0).mul hA).add ((cd_ofReal hJ1).mul hB)).continuousOn.norm.mono hDU).div
   (hJS.continuousOn.mono hDU) (fun p hp => (hJ p hp).ne')
 obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E2) 1).exists_bound_of_continuousOn hNc
 refine ⟨max C 0, le_max_right _ _, ?_⟩
 intro φ hφ v hv hv0 hpc τ hτ
 have hK : ∀ p ∈ D2, ‖(pdS 0 (jac A B) p : ℂ) * A p + (pdS 1 (jac A B) p : ℂ) * B p‖ <=
   max C 0 * jac A B p := by
  intro p hp
  have h := (le_abs_self _).trans (hC p hp)
  exact (div_le_iff₀ (hJ p hp)).mp (h.trans (le_max_left _ _))
 have hS : ContDiffOn ℝ ∞ (symA A B φ) U :=
  (hA.mul (cd_ofReal (cdo_pdS hU hφ 0))).add
   (hB.mul (cd_ofReal (cdo_pdS hU hφ 1)))
 have hX : ContDiffOn ℝ ∞ (fldX A B φ) U := cd_re ((cd_conj hS).mul hA)
 have hY : ContDiffOn ℝ ∞ (fldY A B φ) U := cd_re ((cd_conj hS).mul hB)
 have hf := cd_re hv
 have hg := cd_im hv
 have hgreen := carl_green hU hDU τ hJS hX hY hf hg
  (fun p hp => by simp [hv0 p hp]) (fun p hp => by simp [hv0 p hp])
 have cN : ContinuousOn (fun p => ‖v p‖ ^ 2) D2 := (hv.continuousOn.mono hDU).norm.pow 2
 have cS : ContinuousOn (fun p => ‖opP A B v p - τ * (symA A B φ p * v p)‖ ^ 2) D2 :=
  ((((hA.mul (contDiffOn_pdC hU hv 0)).add (hB.mul (contDiffOn_pdC hU hv 1))).sub
   (contDiffOn_const.mul (hS.mul hv))).continuousOn.mono hDU).norm.pow 2
 have hm : ∀ {F : E2 -> ℝ}, ContDiffOn ℝ ∞ F U -> ContinuousOn F D2 := fun h =>
  h.continuousOn.mono hDU
 have cD := carl_cont τ (hm hJS) (hm hJ0) (hm hJ1) (hm hX) (hm hY)
  ((hm (cdo_pdS hU hX 0)).add (hm (cdo_pdS hU hY 1)))
  (hm hf) (hm hg) (hm (cdo_pdS hU hf 0)) (hm (cdo_pdS hU hf 1))
  (hm (cdo_pdS hU hg 0)) (hm (cdo_pdS hU hg 1))
 have himc : ∀ z w : ℂ, (z * conj w).im = z.im * w.re - z.re * w.im := by
  intro z w
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring
 have hRc : ContinuousOn (fun p => 2 * ‖opP A B v p - τ * (symA A B φ p * v p)‖ ^ 2 -
    τ * ‖v p‖ ^ 2) D2 := (continuousOn_const.mul cS).sub (continuousOn_const.mul cN)
 have hle := diskInt_mono cD hRc (fun p hp => by
  have dv : DifferentiableAt ℝ v p :=
   (hv.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hDU hp))
  have h := carl_pointwise (A p) (B p) (v p) (pdC 0 v p) (pdC 1 v p) (pdS 0 φ p)
   (pdS 1 φ p) (pdS 0 (jac A B) p) (pdS 1 (jac A B) p) (divX A B φ p) τ
   (max C 0) (hJ p hp) (le_max_right _ _) (hK p hp) (hpc p hp) hτ
  have hn : ‖v p‖ ^ 2 = (v p).re * (v p).re + (v p).im * (v p).im := by
   rw [Complex.sq_norm, Complex.normSq_apply]
  refine le_trans (le_of_eq ?_) h
  simp only [Pi.add_apply]
  rw [pdS_re 0 dv, pdS_re 1 dv, pdS_im 0 dv, pdS_im 1 dv, hn, himc, himc, himc]
  simp only [jac, divX, fldX, fldY, symA])
 have hz := hgreen.symm.trans_le hle
 rw [diskInt_comb cS cN 2 τ] at hz
 linarith
lemma diskInt_congr {F G : E2 -> ℝ} (h : ∀ p ∈ D2, F p = G p) : diskInt F = diskInt G := by
 unfold diskInt
 refine intervalIntegral.integral_congr fun r hr => ?_
 rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) <= 1)] at hr
 refine intervalIntegral.integral_congr fun θ _ => ?_
 beta_reduce
 rw [h _ (pol_D2 hr.1 hr.2 θ)]
lemma pdC_exp_smul (j : Fin 2) (τ : ℝ) {φ : E2 -> ℝ} {r : E2 -> ℂ} {p : E2}
  (hφ : DifferentiableAt ℝ φ p) (hr : DifferentiableAt ℝ r p) :
  pdC j (fun q => Real.exp (τ * φ q) • r q) p =
   (Real.exp (τ * φ p) : ℂ) * (pdC j r p + τ * (pdS j φ p : ℂ) * r p) := by
 have h1 : HasFDerivAt (fun q => Real.exp (τ * φ q))
   (Real.exp (τ * φ p) • (τ • fderiv ℝ φ p)) p := (hφ.hasFDerivAt.const_mul τ).exp
 have h2 : HasFDerivAt (fun q => Real.exp (τ * φ q) • r q)
   (Real.exp (τ * φ p) • fderiv ℝ r p +
    (Real.exp (τ * φ p) • (τ • fderiv ℝ φ p)).smulRight (r p)) p :=
  h1.smul hr.hasFDerivAt
 have h3 : pdC j (fun q => Real.exp (τ * φ q) • r q) p =
   Real.exp (τ * φ p) • pdC j r p +
    (Real.exp (τ * φ p) * (τ * pdS j φ p)) • r p := by
  unfold pdC
  rw [h2.fderiv]
  rfl
 rw [h3, Complex.real_smul, Complex.real_smul]
 push_cast
 ring
theorem carleman_exp {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {A B : E2 -> ℂ}
  (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hJ : ∀ p ∈ D2, 0 < jac A B p) :
  ∃ K : ℝ, 0 <= K /\ ∀ φ : E2 -> ℝ, ContDiffOn ℝ ∞ φ U -> ∀ r : E2 -> ℂ, ContDiffOn ℝ ∞ r U ->
   (∀ p ∈ S1, r p = 0) ->
   (∀ p ∈ D2, r p ≠ 0 -> 1 + K * ‖symA A B φ p‖ <= divX A B φ p) ->
   ∀ τ : ℝ, K ^ 2 <= 2 * τ ->
    τ * diskInt (fun p => Real.exp (τ * φ p) ^ 2 * ‖r p‖ ^ 2) <=
     2 * diskInt (fun p => Real.exp (τ * φ p) ^ 2 * ‖opP A B r p‖ ^ 2) := by
 obtain ⟨K, hK0, hK⟩ := carleman hU hDU hA hB hJ
 refine ⟨K, hK0, fun φ hφ r hr hr0 hpc τ hτ => ?_⟩
 have hv : ContDiffOn ℝ ∞ (fun q => Real.exp (τ * φ q) • r q) U :=
  (contDiffOn_const.mul hφ).exp.smul hr
 have h := hK φ hφ (fun q => Real.exp (τ * φ q) • r q) hv
  (fun p hp => by simp [hr0 p hp])
  (fun p hp hne => hpc p hp (fun h0 => hne (by simp [h0]))) τ hτ
 have e1 : diskInt (fun p => ‖Real.exp (τ * φ p) • r p‖ ^ 2) =
   diskInt (fun p => Real.exp (τ * φ p) ^ 2 * ‖r p‖ ^ 2) := diskInt_congr fun p _ => by
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le]
 have e2 : diskInt (fun p => ‖opP A B (fun q => Real.exp (τ * φ q) • r q) p -
    τ * (symA A B φ p * (Real.exp (τ * φ p) • r p))‖ ^ 2) =
   diskInt (fun p => Real.exp (τ * φ p) ^ 2 * ‖opP A B r p‖ ^ 2) := diskInt_congr fun p hp => by
  have hn := hU.mem_nhds (hDU hp)
  have dφ : DifferentiableAt ℝ φ p := (hφ.differentiableOn (by simp)).differentiableAt hn
  have dr : DifferentiableAt ℝ r p := (hr.differentiableOn (by simp)).differentiableAt hn
  have h3 : opP A B (fun q => Real.exp (τ * φ q) • r q) p -
    τ * (symA A B φ p * (Real.exp (τ * φ p) • r p)) =
    (Real.exp (τ * φ p) : ℂ) * opP A B r p := by
   simp only [opP, symA]
   rw [pdC_exp_smul 0 τ dφ dr, pdC_exp_smul 1 τ dφ dr, Complex.real_smul]
   ring
  rw [h3, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
 rw [e1, e2] at h
 exact h
lemma exists_polar_ball {p : E2} (hp : p ∈ D2) (hp0 : p ≠ 0) :
  ∃ R ∈ Set.Ioc (0 : ℝ) 1, ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π), p = polar R θ := by
 have h1 : ‖p‖ <= 1 := by
  rw [D2, Metric.mem_closedBall, dist_zero_right] at hp
  exact hp
 have hR : 0 < ‖p‖ := norm_pos_iff.mpr hp0
 have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq p, Fin.sum_univ_two]
 obtain ⟨x, hx0, hx1⟩ : ∃ x : ℂ, x.re = p 0 /\ x.im = p 1 := ⟨⟨p 0, p 1⟩, rfl, rfl⟩
 have hx : ‖x‖ = ‖p‖ := by
  have h3 : ‖x‖ ^ 2 = ‖p‖ ^ 2 := by
   rw [Complex.sq_norm, Complex.normSq_apply, hx0, hx1, h2]
   ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3
 have hxne : x ≠ 0 := norm_pos_iff.mp (hx ▸ hR)
 have hcos := Complex.cos_arg hxne
 have hsin := Complex.sin_arg x
 rw [hx, hx0] at hcos
 rw [hx, hx1] at hsin
 have hpol : p = polar ‖p‖ (Complex.arg x) := by
  ext i
  fin_cases i
  ·change p 0 = polar ‖p‖ (Complex.arg x) 0
   rw [polar_apply_zero, hcos]
   field_simp
  ·change p 1 = polar ‖p‖ (Complex.arg x) 1
   rw [polar_apply_one, hsin]
   field_simp
 have ha := Complex.neg_pi_lt_arg x
 have hb := Complex.arg_le_pi x
 have hπ := Real.pi_pos
 refine ⟨‖p‖, ⟨hR, h1⟩, ?_⟩
 by_cases hneg : Complex.arg x < 0
 ·refine ⟨Complex.arg x + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
  rw [polar, Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact hpol
 ·exact ⟨Complex.arg x, ⟨not_lt.mp hneg, by linarith⟩, hpol⟩
lemma diskInt_zero {F : E2 -> ℝ} (hF : ContinuousOn F D2) (h0 : ∀ p ∈ D2, 0 <= F p)
  (h : diskInt F <= 0) : ∀ p ∈ D2, F p = 0 := by
 have hcl : ∀ r θ, polar (max 0 (min r 1)) θ ∈ D2 := fun r θ =>
  pol_D2 (le_max_left _ _) (max_le zero_le_one (min_le_right _ _)) θ
 have cF := diskInt_ext hF
 have cO := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  (μ := volume) (f := fun r θ => max 0 (min r 1) * F (polar (max 0 (min r 1)) θ)) cF 0 (2 * π)
 have hπ : (0 : ℝ) < 2 * π := by positivity
 have hpt : ∀ p ∈ D2, p ≠ 0 -> F p = 0 := by
  intro p hp hp0
  by_contra hne
  have hpos : 0 < F p := lt_of_le_of_ne (h0 p hp) (Ne.symm hne)
  obtain ⟨R, hR, θ, hθ, rfl⟩ := exists_polar_ball hp hp0
  have hcR : max 0 (min R 1) = R := by rw [min_eq_left hR.2, max_eq_right hR.1.le]
  have h1 : 0 < ∫ t in (0 : ℝ)..(2 * π),
    max 0 (min R 1) * F (polar (max 0 (min R 1)) t) := by
   refine intervalIntegral.integral_pos hπ
    (cF.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t _ => mul_nonneg (le_max_left _ _) (h0 _ (hcl R t))) ⟨θ, hθ, ?_⟩
   rw [hcR]
   exact mul_pos hR.1 hpos
  have h2 := intervalIntegral.integral_pos (zero_lt_one' ℝ) cO.continuousOn
   (fun r _ => intervalIntegral.integral_nonneg hπ.le
    fun t _ => mul_nonneg (le_max_left _ _) (h0 _ (hcl r t))) ⟨R, ⟨hR.1.le, hR.2⟩, h1⟩
  rw [diskInt_eq] at h
  exact absurd h (not_le.mpr h2)
 intro p hp
 by_cases hp0 : p = 0
 ·have ck : Continuous (fun t : ℝ => F (polar (max 0 (min t 1)) 0)) :=
   hF.comp_continuous (cont_pol.comp
    ((continuous_const.max (continuous_id.min continuous_const)).prodMk continuous_const))
    (fun t => hcl t 0)
  have hev : ∀ t ∈ Set.Ioi (0 : ℝ), F (polar (max 0 (min t 1)) 0) = 0 := by
   intro t ht
   refine hpt _ (hcl t 0) fun h1 => ?_
   have h2 : polar (max 0 (min t 1)) 0 0 = (0 : E2) 0 := by rw [h1]
   have h3 : 0 < max 0 (min t 1) := lt_max_of_lt_right (lt_min ht one_pos)
   rw [polar_apply_zero, Real.cos_zero, mul_one, PiLp.zero_apply] at h2
   exact h3.ne' h2
  have h4 : F (polar (max 0 (min (0 : ℝ) 1)) 0) = 0 :=
   tendsto_nhds_unique ((ck.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (tendsto_const_nhds.congr' (by
     filter_upwards [self_mem_nhdsWithin] with t ht using (hev t ht).symm))
  have h5 : polar (max 0 (min (0 : ℝ) 1)) 0 = p := by
   rw [hp0, min_eq_left zero_le_one, max_self]
   simp [polar]
  rwa [h5] at h4
 ·exact hpt p hp hp0
end Carl
lemma mB_diskInt_sum {F : Fin 3 -> E2 -> ℝ} (hF : ∀ k, ContinuousOn (F k) D2) :
  Carl.diskInt (fun p => ∑ k, F k p) = ∑ k, Carl.diskInt (F k) := by
 have h1 := Carl.diskInt_comb (hF 0) (hF 1) 1 (-1)
 have c1 : ContinuousOn (fun p => 1 * F 0 p - (-1) * F 1 p) D2 :=
  (continuousOn_const.mul (hF 0)).sub (continuousOn_const.mul (hF 1))
 have h2 := Carl.diskInt_comb c1 (hF 2) 1 (-1)
 have h3 : Carl.diskInt (fun p => ∑ k, F k p) =
   Carl.diskInt (fun p => 1 * (1 * F 0 p - (-1) * F 1 p) - (-1) * F 2 p) :=
  Carl.diskInt_congr fun p _ => by
   rw [Fin.sum_univ_three]
   ring
 rw [h3, h2, h1, Fin.sum_univ_three]
 ring
lemma mB_symA_ne {a b : ℂ} {x y : ℝ} (hJ : 0 < a.re * b.im - a.im * b.re)
  (h : a * (x : ℂ) + b * (y : ℂ) = 0) : x = 0 /\ y = 0 := by
 have h1 := congrArg Complex.re h
 have h2 := congrArg Complex.im h
 simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
  Complex.ofReal_im, Complex.zero_re, Complex.zero_im, mul_zero, sub_zero, zero_add] at h1 h2
 constructor
 ·have h3 : (a.re * b.im - a.im * b.re) * x = 0 := by linear_combination b.im * h1 - b.re * h2
  exact (mul_eq_zero.mp h3).resolve_left hJ.ne'
 ·have h3 : (a.re * b.im - a.im * b.re) * y = 0 := by linear_combination a.re * h2 - a.im * h1
  exact (mul_eq_zero.mp h3).resolve_left hJ.ne'
lemma mB_pderivS_weight (j : Fin 2) {ψ : E2 -> ℝ} (hψ : ContDiff ℝ ∞ ψ) {l : ℝ} (hl : 0 < l)
  (m : ℝ) (q : E2) :
  pdS j (fun x => Real.exp (l * ψ x) / l - m) q = Real.exp (l * ψ q) * pdS j ψ q := by
 have hd : DifferentiableAt ℝ ψ q := (hψ.differentiable (by simp)).differentiableAt
 have h : HasFDerivAt (fun x => Real.exp (l * ψ x) / l - m)
   (l⁻¹ • (Real.exp (l * ψ q) • (l • fderiv ℝ ψ q))) q := by
  have h1 := (((hd.hasFDerivAt.const_mul l).exp).const_mul l⁻¹).sub_const m
  simpa only [div_eq_mul_inv, mul_comm] using h1
 unfold pdS
 rw [h.fderiv]
 simp only [smul_apply, smul_eq_mul]
 field_simp
lemma mB_pderivS_exp (j : Fin 2) {ψ : E2 -> ℝ} (hψ : ContDiff ℝ ∞ ψ) (l : ℝ) (q : E2) :
  pdS j (fun x => Real.exp (l * ψ x)) q = l * (Real.exp (l * ψ q) * pdS j ψ q) := by
 have hd : DifferentiableAt ℝ ψ q := (hψ.differentiable (by simp)).differentiableAt
 have h := (hd.hasFDerivAt.const_mul l).exp
 unfold pdS
 rw [h.fderiv]
 simp only [smul_apply, smul_eq_mul]
 ring
open ComplexConjugate in
lemma mB_weight {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {A B : E2 -> ℂ}
  (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hJ : ∀ p ∈ D2, 0 < jac A B p)
  {ψ : E2 -> ℝ} (hψ : ContDiff ℝ ∞ ψ) {S : Set E2} (hS : IsCompact S) (hSD : S ⊆ D2)
  (hd : ∀ p ∈ S, pdS 0 ψ p ≠ 0 ∨ pdS 1 ψ p ≠ 0) (hψ0 : ∀ p ∈ S, 0 <= ψ p)
  (K : ℝ) :
  ∃ l : ℝ, 0 < l /\ ∀ m : ℝ, ∀ p ∈ S,
   1 + K * ‖symA A B (fun q => Real.exp (l * ψ q) / l - m) p‖ <=
    divX A B (fun q => Real.exp (l * ψ q) / l - m) p := by
 have hψU : ContDiffOn ℝ ∞ ψ U := hψ.contDiffOn
 have hs : ContDiffOn ℝ ∞ (symA A B ψ) U :=
  (hA.mul (Carl.cd_ofReal (Carl.cdo_pdS hU hψU 0))).add
   (hB.mul (Carl.cd_ofReal (Carl.cdo_pdS hU hψU 1)))
 have hX : ContDiffOn ℝ ∞ (fldX A B ψ) U := Carl.cd_re ((Carl.cd_conj hs).mul hA)
 have hY : ContDiffOn ℝ ∞ (fldY A B ψ) U := Carl.cd_re ((Carl.cd_conj hs).mul hB)
 have hD : ContinuousOn (divX A B ψ) S :=
  ((Carl.cdo_pdS hU hX 0).add
   (Carl.cdo_pdS hU hY 1)).continuousOn.mono (hSD.trans hDU)
 have hsc : ContinuousOn (fun p => ‖symA A B ψ p‖) S :=
  (hs.continuousOn.mono (hSD.trans hDU)).norm
 have hne : ∀ p ∈ S, 0 < ‖symA A B ψ p‖ ^ 2 := by
  intro p hp
  refine pow_pos (norm_pos_iff.mpr fun h0 => ?_) 2
  have hj := hJ p (hSD hp)
  have hj' : 0 < (A p).re * (B p).im - (A p).im * (B p).re := by
   have : jac A B p = (A p).re * (B p).im - (A p).im * (B p).re := by
    simp only [jac, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
   rwa [this] at hj
  obtain ⟨h1, h2⟩ := mB_symA_ne hj' h0
  exact (hd p hp).elim (fun h => h h1) (fun h => h h2)
 have hgc : ContinuousOn (fun p => (1 + K * ‖symA A B ψ p‖ - divX A B ψ p) /
   ‖symA A B ψ p‖ ^ 2) S :=
  ((continuousOn_const.add (continuousOn_const.mul hsc)).sub hD).div (hsc.pow 2)
   (fun p hp => (hne p hp).ne')
 obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hgc
 refine ⟨max C 1, lt_max_of_lt_right one_pos, fun m p hp => ?_⟩
 have hl : 0 < max C 1 := lt_max_of_lt_right one_pos
 have h3 := (le_abs_self _).trans ((hC p hp).trans (le_max_left C 1))
 have h4 := (div_le_iff₀ (hne p hp)).mp h3
 generalize max C 1 = l at hl h4 ⊢
 have hsym : ∀ q, symA A B (fun x => Real.exp (l * ψ x) / l - m) q =
   (Real.exp (l * ψ q) : ℂ) * symA A B ψ q := by
  intro q
  unfold symA
  rw [mB_pderivS_weight 0 hψ hl m q, mB_pderivS_weight 1 hψ hl m q]
  push_cast
  ring
 have hfX : fldX A B (fun x => Real.exp (l * ψ x) / l - m) =
   fun q => Real.exp (l * ψ q) * fldX A B ψ q := by
  funext q
  unfold fldX
  rw [hsym q, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
 have hfY : fldY A B (fun x => Real.exp (l * ψ x) / l - m) =
   fun q => Real.exp (l * ψ q) * fldY A B ψ q := by
  funext q
  unfold fldY
  rw [hsym q, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
 have hn := hU.mem_nhds (hDU (hSD hp))
 have dX : DifferentiableAt ℝ (fldX A B ψ) p :=
  (hX.differentiableOn (by simp)).differentiableAt hn
 have dY : DifferentiableAt ℝ (fldY A B ψ) p :=
  (hY.differentiableOn (by simp)).differentiableAt hn
 have dE : DifferentiableAt ℝ (fun q => Real.exp (l * ψ q)) p :=
  (((hψ.differentiable (by simp)).differentiableAt).const_mul l).exp
 have hsq : pdS 0 ψ p * fldX A B ψ p + pdS 1 ψ p * fldY A B ψ p =
   ‖symA A B ψ p‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [fldX, fldY, symA, Complex.add_re, Complex.add_im, Complex.mul_re,
   Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
 have hdiv : divX A B (fun x => Real.exp (l * ψ x) / l - m) p =
   Real.exp (l * ψ p) * (divX A B ψ p + l * ‖symA A B ψ p‖ ^ 2) := by
  rw [<- hsq]
  unfold divX
  rw [hfX, hfY, pdS_mul 0 dE dX, pdS_mul 1 dE dY, mB_pderivS_exp 0 hψ l p,
   mB_pderivS_exp 1 hψ l p]
  ring
 have he : 1 <= Real.exp (l * ψ p) := Real.one_le_exp (mul_nonneg hl.le (hψ0 p hp))
 rw [hdiv, hsym p, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
 have h6 : 1 + K * ‖symA A B ψ p‖ <= divX A B ψ p + l * ‖symA A B ψ p‖ ^ 2 := by linarith
 have h7 := mul_le_mul_of_nonneg_left h6 (zero_le_one.trans he)
 linarith
lemma mB_vanish {U : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {A B : E2 -> ℂ}
  (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hJ : ∀ p ∈ D2, 0 < jac A B p)
  {ψ : E2 -> ℝ} (hψ : ContDiff ℝ ∞ ψ) {S : Set E2} (hS : IsCompact S) (hSD : S ⊆ D2)
  (hd : ∀ p ∈ S, pdS 0 ψ p ≠ 0 ∨ pdS 1 ψ p ≠ 0) (hψ0 : ∀ p ∈ S, 0 <= ψ p)
  {f : Fin 3 -> E2 -> ℂ} (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U) (hf0 : ∀ k, ∀ p ∈ S1, f k p = 0)
  (hfS : ∀ k, ∀ p ∈ D2, f k p ≠ 0 -> p ∈ S) {M c : ℝ} (hM0 : 0 <= M)
  (hM : ∀ p ∈ D2, c < ψ p -> ∑ k, ‖opP A B (f k) p‖ ^ 2 <= M * ∑ k, ‖f k p‖ ^ 2) :
  ∀ p ∈ D2, c < ψ p -> ∀ k, f k p = 0 := by
 obtain ⟨K, hK0, hK⟩ := Carl.carleman_exp hU hDU hA hB hJ
 obtain ⟨l, hl, hw⟩ := mB_weight hU hDU hA hB hJ hψ hS hSD hd hψ0 K
 have hw' := hw (Real.exp (l * c) / l)
 obtain ⟨φ, hφe⟩ : ∃ φ : E2 -> ℝ, φ = fun q => Real.exp (l * ψ q) / l - Real.exp (l * c) / l :=
  ⟨_, rfl⟩
 rw [<- hφe] at hw'
 have hφs : ContDiff ℝ ∞ φ := by
  rw [hφe]
  exact ((contDiff_const.mul hψ).exp.div_const l).sub contDiff_const
 have hφpos : ∀ p, c < ψ p -> 0 < φ p := by
  intro p hp
  rw [hφe]
  exact sub_pos.mpr (div_lt_div_of_pos_right
   (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hp hl)) hl)
 have hφneg : ∀ p, ¬ c < ψ p -> φ p <= 0 := by
  intro p hp
  rw [hφe]
  exact sub_nonpos.mpr (div_le_div_of_nonneg_right
   (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (not_lt.mp hp) hl.le)) hl.le)
 have cφ : ContinuousOn φ D2 := hφs.continuous.continuousOn
 have cF : ∀ k, ContinuousOn (fun p => ‖f k p‖ ^ 2) D2 := fun k =>
  ((hf k).continuousOn.mono hDU).norm.pow 2
 have cG : ∀ k, ContinuousOn (fun p => ‖opP A B (f k) p‖ ^ 2) D2 := fun k =>
  ((((hA.mul (Carl.contDiffOn_pdC hU (hf k) 0)).add
   (hB.mul (Carl.contDiffOn_pdC hU (hf k) 1))).continuousOn.mono hDU).norm.pow 2)
 have cFs : ContinuousOn (fun p => ∑ k, ‖f k p‖ ^ 2) D2 :=
  continuousOn_finsetSum _ fun k _ => cF k
 have cGs : ContinuousOn (fun p => ∑ k, ‖opP A B (f k) p‖ ^ 2) D2 :=
  continuousOn_finsetSum _ fun k _ => cG k
 have cN : ContinuousOn (fun p => max (φ p) 0 * ∑ k, ‖f k p‖ ^ 2) D2 :=
  ((continuous_id.max continuous_const).comp_continuousOn cφ).mul cFs
 have key : ∀ τ : ℝ, 0 <= τ -> K ^ 2 <= 2 * τ -> 2 * M + 1 <= τ ->
   τ * Carl.diskInt (fun p => max (φ p) 0 * ∑ k, ‖f k p‖ ^ 2) <=
    2 * Carl.diskInt (fun p => ∑ k, ‖opP A B (f k) p‖ ^ 2) := by
  intro τ hτ0 hτK hτM
  have cE : ContinuousOn (fun p => Real.exp (τ * φ p) ^ 2) D2 :=
   ((continuousOn_const.mul cφ).rexp).pow 2
  have hk : ∀ k, τ * Carl.diskInt (fun p => Real.exp (τ * φ p) ^ 2 * ‖f k p‖ ^ 2) <=
    2 * Carl.diskInt (fun p => Real.exp (τ * φ p) ^ 2 * ‖opP A B (f k) p‖ ^ 2) := fun k =>
   hK φ hφs.contDiffOn (f k) (hf k) (hf0 k) (fun p hp hne => hw' p (hfS k p hp hne)) τ hτK
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [<- Finset.mul_sum, <- Finset.mul_sum,
   <- mB_diskInt_sum (F := fun k p => Real.exp (τ * φ p) ^ 2 * ‖f k p‖ ^ 2)
    (fun k => cE.mul (cF k)),
   <- mB_diskInt_sum (F := fun k p => Real.exp (τ * φ p) ^ 2 * ‖opP A B (f k) p‖ ^ 2)
    (fun k => cE.mul (cG k))] at hsum
  have cR : ContinuousOn (fun p => ∑ k, Real.exp (τ * φ p) ^ 2 * ‖f k p‖ ^ 2) D2 :=
   continuousOn_finsetSum _ fun k _ => cE.mul (cF k)
  have cL : ContinuousOn (fun p => ∑ k, Real.exp (τ * φ p) ^ 2 * ‖opP A B (f k) p‖ ^ 2) D2 :=
   continuousOn_finsetSum _ fun k _ => cE.mul (cG k)
  have cM : ContinuousOn (fun p => M * (∑ k, Real.exp (τ * φ p) ^ 2 * ‖f k p‖ ^ 2) -
    (-1) * ∑ k, ‖opP A B (f k) p‖ ^ 2) D2 :=
   (continuousOn_const.mul cR).sub (continuousOn_const.mul cGs)
  have h1 := Carl.diskInt_mono cL cM (fun p hp => by
   rw [<- Finset.mul_sum, <- Finset.mul_sum]
   have hG0 : 0 <= ∑ k, ‖opP A B (f k) p‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
   have hF0 : 0 <= ∑ k, ‖f k p‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
   by_cases hc : c < ψ p
   ·have h2 := mul_le_mul_of_nonneg_left (hM p hp hc) (sq_nonneg (Real.exp (τ * φ p)))
    linarith
   ·have h2 : Real.exp (τ * φ p) ^ 2 <= 1 := pow_le_one₀ (Real.exp_pos _).le
     (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hτ0 (hφneg p hc)))
    have h3 := mul_le_mul_of_nonneg_right h2 hG0
    have h4 := mul_nonneg hM0 (mul_nonneg (sq_nonneg (Real.exp (τ * φ p))) hF0)
    linarith)
  rw [Carl.diskInt_comb cR cGs M (-1)] at h1
  have h5 := Carl.diskInt_mono ((continuousOn_const.mul cN).sub (continuousOn_const.mul cN)) cR
   (F := fun p => τ * (max (φ p) 0 * ∑ k, ‖f k p‖ ^ 2) -
    0 * (max (φ p) 0 * ∑ k, ‖f k p‖ ^ 2)) (fun p _ => by
   rw [<- Finset.mul_sum]
   have hF0 : 0 <= ∑ k, ‖f k p‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
   have h6 : τ * max (φ p) 0 <= Real.exp (τ * φ p) ^ 2 := by
    rcases le_total (φ p) 0 with h | h
    ·rw [max_eq_right h, mul_zero]
     exact sq_nonneg _
    ·rw [max_eq_left h]
     have h7 := Real.add_one_le_exp (τ * φ p)
     have h8 := mul_nonneg hτ0 h
     nlinarith
   have h9 := mul_le_mul_of_nonneg_right h6 hF0
   linarith)
  rw [Carl.diskInt_comb cN cN τ 0] at h5
  have h10 := Carl.diskInt_mono
   ((continuousOn_const.mul cN).sub (continuousOn_const.mul cN)) cR
   (F := fun p => 0 * (max (φ p) 0 * ∑ k, ‖f k p‖ ^ 2) -
    0 * (max (φ p) 0 * ∑ k, ‖f k p‖ ^ 2)) (fun p _ => by
   have h11 : 0 <= ∑ k, Real.exp (τ * φ p) ^ 2 * ‖f k p‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => by positivity
   linarith)
  rw [Carl.diskInt_comb cN cN 0 0] at h10
  have h12 := mul_le_mul_of_nonneg_right hτM (show 0 <= Carl.diskInt (fun p =>
   ∑ k, Real.exp (τ * φ p) ^ 2 * ‖f k p‖ ^ 2) by linarith)
  linarith
 have hN : Carl.diskInt (fun p => max (φ p) 0 * ∑ k, ‖f k p‖ ^ 2) <= 0 := by
  by_contra hcon
  have hpos := not_le.mp hcon
  generalize Carl.diskInt (fun p => max (φ p) 0 * ∑ k, ‖f k p‖ ^ 2) = N at key hpos
  generalize Carl.diskInt (fun p => ∑ k, ‖opP A B (f k) p‖ ^ 2) = G at key
  have hq : 0 <= 2 * |G| / N := by positivity
  have h1 := key (K ^ 2 + 2 * |M| + 1 + 2 * |G| / N) (by positivity)
   (by nlinarith [sq_nonneg K, abs_nonneg M])
   (by nlinarith [sq_nonneg K, le_abs_self M])
  have h2 : 2 * |G| / N * N = 2 * |G| := div_mul_cancel₀ _ hpos.ne'
  have h3 : 0 < (K ^ 2 + 2 * |M| + 1) * N := by positivity
  have h4 := le_abs_self G
  nlinarith
 have hz := Carl.diskInt_zero cN (fun p _ => mul_nonneg (le_max_right _ _)
  (Finset.sum_nonneg fun k _ => sq_nonneg _)) hN
 intro p hp hc k
 have h1 := (mul_eq_zero.mp (hz p hp)).resolve_left
  (lt_max_of_lt_left (hφpos p hc)).ne'
 have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖f k p‖).mp h1 k
  (Finset.mem_univ k)
 exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
lemma mB_opP_congr {A B f g : E2 -> ℂ} {p : E2} (h : f =ᶠ[𝓝 p] g) :
  opP A B f p = opP A B g p := by
 unfold opP pdC
 rw [h.fderiv_eq]
lemma mB_core {U V : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {A B : E2 -> ℂ}
  (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hJ : ∀ p ∈ D2, 0 < jac A B p)
  (hV : IsOpen V) {r : Fin 3 -> E2 -> ℂ} (hr : ∀ k, ContDiffOn ℝ ∞ (r k) V)
  {κ : E2 -> ℝ} (hκ : ContinuousOn κ (V ∩ D2))
  (hM : ∀ p ∈ V ∩ D2, ∑ k, ‖opP A B (r k) p‖ ^ 2 <= κ p * ∑ k, ‖r k p‖ ^ 2)
  {ψ : E2 -> ℝ} (hψ : ContDiff ℝ ∞ ψ) {S : Set E2} (hS : IsCompact S) (hSD : S ⊆ D2)
  (hd : ∀ p ∈ S, pdS 0 ψ p ≠ 0 ∨ pdS 1 ψ p ≠ 0) (hψ0 : ∀ p ∈ S, 0 <= ψ p)
  {c : ℝ} {χ : E2 -> ℝ} (hχ : ContDiff ℝ ∞ χ) {W Q : Set E2} (hW : IsOpen W)
  (hW0 : ∀ p ∈ W, χ p = 0) (hVW : ∀ p ∈ D2, p ∈ V ∨ p ∈ W)
  (hb : ∀ k, ∀ p ∈ S1, χ p = 0 ∨ r k p = 0)
  (hS' : ∀ k, ∀ p ∈ D2, χ p ≠ 0 -> r k p ≠ 0 -> p ∈ S)
  (hQ : IsCompact Q) (hQV : Q ⊆ V ∩ D2)
  (h1 : ∀ p ∈ D2, c < ψ p -> p ∈ Q /\ ∀ᶠ q in 𝓝 p, χ q = 1) :
  ∀ p ∈ D2, c < ψ p -> ∀ k, r k p = 0 := by
 obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn (hκ.mono hQV)
 have hf : ∀ k, ContDiffOn ℝ ∞ (fun q => χ q • r k q) (U ∩ (V ∪ W)) := by
  intro k p hp
  rcases hp.2 with h | h
  ·exact (hχ.contDiffAt.smul ((hr k).contDiffAt (hV.mem_nhds h))).contDiffWithinAt
  ·have h2 : (fun q => χ q • r k q) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hW.mem_nhds h] with q hq
    rw [hW0 q hq, zero_smul]
   exact (contDiffAt_const.congr_of_eventuallyEq h2).contDiffWithinAt
 have heq : ∀ p ∈ D2, c < ψ p -> ∀ k, (fun q => χ q • r k q) =ᶠ[𝓝 p] r k := by
  intro p hp hc k
  filter_upwards [(h1 p hp hc).2] with q hq
  rw [hq, one_smul]
 have h := mB_vanish (hU.inter (hV.union hW)) (fun p hp => ⟨hDU hp, hVW p hp⟩)
  (hA.mono inter_subset_left) (hB.mono inter_subset_left) hJ hψ hS hSD hd hψ0 hf
  (fun k p hp => by
   rcases hb k p hp with h | h
   ·rw [h, zero_smul]
   ·rw [h, smul_zero])
  (fun k p hp hne => hS' k p hp (fun h0 => hne (by rw [h0, zero_smul]))
   (fun h0 => hne (by rw [h0, smul_zero]))) (M := max C 0) (c := c) (le_max_right _ _)
  (fun p hp hc => by
   have hQp := (h1 p hp hc).1
   have e1 : ∀ k, opP A B (fun q => χ q • r k q) p = opP A B (r k) p := fun k =>
    mB_opP_congr (heq p hp hc k)
   have e2 : ∀ k, χ p • r k p = r k p := fun k => (heq p hp hc k).self_of_nhds
   simp only [e1, e2]
   refine (hM p (hQV hQp)).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun k _ => sq_nonneg _))
   exact ((le_abs_self _).trans (hC p hQp)).trans (le_max_left _ _))
 intro p hp hc k
 rw [<- (heq p hp hc k).self_of_nhds]
 exact h p hp hc k
lemma mB_contDiff_quad (b s : ℝ) (c : E2) :
  ContDiff ℝ ∞ (fun q : E2 => b + s * ‖q - c‖ ^ 2) :=
 contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
lemma mB_pderivS_quad (j : Fin 2) (b s : ℝ) (c p : E2) :
  pdS j (fun q : E2 => b + s * ‖q - c‖ ^ 2) p = s * (2 * (p j - c j)) := by
 have h : HasFDerivAt (fun q : E2 => b + s * ‖q - c‖ ^ 2)
   (s • (2 • (innerSL ℝ (p - c)).comp (ContinuousLinearMap.id ℝ E2))) p :=
  ((((hasFDerivAt_id p).sub_const c).norm_sq).const_mul s).const_add b
 unfold pdS
 rw [h.fderiv]
 simp [EuclideanSpace.inner_single_right]
lemma mB_quad_ne (b : ℝ) {s : ℝ} (hs : s ≠ 0) {c p : E2} (hp : p ≠ c) :
  pdS 0 (fun q : E2 => b + s * ‖q - c‖ ^ 2) p ≠ 0 ∨
   pdS 1 (fun q : E2 => b + s * ‖q - c‖ ^ 2) p ≠ 0 := by
 rw [mB_pderivS_quad, mB_pderivS_quad]
 by_contra hcon
 rw [not_or, not_not, not_not] at hcon
 refine hp (PiLp.ext fun i => ?_)
 have h0 := (mul_eq_zero.mp hcon.1).resolve_left hs
 have h1 := (mul_eq_zero.mp hcon.2).resolve_left hs
 fin_cases i
 ·change p 0 = c 0
  linarith
 ·change p 1 = c 1
  linarith
lemma mB_cutoff (c : E2) (s : ℝ) {a b : ℝ} (hab : a < b) :
  ∃ χ : E2 -> ℝ, ContDiff ℝ ∞ χ /\ (∀ q, s * ‖q - c‖ ^ 2 <= a -> χ q = 0) /\
   ∀ q, b <= s * ‖q - c‖ ^ 2 -> χ q = 1 := by
 refine ⟨fun q => Real.smoothTransition ((-a + s * ‖q - c‖ ^ 2) / (b - a)),
  Real.smoothTransition.contDiff.comp ((mB_contDiff_quad (-a) s c).div_const (b - a)),
  fun q hq => ?_, fun q hq => ?_⟩
 ·exact Real.smoothTransition.zero_of_nonpos
   (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le)
 ·exact Real.smoothTransition.one_of_one_le
   ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))
theorem uc_collar {U V : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {A B : E2 -> ℂ}
  (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hJ : ∀ p ∈ D2, 0 < jac A B p)
  (hV : IsOpen V) (hSV : S1 ⊆ V) {r : Fin 3 -> E2 -> ℂ} (hr : ∀ k, ContDiffOn ℝ ∞ (r k) V)
  (hr0 : ∀ k, ∀ p ∈ S1, r k p = 0) {κ : E2 -> ℝ} (hκ : ContinuousOn κ (V ∩ D2))
  (hM : ∀ p ∈ V ∩ D2, ∑ k, ‖opP A B (r k) p‖ ^ 2 <= κ p * ∑ k, ‖r k p‖ ^ 2) :
  ∃ ε : ℝ, 0 < ε /\ ε < 1 /\ ∀ p : E2, 1 - ε < ‖p‖ -> ‖p‖ <= 1 -> p ∈ V /\ ∀ k, r k p = 0 := by
 obtain ⟨δ, hδ, hδV⟩ := (isCompact_sphere (0 : E2) 1).exists_thickening_subset_open hV hSV
 obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e /\ 3 * e < δ /\ 3 * e < 1 :=
  ⟨min δ 1 / 4, by positivity, by linarith [min_le_left δ 1], by linarith [min_le_right δ 1]⟩
 have hD : ∀ p : E2, p ∈ D2 ↔ ‖p‖ <= 1 := fun p => by
  rw [D2, Metric.mem_closedBall, dist_zero_right]
 have hcol : ∀ p : E2, 1 - 3 * e < ‖p‖ -> ‖p‖ <= 1 -> p ∈ V := by
  intro p hp hp1
  have hpos : 0 < ‖p‖ := by linarith
  refine hδV (Metric.mem_thickening_iff.mpr ⟨‖p‖⁻¹ • p, ?_, ?_⟩)
  ·rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  ·have h1 : p - ‖p‖⁻¹ • p = (1 - ‖p‖⁻¹) • p := by rw [sub_smul, one_smul]
   have h2 : |1 - ‖p‖⁻¹| * ‖p‖ = 1 - ‖p‖ := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hpos).mpr hp1)), neg_sub, sub_mul,
     inv_mul_cancel₀ hpos.ne', one_mul]
   rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, h2]
   linarith
 obtain ⟨χ, hχ, hχ0, hχ1⟩ := mB_cutoff (0 : E2) 1
  (show (1 - 2 * e) ^ 2 < (1 - e) ^ 2 by nlinarith)
 simp only [sub_zero, one_mul] at hχ0 hχ1
 have hsq : ∀ {a : ℝ} (q : E2), 0 <= a -> a < ‖q‖ -> a ^ 2 < ‖q‖ ^ 2 := fun q ha h =>
  pow_lt_pow_left₀ h ha two_ne_zero
 have hsq' : ∀ {a : ℝ} (q : E2), 0 <= a -> a ^ 2 < ‖q‖ ^ 2 -> a < ‖q‖ := fun q _ h =>
  lt_of_pow_lt_pow_left₀ 2 (norm_nonneg q) h
 have hcpt : IsCompact (D2 ∩ {p : E2 | 1 - 2 * e <= ‖p‖}) :=
  (isCompact_closedBall (0 : E2) 1).inter_right (isClosed_le continuous_const continuous_norm)
 have hSV' : D2 ∩ {p : E2 | 1 - 2 * e <= ‖p‖} ⊆ V ∩ D2 := fun p hp =>
  ⟨hcol p (by linarith [hp.2.out]) ((hD p).mp hp.1), hp.1⟩
 have hmain := mB_core hU hDU hA hB hJ hV hr hκ hM (mB_contDiff_quad 0 1 0) hcpt
  inter_subset_left
  (fun p hp => mB_quad_ne 0 one_ne_zero (fun h0 => by
   have h1 := hp.2.out
   rw [h0, norm_zero] at h1
   linarith))
  (fun p _ => by positivity) (c := (1 - e) ^ 2) hχ
  (W := {p : E2 | ‖p‖ < 1 - 2 * e}) (isOpen_lt continuous_norm continuous_const)
  (fun p hp => hχ0 p (pow_le_pow_left₀ (norm_nonneg p) hp.out.le 2))
  (fun p hp => by
   rcases lt_or_ge ‖p‖ (1 - 2 * e) with h | h
   ·exact Or.inr h
   ·exact Or.inl (hSV' ⟨hp, h⟩).1)
  (fun k p hp => Or.inr (hr0 k p hp))
  (fun k p hp h _ => ⟨hp, by
   by_contra hcon
   exact h (hχ0 p (pow_le_pow_left₀ (norm_nonneg p) (not_le.mp hcon).le 2))⟩)
  hcpt hSV'
  (fun p hp hc => by
   rw [zero_add, one_mul, sub_zero] at hc
   have h1 := hsq' p (by linarith) hc
   refine ⟨⟨hp, ?_⟩, ?_⟩
   ·change 1 - 2 * e <= ‖p‖
    linarith
   ·filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with q hq
    exact hχ1 q (hsq q (by linarith) hq).le)
 refine ⟨e, he0, by linarith, fun p hp hp1 => ⟨hcol p (by linarith) hp1, ?_⟩⟩
 refine hmain p ((hD p).mpr hp1) ?_
 rw [zero_add, one_mul, sub_zero]
 exact hsq p (by linarith) hp
lemma mB_local {U V : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {A B : E2 -> ℂ}
  (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hJ : ∀ p ∈ D2, 0 < jac A B p)
  (hV : IsOpen V) {r : Fin 3 -> E2 -> ℂ} (hr : ∀ k, ContDiffOn ℝ ∞ (r k) V)
  {κ : E2 -> ℝ} (hκ : ContinuousOn κ (V ∩ D2))
  (hM : ∀ p ∈ V ∩ D2, ∑ k, ‖opP A B (r k) p‖ ^ 2 <= κ p * ∑ k, ‖r k p‖ ^ 2)
  {c : E2} {R1 R2 : ℝ} (hR1 : 0 < R1) (hcV : Metric.closedBall c R2 ⊆ V)
  (hcB : Metric.closedBall c R2 ⊆ Metric.ball 0 1)
  (h0 : ∀ q ∈ Metric.ball c R1, ∀ k, r k q = 0) :
  ∀ p ∈ Metric.ball c R2, ∀ k, r k p = 0 := by
 intro p hp
 rw [Metric.mem_ball, dist_eq_norm] at hp
 obtain ⟨b, hb1, hb2⟩ := exists_between hp
 obtain ⟨a, ha1, ha2⟩ := exists_between hb2
 have hb0 : 0 < b := (norm_nonneg _).trans_lt hb1
 have hBD : Metric.closedBall c R2 ⊆ D2 := hcB.trans Metric.ball_subset_closedBall
 have hc1 : ‖c‖ < 1 := by
  have h := hcB (Metric.mem_closedBall_self (by linarith))
  rwa [mem_ball_zero_iff] at h
 have hD : ∀ q : E2, q ∈ D2 -> ‖q‖ <= 1 := fun q hq => by
  rwa [D2, Metric.mem_closedBall, dist_zero_right] at hq
 have cn : Continuous (fun q : E2 => ‖q - c‖) := (continuous_id.sub continuous_const).norm
 obtain ⟨χ, hχ, hχ0, hχ1⟩ := mB_cutoff c (-1)
  (show -(a ^ 2) < -(b ^ 2) by nlinarith)
 have hχ0' : ∀ q, a <= ‖q - c‖ -> χ q = 0 := fun q hq => hχ0 q (by
  have := pow_le_pow_left₀ (by linarith) hq 2
  linarith)
 have hχ1' : ∀ q, ‖q - c‖ <= b -> χ q = 1 := fun q hq => hχ1 q (by
  have := pow_le_pow_left₀ (norm_nonneg _) hq 2
  linarith)
 have hball : ∀ q, ‖q - c‖ <= a -> q ∈ Metric.closedBall c R2 := fun q hq => by
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith
 have hmain := mB_core hU hDU hA hB hJ hV hr hκ hM (mB_contDiff_quad 16 (-1) c)
  (S := D2 ∩ {q : E2 | R1 <= ‖q - c‖})
  ((isCompact_closedBall (0 : E2) 1).inter_right (isClosed_le continuous_const cn))
  inter_subset_left
  (fun q hq => mB_quad_ne 16 (by norm_num) (fun h1 => by
   have h2 := hq.2.out
   rw [h1, sub_self, norm_zero] at h2
   linarith))
  (fun q hq => by
   have h1 := norm_sub_le q c
   have h2 := hD q hq.1
   have h3 : ‖q - c‖ ^ 2 <= 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
   linarith)
  (c := 16 - b ^ 2) hχ (W := {q : E2 | a < ‖q - c‖}) (isOpen_lt continuous_const cn)
  (fun q hq => hχ0' q hq.out.le)
  (fun q _ => by
   rcases lt_or_ge a ‖q - c‖ with h | h
   ·exact Or.inr h
   ·exact Or.inl (hcV (hball q h)))
  (fun k q hq => Or.inl (hχ0' q (by
   by_contra hcon
   have h1 := hcB (hball q (not_le.mp hcon).le)
   rw [mem_ball_zero_iff] at h1
   rw [S1, mem_sphere_zero_iff_norm] at hq
   linarith)))
  (fun k q hq _ h => ⟨hq, by
   by_contra hcon
   exact h (h0 q (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact not_le.mp hcon) k)⟩)
  (Q := Metric.closedBall c a) (isCompact_closedBall c a)
  (fun q hq => by
   rw [Metric.mem_closedBall, dist_eq_norm] at hq
   exact ⟨hcV (hball q hq), hBD (hball q hq)⟩)
  (fun q _ hc => by
   have h1 : ‖q - c‖ < b := lt_of_pow_lt_pow_left₀ 2 hb0.le (by linarith)
   refine ⟨?_, ?_⟩
   ·rw [Metric.mem_closedBall, dist_eq_norm]
    linarith
   ·filter_upwards [(isOpen_lt cn continuous_const).mem_nhds h1] with x hx
    exact hχ1' x (le_of_lt hx))
 refine hmain p (hBD (hball p (by linarith))) ?_
 have h1 := pow_lt_pow_left₀ hb1 (norm_nonneg _) two_ne_zero
 linarith
theorem uc_conn {U V Ω : Set E2} (hU : IsOpen U) (hDU : D2 ⊆ U) {A B : E2 -> ℂ}
  (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hJ : ∀ p ∈ D2, 0 < jac A B p)
  (hV : IsOpen V) {r : Fin 3 -> E2 -> ℂ} (hr : ∀ k, ContDiffOn ℝ ∞ (r k) V)
  {κ : E2 -> ℝ} (hκ : ContinuousOn κ (V ∩ D2))
  (hM : ∀ p ∈ V ∩ D2, ∑ k, ‖opP A B (r k) p‖ ^ 2 <= κ p * ∑ k, ‖r k p‖ ^ 2)
  (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hΩV : Ω ⊆ V) (hΩB : Ω ⊆ Metric.ball 0 1)
  {q : E2} (hq : q ∈ Ω) (hq0 : ∀ᶠ p in 𝓝 q, ∀ k, r k p = 0) :
  ∀ p ∈ Ω, ∀ k, r k p = 0 := by
 have hZ : IsOpen {x : E2 | ∀ᶠ p in 𝓝 x, ∀ k, r k p = 0} := isOpen_setOfPred_eventually_nhds
 have hsub : Ω ⊆ {x : E2 | ∀ᶠ p in 𝓝 x, ∀ k, r k p = 0} := by
  refine hΩc.subset_of_closure_inter_subset hZ ⟨q, hq, hq0⟩ ?_
  rintro x ⟨hx, hxΩ⟩
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
  obtain ⟨c, hc, hcx⟩ := Metric.mem_closure_iff.mp hx (δ / 4) (by linarith)
  obtain ⟨R1, hR1, hR⟩ := Metric.eventually_nhds_iff_ball.mp hc
  have hcb : Metric.closedBall c (δ / 2) ⊆ Ω := by
   intro y hy
   refine hδΩ ?_
   rw [Metric.mem_closedBall] at hy
   rw [Metric.mem_ball]
   have h1 := dist_triangle y c x
   rw [dist_comm c x] at h1
   linarith
  have h := mB_local hU hDU hA hB hJ hV hr hκ hM hR1 (hcb.trans hΩV) (hcb.trans hΩB) hR
  have hx1 : x ∈ Metric.ball c (δ / 2) := by
   rw [Metric.mem_ball]
   linarith
  exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx1) h
 intro p hp
 exact (hsub hp).self_of_nhds
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
lemma mC_exp_const {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {g : A -> ℂ}
  (hg : Continuous g) (h : ∀ a a', Complex.exp (g a) = Complex.exp (g a')) (a a' : A) :
  g a = g a' :=
 Complex.isCoveringMap_exp.const_of_comp hg (fun a a' => Subtype.ext (h a a')) a a'
lemma mC_circle_log {ρ : ℝ} {q : ℂ} (hq : ‖q‖ < ρ) :
  ∃ m : ℝ -> ℂ, Continuous m /\ m (2 * π) = m 0 + 2 * π * Complex.I /\
   ∀ θ : ℝ, Complex.exp (m θ) = ρ * Complex.exp (θ * Complex.I) - q := by
 have hρ : 0 < ρ := (norm_nonneg q).trans_lt hq
 have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
 have hsl : ∀ θ : ℝ, 1 - q * Complex.exp (-(θ * Complex.I)) / ρ ∈ Complex.slitPlane := by
  intro θ
  left
  have h1 : ‖q * Complex.exp (-(θ * Complex.I)) / ρ‖ < 1 := by
   have h2 : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
   rw [norm_div, norm_mul, h2, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, div_lt_one hρ]
   exact hq
  have h3 := (Complex.re_le_norm (q * Complex.exp (-(θ * Complex.I)) / ρ)).trans_lt h1
  rw [Complex.sub_re, Complex.one_re]
  linarith
 refine ⟨fun θ => Complex.log ρ + θ * Complex.I +
  Complex.log (1 - q * Complex.exp (-(θ * Complex.I)) / ρ), ?_, ?_, ?_⟩
 ·refine (by fun_prop : Continuous fun θ : ℝ => Complex.log ρ + θ * Complex.I).add ?_
  exact Continuous.clog (by fun_prop) hsl
 ·have h4 : Complex.exp (-(((2 * π : ℝ) : ℂ) * Complex.I)) = 1 := by
   rw [Complex.exp_neg]
   push_cast
   rw [Complex.exp_two_pi_mul_I, inv_one]
  simp only [h4]
  push_cast
  simp
  ring
 ·intro θ
  have h5 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
   rw [<- Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hρc,
   Complex.exp_log (Complex.slitPlane_ne_zero (hsl θ))]
  field_simp
  linear_combination (-q) * h5
lemma mC_winding {ρ : ℝ} {q c : ℂ} (hq : ‖q‖ < ρ) (h : ℝ × ℝ -> ℂ) (hc : Continuous h)
  (hne : ∀ x, h x ≠ 0) (h0 : ∀ θ, h (0, θ) = c)
  (hper : ∀ s, h (s, 2 * π) = h (s, 0))
  (h1 : ∀ θ : ℝ, h (1, θ) = ρ * Complex.exp (θ * Complex.I) - q) : False := by
 obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
  (⟨fun x => ⟨h x, hne x⟩, hc.subtype_mk hne⟩ : C(ℝ × ℝ, {z : ℂ // z ≠ 0})) (0, 0)
  (Complex.log (h (0, 0))) (Subtype.ext (Complex.exp_log (hne _)))
 have hexp : ∀ x, Complex.exp (L x) = h x := fun x => congrArg Subtype.val (congrFun hL x)
 obtain ⟨m, hm, hm2, hme⟩ := mC_circle_log hq
 have e0 : L (0, 2 * π) = L (0, 0) :=
  mC_exp_const (g := fun θ : ℝ => L (0, θ)) (by fun_prop)
   (fun a a' => by simp only [hexp, h0]) (2 * π) 0
 have e1 : L (0, 2 * π) - L (0, 0) = L (1, 2 * π) - L (1, 0) :=
  mC_exp_const (g := fun s : ℝ => L (s, 2 * π) - L (s, 0)) (by fun_prop)
   (fun a a' => by simp only [Complex.exp_sub, hexp, hper, div_self (hne _)]) 0 1
 have e2 : L (1, 2 * π) - m (2 * π) = L (1, 0) - m 0 :=
  mC_exp_const (g := fun θ : ℝ => L (1, θ) - m θ) (by fun_prop)
   (fun a a' => by
    have h3 : ∀ θ : ℝ, h (1, θ) = Complex.exp (m θ) := fun θ => by rw [h1, hme]
    simp only [Complex.exp_sub, hexp, h3, div_self (Complex.exp_ne_zero _)]) (2 * π) 0
 have h6 : (2 * π * Complex.I : ℂ) = 0 := by
  linear_combination e0 - e1 - e2 - hm2
 exact Complex.two_pi_I_ne_zero h6
lemma mC_covering {F : E2 -> E2} {Ω : Set E2} (hΩ : IsOpen Ω) (hF : ContinuousOn F Ω)
  (hmaps : MapsTo F Ω (Metric.ball 0 1)) (hloc : IsLocalHomeomorphOn F Ω)
  (hprop : ∀ r < 1, IsCompact (Ω ∩ F ⁻¹' Metric.closedBall 0 r)) :
  IsCoveringMap (hmaps.restrict F Ω (Metric.ball 0 1)) := by
 have hcont : Continuous (hmaps.restrict F Ω (Metric.ball 0 1)) := hF.mapsToRestrict hmaps
 have hlh : IsLocalHomeomorph (hmaps.restrict F Ω (Metric.ball 0 1)) := by
  refine IsLocalHomeomorph.of_comp (g := (Subtype.val : Metric.ball (0 : E2) 1 -> E2)) ?_
   Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph hcont
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  exact hloc.comp (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
   hΩ.isOpenEmbedding_subtypeVal.isLocalHomeomorph) (fun x _ => x.2)
 have : LocallyCompactSpace (Metric.ball (0 : E2) 1) :=
  Metric.isOpen_ball.locallyCompactSpace
 have hproper : IsProperMap (hmaps.restrict F Ω (Metric.ball 0 1)) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩
  obtain ⟨r, hr, hKr⟩ : ∃ r < (1 : ℝ), ∀ y ∈ K, ‖(y : E2)‖ <= r := by
   rcases K.eq_empty_or_nonempty with rfl | hne
   ·exact ⟨0, one_pos, by simp⟩
   ·obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne
     (f := fun y : Metric.ball (0 : E2) 1 => ‖(y : E2)‖) (by fun_prop)
    exact ⟨‖(y : E2)‖, mem_ball_zero_iff.1 y.2, fun z hz => isMaxOn_iff.1 hmax z hz⟩
  have hcpt : IsCompact ((Subtype.val : Ω -> E2) ⁻¹' (Ω ∩ F ⁻¹' Metric.closedBall 0 r)) := by
   rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, <- inter_assoc, inter_self]
   exact hprop r hr
  refine hcpt.of_isClosed_subset (hK.isClosed.preimage hcont) fun x hx => ?_
  have h1 := hKr (hmaps.restrict F Ω (Metric.ball 0 1) x) hx
  rw [MapsTo.val_restrict_apply] at h1
  exact ⟨x.2, mem_closedBall_zero_iff.2 h1⟩
 rw [isCoveringMap_iff_isCoveringMapOn_univ]
 refine hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => ?_) ?_
 ·exact (hproper.isCompact_preimage isCompact_singleton).finite
   (.of_openPartialHomeomorph _ subset_rfl fun x _ => by
    obtain ⟨e, he, h⟩ := hlh x
    exact ⟨e, he, h.symm⟩)
 ·exact (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hlh)
lemma mC_section {F : E2 -> E2} {Ω : Set E2} (hΩ : IsOpen Ω)
  (hconn : IsConnected Ω) (hF : ContinuousOn F Ω)
  (hmaps : MapsTo F Ω (Metric.ball 0 1)) (hloc : IsLocalHomeomorphOn F Ω)
  (hprop : ∀ r < 1, IsCompact (Ω ∩ F ⁻¹' Metric.closedBall 0 r)) :
  ∃ G : Metric.ball (0 : E2) 1 -> E2, Continuous G /\ (∀ y, G y ∈ Ω) /\ (∀ y, F (G y) = y) /\
   ∀ x (hx : x ∈ Ω), G ⟨F x, hmaps hx⟩ = x := by
 have hcov := mC_covering hΩ hF hmaps hloc hprop
 obtain ⟨x₀, hx₀⟩ := hconn.nonempty
 have : ConnectedSpace Ω := isConnected_iff_connectedSpace.1 hconn
 have : ContractibleSpace (Metric.ball (0 : E2) 1) :=
  (convex_ball (0 : E2) 1).contractibleSpace (Metric.nonempty_ball.2 one_pos)
 have : LocallyPathConnectedSpace (Metric.ball (0 : E2) 1) :=
  Metric.isOpen_ball.locallyPathConnectedSpace
 obtain ⟨G, ⟨hG0, hG⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
  (ContinuousMap.id (Metric.ball (0 : E2) 1)) (hmaps.restrict F Ω (Metric.ball 0 1) ⟨x₀, hx₀⟩)
  ⟨x₀, hx₀⟩ rfl
 have hinv : (fun x => G (hmaps.restrict F Ω (Metric.ball 0 1) x)) = id := by
  refine hcov.eq_of_comp_eq (G.continuous.comp hcov.continuous) continuous_id ?_ ⟨x₀, hx₀⟩ hG0
  ext1 x
  exact congrFun hG (hmaps.restrict F Ω (Metric.ball 0 1) x)
 refine ⟨fun y => G y, by fun_prop, fun y => (G y).2, fun y => ?_, fun x hx => ?_⟩
 ·exact congrArg Subtype.val (congrFun hG y)
 ·exact congrArg Subtype.val (congrFun hinv ⟨x, hx⟩)
theorem topo_disk {F : E2 -> E2} {Ω : Set E2} (hΩ : IsOpen Ω) (hsub : Ω ⊆ Metric.ball 0 1)
  (hconn : IsConnected Ω) {ε : ℝ} (hε : 0 < ε)
  (hcol : ∀ p : E2, 1 - ε < ‖p‖ -> ‖p‖ < 1 -> p ∈ Ω) (hF : ContinuousOn F Ω)
  (hmaps : MapsTo F Ω (Metric.ball 0 1)) (hloc : IsLocalHomeomorphOn F Ω)
  (hprop : ∀ r < 1, IsCompact (Ω ∩ F ⁻¹' Metric.closedBall 0 r)) :
  Ω = Metric.ball 0 1 /\ F '' Ω = Metric.ball 0 1 := by
 obtain ⟨G, hG, hGΩ, hFG, hGF⟩ := mC_section hΩ hconn hF hmaps hloc hprop
 have himg : F '' Ω = Metric.ball 0 1 :=
  subset_antisymm hmaps.image_subset fun y hy => ⟨G ⟨y, hy⟩, hGΩ _, hFG ⟨y, hy⟩⟩
 refine ⟨subset_antisymm hsub fun q hq => ?_, himg⟩
 by_contra hqΩ
 obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ, max ‖q‖ (1 - ε) < ρ /\ ρ < 1 :=
  exists_between (max_lt (mem_ball_zero_iff.1 hq) (by linarith))
 have hqρ : ‖q‖ < ρ := (le_max_left _ _).trans_lt hρ1
 have hερ : 1 - ε < ρ := (le_max_right _ _).trans_lt hρ1
 have hρ0 : 0 < ρ := (norm_nonneg q).trans_lt hqρ
 obtain ⟨e⟩ : Nonempty (ℂ ≃ₗᵢ[ℝ] E2) := ⟨Complex.orthonormalBasisOneI.repr⟩
 let c : ℝ -> E2 := fun θ => e (ρ * Complex.exp (θ * Complex.I))
 have hc : Continuous c := e.continuous.comp (by fun_prop)
 have hcn : ∀ θ, ‖c θ‖ = ρ := fun θ => by
  simp only [c, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
   Complex.norm_real, Real.norm_of_nonneg hρ0.le]
 have hcΩ : ∀ θ, c θ ∈ Ω := fun θ => hcol _ (by rw [hcn]; exact hερ) (by rw [hcn]; exact hρ2)
 have hFc : Continuous fun θ => F (c θ) := hF.comp_continuous hc hcΩ
 have hb : ∀ x : ℝ × ℝ, max 0 (min x.1 1) • F (c x.2) ∈ Metric.ball (0 : E2) 1 := fun x => by
  have h1 : ‖F (c x.2)‖ < 1 := mem_ball_zero_iff.1 (hmaps (hcΩ x.2))
  have h2 : max 0 (min x.1 1) <= 1 := max_le zero_le_one (min_le_right _ _)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans_lt h1
 have hbc : Continuous fun x : ℝ × ℝ => max 0 (min x.1 1) • F (c x.2) :=
  (by fun_prop : Continuous fun x : ℝ × ℝ => max 0 (min x.1 1)).smul (hFc.comp continuous_snd)
 refine mC_winding (ρ := ρ) (q := e.symm q)
  (c := e.symm (G ⟨0, Metric.mem_ball_self one_pos⟩) - e.symm q)
  (by rw [LinearIsometryEquiv.norm_map]; exact hqρ)
  (fun x => e.symm (G ⟨_, hb x⟩) - e.symm q)
  ((e.symm.continuous.comp (hG.comp (hbc.subtype_mk hb))).sub continuous_const)
  (fun x hx => ?_) (fun θ => ?_) (fun s => ?_) (fun θ => ?_)
 ·have h3 : G ⟨_, hb x⟩ = q := e.symm.injective (sub_eq_zero.1 hx)
  exact hqΩ (h3 ▸ hGΩ _)
 ·congr 3
  exact Subtype.ext (by simp)
 ·have h4 : c (2 * π) = c 0 := by
   simp only [c]
   push_cast
   rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]
  congr 3
  exact Subtype.ext (by simp only [h4])
 ·have h5 : G ⟨_, hb (1, θ)⟩ = c θ :=
   (congrArg G (Subtype.ext (by simp))).trans (hGF (c θ) (hcΩ θ))
  simp only [h5]
  simp only [c, LinearIsometryEquiv.symm_apply_apply]
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 OMA.P_mo_510794_Geo MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
theorem mD1_lip {n p β : ℂ -> ℂ}
  (hn : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (H3.wir (p z) (β z)) z)
  (hp : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖p z - 1‖ <= 1 / 100)
  (hβ : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖β z‖ <= 12 / 100) {z w : ℂ}
  (hz : ‖z‖ <= 3 / 2) (hw : ‖w‖ <= 3 / 2) :
  ‖(n z - z) - (n w - w)‖ <= 15 / 100 * ‖z - w‖ := by
 have hd : ∀ x ∈ Metric.closedBall (0 : ℂ) (3 / 2), HasFDerivWithinAt (fun y => n y - y)
   (H3.wir (p x) (β x) - ContinuousLinearMap.id ℝ ℂ) (Metric.closedBall 0 (3 / 2)) x := by
  intro x hx
  have hx' : ‖x‖ <= 3 / 2 := by simpa using hx
  exact ((hn x (hx'.trans_lt (by norm_num))).sub (hasFDerivAt_id x)).hasFDerivWithinAt
 have hb : ∀ x ∈ Metric.closedBall (0 : ℂ) (3 / 2),
   ‖H3.wir (p x) (β x) - ContinuousLinearMap.id ℝ ℂ‖ <= 15 / 100 := by
  intro x hx
  have hx' : ‖x‖ <= 3 / 2 := by simpa using hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have e : (H3.wir (p x) (β x) - ContinuousLinearMap.id ℝ ℂ) v =
    (p x - 1) * v + β x * starRingEnd ℂ v := by
   change p x * v + β x * starRingEnd ℂ v - v = _
   ring
  rw [e]
  calc _ <= ‖(p x - 1) * v‖ + ‖β x * starRingEnd ℂ v‖ := norm_add_le _ _
   _ = ‖p x - 1‖ * ‖v‖ + ‖β x‖ * ‖v‖ := by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
   _ <= 1 / 100 * ‖v‖ + 12 / 100 * ‖v‖ :=
    add_le_add (mul_le_mul_of_nonneg_right (hp x hx') (norm_nonneg _))
     (mul_le_mul_of_nonneg_right (hβ x hx') (norm_nonneg _))
   _ <= 15 / 100 * ‖v‖ := by nlinarith [norm_nonneg v]
 exact (convex_closedBall (0 : ℂ) (3 / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
  (x := w) (y := z) (by simpa using hw) (by simpa using hz)
theorem mD1_inj {n p β : ℂ -> ℂ}
  (hn : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (H3.wir (p z) (β z)) z)
  (hp : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖p z - 1‖ <= 1 / 100)
  (hβ : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖β z‖ <= 12 / 100) :
  InjOn n (Metric.ball 0 (3 / 2)) := by
 intro z hz w hw h
 have hz' : ‖z‖ < 3 / 2 := by simpa using hz
 have hw' : ‖w‖ < 3 / 2 := by simpa using hw
 have hl := mD1_lip hn hp hβ hz'.le hw'.le
 have e : n z - z - (n w - w) = -(z - w) := by rw [h]; ring
 rw [e, norm_neg] at hl
 have : ‖z - w‖ = 0 := le_antisymm (by linarith [norm_nonneg (z - w)]) (norm_nonneg _)
 exact sub_eq_zero.1 (norm_eq_zero.1 this)
theorem mD1_cover {n p β : ℂ -> ℂ}
  (hn : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (H3.wir (p z) (β z)) z)
  (hp : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖p z - 1‖ <= 1 / 100)
  (hβ : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖β z‖ <= 12 / 100)
  (hnz : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖n z - z‖ <= 1 / 100) {w : ℂ} (hw : ‖w‖ <= 1) :
  ∃ z : ℂ, ‖z‖ < 3 / 2 /\ n z = w := by
 let f : ℂ -> ℂ := fun z => w - (n z - z)
 have hm : MapsTo f (Metric.closedBall 0 (5 / 4)) (Metric.closedBall 0 (5 / 4)) := by
  intro z hz
  have hz' : ‖z‖ <= 5 / 4 := by simpa using hz
  have h1 := hnz z (hz'.trans (by norm_num))
  have h2 : ‖f z‖ <= ‖w‖ + ‖n z - z‖ := norm_sub_le _ _
  exact mem_closedBall_zero_iff.2 (h2.trans (by linarith))
 have hc : ContractingWith (1 / 2) (hm.restrict f _ _) := by
  refine ⟨by rw [<- NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hx : ‖(x : ℂ)‖ <= 5 / 4 := mem_closedBall_zero_iff.1 x.2
  have hy : ‖(y : ℂ)‖ <= 5 / 4 := mem_closedBall_zero_iff.1 y.2
  have h := mD1_lip hn hp hβ (hy.trans (by norm_num)) (hx.trans (by norm_num))
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  have e : ((hm.restrict f _ _ x : ℂ) - (hm.restrict f _ _ y : ℂ)) =
    n y - y - (n x - x) := by
   change w - (n x - x) - (w - (n y - y)) = _
   ring
  rw [e, norm_sub_rev (x : ℂ) y]
  refine h.trans ?_
  have : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [this]
  exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
 obtain ⟨z, hz, hfix, -⟩ := hc.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm
  (x := 0) (by norm_num) (edist_ne_top _ _)
 have h1 : w - (n z - z) = z := hfix
 exact ⟨z, (mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num), by linear_combination -h1⟩
theorem mD1_real {N c q Y s : ℝ} (hN : 0 <= N) (hc : 99 / 100 <= c) (hq : |q| <= 15 / 100 * |s|)
  (hY : 0 <= Y) (hY1 : Y <= 115 / 100 * |s|) (hs : -1 <= s)
  (h : N ^ 2 = 1 + 2 * (s * c + q) + Y ^ 2) (hc1 : s = 0 -> N = 1) :
  (N < 1 ↔ s < 0) /\ (N = 1 ↔ s = 0) := by
 have q1 := abs_le.1 hq
 rcases lt_trichotomy s 0 with hs0 | hs0 | hs0
 ·rw [abs_of_neg hs0] at q1 hY1
  have h1 : Y ^ 2 <= (115 / 100) ^ 2 * -s := by nlinarith
  have h2 : N ^ 2 < 1 := by nlinarith
  have h3 : N < 1 := by nlinarith
  exact ⟨⟨fun _ => hs0, fun _ => h3⟩, ⟨fun e => absurd e h3.ne, fun e => absurd e hs0.ne⟩⟩
 ·have := hc1 hs0
  exact ⟨⟨fun e => absurd this e.ne, fun e => absurd hs0 e.ne⟩, ⟨fun _ => hs0, fun _ => this⟩⟩
 ·rw [abs_of_pos hs0] at q1 hY1
  have h2 : 1 < N ^ 2 := by nlinarith [sq_nonneg Y]
  have h3 : 1 < N := by nlinarith
  exact ⟨⟨fun e => absurd e h3.not_gt, fun e => absurd e hs0.not_gt⟩,
   ⟨fun e => absurd e h3.ne', fun e => absurd e hs0.ne'⟩⟩
theorem mD1_radial {n p β : ℂ -> ℂ}
  (hn : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (H3.wir (p z) (β z)) z)
  (hp : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖p z - 1‖ <= 1 / 100)
  (hβ : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖β z‖ <= 12 / 100)
  (hnz : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖n z - z‖ <= 1 / 100)
  (hB : ∀ z : ℂ, ‖z‖ = 1 -> ‖n z‖ = 1) {z : ℂ} (hz : ‖z‖ < 3 / 2) :
  (‖n z‖ < 1 ↔ ‖z‖ < 1) /\ (‖n z‖ = 1 ↔ ‖z‖ = 1) := by
 obtain ⟨r, hr⟩ : ∃ r : ℝ, ‖z‖ = r := ⟨_, rfl⟩
 have hr0 : 0 <= r := hr ▸ norm_nonneg z
 obtain ⟨e, he, hze⟩ : ∃ e : ℂ, ‖e‖ = 1 /\ z = (r : ℂ) * e := by
  by_cases h : z = 0
  ·refine ⟨1, by simp, ?_⟩
   have : r = 0 := by rw [<- hr, h, norm_zero]
   rw [h, this]; simp
  ·have h0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
   have h1 : (r : ℂ) ≠ 0 := by rw [<- hr]; exact_mod_cast h0
   refine ⟨z / r, ?_, ?_⟩
   ·rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0, hr, div_self (hr ▸ h0)]
   ·field_simp
 obtain ⟨d, hdd⟩ : ∃ d : ℂ, d = (n z - z) - (n e - e) := ⟨_, rfl⟩
 have hd : ‖d‖ <= 15 / 100 * |r - 1| := by
  have h := mD1_lip hn hp hβ hz.le (he.le.trans (by norm_num))
  have h2 : z - e = ((r - 1 : ℝ) : ℂ) * e := by rw [hze]; push_cast; ring
  rw [h2, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, <- hdd] at h
  exact h
 have e1 : n z = n e + ((r - 1) • e + d) := by
  rw [hdd, Complex.real_smul]
  push_cast
  linear_combination hze
 have hne := hB e he
 have h1 := norm_add_sq_real (n e) ((r - 1) • e + d)
 rw [<- e1, hne, inner_add_right, inner_smul_right] at h1
 have h2 := norm_sub_sq_real (n e) e
 rw [hne, he] at h2
 have h3 := hnz e (he.le.trans (by norm_num))
 have h4 : ‖n e - e‖ ^ 2 <= (1 / 100) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
 have h5 : |(inner ℝ (n e) d : ℝ)| <= 15 / 100 * |r - 1| := by
  have := abs_real_inner_le_norm (n e) d
  rw [hne, one_mul] at this
  exact this.trans hd
 have h6 : ‖(r - 1) • e + d‖ <= 115 / 100 * |r - 1| := by
  have := norm_add_le ((r - 1) • e) d
  rw [norm_smul, he, mul_one, Real.norm_eq_abs] at this
  linarith
 have h7 := mD1_real (norm_nonneg (n z)) (c := inner ℝ (n e) e) (by linarith) h5
  (norm_nonneg _) h6 (by linarith) (by rw [h1]; ring) (fun h => by
   have : z = e := by
    rw [hze, show r = 1 by linarith]; simp
   rw [this, hne])
 rw [hr]
 exact ⟨h7.1.trans sub_neg, h7.2.trans sub_eq_zero⟩
theorem mD1_equiv {α β : ℂ} (h : ‖β‖ < ‖α‖) :
  ∃ L : ℂ ≃L[ℝ] ℂ, (L : ℂ →L[ℝ] ℂ) = H3.wir α β := by
 have hi : Function.Injective (H3.wir α β : ℂ →ₗ[ℝ] ℂ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : α * v + β * starRingEnd ℂ v = 0 := hv
  have h1 : ‖α‖ * ‖v‖ = ‖β‖ * ‖v‖ := by
   have h2 : α * v = -(β * starRingEnd ℂ v) := by linear_combination hv'
   have h3 := congrArg norm h2
   rwa [norm_neg, norm_mul, norm_mul, RCLike.norm_conj] at h3
  by_contra hne
  exact h.ne' (mul_right_cancel₀ (norm_ne_zero_iff.2 hne) h1)
 exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv,
  ContinuousLinearMap.ext fun v => rfl⟩
theorem mD1_small {p β : ℂ -> ℂ}
  (hp : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖p z - 1‖ <= 1 / 100)
  (hβ : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖β z‖ <= 12 / 100) {z : ℂ} (hz : ‖z‖ <= 3 / 2) :
  ‖β z‖ < ‖p z‖ := by
 have h1 := norm_sub_norm_le (1 : ℂ) (p z)
 rw [norm_one, norm_sub_rev] at h1
 linarith [hp z hz, hβ z hz]
theorem mD1_inv {n p β : ℂ -> ℂ} (hsm : ∀ z : ℂ, ‖z‖ < 2 -> ContDiffAt ℝ ∞ n z)
  (hn : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (H3.wir (p z) (β z)) z)
  (hp : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖p z - 1‖ <= 1 / 100)
  (hβ : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖β z‖ <= 12 / 100) :
  IsOpen (n '' Metric.ball 0 (3 / 2)) /\
  ContDiffOn ℝ ∞ (Function.invFunOn n (Metric.ball 0 (3 / 2)))
   (n '' Metric.ball 0 (3 / 2)) := by
 have hinj := mD1_inj hn hp hβ
 have key : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 2), n '' Metric.ball 0 (3 / 2) ∈ 𝓝 (n z) /\
   ContDiffAt ℝ ∞ (Function.invFunOn n (Metric.ball 0 (3 / 2))) (n z) := by
  intro z hz
  have hz1 : ‖z‖ < 3 / 2 := mem_ball_zero_iff.1 hz
  have hz2 : ‖z‖ < 2 := hz1.trans (by norm_num)
  obtain ⟨L, hL⟩ := mD1_equiv (mD1_small hp hβ hz1.le)
  have hd : HasFDerivAt n (L : ℂ →L[ℝ] ℂ) z := by rw [hL]; exact hn z hz2
  have hs := hsm z hz2
  have hi : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hst : HasStrictFDerivAt n (L : ℂ →L[ℝ] ℂ) z := hs.hasStrictFDerivAt' hd hi
  have hb : Metric.ball (0 : ℂ) (3 / 2) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
  have h1 : n '' Metric.ball 0 (3 / 2) ∈ 𝓝 (n z) := by
   rw [<- hst.map_nhds_eq_of_equiv]
   exact image_mem_map hb
  refine ⟨h1, (hs.to_localInverse hd hi).congr_of_eventuallyEq ?_⟩
  have h3 : ∀ᶠ w in 𝓝 (n z), n (hs.localInverse hd hi w) = w := hst.eventually_right_inverse
  have h4 : ∀ᶠ w in 𝓝 (n z), hs.localInverse hd hi w ∈ Metric.ball (0 : ℂ) (3 / 2) :=
   hst.localInverse_tendsto hb
  filter_upwards [h1, h3, h4] with w a b c
  exact hinj (Function.invFunOn_mem a) c ((Function.invFunOn_eq a).trans b.symm)
 refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
 ·rintro _ ⟨z, hz, rfl⟩
  exact (key z hz).1
 ·rintro _ ⟨z, hz, rfl⟩
  exact (key z hz).2.contDiffWithinAt
noncomputable def mD1_st (y : E3) : ℂ := ⟨-(y 0) / (1 + y 2), -(y 1) / (1 + y 2)⟩
noncomputable def mD1_nu (n : ℂ -> ℂ) (x : E2) : E3 := -(nm (n (cz x)).re (n (cz x)).im)
theorem mD1_nm_unit (a b : ℝ) : ‖-(nm a b)‖ = 1 := by
 have hS : (1 : ℝ) + a ^ 2 + b ^ 2 ≠ 0 := by positivity
 have h : ‖nm a b‖ ^ 2 = 1 := by
  rw [<- real_inner_self_eq_norm_sq, inner3]
  simp only [nm, vec0, vec1, vec2]
  field_simp
  ring
 rw [norm_neg]
 nlinarith [norm_nonneg (nm a b)]
theorem mD1_nm_two (a b : ℝ) : 1 + (-(nm a b)) 2 = 2 / (1 + a ^ 2 + b ^ 2) := by
 have hS : (1 : ℝ) + a ^ 2 + b ^ 2 ≠ 0 := by positivity
 change 1 + -(-((1 - a ^ 2 - b ^ 2) / (1 + a ^ 2 + b ^ 2))) = _
 field_simp
 ring
theorem mD1_st_nm (w : ℂ) : mD1_st (-(nm w.re w.im)) = w := by
 have hS : (1 : ℝ) + w.re ^ 2 + w.im ^ 2 ≠ 0 := by positivity
 unfold mD1_st
 rw [mD1_nm_two]
 apply Complex.ext
 ·change -(-(2 * w.re / (1 + w.re ^ 2 + w.im ^ 2))) / (2 / (1 + w.re ^ 2 + w.im ^ 2)) = w.re
  field_simp
 ·change -(-(2 * w.im / (1 + w.re ^ 2 + w.im ^ 2))) / (2 / (1 + w.re ^ 2 + w.im ^ 2)) = w.im
  field_simp
theorem mD1_unit_sum {y : E3} (hy : ‖y‖ = 1) : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
 have h := EuclideanSpace.real_norm_sq_eq y
 rw [hy, Fin.sum_univ_three] at h
 linarith
theorem mD1_real_st {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hc : 0 < 1 + c) :
  (-a / (1 + c)) ^ 2 + (-b / (1 + c)) ^ 2 = (1 - c) / (1 + c) := by
 have h1 : a ^ 2 + b ^ 2 = (1 - c) * (1 + c) := by linarith
 rw [div_pow, div_pow, <- add_div, neg_sq, neg_sq, h1]
 field_simp
theorem mD1_nm_st {y : E3} (hy : ‖y‖ = 1) (hc : 0 < 1 + y 2) :
  -(nm (mD1_st y).re (mD1_st y).im) = y := by
 have h := mD1_real_st (mD1_unit_sum hy) hc
 have hS : 1 + (-(y 0) / (1 + y 2)) ^ 2 + (-(y 1) / (1 + y 2)) ^ 2 = 2 / (1 + y 2) := by
  rw [add_assoc, h]
  field_simp
  ring
 have hS2 : 1 - (-(y 0) / (1 + y 2)) ^ 2 - (-(y 1) / (1 + y 2)) ^ 2 = 2 * y 2 / (1 + y 2) := by
  rw [sub_sub, h]
  field_simp
  ring
 ext i
 fin_cases i
 ·change -(2 * (-(y 0) / (1 + y 2)) /
   (1 + (-(y 0) / (1 + y 2)) ^ 2 + (-(y 1) / (1 + y 2)) ^ 2)) = y 0
  rw [hS]
  field_simp
 ·change -(2 * (-(y 1) / (1 + y 2)) /
   (1 + (-(y 0) / (1 + y 2)) ^ 2 + (-(y 1) / (1 + y 2)) ^ 2)) = y 1
  rw [hS]
  field_simp
 ·change -(-((1 - (-(y 0) / (1 + y 2)) ^ 2 - (-(y 1) / (1 + y 2)) ^ 2) /
   (1 + (-(y 0) / (1 + y 2)) ^ 2 + (-(y 1) / (1 + y 2)) ^ 2))) = y 2
  rw [hS, hS2]
  field_simp
theorem mD1_norm_st {y : E3} (hy : ‖y‖ = 1) (hc : 0 < 1 + y 2) :
  (‖mD1_st y‖ < 1 ↔ 0 < y 2) /\ (‖mD1_st y‖ = 1 ↔ y 2 = 0) := by
 have h : ‖mD1_st y‖ ^ 2 = (1 - y 2) / (1 + y 2) := by
  rw [<- mD1_real_st (mD1_unit_sum hy) hc, Complex.sq_norm, Complex.normSq_apply]
  simp only [mD1_st]
  ring
 have h0 := norm_nonneg (mD1_st y)
 have h1 : ‖mD1_st y‖ ^ 2 * (1 + y 2) = 1 - y 2 := by rw [h]; field_simp
 generalize ‖mD1_st y‖ = N at h0 h1
 generalize y 2 = c at hc h1
 have h2 : (1 - N ^ 2) * (1 + c) = 2 * c := by linarith
 refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
 ·have : 0 < (1 - N ^ 2) * (1 + c) := mul_pos (by nlinarith) hc
  linarith
 ·by_contra hN
  have : (1 - N ^ 2) * (1 + c) <= 0 := mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hc.le
  linarith
 ·rw [e] at h2; linarith
 ·rw [e] at h2
  have h3 : N ^ 2 = 1 := by linarith
  nlinarith
theorem mD1_cross_neg (x y : E3) : cross3 (-x) (-y) = cross3 x y := by
 ext i
 fin_cases i
 ·change -(x 1) * -(y 2) - -(x 2) * -(y 1) = x 1 * y 2 - x 2 * y 1
  ring
 ·change -(x 2) * -(y 0) - -(x 0) * -(y 2) = x 2 * y 0 - x 0 * y 2
  ring
 ·change -(x 0) * -(y 1) - -(x 1) * -(y 0) = x 0 * y 1 - x 1 * y 0
  ring
theorem mD1_gauss {a b A0 B0 A1 B1 : ℝ} (hJ : A0 * B1 - B0 * A1 ≠ 0) :
  cross3 (dnm a b A0 B0) (dnm a b A1 B1) ≠ 0 := by
 intro h
 have hS : (1 : ℝ) + a ^ 2 + b ^ 2 ≠ 0 := by positivity
 have h0 : (dnm a b A0 B0) 1 * (dnm a b A1 B1) 2 - (dnm a b A0 B0) 2 * (dnm a b A1 B1) 1 = 0 :=
  congrArg (fun w : E3 => w 0) h
 have h1 : (dnm a b A0 B0) 2 * (dnm a b A1 B1) 0 - (dnm a b A0 B0) 0 * (dnm a b A1 B1) 2 = 0 :=
  congrArg (fun w : E3 => w 1) h
 have h2 : (dnm a b A0 B0) 0 * (dnm a b A1 B1) 1 - (dnm a b A0 B0) 1 * (dnm a b A1 B1) 0 = 0 :=
  congrArg (fun w : E3 => w 2) h
 simp only [dnm, vec0, vec1, vec2] at h0 h1 h2
 have cl : ∀ X Y Z T S : ℝ, S ≠ 0 -> X / S ^ 2 * (Y / S ^ 2) - Z / S ^ 2 * (T / S ^ 2) = 0 ->
   X * Y - Z * T = 0 := by
  intro X Y Z T S hS h
  field_simp at h
  linarith
 have k0 := cl _ _ _ _ _ hS h0
 have k1 := cl _ _ _ _ _ hS h1
 have k2 := cl _ _ _ _ _ hS h2
 have key : 4 * (A0 * B1 - B0 * A1) * (1 + a ^ 2 + b ^ 2) ^ 3 = 0 := by
  linear_combination (-2 * a) * k0 + (-2 * b) * k1 + (1 - a ^ 2 - b ^ 2) * k2
 have : A0 * B1 - B0 * A1 = 0 := by
  have h3 := (mul_eq_zero.1 key).resolve_right (pow_ne_zero 3 hS)
  linarith
 exact hJ this
theorem mD1_pderiv_nu (n : ℂ -> ℂ) (x : E2) (j : Fin 2) :
  pderiv2 j (mD1_nu n) x = -(pderiv2 j (fun y => nm (n (cz y)).re (n (cz y)).im) x) := by
 have e : mD1_nu n = -(fun y => nm (n (cz y)).re (n (cz y)).im) := rfl
 unfold pderiv2
 rw [e, fderiv_neg]
 rfl
theorem mD1_cz_repr (w : ℂ) : cz (Complex.orthonormalBasisOneI.repr w) = w := by
 apply Complex.ext
 ·rw [cz_re]; rfl
 ·rw [cz_im]; rfl
theorem mD1_repr_cz (x : E2) : Complex.orthonormalBasisOneI.repr (cz x) = x := by
 ext i
 fin_cases i
 ·exact cz_re x
 ·exact cz_im x
theorem mD1_st_cont : ContDiffOn ℝ ∞ mD1_st {y : E3 | 0 < 1 + y 2} := by
 intro y hy
 have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : E3 => y i) y := fun i =>
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
 have hne : 1 + y 2 ≠ 0 := (show 0 < 1 + y 2 from hy).ne'
 have h0 : ContDiffAt ℝ ∞ (fun y : E3 => -(y 0) / (1 + y 2)) y :=
  (hc 0).neg.div (contDiffAt_const.add (hc 2)) hne
 have h1 : ContDiffAt ℝ ∞ (fun y : E3 => -(y 1) / (1 + y 2)) y :=
  (hc 1).neg.div (contDiffAt_const.add (hc 2)) hne
 have h2 : ContDiffAt ℝ ∞ (fun y : E3 => ((-(y 0) / (1 + y 2) : ℝ) : ℂ) +
   ((-(y 1) / (1 + y 2) : ℝ) : ℂ) * Complex.I) y :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp y h0).add
   ((Complex.ofRealCLM.contDiff.contDiffAt.comp y h1).mul contDiffAt_const)
 exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun y =>
  Complex.mk_eq_add_mul_I _ _)).contDiffWithinAt
theorem mD1_known_surf {ε H : ℝ} {n b Cp p : ℂ -> ℂ} {C3 : ℂ -> ℝ} (hH : 0 < H) (hε : 0 < ε)
  (hε1 : ε <= 1 / 100)
  (hsm : ∀ z : ℂ, ‖z‖ < 2 -> ContDiffAt ℝ ∞ n z /\ ContDiffAt ℝ ∞ b z /\ ContDiffAt ℝ ∞ Cp z /\
   ContDiffAt ℝ ∞ C3 z)
  (hn : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (H3.wir (p z)
   (ε * (starRingEnd ℂ (b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2))) z)
  (hCp : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt Cp (H3.wir (2 * ε * (b z * (n z * n z)))
   (-2 * ε * starRingEnd ℂ (b z))) z)
  (hC3 : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt (fun x => (C3 x : ℂ)) (H3.wir (2 * ε * (b z * n z))
   (2 * ε * (starRingEnd ℂ (b z) * starRingEnd ℂ (n z)))) z)
  (hB1 : ∀ z : ℂ, ‖z‖ = 1 -> n z * starRingEnd ℂ (n z) = 1)
  (hbd : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖n z - z‖ <= 1 / 100 /\ ‖p z - 1‖ <= 1 / 100 /\
   ‖b z - 1‖ <= 1 / 100 /\ ‖Cp z‖ <= 1 / 100 /\ |C3 z - 2 / 3| <= 2 * (1 / 100)) :
  Known H (surf H n Cp C3) (mD1_nu n)
   (fun y => Complex.orthonormalBasisOneI.repr
    (Function.invFunOn n (Metric.ball 0 (3 / 2)) (mD1_st y)))
   {y : E3 | 0 < 1 + y 2 /\ mD1_st y ∈ n '' Metric.ball 0 (3 / 2)} := by
 have hnz : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖n z - z‖ <= 1 / 100 := fun z hz => (hbd z hz).1
 have hp : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖p z - 1‖ <= 1 / 100 := fun z hz => (hbd z hz).2.1
 have hβ : ∀ z : ℂ, ‖z‖ <= 3 / 2 ->
   ‖(ε : ℂ) * (starRingEnd ℂ (b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2)‖ <= 12 / 100 := by
  intro z hz
  have nε : ‖(ε : ℂ)‖ <= 1 / 100 := by
   rw [Complex.norm_real, Real.norm_of_nonneg hε.le]; exact hε1
  have n1 : ‖n z‖ <= 151 / 100 := by
   have := norm_le_norm_add_norm_sub' (n z) z
   linarith [hnz z hz]
  have n2 : ‖b z‖ <= 101 / 100 := by
   have := norm_le_norm_add_norm_sub' (b z) 1
   rw [norm_one] at this
   linarith [(hbd z hz).2.2.1]
  have a1 : ‖1 + n z * starRingEnd ℂ (n z)‖ <= 1 + 151 / 100 * (151 / 100) := by
   refine (norm_add_le _ _).trans ?_
   rw [norm_one, norm_mul, RCLike.norm_conj]
   gcongr
  rw [norm_mul, norm_mul, norm_pow, RCLike.norm_conj]
  calc _ <= (1 / 100 : ℝ) * (101 / 100 * (1 + 151 / 100 * (151 / 100)) ^ 2) := by gcongr
   _ <= 12 / 100 := by norm_num
 have hB : ∀ z : ℂ, ‖z‖ = 1 -> ‖n z‖ = 1 := by
  intro z hz
  have h := congrArg norm (hB1 z hz)
  rw [norm_mul, RCLike.norm_conj, norm_one] at h
  nlinarith [norm_nonneg (n z)]
 have hinj := mD1_inj hn hp hβ
 obtain ⟨hSo, hNs⟩ := mD1_inv (fun z hz => (hsm z hz).1) hn hp hβ
 have hrad := fun (z : ℂ) (hz : ‖z‖ < 3 / 2) => mD1_radial hn hp hβ hnz hB hz
 have hzz : ∀ x ∈ Metric.ball (0 : E2) (3 / 2), ‖cz x‖ < 3 / 2 := fun x hx => by
  rw [norm_cz]; simpa using hx
 have hz : ∀ x ∈ Metric.ball (0 : E2) (3 / 2), ‖cz x‖ < 2 := fun x hx =>
  (hzz x hx).trans (by norm_num)
 have husA : ∀ x ∈ Metric.ball (0 : E2) (3 / 2), ContDiffAt ℝ ∞ (surf H n Cp C3) x := fun x hx =>
  surf_smooth (hsm _ (hz x hx)).1 (hsm _ (hz x hx)).2.2.1 (hsm _ (hz x hx)).2.2.2
 have hnn : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (H3.wir (p z)
   (starRingEnd ℂ (ε * b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2)) z := by
  intro z h
  have e : starRingEnd ℂ (ε * b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2 =
    ε * (starRingEnd ℂ (b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2) := by
   rw [map_mul, Complex.conj_ofReal]; ring
  rw [e]; exact hn z h
 have hpart : ∀ x ∈ Metric.ball (0 : E2) (3 / 2),
   pderiv2 0 (surf H n Cp C3) x = ux (n (cz x)).re (n (cz x)).im (p (cz x)).re (p (cz x)).im H /\
   pderiv2 1 (surf H n Cp C3) x =
    ux (n (cz x)).re (n (cz x)).im (-(p (cz x)).im) (p (cz x)).re H := by
  intro x hx
  refine surf_partials (t := ε * b (cz x)) hH.ne' ((husA x hx).differentiableAt (by simp))
   (hnn _ (hz x hx)) ?_ ?_
  ·have e1 : 2 * ((ε : ℂ) * b (cz x)) * (n (cz x) * n (cz x)) =
     2 * ε * (b (cz x) * (n (cz x) * n (cz x))) := by ring
   have e2 : -2 * starRingEnd ℂ ((ε : ℂ) * b (cz x)) = -2 * ε * starRingEnd ℂ (b (cz x)) := by
    rw [map_mul, Complex.conj_ofReal]; ring
   rw [e1, e2]; exact hCp _ (hz x hx)
  ·have e1 : 2 * ((ε : ℂ) * b (cz x)) * n (cz x) = 2 * ε * (b (cz x) * n (cz x)) := by ring
   have e2 : 2 * (starRingEnd ℂ ((ε : ℂ) * b (cz x)) * starRingEnd ℂ (n (cz x))) =
     2 * ε * (starRingEnd ℂ (b (cz x)) * starRingEnd ℂ (n (cz x))) := by
    rw [map_mul, Complex.conj_ofReal]; ring
   rw [e1, e2]; exact hC3 _ (hz x hx)
 have hmp : ∀ x ∈ Metric.ball (0 : E2) (3 / 2), _ := fun x hx =>
  nm_partials ((nm_smooth (hsm _ (hz x hx)).1).differentiableAt (by simp)) (hnn _ (hz x hx))
 have hE : ∀ x ∈ Metric.ball (0 : E2) (3 / 2), gE (surf H n Cp C3) x =
   4 * ((p (cz x)).re * (p (cz x)).re + (p (cz x)).im * (p (cz x)).im) /
    ((1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) * H) ^ 2 := fun x hx => by
  unfold gE
  rw [(hpart x hx).1]; exact ux_ux _ _ _ _ hH.ne' _ _
 have hF : ∀ x ∈ Metric.ball (0 : E2) (3 / 2), gF (surf H n Cp C3) x = 0 := fun x hx => by
  unfold gF
  rw [(hpart x hx).1, (hpart x hx).2, ux_ux _ _ _ _ hH.ne']; ring
 have hG : ∀ x ∈ Metric.ball (0 : E2) (3 / 2),
   gG (surf H n Cp C3) x = gE (surf H n Cp C3) x := fun x hx => by
  rw [hE x hx]
  unfold gG
  rw [(hpart x hx).2, ux_ux _ _ _ _ hH.ne']; ring
 have hsmall := fun (z : ℂ) (hz : ‖z‖ <= 3 / 2) => mD1_small hp hβ hz
 have hνO : ∀ x ∈ Metric.ball (0 : E2) (3 / 2),
   mD1_nu n x ∈ {y : E3 | 0 < 1 + y 2 /\ mD1_st y ∈ n '' Metric.ball 0 (3 / 2)} := by
  intro x hx
  refine ⟨?_, ?_⟩
  ·unfold mD1_nu
   rw [mD1_nm_two]
   positivity
  ·unfold mD1_nu
   rw [mD1_st_nm]
   exact mem_image_of_mem n (mem_ball_zero_iff.2 (hzz x hx))
 have hthird : ∀ y ∈ {y : E3 | 0 < 1 + y 2 /\ mD1_st y ∈ n '' Metric.ball 0 (3 / 2)}, ‖y‖ = 1 ->
   (0 < y 2 ↔ ‖Complex.orthonormalBasisOneI.repr
    (Function.invFunOn n (Metric.ball 0 (3 / 2)) (mD1_st y))‖ < 1) /\
   (y 2 = 0 ↔ ‖Complex.orthonormalBasisOneI.repr
    (Function.invFunOn n (Metric.ball 0 (3 / 2)) (mD1_st y))‖ = 1) := by
  intro y hy hy1
  have h1 := mD1_norm_st hy1 hy.1
  have h2 := hrad _ (mem_ball_zero_iff.1 (Function.invFunOn_mem hy.2))
  rw [Function.invFunOn_eq hy.2] at h2
  rw [LinearIsometryEquiv.norm_map]
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
 exact
  {hu := fun x hx => (husA x hx).contDiffWithinAt
   hν := fun x hx => (nm_smooth (hsm _ (hz x hx)).1).neg.contDiffWithinAt
   pos := by
    intro x hx
    rw [hE x hx]
    have h := (small_parts (hp _ (hzz x hx).le)).1
    rw [Complex.one_re] at h
    have h1 := (abs_le.1 h).1
    have h2 : 0 < (p (cz x)).re * (p (cz x)).re + (p (cz x)).im * (p (cz x)).im := by
     nlinarith [mul_self_nonneg (p (cz x)).im]
    exact div_pos (mul_pos four_pos h2) (pow_pos (mul_pos (by positivity) hH) 2)
   conf0 := hF
   conf1 := hG
   unit := fun x _ => mD1_nm_unit _ _
   cross := by
    intro x hx
    rw [hE x hx, (hpart x hx).1, (hpart x hx).2, cross_uv _ _ _ _ hH.ne', neg_smul]
    unfold mD1_nu
    rw [smul_neg]
   trace := by
    intro x hx
    have hT := trace_k (n (cz x)).re (n (cz x)).im (p (cz x)).re (p (cz x)).im
     hH.ne' ((ε : ℂ) * b (cz x)).re ((ε : ℂ) * b (cz x)).im
    rw [mD1_pderiv_nu, mD1_pderiv_nu, inner_neg_right, inner_neg_right, (hpart x hx).1,
     (hpart x hx).2, (hmp x hx).1, (hmp x hx).2, <- neg_add, hT, hE x hx]
    have hS : (1 : ℝ) + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2 ≠ 0 := by positivity
    generalize (p (cz x)).re * (p (cz x)).re + (p (cz x)).im * (p (cz x)).im = q
    generalize 1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2 = S at hS ⊢
    have hH' := hH.ne'
    field_simp
    ring
   gauss := by
    intro x hx
    rw [mD1_pderiv_nu, mD1_pderiv_nu, mD1_cross_neg, (hmp x hx).1, (hmp x hx).2]
    apply mD1_gauss
    have h := hsmall _ (hzz x hx).le
    have e : (ε : ℂ) * (starRingEnd ℂ (b (cz x)) *
      (1 + n (cz x) * starRingEnd ℂ (n (cz x))) ^ 2) =
      starRingEnd ℂ ((ε : ℂ) * b (cz x)) *
       (((1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) ^ 2 : ℝ) : ℂ) := by
     rw [<- sq_real, map_mul, Complex.conj_ofReal]; ring
    have h1 : ‖(ε : ℂ) * (starRingEnd ℂ (b (cz x)) *
      (1 + n (cz x) * starRingEnd ℂ (n (cz x))) ^ 2)‖ ^ 2 < ‖p (cz x)‖ ^ 2 :=
     pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    rw [e, norm_mul, mul_pow, RCLike.norm_conj, Complex.sq_norm, Complex.sq_norm,
     Complex.sq_norm, Complex.normSq_ofReal, Complex.normSq_apply, Complex.normSq_apply] at h1
    generalize ((ε : ℂ) * b (cz x)).re = t1 at h1 ⊢
    generalize ((ε : ℂ) * b (cz x)).im = t2 at h1 ⊢
    generalize (1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) ^ 2 = S at h1 ⊢
    exact (lt_of_lt_of_eq (sub_pos.2 h1) (by ring)).ne'
   hO := by
    have h := mD1_st_cont.continuousOn.isOpen_inter_preimage
     (isOpen_lt continuous_const (continuous_const.add
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)) hSo
    exact h
   hT := by
    have h1 : ContDiffOn ℝ ∞ (fun y => Function.invFunOn n (Metric.ball 0 (3 / 2)) (mD1_st y))
      {y : E3 | 0 < 1 + y 2 /\ mD1_st y ∈ n '' Metric.ball 0 (3 / 2)} :=
     hNs.comp (mD1_st_cont.mono fun y hy => hy.1) fun y hy => hy.2
    exact Complex.orthonormalBasisOneI.repr.contDiff.comp_contDiffOn h1
   TV := by
    intro y hy
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 (Function.invFunOn_mem hy.2)
   νT := by
    intro y hy hy1
    unfold mD1_nu
    rw [mD1_cz_repr, Function.invFunOn_eq hy.2]
    exact mD1_nm_st hy1 hy.1
   Tν := by
    intro x hx
    have hx' : x ∈ Metric.ball (0 : E2) (3 / 2) :=
     Metric.closedBall_subset_ball (by norm_num) hx
    refine ⟨hνO x hx', ?_⟩
    have hm : cz x ∈ Metric.ball (0 : ℂ) (3 / 2) := mem_ball_zero_iff.2 (hzz x hx')
    have h1 : mD1_st (mD1_nu n x) = n (cz x) := mD1_st_nm _
    have h2 : Function.invFunOn n (Metric.ball 0 (3 / 2)) (n (cz x)) = cz x :=
     hinj (Function.invFunOn_mem (mem_image_of_mem n hm)) hm
      (Function.invFunOn_eq (mem_image_of_mem n hm))
    change Complex.orthonormalBasisOneI.repr
     (Function.invFunOn n (Metric.ball 0 (3 / 2)) (mD1_st (mD1_nu n x))) = x
    rw [h1, h2, mD1_repr_cz]
   cap := by
    intro y hy1 hy2
    have hc : 0 < 1 + y 2 := by linarith
    have h1 := mD1_norm_st hy1 hc
    have h2 : ‖mD1_st y‖ <= 1 := by
     rcases hy2.lt_or_eq with h | h
     ·exact (h1.1.2 h).le
     ·exact (h1.2.2 h.symm).le
    obtain ⟨z, hz1, hz2⟩ := mD1_cover hn hp hβ hnz h2
    exact ⟨hc, z, mem_ball_zero_iff.2 hz1, hz2⟩
   third_pos := fun y hy hy1 => (hthird y hy hy1).1
   third_zero := fun y hy hy1 => (hthird y hy hy1).2 }
theorem mD1_extremal_of_data {ε K : ℝ} {n b Cp p : ℂ -> ℂ} {C3 : ℂ -> ℝ} (hε : 0 < ε)
  (hε1 : ε <= 1 / 100)
  (hsm : ∀ z : ℂ, ‖z‖ < 2 -> ContDiffAt ℝ ∞ n z /\ ContDiffAt ℝ ∞ b z /\ ContDiffAt ℝ ∞ Cp z /\
   ContDiffAt ℝ ∞ C3 z)
  (hn : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (H3.wir (p z)
   (ε * (starRingEnd ℂ (b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2))) z)
  (hCp : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt Cp (H3.wir (2 * ε * (b z * (n z * n z)))
   (-2 * ε * starRingEnd ℂ (b z))) z)
  (hC3 : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt (fun x => (C3 x : ℂ)) (H3.wir (2 * ε * (b z * n z))
   (2 * ε * (starRingEnd ℂ (b z) * starRingEnd ℂ (n z)))) z)
  (hB1 : ∀ z : ℂ, ‖z‖ = 1 -> n z * starRingEnd ℂ (n z) = 1)
  (hB2 : ∀ z : ℂ, ‖z‖ = 1 -> starRingEnd ℂ (n z) * Cp z + n z * starRingEnd ℂ (Cp z) +
   Cp z * starRingEnd ℂ (Cp z) + (C3 z : ℂ) * C3 z = K)
  (hbd : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖n z - z‖ <= 1 / 100 /\ ‖p z - 1‖ <= 1 / 100 /\
   ‖b z - 1‖ <= 1 / 100 /\ ‖Cp z‖ <= 1 / 100 /\ |C3 z - 2 / 3| <= 2 * (1 / 100)) :
  0 < Real.sqrt (1 + K) /\ ∃ γ : ℝ -> E3,
   Extremal (Real.sqrt (1 + K)) γ (surf (Real.sqrt (1 + K)) n Cp C3) := by
 have B1 : ∀ z : ℂ, ‖z‖ = 1 -> (n z).re ^ 2 + (n z).im ^ 2 = 1 := by
  intro z hz
  have h := congrArg Complex.re (hB1 z hz)
  simp at h
  linarith
 have B2 : ∀ z : ℂ, ‖z‖ = 1 -> 2 * ((n z).re * (Cp z).re + (n z).im * (Cp z).im) +
   (Cp z).re ^ 2 + (Cp z).im ^ 2 + C3 z ^ 2 = K := by
  intro z hz
  have h := congrArg Complex.re (hB2 z hz)
  simp at h
  linarith
 have hK : 0 < 1 + K := by
  have h := B2 1 (by simp)
  have h1 := B1 1 (by simp)
  nlinarith [sq_nonneg ((n 1).re + (Cp 1).re), sq_nonneg ((n 1).im + (Cp 1).im),
   sq_nonneg (C3 1), sq_nonneg (C3 1 - 2 / 3), (abs_le.1 (hbd 1 (by norm_num)).2.2.2.2).1]
 set H : ℝ := Real.sqrt (1 + K) with hHd
 have hH : 0 < H := Real.sqrt_pos.2 hK
 have hH2 : H ^ 2 = 1 + K := Real.sq_sqrt hK.le
 let u : E2 -> E3 := surf H n Cp C3
 let W : Set E2 := Metric.ball 0 2
 have hW : IsOpen W := Metric.isOpen_ball
 have hz : ∀ x ∈ W, ‖cz x‖ < 2 := fun x hx => by rw [norm_cz]; simpa [W] using hx
 have hz1 : ∀ x ∈ D2, ‖cz x‖ <= 1 := fun x hx => by rw [norm_cz]; simpa [D2] using hx
 have hDW : D2 ⊆ W := Metric.closedBall_subset_ball (by norm_num)
 have husA : ∀ x ∈ W, ContDiffAt ℝ ∞ u x := fun x hx =>
  surf_smooth (hsm _ (hz x hx)).1 (hsm _ (hz x hx)).2.2.1 (hsm _ (hz x hx)).2.2.2
 have hus : ContDiffOn ℝ ∞ u W := fun x hx => (husA x hx).contDiffWithinAt
 have hnn : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (H3.wir (p z)
   (starRingEnd ℂ (ε * b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2)) z := by
  intro z h
  have e : starRingEnd ℂ (ε * b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2 =
    ε * (starRingEnd ℂ (b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2) := by
   rw [map_mul, Complex.conj_ofReal]; ring
  rw [e]; exact hn z h
 have hpart : ∀ x ∈ W, pderiv2 0 u x = ux (n (cz x)).re (n (cz x)).im (p (cz x)).re (p (cz x)).im H /\
   pderiv2 1 u x = ux (n (cz x)).re (n (cz x)).im (-(p (cz x)).im) (p (cz x)).re H := by
  intro x hx
  refine surf_partials (t := ε * b (cz x)) hH.ne' ((husA x hx).differentiableAt (by simp))
   (hnn _ (hz x hx)) ?_ ?_
  ·have e1 : 2 * ((ε : ℂ) * b (cz x)) * (n (cz x) * n (cz x)) =
     2 * ε * (b (cz x) * (n (cz x) * n (cz x))) := by ring
   have e2 : -2 * starRingEnd ℂ ((ε : ℂ) * b (cz x)) = -2 * ε * starRingEnd ℂ (b (cz x)) := by
    rw [map_mul, Complex.conj_ofReal]; ring
   rw [e1, e2]; exact hCp _ (hz x hx)
  ·have e1 : 2 * ((ε : ℂ) * b (cz x)) * n (cz x) = 2 * ε * (b (cz x) * n (cz x)) := by ring
   have e2 : 2 * (starRingEnd ℂ ((ε : ℂ) * b (cz x)) * starRingEnd ℂ (n (cz x))) =
     2 * ε * (starRingEnd ℂ (b (cz x)) * starRingEnd ℂ (n (cz x))) := by
    rw [map_mul, Complex.conj_ofReal]; ring
   rw [e1, e2]; exact hC3 _ (hz x hx)
 let m : E2 -> E3 := fun y => nm (n (cz y)).re (n (cz y)).im
 have hmd : ∀ x ∈ W, DifferentiableAt ℝ m x := fun x hx =>
  (nm_smooth (hsm _ (hz x hx)).1).differentiableAt (by simp)
 have hmp := fun x (hx : x ∈ W) => nm_partials (hmd x hx) (hnn _ (hz x hx))
 have hpp : ∀ x ∈ D2, 0 < (p (cz x)).re * (p (cz x)).re + (p (cz x)).im * (p (cz x)).im := by
  intro x hx
  have h := (small_parts (hbd _ ((hz1 x hx).trans (by norm_num))).2.1).1
  rw [Complex.one_re] at h
  have := (abs_le.1 h).1
  nlinarith [mul_self_nonneg (p (cz x)).im]
 have htt : ∀ x ∈ D2, 0 < ((ε : ℂ) * b (cz x)).re ^ 2 + ((ε : ℂ) * b (cz x)).im ^ 2 := by
  intro x hx
  have h := (small_parts (hbd _ ((hz1 x hx).trans (by norm_num))).2.2.1).1
  rw [Complex.one_re] at h
  have h1 := (abs_le.1 h).1
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have h2 : 0 < ε * (b (cz x)).re := mul_pos hε (by linarith)
  nlinarith [sq_nonneg (ε * (b (cz x)).im)]
 let g : E2 -> ℝ := fun x => 4 * ((p (cz x)).re * (p (cz x)).re + (p (cz x)).im * (p (cz x)).im) /
  ((1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) * H) ^ 2
 have hg : ∀ x ∈ D2, 0 < g x := fun x hx =>
  div_pos (mul_pos four_pos (hpp x hx)) (pow_pos (mul_pos (by positivity) hH) 2)
 have hE : ∀ x ∈ W, inner ℝ (pderiv2 0 u x) (pderiv2 0 u x) = g x := fun x hx => by
  rw [(hpart x hx).1]; exact ux_ux _ _ _ _ hH.ne' _ _
 have hF : ∀ x ∈ W, inner ℝ (pderiv2 0 u x) (pderiv2 1 u x) = (0 : ℝ) := fun x hx => by
  rw [(hpart x hx).1, (hpart x hx).2]; rw [ux_ux _ _ _ _ hH.ne']; ring
 have hG : ∀ x ∈ W, inner ℝ (pderiv2 1 u x) (pderiv2 1 u x) = g x := fun x hx => by
  rw [(hpart x hx).2]; rw [ux_ux _ _ _ _ hH.ne']; simp only [g]; ring
 have hcr : ∀ x ∈ W, cross3 (pderiv2 0 u x) (pderiv2 1 u x) = (-g x) • m x := fun x hx => by
  rw [(hpart x hx).1, (hpart x hx).2]; exact cross_uv _ _ _ _ hH.ne'
 have ho0 : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, inner ℝ (pderiv2 0 u y) (m y) = (0 : ℝ) := fun x hx =>
  (hW.eventually_mem hx).mono fun y hy => by
   rw [(hpart y hy).1]; exact ux_nm _ _ _ _ _
 have ho1 : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, inner ℝ (pderiv2 1 u y) (m y) = (0 : ℝ) := fun x hx =>
  (hW.eventually_mem hx).mono fun y hy => by
   rw [(hpart y hy).2]; exact ux_nm _ _ _ _ _
 have hd0 : ∀ x ∈ W, DifferentiableAt ℝ (pderiv2 0 u) x := fun x hx =>
  ((cdo_p2 hW hus 0).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
 have hd1 : ∀ x ∈ W, DifferentiableAt ℝ (pderiv2 1 u) x := fun x hx =>
  ((cdo_p2 hW hus 1).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
 have himm : ∀ x ∈ D2, Function.Injective (fderiv ℝ u x) := fun x hx =>
  inj_of_conf (hg x hx) (hE x (hDW hx)) (hF x (hDW hx)) (hG x (hDW hx))
 have hcurv : ∀ x ∈ D2, absMeanCurv u x = H := by
  intro x hx
  have hx' := hDW hx
  have hT := trace_k (n (cz x)).re (n (cz x)).im (p (cz x)).re (p (cz x)).im
   hH.ne' ((ε : ℂ) * b (cz x)).re ((ε : ℂ) * b (cz x)).im
  rw [curv_of_normal (hg x hx) (hd0 x hx') (hd1 x hx') (hmd x hx') (ho0 x hx') (ho1 x hx')
   (hE x hx') (hF x hx') (hG x hx') (hcr x hx') (k := 8 * ((p (cz x)).re * (p (cz x)).re +
    (p (cz x)).im * (p (cz x)).im) / ((1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2) ^ 2 * H))
   (by rw [(hpart x hx').1, (hpart x hx').2, (hmp x hx').1, (hmp x hx').2]; exact hT)]
  have hP := hpp x hx
  have hS : (0 : ℝ) < 1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2 := by positivity
  rw [abs_of_pos (div_pos (mul_pos (by norm_num) hP) (mul_pos (pow_pos hS 2) hH))]
  simp only [g]
  generalize (p (cz x)).re * (p (cz x)).re + (p (cz x)).im * (p (cz x)).im = q at hP ⊢
  generalize 1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2 = S at hS ⊢
  field_simp
  ring
 have hzS : ∀ θ, ‖cz (polar 1 θ)‖ = 1 := fun θ => by
  have h := norm_polar_sq 1 θ
  rw [norm_cz]
  nlinarith [norm_nonneg (polar 1 θ)]
 have hpD : ∀ θ, polar 1 θ ∈ D2 := fun θ => pol_D2 zero_le_one le_rfl θ
 have hvert : VerticalBoundary u := by
  intro x hx
  obtain ⟨θ, rfl⟩ := exists_polar hx
  rw [hcr _ (hDW (hpD θ))]
  have h := B1 _ (hzS θ)
  simp only [PiLp.smul_apply, smul_eq_mul, m, nm, vec2]
  rw [show 1 - (n (cz (polar 1 θ))).re ^ 2 - (n (cz (polar 1 θ))).im ^ 2 = 0 by linarith]
  simp
 have hfl : ∀ θ, 0 < flux u θ := by
  intro θ
  have hx := hpD θ
  have hx' := hDW hx
  rw [flux_conf (hg _ hx) (hE _ hx') (hF _ hx') (hG _ hx'), (hpart _ hx').1, (hpart _ hx').2]
  obtain ⟨b1, b2, -, -, -⟩ := hbd (cz (polar 1 θ)) (by rw [hzS]; norm_num)
  have s1 := small_parts b1
  have s2 := small_parts b2
  rw [cz_polar] at s1
  simp only [Complex.one_re, Complex.one_im, sub_zero] at s2
  have hA := flux_pos_alg (by linarith [Real.cos_sq_add_sin_sq θ]) s1.1 s1.2 s2.1 s2.2
  rw [<- cz_polar] at hA
  rw [show (cz (polar 1 θ)).re = Real.cos θ by rw [cz_polar],
   show (cz (polar 1 θ)).im = Real.sin θ by rw [cz_polar]] at hA
  simp only [ux, vec2]
  have hS : (0 : ℝ) < (1 + (n (cz (polar 1 θ))).re ^ 2 + (n (cz (polar 1 θ))).im ^ 2) ^ 2 * H :=
   mul_pos (by positivity) hH
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, <- add_div]
  exact div_pos (by linarith) hS
 have hhopf : ∀ x ∈ S1, hopf u x ≠ 0 := by
  intro x hx
  have hxD : x ∈ D2 := Metric.sphere_subset_closedBall hx
  have hx' := hDW hxD
  have s0 := second (hd0 x hx') (hmd x hx') (ho0 x hx') 0
  have s1 := second (hd1 x hx') (hmd x hx') (ho1 x hx') 0
  have s2 := second (hd1 x hx') (hmd x hx') (ho1 x hx') 1
  refine hopf_ne (hg x hxD) (hE x hx') (hF x hx') (hG x hx') (hcr x hx') s0 s1 s2 ?_
  rw [(hpart x hx').1, (hpart x hx').2, (hmp x hx').1, (hmp x hx').2]
  obtain ⟨v1, v2⟩ := hopf_vals (n (cz x)).re (n (cz x)).im (p (cz x)).re (p (cz x)).im
   hH.ne' ((ε : ℂ) * b (cz x)).re ((ε : ℂ) * b (cz x)).im
  rw [v1, v2]
  exact no_zero hH.ne' (hpp x hxD) (htt x hxD)
 let γ : ℝ -> E3 := fun t => u (polar 1 (2 * π * t))
 have hγs : ContDiff ℝ ∞ γ := hus.comp_contDiff polar_smooth fun t => hDW (hpD _)
 have hbv := (flux_identity hH hW hDW hus himm hcurv).1
 have hγd : ∀ t, deriv γ t = (2 * π) • bvel u (2 * π * t) := fun t => by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
   simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ((hbv (2 * π * t)).scomp t h1).deriv
 have hhor : ∀ t, (deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2 ≠ 0 := by
  intro t
  have h1 := flux_sq (himm _ (hpD (2 * π * t)))
  rw [hvert _ (pol1_S1 _)] at h1
  have h2 := pow_pos (hfl (2 * π * t)) 2
  have h3 : 0 < (bvel u (2 * π * t) 0) ^ 2 + (bvel u (2 * π * t) 1) ^ 2 := by
   rw [h1] at h2; simpa using h2
  have e : (deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2 =
    (2 * π) ^ 2 * ((bvel u (2 * π * t) 0) ^ 2 + (bvel u (2 * π * t) 1) ^ 2) := by
   rw [hγd]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact (mul_pos (by positivity) h3).ne'
 have hcoord : ∀ x, ‖cz x‖ = 1 -> u x 0 * H = (n (cz x) + Cp (cz x)).re /\
   u x 1 * H = (n (cz x) + Cp (cz x)).im /\ u x 2 * H = -C3 (cz x) := by
  intro x hx
  have h := B1 _ hx
  have hS : 1 + (n (cz x)).re ^ 2 + (n (cz x)).im ^ 2 = 2 := by linarith
  have hS0 : 1 - (n (cz x)).re ^ 2 - (n (cz x)).im ^ 2 = 0 := by linarith
  simp only [u, surf, vec0, vec1, vec2, hS, hS0, Complex.add_re, Complex.add_im]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
 have hsph : ∀ t, γ t ∈ S2 := by
  intro t
  have h1 := hzS (2 * π * t)
  obtain ⟨c0, c1, c2⟩ := hcoord _ h1
  have h2 := B1 _ h1
  have h3 := B2 _ h1
  rw [Complex.add_re] at c0
  rw [Complex.add_im] at c1
  have h4 : (‖γ t‖ ^ 2 - 1) * H ^ 2 = 0 := by
   rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
   have : (u (polar 1 (2 * π * t)) 0 * H) ^ 2 + (u (polar 1 (2 * π * t)) 1 * H) ^ 2 +
     (u (polar 1 (2 * π * t)) 2 * H) ^ 2 = H ^ 2 := by
    rw [c0, c1, c2, hH2]; linarith
   simp only [γ]
   linarith
  have h5 : ‖γ t‖ ^ 2 = 1 := by
   have := (mul_eq_zero.1 h4).resolve_right (by positivity)
   linarith
  have h6 : ‖γ t‖ = 1 := by nlinarith [norm_nonneg (γ t)]
  simpa [S2] using h6
 have hinj : ∀ s t, γ s = γ t -> ∃ k : ℤ, s = t + k := by
  intro s t h
  have h1 := hcoord _ (hzS (2 * π * s))
  have h2 := hcoord _ (hzS (2 * π * t))
  have h' : u (polar 1 (2 * π * s)) = u (polar 1 (2 * π * t)) := h
  rw [h'] at h1
  have e : n (cz (polar 1 (2 * π * s))) + Cp (cz (polar 1 (2 * π * s))) =
    n (cz (polar 1 (2 * π * t))) + Cp (cz (polar 1 (2 * π * t))) :=
   Complex.ext (h1.1.symm.trans h2.1) (h1.2.1.symm.trans h2.2.1)
  have nb : ∀ z : ℂ, ‖z‖ <= 1 -> ‖n z‖ <= 101 / 100 /\ ‖b z‖ <= 101 / 100 := by
   intro z hz
   obtain ⟨b1, -, b3, -, -⟩ := hbd z (hz.trans (by norm_num))
   constructor
   ·have := norm_le_norm_add_norm_sub' (n z) z
    linarith
   ·have := norm_le_norm_add_norm_sub' (b z) 1
    rw [norm_one] at this
    linarith
  have nε : ‖(ε : ℂ)‖ <= 1 / 100 := by
   rw [Complex.norm_real, Real.norm_of_nonneg hε.le]; exact hε1
  have hzz := inj_near_id (f := fun z => n z + Cp z)
   (α := fun z => p z + 2 * ε * (b z * (n z * n z)))
   (β := fun z => ε * (starRingEnd ℂ (b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2) +
    -2 * ε * starRingEnd ℂ (b z))
   (fun z hz => by
    have h3 := (hn z (hz.trans_lt (by norm_num))).add (hCp z (hz.trans_lt (by norm_num)))
    refine h3.congr_fderiv ?_
    ext v <;> simp [H3.wir] <;> ring)
   (fun z hz => by
    obtain ⟨n1, n2⟩ := nb z hz
    have hp1 := (hbd z (hz.trans (by norm_num))).2.1
    have : ‖2 * (ε : ℂ) * (b z * (n z * n z))‖ <= 1 / 10 := by
     rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
     calc _ <= 2 * (1 / 100 : ℝ) * (101 / 100 * (101 / 100 * (101 / 100))) := by gcongr
      _ <= 1 / 10 := by norm_num
    calc _ = ‖(p z - 1) + 2 * ε * (b z * (n z * n z))‖ := by congr 1; ring
     _ <= _ := (norm_add_le _ _).trans (by linarith))
   (fun z hz => by
    obtain ⟨n1, n2⟩ := nb z hz
    have a1 : ‖1 + n z * starRingEnd ℂ (n z)‖ <= 1 + 101 / 100 * (101 / 100) := by
     refine (norm_add_le _ _).trans ?_
     rw [norm_one, norm_mul, RCLike.norm_conj]
     gcongr
    have a2 : ‖(ε : ℂ) * (starRingEnd ℂ (b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2)‖ <=
      1 / 10 := by
     rw [norm_mul, norm_mul, norm_pow, RCLike.norm_conj]
     calc _ <= (1 / 100 : ℝ) * (101 / 100 * (1 + 101 / 100 * (101 / 100)) ^ 2) := by gcongr
      _ <= 1 / 10 := by norm_num
    have a3 : ‖-2 * (ε : ℂ) * starRingEnd ℂ (b z)‖ <= 1 / 10 := by
     rw [norm_mul, norm_mul, norm_neg, RCLike.norm_conj, Complex.norm_ofNat]
     calc _ <= 2 * (1 / 100 : ℝ) * (101 / 100) := by gcongr
      _ <= 1 / 10 := by norm_num
    exact (norm_add_le _ _).trans (by linarith))
   (hzS _).le (hzS _).le e
  rw [cz_polar, cz_polar] at hzz
  obtain ⟨q1, q2⟩ := Complex.mk.inj hzz
  exact trig_inj q1 q2
 have hper : ∀ t, γ (t + 1) = γ t := by
  intro t
  have : polar 1 (2 * π * (t + 1)) = polar 1 (2 * π * t) := by
   unfold polar
   rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, Real.cos_add_two_pi,
    Real.sin_add_two_pi]
  simp only [γ, this]
 have hdne : ∀ t, deriv γ t ≠ 0 := by
  intro t h
  apply hhor t
  rw [h]
  simp
 have himg : u '' S1 = Set.range γ := by
  ext y
  constructor
  ·rintro ⟨x, hx, rfl⟩
   obtain ⟨θ, rfl⟩ := exists_polar hx
   refine ⟨θ / (2 * π), ?_⟩
   have : 2 * π * (θ / (2 * π)) = θ := by field_simp
   simp only [γ, this]
  ·rintro ⟨t, rfl⟩
   exact ⟨_, pol1_S1 _, rfl⟩
 exact ⟨hH, γ, ⟨hγs, hper, hsph, hdne⟩, hinj, hhor,
  ⟨⟨W, hW, hDW, hus⟩, himm, hcurv, himg⟩, hvert, hfl, hhopf⟩
theorem known_of_data {ε K : ℝ} {n b Cp p : ℂ -> ℂ} {C3 : ℂ -> ℝ} (hε : 0 < ε)
  (hε1 : ε <= 1 / 100)
  (hsm : ∀ z : ℂ, ‖z‖ < 2 -> ContDiffAt ℝ ∞ n z /\ ContDiffAt ℝ ∞ b z /\ ContDiffAt ℝ ∞ Cp z /\
   ContDiffAt ℝ ∞ C3 z)
  (hn : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt n (H3.wir (p z)
   (ε * (starRingEnd ℂ (b z) * (1 + n z * starRingEnd ℂ (n z)) ^ 2))) z)
  (hCp : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt Cp (H3.wir (2 * ε * (b z * (n z * n z)))
   (-2 * ε * starRingEnd ℂ (b z))) z)
  (hC3 : ∀ z : ℂ, ‖z‖ < 2 -> HasFDerivAt (fun x => (C3 x : ℂ)) (H3.wir (2 * ε * (b z * n z))
   (2 * ε * (starRingEnd ℂ (b z) * starRingEnd ℂ (n z)))) z)
  (hB1 : ∀ z : ℂ, ‖z‖ = 1 -> n z * starRingEnd ℂ (n z) = 1)
  (hB2 : ∀ z : ℂ, ‖z‖ = 1 -> starRingEnd ℂ (n z) * Cp z + n z * starRingEnd ℂ (Cp z) +
   Cp z * starRingEnd ℂ (Cp z) + (C3 z : ℂ) * C3 z = K)
  (hbd : ∀ z : ℂ, ‖z‖ <= 3 / 2 -> ‖n z - z‖ <= 1 / 100 /\ ‖p z - 1‖ <= 1 / 100 /\
   ‖b z - 1‖ <= 1 / 100 /\ ‖Cp z‖ <= 1 / 100 /\ |C3 z - 2 / 3| <= 2 * (1 / 100)) :
  ∃ (H : ℝ) (γ : ℝ -> E3) (u ν : E2 -> E3) (T : E3 -> E2) (O : Set E3),
   0 < H /\ Extremal H γ u /\ Known H u ν T O := by
 obtain ⟨hH, γ, hγ⟩ := mD1_extremal_of_data hε hε1 hsm hn hCp hC3 hB1 hB2 hbd
 exact ⟨_, γ, _, _, _, _, hH, hγ, mD1_known_surf hH hε hε1 hsm hn hCp hC3 hB1 hbd⟩
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
lemma mD2_flux_alg {x y r a b : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = x ^ 2 + y ^ 2) :
  b * x * -(a * (x / r)) - b * y * (a * (y / r)) = -(a * b * r) := by
 have h1 : (x ^ 2 + y ^ 2) / r = r := by
  rw [<- hr2, pow_two, mul_div_assoc, div_self hr.ne', mul_one]
 linear_combination (-(a * b)) * h1
lemma mD2_sign {a b n h A r : ℝ} (hr : 0 < r) (h1 : 0 < -(a * b * r)) (h2 : 0 < n * b)
  (h3 : 0 < h * (n * A)) : h * a * A < 0 := by
 have h4 : 0 < -(a * b) := by
  by_contra hc
  have := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hc) (neg_nonpos.mpr hr.le)
  linarith
 have h5 : 0 < -(a * n) * b ^ 2 := by
  have := mul_pos h4 h2
  linarith
 have h6 : 0 < -(a * n) := by
  by_contra hc
  have := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hc) (neg_nonpos.mpr (sq_nonneg b))
  linarith
 have h7 : 0 < -(h * a * A) * n ^ 2 := by
  have := mul_pos h6 h3
  linarith
 by_contra hc
 have := mul_nonneg (not_lt.mp hc) (sq_nonneg n)
 linarith
lemma mD2_form {H : ℝ} (hH : 0 < H) {γ : ℝ -> E3} (hγ : ContDiff ℝ ∞ γ)
  (hper : ∀ t, γ (t + 1) = γ t) (hinj : ∀ s t, γ s = γ t -> ∃ k : ℤ, s = t + k)
  (hhor : ∀ t, (deriv γ t 0) ^ 2 + (deriv γ t 1) ^ 2 ≠ 0)
  {u : E2 -> E3} (hu : IsCMCDisk H γ u) (hv : VerticalBoundary u)
  (hfl : ∀ θ, 0 < flux u θ) :
  ∃ (V : Set E2) (a h : ℝ) (τ : ℝ -> ℝ), IsOpen V /\ D2 ⊆ V /\ ContDiffOn ℝ ∞ u V /\
   (∀ p ∈ V, 0 < gE u p * gG u p - gF u p ^ 2) /\ (a = 1 ∨ a = -1) /\ |h| = H /\
   (∀ p ∈ D2, gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p =
    2 * h * gW u p ^ 2) /\
   (∀ θ, u (polar 1 θ) = γ (τ θ)) /\
   h * a * (∫ t in (0 : ℝ)..1, (γ t 0 * deriv γ t 1 - γ t 1 * deriv γ t 0)) < 0 /\
   ∀ θ, gNu u (polar 1 θ) 0 =
     a * (deriv γ (τ θ) 1 / Real.sqrt (deriv γ (τ θ) 0 ^ 2 + deriv γ (τ θ) 1 ^ 2)) /\
    gNu u (polar 1 θ) 1 =
     -(a * (deriv γ (τ θ) 0 / Real.sqrt (deriv γ (τ θ) 0 ^ 2 + deriv γ (τ θ) 1 ^ 2))) /\
    gNu u (polar 1 θ) 2 = 0 := by
 obtain ⟨⟨U, hUo, hDU, huS⟩, huI, huH, hub⟩ := hu
 obtain ⟨hcd, hwc, hfc, h, hs, hh, hint⟩ := flux_identity_signed hH hUo hDU huS huI huH
 have hmem : ∀ θ, polar 1 θ ∈ D2 := fun θ => pol_D2 zero_le_one le_rfl θ
 have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by simp)
 have hγ' : ∀ t, deriv γ t ≠ 0 := by
  intro t h0
  apply hhor t
  rw [h0]
  simp
 have hβ : ContDiff ℝ 1 (fun θ => u (polar 1 θ)) :=
  (huS.of_le (by simp)).comp_contDiff contDiff_polar_one (fun θ => hDU (hmem θ))
 have hdβ : ∀ θ, deriv (fun θ => u (polar 1 θ)) θ = bvel u θ := fun θ => (hcd θ).deriv
 have hβr : Set.range (fun θ => u (polar 1 θ)) ⊆ Set.range γ := by
  rintro _ ⟨θ, rfl⟩
  rw [<- hub]
  exact ⟨polar 1 θ, pol1_S1 θ, rfl⟩
 obtain ⟨τ, τ', n, hn0, hτ'c, hd, hlift, hw', hsign, hn⟩ :=
  exists_lift hγ1 hper hinj hγ' hβ (fun θ => by simp only [polar_add_two_pi])
   (fun θ => by rw [hdβ]; exact bvel_ne_zero (huI _ (hmem θ))) hβr
 have hw : ∀ θ, bvel u θ = τ' θ • deriv γ (τ θ) := fun θ => (hdβ θ).symm.trans (hw' θ)
 have hul : ∀ θ, u (polar 1 θ) = γ (τ θ) := hlift
 have hτ'ne : ∀ θ, τ' θ ≠ 0 := by
  intro θ h0
  rcases hsign with h | h
  ·exact (h θ).ne' h0
  ·exact (h θ).ne h0
 have hdS : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
 have hdc : Continuous (deriv γ) := hdS.continuous
 have hdper : ∀ t, deriv γ (t + 1) = deriv γ t := by
  intro t
  have h1 : (fun x => γ (x + 1)) = γ := funext hper
  have h2 := deriv_comp_add_const γ 1 t
  rw [h1] at h2
  exact h2.symm
 have hτc : Continuous τ := continuous_iff_continuousAt.mpr fun θ => (hd θ).continuousAt
 have hq : ∀ t, 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := fun t =>
  lt_of_le_of_ne (by positivity) (hhor t).symm
 have hA := integral_lift (G := fun t => γ t 0 * deriv γ t 1 - γ t 1 * deriv γ t 0)
  (((cont_co hγ1.continuous 0).mul (cont_co hdc 1)).sub
   ((cont_co hγ1.continuous 1).mul (cont_co hdc 0)))
  (fun t => by simp only [hper, hdper]) hτ'c hd hn
 obtain ⟨V, hV, hDV, hVU, hpos⟩ := geo_nbhd hUo hDU huS huI
 have huV := huS.mono hVU
 obtain ⟨N', hN⟩ := boundary_normal hV hDV huV hpos h
 have cN : Continuous fun θ => gNu u (polar 1 θ) :=
  continuous_iff_continuousAt.mpr fun θ => (hN θ).1.continuousAt
 have hN2 : ∀ θ, gNu u (polar 1 θ) 2 = 0 := fun θ => by
  rw [(hN θ).2.2.2.1, hv _ (pol1_S1 θ), mul_zero]
 obtain ⟨a, ha, hNa⟩ := normal_sign (N0 := fun θ => gNu u (polar 1 θ) 0)
  (N1 := fun θ => gNu u (polar 1 θ) 1) (X := fun θ => deriv γ (τ θ) 0)
  (Y := fun θ => deriv γ (τ θ) 1) (cont_co cN 0) (cont_co cN 1)
  (cont_co (hdc.comp hτc) 0) (cont_co (hdc.comp hτc) 1)
  (fun θ => by
   have h1 := (hN θ).2.1
   rw [in3_eq, hN2 θ] at h1
   linarith)
  (fun θ => by
   have h1 := (hN θ).2.2.1
   rw [in3_eq, hN2 θ, hw θ] at h1
   simp only [PiLp.smul_apply, smul_eq_mul] at h1
   have h2 : τ' θ * (deriv γ (τ θ) 0 * gNu u (polar 1 θ) 0 +
    deriv γ (τ θ) 1 * gNu u (polar 1 θ) 1) = 0 := by linarith
   exact (mul_eq_zero.mp h2).resolve_left (hτ'ne θ))
  (fun θ => hq (τ θ))
 have hnτ : ∀ θ, 0 < (n : ℝ) * τ' θ := by
  intro θ
  have h2 := hn 0
  have h3 : (0 : ℝ) < 0 + 2 * π := by positivity
  rcases hsign with h1 | h1
  ·have h4 : StrictMono τ := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]
    exact h1 x
   have h5 := h4 h3
   exact mul_pos (by linarith) (h1 θ)
  ·have h4 : StrictAnti τ := strictAnti_of_deriv_neg fun x => by
    rw [(hd x).deriv]
    exact h1 x
   have h5 := h4 h3
   exact mul_pos_of_neg_of_neg (by linarith) (h1 θ)
 have hI : 0 < h * (n * ∫ t in (0 : ℝ)..1, (γ t 0 * deriv γ t 1 - γ t 1 * deriv γ t 0)) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have j := intervalIntegral.intervalIntegral_pos_of_pos (hfc.intervalIntegrable 0 (2 * π)) hfl hpi
  rw [hint] at j
  rw [<- hA]
  refine lt_of_lt_of_eq j ?_
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  change u (polar 1 θ) 0 * bvel u θ 1 - u (polar 1 θ) 1 * bvel u θ 0 =
   (γ (τ θ) 0 * deriv γ (τ θ) 1 - γ (τ θ) 1 * deriv γ (τ θ) 0) * τ' θ
  rw [hw θ, hul θ]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring
 have hr0 : 0 < Real.sqrt (deriv γ (τ 0) 0 ^ 2 + deriv γ (τ 0) 1 ^ 2) := Real.sqrt_pos.mpr (hq _)
 have hF : 0 < -(a * τ' 0 * Real.sqrt (deriv γ (τ 0) 0 ^ 2 + deriv γ (τ 0) 1 ^ 2)) := by
  have h1 := hfl 0
  rw [(hN 0).2.2.2.2.1, (hNa 0).1, (hNa 0).2, hw 0, PiLp.smul_apply, PiLp.smul_apply,
   smul_eq_mul, smul_eq_mul, mD2_flux_alg hr0 (Real.sq_sqrt (hq (τ 0)).le)] at h1
  exact h1
 exact ⟨V, a, h, τ, hV, hDV, huV, hpos, ha, hs, hh, hul, mD2_sign hr0 hF (hnτ 0) hI,
  fun θ => ⟨(hNa θ).1, (hNa θ).2, hN2 θ⟩⟩
lemma mD2_known_nu {H : ℝ} {u ν : E2 -> E3} {T : E3 -> E2} {O : Set E3} (hK : Known H u ν T O)
  {z : E2} (hz : z ∈ Metric.ball (0 : E2) (3 / 2)) : gNu u z = ν z := by
 have hE := hK.pos z hz
 have hW : gW u z = gE u z := by
  rw [gW, hK.conf0 z hz, hK.conf1 z hz]
  rw [show gE u z * gE u z - 0 ^ 2 = gE u z ^ 2 by ring, Real.sqrt_sq hE.le]
 rw [gNu, hW, hK.cross z hz, smul_smul, one_div, inv_mul_cancel₀ hE.ne', one_smul]
lemma mD2_known_H {H h : ℝ} {u ν : E2 -> E3} {T : E3 -> E2} {O : Set E3} (hK : Known H u ν T O)
  (hh : ∀ p ∈ D2, gE u p * gN u p - 2 * gF u p * gM u p + gG u p * gL u p =
    2 * h * gW u p ^ 2) : h = H := by
 have h0 : (0 : E2) ∈ Metric.ball (0 : E2) (3 / 2) := Metric.mem_ball_self (by norm_num)
 have h0D : (0 : E2) ∈ D2 := Metric.mem_closedBall_self zero_le_one
 have hE := hK.pos 0 h0
 have hpos : ∀ p ∈ Metric.ball (0 : E2) (3 / 2), 0 < gE u p * gG u p - gF u p ^ 2 := by
  intro p hp
  rw [hK.conf0 p hp, hK.conf1 p hp]
  have := mul_pos (hK.pos p hp) (hK.pos p hp)
  linarith
 obtain ⟨w1, -, -, w4, -⟩ := weingarten Metric.isOpen_ball hK.hu hpos h0
 have hev : gNu u =ᶠ[𝓝 0] ν := by
  filter_upwards [Metric.isOpen_ball.mem_nhds h0] with z hz
  exact mD2_known_nu hK hz
 have hd : ∀ j, pderiv2 j (gNu u) 0 = pderiv2 j ν 0 := fun j => by
  rw [pderiv2, pderiv2, hev.fderiv_eq]
 rw [hd] at w1 w4
 have ht := hK.trace 0 h0
 rw [w1, w4] at ht
 have h1 := hh 0 h0D
 have hW2 : gW u 0 ^ 2 = gE u 0 ^ 2 := by
  rw [gW, Real.sq_sqrt (hpos 0 h0).le, hK.conf0 0 h0, hK.conf1 0 h0]
  ring
 rw [hW2, hK.conf0 0 h0, hK.conf1 0 h0] at h1
 have h2 : (h - H) * gE u 0 ^ 2 = 0 := by linear_combination (-1 / 2) * h1 - (gE u 0 / 2) * ht
 have h3 := (mul_eq_zero.mp h2).resolve_right (pow_pos hE 2).ne'
 linarith
lemma mD2_comp {H h s : ℝ} {v : E2 -> E3} {V : Set E2} (hV : IsOpen V) (hDV : D2 ⊆ V)
  (hv : ContDiffOn ℝ ∞ v V) (hpos : ∀ p ∈ V, 0 < gE v p * gG v p - gF v p ^ 2)
  (hs : s = 1 ∨ s = -1) (hsh : s * h = H)
  (hh : ∀ p ∈ D2, gE v p * gN v p - 2 * gF v p * gM v p + gG v p * gL v p =
    2 * h * gW v p ^ 2) : Comp H v (fun p => s • gNu v p) V := by
 obtain ⟨-, -, -, -, sn, -, -, -⟩ := geo_smooth hV hv hpos
 have hs2 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
 refine ⟨hV, hDV, hv, sn.const_smul s, hpos, fun p hp => ?_, fun p hp => ?_,
  fun p hp => ?_, fun p hp => ?_⟩
 ·obtain ⟨-, -, -, -, w5⟩ := weingarten hV hv hpos hp
  rw [real_inner_self_eq_norm_sq] at w5
  rw [norm_smul, Real.norm_eq_abs, hs2, one_mul]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp w5
 ·rw [real_inner_smul_right, gNu, real_inner_smul_right]
  have h : inner ℝ (pderiv2 0 v p) (cross3 (pderiv2 0 v p) (pderiv2 1 v p)) = 0 := by
   simp only [in3_eq, c3_a0, c3_a1, c3_a2]
   ring
  rw [h, mul_zero, mul_zero]
 ·rw [real_inner_smul_right, gNu, real_inner_smul_right]
  have h : inner ℝ (pderiv2 1 v p) (cross3 (pderiv2 0 v p) (pderiv2 1 v p)) = 0 := by
   simp only [in3_eq, c3_a0, c3_a1, c3_a2]
   ring
  rw [h, mul_zero, mul_zero]
 ·obtain ⟨w1, w2, w3, w4, -⟩ := weingarten hV hv hpos (hDV hp)
  have hd : ∀ j, pderiv2 j (fun p => s • gNu v p) p = s • pderiv2 j (gNu v) p := fun j => by
   have h1 : DifferentiableAt ℝ (gNu v) p :=
    (sn.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hDV hp))
   rw [pderiv2, pderiv2, fderiv_fun_const_smul h1]
   rfl
  have hW2 : gW v p ^ 2 = gE v p * gG v p - gF v p ^ 2 := Real.sq_sqrt (hpos p (hDV hp)).le
  rw [hd, hd, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
   real_inner_smul_right, w1, w2, w3, w4, <- hW2]
  linear_combination (-s) * hh p hp - (2 * gW v p ^ 2) * hsh
lemma mD2_match {a b s h H A : ℝ} (hH : 0 < H) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
  (hs : s = 1 ∨ s = -1) (hsh : s * h = H) (h1 : H * a * A < 0) (h2 : h * b * A < 0) :
  s * b = a := by
 have h3 : H * (a * A) < 0 := by linarith
 have h4 : a * A < 0 := by
  by_contra hc
  have := mul_nonneg hH.le (not_lt.mp hc)
  linarith
 have hh : h = s * H := by rcases hs with rfl | rfl <;> linarith
 have h5 : H * (s * b * A) < 0 := by
  rw [hh] at h2
  linarith
 have h6 : s * b * A < 0 := by
  by_contra hc
  have := mul_nonneg hH.le (not_lt.mp hc)
  linarith
 rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hs with rfl | rfl <;>
  first | (exfalso; linarith) | norm_num
theorem boundary_match {H : ℝ} {γ : ℝ -> E3} {u ν v : E2 -> E3} {T : E3 -> E2} {O : Set E3}
  (hH : 0 < H) (hu : Extremal H γ u) (hK : Known H u ν T O) (hv : IsCMCDisk H γ v)
  (hvv : VerticalBoundary v) (hflux : ∀ θ, 0 < flux v θ) :
  ∃ (N : E2 -> E3) (U : Set E2), Comp H v N U /\ ∀ p ∈ S1, ∃ q ∈ S1, v p = u q /\ N p = ν q := by
 obtain ⟨⟨hγ, hper, -, -⟩, hinj, hhor, huC, huv, huf, -⟩ := hu
 obtain ⟨V₁, a₁, h₁, τ₁, -, -, -, -, ha₁, -, hh₁, l₁, m₁, n₁⟩ :=
  mD2_form hH hγ hper hinj hhor huC huv huf
 obtain ⟨V, a, h, τ, hV, hDV, hvS, hpos, ha, habs, hh, l, m, n⟩ :=
  mD2_form hH hγ hper hinj hhor hv hvv hflux
 have hu1 : h₁ = H := mD2_known_H hK hh₁
 rw [hu1] at m₁
 obtain ⟨s, hs, hsh⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) /\ s * h = H := by
  rcases abs_choice h with h1 | h1
  ·exact ⟨1, Or.inl rfl, by rw [one_mul, <- h1, habs]⟩
  ·exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, <- h1, habs]⟩
 have hsa := mD2_match hH ha₁ ha hs hsh m₁ m
 refine ⟨fun p => s • gNu v p, V, mD2_comp hV hDV hvS hpos hs hsh hh, fun p hp => ?_⟩
 obtain ⟨θ, rfl⟩ := exists_polar hp
 have x1 : v (polar 1 θ) ∈ u '' S1 := by
  rw [huC.2.2.2, l θ]
  exact ⟨τ θ, rfl⟩
 obtain ⟨q, hq, hqe⟩ := x1
 obtain ⟨φ, rfl⟩ := exists_polar hq
 refine ⟨polar 1 φ, hq, hqe.symm, ?_⟩
 have hqB : polar 1 φ ∈ Metric.ball (0 : E2) (3 / 2) :=
  Metric.closedBall_subset_ball (by norm_num) (pol_D2 zero_le_one le_rfl φ)
 have hγe : γ (τ₁ φ) = γ (τ θ) := by rw [<- l₁, <- l, hqe]
 obtain ⟨k, hk⟩ := hinj _ _ hγe
 have hdp : Function.Periodic (deriv γ) 1 := by
  intro t
  have h1 : (fun x => γ (x + 1)) = γ := funext hper
  have h2 := deriv_comp_add_const γ 1 t
  rw [h1] at h2
  exact h2.symm
 have hde : deriv γ (τ₁ φ) = deriv γ (τ θ) := by
  rw [hk]
  simpa using hdp.int_mul k (τ θ)
 rw [<- mD2_known_nu hK hqB]
 obtain ⟨y0, y1, y2⟩ := n₁ φ
 obtain ⟨z0, z1, z2⟩ := n θ
 rw [hde, <- hsa] at y0 y1
 ext i
 fin_cases i
 ·change s * gNu v (polar 1 θ) 0 = gNu u (polar 1 φ) 0
  rw [y0, z0, mul_assoc]
 ·change s * gNu v (polar 1 θ) 1 = gNu u (polar 1 φ) 1
  rw [y1, z1]
  ring
 ·change s * gNu v (polar 1 θ) 2 = gNu u (polar 1 φ) 2
  rw [y2, z2, mul_zero]
end OMA.P_mo_510794_H3
namespace OMA.P_mo_510794_H3
open OMA.S_mo_510794 MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Real
lemma mD_sign {C S S0 S1 R0 R1 U0 U1 g : ℝ} (h1 : C ^ 2 + S ^ 2 = 1) (h2 : C * S0 + S * S1 = 0)
  (hg : 0 < g) (hU : 0 < C * U0 + S * U1)
  (h : 0 < g * ((S1 * R0 - S0 * R1) * (S1 * U0 - S0 * U1))) : 0 < C * R0 + S * R1 := by
 have e0 : S0 = -(-S * S0 + C * S1) * S := by linear_combination -S0 * h1 + C * h2
 have e1 : S1 = (-S * S0 + C * S1) * C := by linear_combination -S1 * h1 + S * h2
 generalize -S * S0 + C * S1 = c at e0 e1
 subst e0 e1
 have e : g * ((c * C * R0 - -c * S * R1) * (c * C * U0 - -c * S * U1)) =
   (g * c ^ 2 * (C * U0 + S * U1)) * (C * R0 + S * R1) := by ring
 rw [e] at h
 exact pos_of_mul_pos_right h (by positivity)
lemma mD_flux_alg (v0 v1 : E3) (C S : ℝ) (h1 : C ^ 2 + S ^ 2 = 1) :
  (inner ℝ v1 v1 * v0 2 - inner ℝ v0 v1 * v1 2) * C + (inner ℝ v0 v0 * v1 2 - inner ℝ v0 v1 * v0 2) * S =
   inner ℝ ((-S) • v0 + C • v1) ((-S) • v0 + C • v1) * (C • v0 + S • v1) 2 -
    inner ℝ (C • v0 + S • v1) ((-S) • v0 + C • v1) * ((-S) • v0 + C • v1) 2 := by
 simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
  PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, real_inner_comm v0 v1]
 generalize inner ℝ v0 v0 = E
 generalize inner ℝ v0 v1 = F
 generalize inner ℝ v1 v1 = G
 generalize v0 2 = a
 generalize v1 2 = b
 linear_combination (-(G * a - F * b) * C - (E * b - F * a) * S) * h1
lemma mD_frame (u0 u1 : E3) {g : ℝ} (h0 : inner ℝ u0 u0 = g) (h1 : inner ℝ u0 u1 = (0 : ℝ))
  (h2 : inner ℝ u1 u1 = g) (R0 R1 S0 S1 : ℝ) :
  inner ℝ (S0 • u0 + S1 • u1) (S0 • u0 + S1 • u1) * (R0 • u0 + R1 • u1) 2 -
   inner ℝ (R0 • u0 + R1 • u1) (S0 • u0 + S1 • u1) * (S0 • u0 + S1 • u1) 2 =
   g * ((S1 * R0 - S0 * R1) * (S1 * u0 2 - S0 * u1 2)) := by
 simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
  PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, real_inner_comm u0 u1, h0, h1, h2]
 ring
lemma mD_flux_num {v : E2 -> E3} {θ : ℝ} (hW : 0 < gE v (polar 1 θ) * gG v (polar 1 θ) - gF v (polar 1 θ) ^ 2)
  (h : 0 < flux v θ) :
  0 < (inner ℝ (pderiv2 1 v (polar 1 θ)) (pderiv2 1 v (polar 1 θ)) * pderiv2 0 v (polar 1 θ) 2 -
    inner ℝ (pderiv2 0 v (polar 1 θ)) (pderiv2 1 v (polar 1 θ)) * pderiv2 1 v (polar 1 θ) 2) *
    Real.cos θ +
   (inner ℝ (pderiv2 0 v (polar 1 θ)) (pderiv2 0 v (polar 1 θ)) * pderiv2 1 v (polar 1 θ) 2 -
    inner ℝ (pderiv2 0 v (polar 1 θ)) (pderiv2 1 v (polar 1 θ)) * pderiv2 0 v (polar 1 θ) 2) *
    Real.sin θ := by
 have hs := Real.sqrt_pos.2 hW
 unfold gE gF gG at hs
 unfold flux at h
 rw [div_mul_eq_mul_div, div_mul_eq_mul_div, <- add_div] at h
 exact (div_pos_iff_of_pos_right hs).1 h
lemma mD_decomp (x : E2) : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
  x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
 ext i
 fin_cases i <;> simp
lemma mD_fderiv {w : E2 -> E3} {p x : E2} :
  fderiv ℝ w p x = x 0 • pderiv2 0 w p + x 1 • pderiv2 1 w p := by
 conv_lhs => rw [mD_decomp x, map_add, map_smul, map_smul]
 rfl
lemma mD_collar {V : Set E2} (hV : IsOpen V) (hS : S1 ⊆ V) :
  ∃ ε : ℝ, 0 < ε /\ ε < 1 /\ ∀ p : E2, 1 - ε < ‖p‖ -> ‖p‖ <= 1 -> p ∈ V := by
 obtain ⟨δ, hδ, h⟩ := (isCompact_sphere (0 : E2) 1).exists_thickening_subset_open hV hS
 refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
 intro p hp hp1
 have hp0 : 0 < ‖p‖ := by
  have := min_le_right δ (1 / 2)
  linarith
 apply h
 rw [Metric.mem_thickening_iff]
 refine ⟨‖p‖⁻¹ • p, ?_, ?_⟩
 ·rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
 ·have e : p - ‖p‖⁻¹ • p = (1 - ‖p‖⁻¹) • p := by rw [sub_smul, one_smul]
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs]
  have h1 : 1 <= ‖p‖⁻¹ := (one_le_inv₀ hp0).2 hp1
  rw [abs_of_nonpos (by linarith)]
  have h2 : -(1 - ‖p‖⁻¹) * ‖p‖ = 1 - ‖p‖ := by field_simp; ring
  rw [h2]
  have := min_le_left δ (1 / 2)
  linarith
lemma mD_collar_conn {ε : ℝ} (hε1 : ε < 1) : IsPreconnected {p : E2 | 1 - ε < ‖p‖ /\ ‖p‖ < 1} := by
 have h : {p : E2 | 1 - ε < ‖p‖ /\ ‖p‖ < 1} =
   (fun x : ℝ × ℝ => polar x.1 x.2) '' (Ioo (1 - ε) 1 ×ˢ univ) := by
  ext p
  constructor
  ·rintro ⟨h1, h2⟩
   have hp0 : 0 < ‖p‖ := by linarith
   have hq : ‖p‖⁻¹ • p ∈ S1 := by
    rw [S1, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
   obtain ⟨θ, hθ⟩ := exists_polar hq
   refine ⟨(‖p‖, θ), ⟨⟨h1, h2⟩, mem_univ _⟩, ?_⟩
   have h3 : polar ‖p‖ θ = ‖p‖ • polar 1 θ := by
    simp [polar, smul_add, smul_smul]
   change polar ‖p‖ θ = p
   rw [h3, <- hθ, smul_smul, mul_inv_cancel₀ hp0.ne', one_smul]
  ·rintro ⟨⟨r, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
   have h3 : ‖polar r θ‖ = r := by
    have h4 := norm_polar_sq r θ
    have h5 : 0 < r := by simp only at h1; linarith
    exact (sq_eq_sq₀ (norm_nonneg _) h5.le).1 h4
   simp only [Set.mem_ofPred_eq, h3]
   exact ⟨h1, h2⟩
 rw [h]
 exact ((isPreconnected_Ioo).prod isPreconnected_univ).image _ cont_pol.continuousOn
lemma mD_radial {h : E2 -> ℝ} {V : Set E2} (hV : IsOpen V) (hh : ContDiffOn ℝ ∞ h V) (hS : S1 ⊆ V)
  (h1 : ∀ p ∈ S1, h p = 1) (hd : ∀ p ∈ S1, 0 < fderiv ℝ h p p) :
  ∃ ε : ℝ, 0 < ε /\ ε < 1 /\ ∀ p : E2, 1 - ε < ‖p‖ -> ‖p‖ < 1 -> p ∈ V /\ h p < 1 := by
 have hc : ContinuousOn (fun p => fderiv ℝ h p p) V :=
  (hh.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_id
 have hO : IsOpen (V ∩ (fun p => fderiv ℝ h p p) ⁻¹' Ioi 0) := hc.isOpen_inter_preimage hV isOpen_Ioi
 obtain ⟨ε, h0, h2, h3⟩ := mD_collar hO fun p hp => ⟨hS hp, hd p hp⟩
 refine ⟨ε, h0, h2, fun p hp hp1 => ⟨(h3 p hp hp1.le).1, ?_⟩⟩
 have hp0 : 0 < ‖p‖ := by linarith
 set e : E2 := ‖p‖⁻¹ • p with he
 have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
 have hpe : p = ‖p‖ • e := by rw [he, smul_smul, mul_inv_cancel₀ hp0.ne', one_smul]
 have hmem : ∀ s ∈ Icc ‖p‖ 1, s • e ∈ V /\ 0 < fderiv ℝ h (s • e) (s • e) := by
  intro s hs
  have hs0 : 0 < s := hp0.trans_le hs.1
  have hn : ‖s • e‖ = s := by rw [norm_smul, hen, mul_one, Real.norm_of_nonneg hs0.le]
  exact h3 (s • e) (by rw [hn]; linarith [hs.1]) (by rw [hn]; exact hs.2)
 have hder : ∀ s ∈ Icc ‖p‖ 1, HasDerivAt (fun s : ℝ => h (s • e)) (fderiv ℝ h (s • e) e) s := by
  intro s hs
  have hh' : DifferentiableAt ℝ h (s • e) :=
   ((hh.contDiffAt (hV.mem_nhds (hmem s hs).1)).differentiableAt (by simp))
  have := hh'.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const e)
  simpa [Function.comp_def] using this
 have hm : StrictMonoOn (fun s : ℝ => h (s • e)) (Icc ‖p‖ 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
   (fun s hs => (hder s hs).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  have hs' : s ∈ Icc ‖p‖ 1 := Ioo_subset_Icc_self hs
  rw [(hder s hs').deriv]
  have := (hmem s hs').2
  rw [map_smul, smul_eq_mul] at this
  exact pos_of_mul_pos_right this (hp0.trans hs.1).le
 have := hm (left_mem_Icc.2 hp1.le) (right_mem_Icc.2 hp1.le) hp1
 simp only [one_smul] at this
 rw [<- hpe] at this
 have h5 := h1 e (by rw [S1, mem_sphere_zero_iff_norm]; exact hen)
 linarith
lemma mD_radial_pos {H : ℝ} {u ν v N : E2 -> E3} {T : E3 -> E2} {O : Set E3} {U : Set E2}
  (hK : Known H u ν T O) (hC : Comp H v N U) (hfu : ∀ θ, 0 < flux u θ) (hfv : ∀ θ, 0 < flux v θ)
  (hFS : ∀ p ∈ S1, p ∈ Reg N O U /\ ‖T (N p)‖ = 1)
  (hz : ∀ p ∈ S1, pderiv2 0 (dif u v N T) p = 0 /\ pderiv2 1 (dif u v N T) p = 0) :
  ∀ p ∈ S1, 0 < fderiv ℝ (fun x => ‖T (N x)‖ ^ 2) p p := by
 intro p hp
 obtain ⟨hVo, hFs, hys, -⟩ := A_smooth hK hC
 obtain ⟨hpV, hF1⟩ := hFS p hp
 obtain ⟨θ, rfl⟩ := exists_polar hp
 set F : E2 -> E2 := fun x => T (N x) with hFd
 set p : E2 := polar 1 θ with hpd
 obtain ⟨φ, hφ⟩ := exists_polar (show F p ∈ S1 by rw [S1, mem_sphere_zero_iff_norm]; exact hF1)
 have dF : DifferentiableAt ℝ F p := (hFs.contDiffAt (hVo.mem_nhds hpV)).differentiableAt (by simp)
 have hFB : F p ∈ Metric.ball (0 : E2) (3 / 2) := hK.TV _ hpV.2
 have du : DifferentiableAt ℝ u (F p) :=
  (hK.hu.contDiffAt (Metric.isOpen_ball.mem_nhds hFB)).differentiableAt (by simp)
 have dv : DifferentiableAt ℝ v p :=
  (hC.hv.contDiffAt (hC.hU.mem_nhds hpV.1)).differentiableAt (by simp)
 have hy0 : fderiv ℝ (dif u v N T) p = 0 := by
  ext1 x
  rw [mD_fderiv, (hz _ hp).1, (hz _ hp).2]
  simp
 have hchain : ∀ x, fderiv ℝ v p x = fderiv ℝ u (F p) (fderiv ℝ F p x) := by
  intro x
  have h1 : HasFDerivAt (dif u v N T) (fderiv ℝ v p - (fderiv ℝ u (F p)).comp (fderiv ℝ F p)) p :=
   dv.hasFDerivAt.sub (du.hasFDerivAt.comp p dF.hasFDerivAt)
  have h2 := h1.fderiv
  rw [hy0] at h2
  have h3 := congrArg (fun L : E2 →L[ℝ] E3 => L x) h2
  simp only [zero_apply, sub_apply,
   ContinuousLinearMap.comp_apply] at h3
  exact (sub_eq_zero.1 h3.symm)
 set t : E2 := (-Real.sin θ) • e0 + Real.cos θ • e1 with ht
 set R : E2 := fderiv ℝ F p p with hR
 set S : E2 := fderiv ℝ F p t with hS
 have hvr : Real.cos θ • pderiv2 0 v p + Real.sin θ • pderiv2 1 v p =
   R 0 • pderiv2 0 u (F p) + R 1 • pderiv2 1 u (F p) := by
  rw [<- mD_fderiv, <- hchain p, mD_fderiv]
  simp [hpd, polar_apply_zero, polar_apply_one]
 have hvt : (-Real.sin θ) • pderiv2 0 v p + Real.cos θ • pderiv2 1 v p =
   S 0 • pderiv2 0 u (F p) + S 1 • pderiv2 1 u (F p) := by
  rw [<- mD_fderiv, <- hchain t, mD_fderiv]
  simp [ht, e0_apply_zero, e0_apply_one, e1_apply_zero, e1_apply_one]
 have hnd : ∀ x, fderiv ℝ (fun x => ‖F x‖ ^ 2) p x = 2 * inner ℝ (F p) (fderiv ℝ F p x) := by
  intro x
  have h1 := (dF.hasFDerivAt.norm_sq).fderiv
  rw [h1]
  simp
 have hinn : ∀ x : E2, inner ℝ (F p) x = Real.cos φ * x 0 + Real.sin φ * x 1 := by
  intro x
  rw [hφ, PiLp.inner_apply, Fin.sum_univ_two, polar_apply_zero, polar_apply_one]
  simp [mul_comm]
 have hSt : Real.cos φ * S 0 + Real.sin φ * S 1 = 0 := by
  have h1 : HasDerivAt (fun s => ‖F (polar 1 s)‖ ^ 2) (fderiv ℝ (fun x => ‖F x‖ ^ 2) p t) θ := by
   have h2 : DifferentiableAt ℝ (fun x => ‖F x‖ ^ 2) (polar 1 θ) := dF.norm_sq ℝ
   have h3 := h2.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polar_theta 1 θ)
   simpa [Function.comp_def, ht, one_mul] using h3
  have h2 : (fun s => ‖F (polar 1 s)‖ ^ 2) = fun _ => (1 : ℝ) := by
   funext s
   have := (hFS _ (pol1_S1 s)).2
   simp only [hFd, this, one_pow]
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const θ (1 : ℝ))
  rw [hnd, hinn] at h3
  linarith
 have hg := hK.pos _ hFB
 have h0 := hK.conf0 _ hFB
 have h1 := hK.conf1 _ hFB
 have hUpos : 0 < Real.cos φ * pderiv2 0 u (F p) 2 + Real.sin φ * pderiv2 1 u (F p) 2 := by
  have h2 := mD_flux_num (v := u) (θ := φ) (by rw [<- hφ, h0, h1]; nlinarith [mul_pos hg hg]) (hfu φ)
  rw [<- hφ] at h2
  unfold gE at hg h1
  unfold gF at h0
  unfold gG at h1
  rw [h0, h1] at h2
  have h3 : (inner ℝ (pderiv2 0 u (F p)) (pderiv2 0 u (F p)) : ℝ) *
    (Real.cos φ * pderiv2 0 u (F p) 2 + Real.sin φ * pderiv2 1 u (F p) 2) > 0 := by
   linarith
  exact pos_of_mul_pos_right h3 hg.le
 have hVpos := mD_flux_num (v := v) (θ := θ) (hC.imm _ hpV.1) (hfv θ)
 rw [mD_flux_alg _ _ _ _ (Real.cos_sq_add_sin_sq θ), <- hpd, hvr, hvt,
  mD_frame _ _ (g := gE u (F p)) rfl h0 h1] at hVpos
 have h4 := mD_sign (Real.cos_sq_add_sin_sq φ) hSt hg hUpos hVpos
 rw [hnd, hinn]
 linarith
theorem same_side {H : ℝ} {γ : ℝ -> E3} {u ν v : E2 -> E3} {T : E3 -> E2} {O : Set E3}
  (hH : 0 < H) (hu : Extremal H γ u) (hK : Known H u ν T O) (hv : IsCMCDisk H γ v)
  (hvv : VerticalBoundary v) (hflux : ∀ θ, 0 < flux v θ) : u '' D2 = v '' D2 := by
 obtain ⟨N, U, hC, hm⟩ := boundary_match hH hu hK hv hvv hflux
 obtain ⟨hVo, hFs, hys, hrs⟩ := A_smooth hK hC
 have hSD : S1 ⊆ D2 := Metric.sphere_subset_closedBall
 have hBD : Metric.ball (0 : E2) 1 ⊆ D2 := Metric.ball_subset_closedBall
 have hbd : ∀ p ∈ S1, p ∈ Reg N O U /\ T (N p) ∈ S1 /\ dif u v N T p = 0 := by
  intro p hp
  obtain ⟨q, hq, h1, h2⟩ := hm p hp
  obtain ⟨h3, h4⟩ := hK.Tν q (hSD hq)
  refine ⟨⟨hC.hDU (hSD hp), h2 ▸ h3⟩, ?_, ?_⟩
  ·rw [h2, h4]; exact hq
  ·unfold dif
   rw [h2, h4, h1, sub_self]
 have hSV : S1 ⊆ Reg N O U := fun p hp => (hbd p hp).1
 have dy : ∀ p ∈ Reg N O U, DifferentiableAt ℝ (dif u v N T) p := fun p hp =>
  (hys.contDiffAt (hVo.mem_nhds hp)).differentiableAt (by simp)
 have hr0 : ∀ k, ∀ p ∈ S1, ww u v N T k p = 0 := by
  intro k p hp
  obtain ⟨θ, rfl⟩ := exists_polar hp
  refine A_boundary hK hC (hSV hp) (hSD hp) (a := -Real.sin θ) (b := Real.cos θ) ?_ ?_ k
  ·have := Real.sin_sq_add_cos_sq θ
   rw [neg_sq, this]; norm_num
  ·have h1 := hd_pol_th (dy _ (hSV hp))
   have h2 : (fun t => dif u v N T (polar 1 t)) = fun _ => (0 : E3) := by
    funext t
    exact (hbd _ (pol1_S1 t)).2.2
   rw [h2] at h1
   have h3 := h1.unique (hasDerivAt_const θ (0 : E3))
   simpa [pderiv2, e0, e1, one_mul] using h3
 obtain ⟨hA, hB, hJ⟩ := A_coef hC
 obtain ⟨κ, hκ, hM⟩ := A_ineq hK hC
 have hJ' : ∀ p ∈ D2, 0 < jac (cA v) (cB v) p := fun p hp => hJ p (hC.hDU hp)
 obtain ⟨ε₁, h10, h11, hcol⟩ := uc_collar hC.hU hC.hDU hA hB hJ' hVo hSV hrs hr0 hκ hM
 have hn1 : ∀ p ∈ S1, p ∈ Reg N O U /\ ‖T (N p)‖ = 1 := fun p hp =>
  ⟨hSV hp, by simpa [S1] using (hbd p hp).2.1⟩
 have hrad := mD_radial_pos hK hC hu.2.2.2.2.2.1 hflux hn1
  fun p hp => A_zero hK hC (hSV hp) fun k => hr0 k p hp
 obtain ⟨ε₂, h20, h21, hcol2⟩ := mD_radial hVo (hFs.norm_sq ℝ) hSV
  (fun p hp => by simp only [(hn1 p hp).2, one_pow]) hrad
 let P : Set E2 := Metric.ball 0 1 ∩ (U ∩ N ⁻¹' {y | 0 < y 2})
 have hPo : IsOpen P := by
  refine Metric.isOpen_ball.inter (hC.hN.continuousOn.isOpen_inter_preimage hC.hU ?_)
  exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
 have hPV : P ⊆ Reg N O U := fun p hp => ⟨hp.2.1, hK.cap _ (hC.unit p hp.2.1) (le_of_lt hp.2.2)⟩
 let ε : ℝ := min ε₁ ε₂
 have hε0 : 0 < ε := lt_min h10 h20
 have hε1 : ε < 1 := (min_le_left _ _).trans_lt h11
 have hCP : {p : E2 | 1 - ε < ‖p‖ /\ ‖p‖ < 1} ⊆ P := by
  rintro p ⟨hp1, hp2⟩
  have h1 : 1 - ε₂ < ‖p‖ := by have := min_le_right ε₁ ε₂; simp only [ε] at hp1; linarith
  obtain ⟨h2, h3⟩ := hcol2 p h1 hp2
  have h4 : ‖T (N p)‖ < 1 := by nlinarith [norm_nonneg (T (N p))]
  exact ⟨by simpa using hp2, h2.1, (hK.third_pos _ h2.2 (hC.unit p h2.1)).2 h4⟩
 obtain ⟨p0, hp0⟩ : ∃ p0 : E2, p0 ∈ {p : E2 | 1 - ε < ‖p‖ /\ ‖p‖ < 1} := by
  refine ⟨polar (1 - ε / 2) 0, ?_⟩
  have h3 : ‖polar (1 - ε / 2) 0‖ = 1 - ε / 2 :=
   (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 (norm_polar_sq _ _)
  rw [Set.mem_ofPred_eq, h3]
  constructor <;> linarith
 let Ω : Set E2 := connectedComponentIn P p0
 have hΩP : Ω ⊆ P := connectedComponentIn_subset _ _
 have hΩo : IsOpen Ω := hPo.connectedComponentIn
 have hΩc : IsConnected Ω := isConnected_connectedComponentIn_iff.2 (hCP hp0)
 have hCΩ : {p : E2 | 1 - ε < ‖p‖ /\ ‖p‖ < 1} ⊆ Ω :=
  (mD_collar_conn hε1).subset_connectedComponentIn hp0 hCP
 have hΩV : Ω ⊆ Reg N O U := hΩP.trans hPV
 have hΩB : Ω ⊆ Metric.ball 0 1 := fun p hp => (hΩP hp).1
 have hCo : IsOpen {p : E2 | 1 - ε < ‖p‖ /\ ‖p‖ < 1} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
 have hrΩ := uc_conn hC.hU hC.hDU hA hB hJ' hVo hrs hκ hM hΩo hΩc.isPreconnected hΩV hΩB (hCΩ hp0)
  (Filter.eventually_of_mem (hCo.mem_nhds hp0) fun p hp k =>
   (hcol p (by have := min_le_left ε₁ ε₂; have := hp.1; simp only [ε] at this; linarith) hp.2.le).2 k)
 have hdy : ∀ p ∈ Ω, fderiv ℝ (dif u v N T) p = 0 := by
  intro p hp
  obtain ⟨h1, h2⟩ := A_zero hK hC (hΩV hp) (hrΩ p hp)
  ext1 x
  rw [mD_fderiv, h1, h2]
  simp
 have hyΩ : ∀ p ∈ Ω, dif u v N T p = 0 := by
  have hconst : ∀ p ∈ Ω, dif u v N T p = dif u v N T p0 := fun p hp =>
   hΩo.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hΩc.isPreconnected
    (fun x hx => (dy x (hΩV hx)).differentiableWithinAt) (fun x hx => hdy x hx) hp (hCΩ hp0)
  have hq := hbd (polar 1 0) (pol1_S1 0)
  have hcont : Tendsto (fun s : ℝ => dif u v N T (polar s 0)) (𝓝[<] 1) (𝓝 (dif u v N T (polar 1 0))) :=
   ((dy _ hq.1).continuousAt.tendsto.comp
    ((cont_pol.comp (Continuous.prodMk_left (0 : ℝ))).tendsto 1)).mono_left
    nhdsWithin_le_nhds
  have hev : ∀ᶠ s : ℝ in 𝓝[<] 1, dif u v N T (polar s 0) = dif u v N T p0 := by
   filter_upwards [Ioo_mem_nhdsLT (show 1 - ε < 1 by linarith)] with s hs
   refine hconst _ (hCΩ ?_)
   have h3 : ‖polar s 0‖ = s :=
    (sq_eq_sq₀ (norm_nonneg _) (by linarith [hs.1])).1 (norm_polar_sq _ _)
   rw [Set.mem_ofPred_eq, h3]
   exact hs
  have h1 := tendsto_nhds_unique (hcont.congr' hev) tendsto_const_nhds
  intro p hp
  rw [hconst p hp, <- h1, hq.2.2]
 have hvF : ∀ p ∈ Ω, v p = u (T (N p)) := fun p hp => sub_eq_zero.1 (hyΩ p hp)
 have hFlt : ∀ p ∈ Ω, ‖T (N p)‖ < 1 := fun p hp =>
  (hK.third_pos _ (hΩV hp).2 (hC.unit p (hΩV hp).1)).1 (hΩP hp).2.2
 have hloc : IsLocalHomeomorphOn (fun p => T (N p)) Ω := by
  refine IsLocalHomeomorphOn.mk _ _ fun p hp => ?_
  have hpV := hΩV hp
  have cF := hFs.contDiffAt (hVo.mem_nhds hpV)
  have dF : DifferentiableAt ℝ (fun p => T (N p)) p := cF.differentiableAt (by simp)
  have hFB : T (N p) ∈ Metric.ball (0 : E2) (3 / 2) := hK.TV _ hpV.2
  have du : DifferentiableAt ℝ u (T (N p)) :=
   (hK.hu.contDiffAt (Metric.isOpen_ball.mem_nhds hFB)).differentiableAt (by simp)
  have h1 : v =ᶠ[𝓝 p] u ∘ fun p => T (N p) :=
   Filter.eventually_of_mem (hΩo.mem_nhds hp) hvF
  have h2 : fderiv ℝ v p = (fderiv ℝ u (T (N p))).comp (fderiv ℝ (fun p => T (N p)) p) := by
   rw [h1.fderiv_eq]
   exact fderiv_comp p du dF
  have hinj : Function.Injective (fderiv ℝ (fun p => T (N p)) p) := by
   have h3 := hv.2.1 p (hBD (hΩB hp))
   rw [h2, ContinuousLinearMap.coe_comp] at h3
   exact h3.of_comp
  let e : E2 ≃L[ℝ] E2 := (LinearEquiv.ofInjectiveEndo
   (fderiv ℝ (fun p => T (N p)) p : E2 →ₗ[ℝ] E2) hinj).toContinuousLinearEquiv
  have he : HasFDerivAt (fun p => T (N p)) (e : E2 →L[ℝ] E2) p := by
   have : (e : E2 →L[ℝ] E2) = fderiv ℝ (fun p => T (N p)) p := by
    ext1 x
    rfl
   rw [this]
   exact dF.hasFDerivAt
  exact ⟨cF.toOpenPartialHomeomorph _ he (by simp),
   cF.mem_toOpenPartialHomeomorph_source he (by simp), fun x _ => rfl⟩
 have hprop : ∀ r < 1, IsCompact (Ω ∩ (fun p => T (N p)) ⁻¹' Metric.closedBall 0 r) := by
  intro r hr
  have hKsub : Ω ∩ (fun p => T (N p)) ⁻¹' Metric.closedBall 0 r ⊆ D2 := fun p hp => hBD (hΩB hp.1)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E2) 1) ?_ hKsub
  refine isClosed_of_closure_subset fun p hp => ?_
  have hpD : p ∈ D2 := closure_minimal hKsub Metric.isClosed_closedBall hp
  have hpU := hC.hDU hpD
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c /\
    ∀ q ∈ Ω ∩ (fun p => T (N p)) ⁻¹' Metric.closedBall 0 r, c <= N q 2 := by
   have hcb : Metric.closedBall (0 : E2) r ⊆ Metric.ball 0 (3 / 2) :=
    Metric.closedBall_subset_ball (by linarith)
   have hcn : ContinuousOn (fun z => ν z 2) (Metric.closedBall (0 : E2) r) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
     (hK.hν.continuousOn.mono hcb)
   have hpos : ∀ z ∈ Metric.closedBall (0 : E2) r, 0 < ν z 2 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := (by simpa using hz : ‖z‖ <= r).trans_lt hr
    obtain ⟨h1, h2⟩ := hK.Tν z (by rw [D2, mem_closedBall_zero_iff]; exact hz1.le)
    exact (hK.third_pos _ h1 (hK.unit z (hcb hz))).2 (by rw [h2]; exact hz1)
   rcases (Metric.closedBall (0 : E2) r).eq_empty_or_nonempty with he | hne
   ·refine ⟨1, one_pos, fun q hq => ?_⟩
    have := hq.2
    rw [he] at this
    exact this.elim
   ·obtain ⟨z0, hz0, hmin⟩ := (isCompact_closedBall (0 : E2) r).exists_isMinOn hne hcn
    refine ⟨ν z0 2, hpos z0 hz0, fun q hq => ?_⟩
    have h1 := hmin hq.2
    have h2 := hK.νT (N q) (hΩV hq.1).2 (hC.unit q (hΩV hq.1).1)
    simp only [Set.mem_ofPred_eq, h2] at h1
    exact h1
  have cN : ContinuousAt N p := hC.hN.continuousOn.continuousAt (hC.hU.mem_nhds hpU)
  have cN2 : ContinuousAt (fun p => N p 2) p :=
   (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp cN
  have hNp : c <= N p 2 := by
   have h1 := mem_closure_iff_frequently.1 hp
   by_contra hlt
   have h2 := cN2.eventually (gt_mem_nhds (not_le.1 hlt))
   obtain ⟨q, hq1, hq2⟩ := (h1.and_eventually h2).exists
   exact absurd (hc q hq1) (not_le.2 hq2)
  have hpO : N p ∈ O := hK.cap _ (hC.unit p hpU) (hc0.le.trans hNp)
  have hpB : p ∈ Metric.ball (0 : E2) 1 := by
   rw [mem_ball_zero_iff]
   have h1 : ‖p‖ <= 1 := by simpa [D2] using hpD
   refine lt_of_le_of_ne h1 fun h2 => ?_
   have h3 := (hK.third_zero _ hpO (hC.unit p hpU)).2
    (hn1 p (by rw [S1, mem_sphere_zero_iff_norm]; exact h2)).2
   linarith
  have hpP : p ∈ P := ⟨hpB, hpU, hc0.trans_le hNp⟩
  have hpΩ : p ∈ Ω := by
   have h1 : p ∈ closure Ω := closure_mono inter_subset_left hp
   have h2 : IsPreconnected (insert p Ω) :=
    hΩc.isPreconnected.subset_closure (subset_insert _ _) (insert_subset h1 subset_closure)
   exact h2.subset_connectedComponentIn (mem_insert_of_mem _ (hCΩ hp0))
    (insert_subset hpP hΩP) (mem_insert _ _)
  refine ⟨hpΩ, ?_⟩
  have cF : ContinuousAt (fun p => T (N p)) p :=
   hFs.continuousOn.continuousAt (hVo.mem_nhds (hΩV hpΩ))
  have h1 : (fun p => T (N p)) p ∈ closure (Metric.closedBall (0 : E2) r) :=
   closure_mono (image_subset_iff.2 fun q hq => hq.2)
    (cF.continuousWithinAt.mem_closure_image hp)
  rwa [Metric.isClosed_closedBall.closure_eq] at h1
 obtain ⟨hΩ1, hΩ2⟩ := topo_disk hΩo hΩB hΩc hε0 (fun p h1 h2 => hCΩ ⟨h1, h2⟩)
  (hFs.continuousOn.mono hΩV) (fun p hp => by simpa using hFlt p hp) hloc hprop
 have hD : D2 = Metric.ball 0 1 ∪ S1 := Metric.ball_union_sphere.symm
 rw [hD, image_union, image_union, hu.2.2.2.1.2.2.2, hv.2.2.2]
 congr 1
 ext x
 constructor
 ·rintro ⟨z, hz, rfl⟩
  rw [<- hΩ2] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact ⟨p, hΩB hp, hvF p hp⟩
 ·rintro ⟨p, hp, rfl⟩
  rw [<- hΩ1] at hp
  exact ⟨T (N p), by simpa using hFlt p hp, (hvF p hp).symm⟩
end OMA.P_mo_510794_H3
open OMA.P_mo_510794_H3 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510794.main) := by
 intro hmain
 obtain ⟨ε, K, n, b, Cp, p, r, C3, h0, h1, hs, hn, -, hC, h3, B1, B2, -, hb, -⟩ :=
  H3.M1_output (1 / 100) (by norm_num)
 obtain ⟨H, γ, u, ν, T, O, hH, hu, hK⟩ := known_of_data h0 h1 hs hn hC h3 B1 B2 hb
 have hu' := hu
 obtain ⟨hγ, hinj, hhor, hdisk, hvert, hflux, humb⟩ := hu'
 obtain ⟨v, hv, hne⟩ := hmain H γ u hH hγ hdisk
 obtain ⟨hvv, hsign⟩ := flux_rigidity hH hγ.1 hγ.2.1 hinj hhor hdisk hvert hflux hv
 rcases hsign with hpos | hneg
 ·exact hne (same_side hH hu hK hv hvv hpos)
 ·exact opposite_sign_false hH hγ.1 hγ.2.1 hinj hhor hdisk hv hvert hvv hflux hneg humb
