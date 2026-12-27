import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Interior estimates for the first two derivatives of a harmonic function.
The convolution with a normalized radial kernel reproduces the function near
the center. Differentiating the kernel and applying Cauchy–Schwarz gives the bounds.
-/

open OMA.S_mo_283568 MeasureTheory Metric Set Filter Function InnerProductSpace
open scoped ContDiff Topology Convolution ENNReal

namespace OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2
-- The gradient of the potential is the radial weight times the position vector.
private noncomputable def radiusArg (y : E3) : ℝ := 1 / 4 - ‖y‖ ^ 2

private noncomputable def potential (y : E3) : ℝ := expNegInvGlue (radiusArg y)

private noncomputable def weight (y : E3) : ℝ := deriv expNegInvGlue (radiusArg y)

private lemma arg_smooth {n : ℕ∞} : ContDiff ℝ n radiusArg := by
  exact contDiff_const.sub (contDiff_norm_sq ℝ)

private lemma pot_smooth {n : ℕ∞} : ContDiff ℝ n potential :=
  expNegInvGlue.contDiff.comp arg_smooth

private lemma weight_smooth {n : ℕ∞} : ContDiff ℝ n weight :=
  (expNegInvGlue.contDiff : ContDiff ℝ (n + 1) expNegInvGlue).deriv'.comp arg_smooth

private lemma scalar_weight (t : ℝ) : deriv expNegInvGlue t = (t⁻¹)^2 * expNegInvGlue t := by
  simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t).deriv

private lemma arg_nonpos {y : E3} (hy : y ∉ closedBall 0 (1 / 2)) : radiusArg y ≤ 0 := by
  have hn : 1 / 2 < ‖y‖ := by simpa [mem_closedBall, not_le] using hy
  unfold radiusArg
  nlinarith

private lemma pot_supp : tsupport potential ⊆ closedBall 0 (1 / 2) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  contrapose! hy
  exact notMem_support.mpr (expNegInvGlue.zero_of_nonpos (arg_nonpos hy))

private lemma weight_supp : tsupport weight ⊆ closedBall 0 (1 / 2) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  contrapose! hy
  apply notMem_support.mpr
  simp [weight, scalar_weight, expNegInvGlue.zero_of_nonpos (arg_nonpos hy)]

private lemma pot_compact : HasCompactSupport potential :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure pot_supp

private lemma weight_compact : HasCompactSupport weight :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure weight_supp

private noncomputable def mass : ℝ := ∫ y, weight y

private lemma mass_pos : 0 < mass := by
  apply (weight_smooth (n := 0)).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero weight_compact
    (x := (0 : E3))
  · intro y
    simp only [weight, scalar_weight]
    positivity [expNegInvGlue.nonneg (radiusArg y)]
  · simp [weight, scalar_weight, radiusArg]

private lemma pot_derivative (y v : E3) :
    fderiv ℝ potential y v = -2 * weight y * inner ℝ y v := by
  have hd : HasFDerivAt radiusArg (-(2 • innerSL ℝ y)) y := by
    change HasFDerivAt ((fun _ : E3 => 1 / 4) - fun z => ‖z‖ ^ 2) _ y
    simpa only [zero_sub] using
      (hasFDerivAt_const (1 / 4 : ℝ) y).sub (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have h := (expNegInvGlue.contDiff.differentiable one_ne_zero (radiusArg y)).hasDerivAt.comp_hasFDerivAt y hd
  rw [show expNegInvGlue ∘ radiusArg = potential from rfl] at h
  rw [h.fderiv]
  simp [weight]
  ring

private lemma smooth_extension {f : E3 → ℝ} (hf : HarmonicOnNhd f (closedBall 0 1)) :
    ∃ g : E3 → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ EqOn g f (ball 0 (3 / 4)) := by
  let b : ContDiffBump (0 : E3) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  let g : E3 → ℝ := fun y => b y * f y
  refine ⟨g, contDiff_iff_contDiffAt.mpr ?_, b.hasCompactSupport.mul_right, ?_⟩
  · intro y
    by_cases hy : y ∈ closedBall (0 : E3) 1
    · exact b.contDiff.contDiffAt.mul (hf y hy).1
    · have he : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        have hb : b z = 0 := notMem_support.mp fun hz' =>
          hz (ball_subset_closedBall (b.support_eq ▸ hz'))
        simp [g, hb]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro y hy
    have hb : b y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [g, hb]

private lemma scaled_derivative_integral {g : E3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hcg : HasCompactSupport g) (x : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, weight y * g (x + s • y))
      (∫ y, weight y * fderiv ℝ g (x + t • y) y) t := by
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hcg.fderiv ℝ |>.exists_bound_of_continuous hg'
  have hi (s : ℝ) : Integrable (fun y => weight y * g (x + s • y)) :=
    ((weight_smooth (n := 0)).continuous.mul (hg.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      weight_compact.mul_right
  have hb : Integrable (fun y => ‖weight y‖ * (max C 0 * ‖y‖)) :=
    ((weight_smooth (n := 0)).continuous.norm.mul (continuous_const.mul continuous_norm)).integrable_of_hasCompactSupport
      weight_compact.norm.mul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t)
    (F' := fun s y => weight y * fderiv ℝ g (x + s • y) y) ?_ ?_ hb ?_).2
  · exact ((weight_smooth (n := 0)).continuous.mul ((hg'.comp (by fun_prop)).clm_apply continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun y s _ => ?_
    rw [norm_mul]
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (norm_nonneg _))
  · refine Eventually.of_forall fun y s _ => ?_
    have ha : HasDerivAt (fun r : ℝ => x + r • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add x
    exact ((hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s ha).const_mul _

private lemma integrable_mul_potential {g : E3 → ℝ} (hg : Continuous g) :
    Integrable (fun y => g y * potential y) :=
  (hg.mul (pot_smooth (n := 0)).continuous).integrable_of_hasCompactSupport pot_compact.mul_left

private lemma second_deriv_integrals {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) (x v : E3) (t : ℝ) :
    (∫ y, (fderiv ℝ g (x + t • y) v) * (weight y * inner ℝ y v)) =
      (t / 2) * ∫ y, (fderiv ℝ (fderiv ℝ g) (x + t • y) v v) * potential y := by
  let F : E3 → ℝ := fun y => fderiv ℝ g (x + t • y) v
  let G : E3 → ℝ := fun y => t * fderiv ℝ (fderiv ℝ g) (x + t • y) v v
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg'' : Continuous (fderiv ℝ (fderiv ℝ g)) := hg'.continuous_fderiv (by norm_num)
  have hF : Continuous F := by
    unfold F
    exact (hg'.continuous.comp (by fun_prop)).clm_apply continuous_const
  have hG : Continuous G := by
    unfold G
    exact continuous_const.mul (((hg''.comp (by fun_prop)).clm_apply continuous_const).clm_apply continuous_const)
  have hFd (y : E3) : fderiv ℝ F y v = G y := by
    let A : E3 →L[ℝ] E3 := t • ContinuousLinearMap.id ℝ E3
    have ha : HasFDerivAt (fun z : E3 => x + t • z) A y := by
      simpa [A] using (A.hasFDerivAt (x := y)).const_add x
    have hd := (hg'.differentiable (by norm_num) _).hasFDerivAt.comp y ha
    have hd' := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hd
    change HasFDerivAt F _ y at hd'
    rw [hd'.fderiv]
    simp [A, G, smul_eq_mul]
  have hInt : Integrable (fun y => F y * fderiv ℝ potential y v) :=
    (hF.mul (((pot_smooth (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((pot_compact.fderiv_apply ℝ v).mul_left)
  have hInt' : Integrable (fun y => fderiv ℝ F y v * potential y) := by
    simpa only [hFd] using integrable_mul_potential hG
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hInt' hInt
    (integrable_mul_potential hF)
    (fun y _ => by
      have hc : Differentiable ℝ F := by
        unfold F
        exact ((hg'.differentiable (by norm_num)).comp (by fun_prop)).clm_apply (differentiable_const _)
      exact hc y)
    (fun y _ => (pot_smooth (n := 1)).differentiable one_ne_zero y)
  have hleft : (fun y => F y * fderiv ℝ potential y v) =
      fun y => (-2 : ℝ) * (F y * (weight y * inner ℝ y v)) := by
    funext y
    rw [pot_derivative]
    ring
  have hright : (fun y => G y * potential y) =
      fun y => t * (fderiv ℝ (fderiv ℝ g) (x + t • y) v v * potential y) := by
    funext y
    simp only [G, mul_assoc]
  rw [hleft, integral_const_mul, show (fun y => fderiv ℝ F y v * potential y) =
    (fun y => G y * potential y) by simp only [hFd], hright, integral_const_mul] at hi
  dsimp only [F] at hi
  linarith

-- Integration by parts turns the scale derivative into a weighted Laplacian.
private lemma harmonic_average_derivative {g : E3 → ℝ} (hg : ContDiff ℝ 2 g)
    (x : E3) (t : ℝ)
    (hzero : ∀ y ∈ closedBall (0 : E3) (1 / 2), Laplacian.laplacian g (x + t • y) = 0) :
    (∫ y, weight y * fderiv ℝ g (x + t • y) y) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hsum (y : E3) :
      weight y * fderiv ℝ g (x + t • y) y =
        ∑ i : Fin 3, fderiv ℝ g (x + t • y) (b i) * (weight y * inner ℝ y (b i)) := by
    conv_lhs => arg 2; arg 2; rw [← b.sum_repr' y]
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, real_inner_comm]
    ring
  have hcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hcont' : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hbi (i : Fin 3) :
      Integrable (fun y => fderiv ℝ g (x + t • y) (b i) * (weight y * inner ℝ y (b i))) := by
    refine (((hcont.comp (by fun_prop)).clm_apply continuous_const).mul
      ((weight_smooth (n := 0)).continuous.mul (continuous_id.inner continuous_const))).integrable_of_hasCompactSupport ?_
    exact weight_compact.mul_right.mul_left
  have hpi (i : Fin 3) :
      Integrable (fun y => fderiv ℝ (fderiv ℝ g) (x + t • y) (b i) (b i) * potential y) :=
    integrable_mul_potential (((hcont'.comp (by fun_prop)).clm_apply continuous_const).clm_apply continuous_const)
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun i _ => hbi i)]
  simp_rw [second_deriv_integrals hg]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hpi i)]
  suffices h : (fun y => ∑ i : Fin 3,
       fderiv ℝ (fderiv ℝ g) (x + t • y) (b i) (b i) * potential y) = 0 by simp [h]
  funext y
  rw [← Finset.sum_mul]
  simp_rw [← show ∀ i, iteratedFDeriv ℝ 2 g (x + t • y) ![b i, b i] =
      fderiv ℝ (fderiv ℝ g) (x + t • y) (b i) (b i) by intro i; simp [iteratedFDeriv_two_apply]]
  rw [show (∑ i : Fin 3, iteratedFDeriv ℝ 2 g (x + t • y) ![b i, b i]) =
      Laplacian.laplacian g (x + t • y) from
    (congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g b) (x + t • y)).symm]
  by_cases hy : y ∈ closedBall (0 : E3) (1 / 2)
  · simp [hzero y hy]
  · simp [notMem_support.mp (fun h => hy (pot_supp (subset_closure h)))]

private lemma weighted_mean {f : E3 → ℝ} (hf : HarmonicOnNhd f (closedBall 0 1))
    {x : E3} (hx : x ∈ ball (0 : E3) (1 / 4)) :
    (∫ y, weight y * (ball (0 : E3) 1).indicator f (x + y)) = mass * f x := by
  obtain ⟨g, hg, hcg, he⟩ := smooth_extension hf
  have hx' : ‖x‖ < 1 / 4 := by simpa [mem_ball] using hx
  have hn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : E3)
      (hy : y ∈ closedBall (0 : E3) (1 / 2)) :
      x + s • y ∈ ball (0 : E3) (3 / 4) := by
    have hy' : ‖y‖ ≤ 1 / 2 := by simpa [mem_closedBall] using hy
    rw [mem_ball, dist_zero_right]
    calc
      ‖x + s • y‖ ≤ ‖x‖ + ‖s • y‖ := norm_add_le _ _
      _ ≤ ‖x‖ + 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        have hh : s * ‖y‖ ≤ 1 * (1 / 2) :=
          mul_le_mul hs.2 hy' (norm_nonneg _) zero_le_one
        linarith
      _ < 3 / 4 := by linarith
  have hdz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => ∫ y, weight y * g (x + t • y)) 0 s := by
    have hd := scaled_derivative_integral hg hcg x s
    have hz := harmonic_average_derivative hg x s (fun y hy => by
      let z := x + s • y
      have hz : z ∈ ball (0 : E3) (3 / 4) := hn s hs y hy
      have hz' : z ∈ closedBall (0 : E3) 1 :=
        ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
      have hEq : g =ᶠ[𝓝 z] f :=
        mem_of_superset (isOpen_ball.mem_nhds hz) he
      rw [(laplacian_congr_nhds hEq).eq_of_nhds]
      exact (hf z hz').2.eq_of_nhds)
    simpa only [hz] using hd
  have h := constant_of_has_deriv_right_zero
    (fun s hs => (hdz s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hdz s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (1 : ℝ) ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, zero_smul, add_zero, integral_mul_const] at h
  have hxg : g x = f x := he (ball_subset_ball (by norm_num) hx)
  rw [hxg] at h
  change (∫ y, weight y * g (x + y)) = mass * f x at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) h
  by_cases hy : y ∈ closedBall (0 : E3) (1 / 2)
  · have hz : x + y ∈ ball (0 : E3) (3 / 4) := by
      simpa only [one_smul] using hn 1 ⟨zero_le_one, le_rfl⟩ y hy
    change weight y * (ball (0 : E3) 1).indicator f (x + y) = _
    rw [indicator_of_mem (ball_subset_ball (by norm_num) hz), he hz]
  · have hw : weight y = 0 :=
      notMem_support.mp (fun hh => hy (weight_supp (subset_closure hh)))
    simp [hw]

private noncomputable def kernel : E3 → ℝ := fun y => mass⁻¹ * weight y

private lemma kernel_supp : tsupport kernel ⊆ closedBall 0 (1 / 2) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra hn
  have hw : weight y = 0 :=
    notMem_support.mp (fun hh => hn (weight_supp (subset_closure hh)))
  exact hy (by simp [kernel, hw])

private lemma kernel_smooth {n : ℕ∞} : ContDiff ℝ n kernel :=
  contDiff_const.mul weight_smooth

private lemma kernel_compact : HasCompactSupport kernel :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure kernel_supp

private lemma reproduces {f : E3 → ℝ} (hf : HarmonicOnNhd f (closedBall 0 1)) :
    f =ᶠ[𝓝 0] ((ball (0 : E3) 1).indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] kernel) := by
  filter_upwards [ball_mem_nhds (0 : E3) (by norm_num : 0 < (1 / 4 : ℝ))] with x hx
  rw [convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_neg_eq_self]
  simp only [sub_neg_eq_add, kernel, weight, radiusArg, norm_neg]
  simp_rw [show ∀ a b : ℝ, a * (mass⁻¹ * b) = mass⁻¹ * (b * a) by intro a b; ring]
  rw [integral_const_mul]
  change f x = mass⁻¹ * (∫ y, weight y * (ball (0 : E3) 1).indicator f (x + y))
  rw [weighted_mean hf hx, ← mul_assoc, inv_mul_cancel₀ mass_pos.ne', one_mul]

private lemma ball_integrable {f : E3 → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

private lemma abs_integral_bound {f : E3 → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    (∫ y in ball (0 : E3) 1, ‖f y‖) ≤
      Real.sqrt (volume.real (ball (0 : E3) 1)) * Real.sqrt (∫ y in ball (0 : E3) 1, (f y)^2) := by
  let μ := (volume : Measure E3).restrict (ball 0 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hfp : MemLp f 2 μ := by
    rw [memLp_two_iff_integrable_sq (ball_integrable hf).aestronglyMeasurable]
    exact ball_integrable (hf.pow 2)
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun _ : E3 => (1 : ℝ))
    (g := f) Real.HolderConjugate.two_two
    (by simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : E3 => (1 : ℝ)) 2 μ))
    (by simpa using hfp)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa [μ, Real.rpow_natCast, sq_abs] using h

private lemma conv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E3 → F} (hg : Continuous g) (hs : tsupport g ⊆ closedBall 0 (1 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E3 → ℝ), ContinuousOn u (closedBall 0 1) →
      ‖((ball (0 : E3) 1).indicator u ⋆[ContinuousLinearMap.lsmul (E := F) ℝ ℝ, volume] g) 0‖ ≤
        C * Real.sqrt (∫ y in ball (0 : E3) 1, (u y)^2) := by
  have hc : HasCompactSupport g := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure hs
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hg
  let D := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  refine ⟨D * Real.sqrt (volume.real (ball (0 : E3) 1)), by positivity, ?_⟩
  intro u hu
  rw [convolution_def]
  simp only [zero_sub, ContinuousLinearMap.lsmul_apply]
  rw [show (fun t => (ball (0 : E3) 1).indicator u t • g (-t)) =
      (ball (0 : E3) 1).indicator (fun t => u t • g (-t)) by
    funext t
    by_cases ht : t ∈ ball (0 : E3) 1 <;> simp [ht],
    integral_indicator measurableSet_ball]
  calc
    _ ≤ ∫ y in ball (0 : E3) 1, ‖u y • g (-y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in ball (0 : E3) 1, D * ‖u y‖ := by
      apply setIntegral_mono_on
      · exact ball_integrable ((hu.smul (hg.comp continuous_neg).continuousOn).norm)
      · exact (ball_integrable hu.norm).const_mul _
      · exact measurableSet_ball
      · intro x hx
        rw [norm_smul, mul_comm D]
        exact mul_le_mul_of_nonneg_left ((hB (-x)).trans (le_max_left _ _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_integral_bound hu) hD

-- A derivative of the convolution acts on the smooth kernel.
private lemma conv_derivatives {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → ℝ} (hf : LocallyIntegrable f volume)
    {g : E3 → F} (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul (E := F) ℝ ℝ, volume] g) =
      (f ⋆[ContinuousLinearMap.lsmul (E := E3 →L[ℝ] F) ℝ ℝ, volume] fderiv ℝ g) := by
  funext x
  have hd := (hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul (E := F) ℝ ℝ) hf hg x).fderiv
  rw [hd]
  rfl

private lemma estimate : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  have hk₁ : tsupport (fderiv ℝ kernel) ⊆ closedBall (0 : E3) (1 / 2) :=
    (tsupport_fderiv_subset ℝ).trans kernel_supp
  have hk₂ : tsupport (fderiv ℝ (fderiv ℝ kernel)) ⊆ closedBall (0 : E3) (1 / 2) :=
    (tsupport_fderiv_subset ℝ).trans hk₁
  have hs₁ : ContDiff ℝ 1 (fderiv ℝ kernel) :=
    (kernel_smooth (n := 2)).fderiv_right (by norm_num)
  obtain ⟨A₀, hA₀, h₀⟩ := conv_bound (kernel_smooth (n := 0)).continuous kernel_supp
  obtain ⟨A₁, hA₁, h₁⟩ := conv_bound hs₁.continuous hk₁
  obtain ⟨A₂, hA₂, h₂⟩ := conv_bound (hs₁.continuous_fderiv one_ne_zero) hk₂
  refine ⟨A₀ + A₁ + A₂, by positivity, ?_⟩
  intro f hf k hk
  let F := (ball (0 : E3) 1).indicator f
  let G := F ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] kernel
  have hc := hf.contDiffOn.continuousOn
  have hF : LocallyIntegrable F volume :=
    ((ball_integrable hc).integrable_indicator measurableSet_ball).locallyIntegrable
  have he : f =ᶠ[𝓝 0] G := reproduces hf
  have hG₁ : fderiv ℝ G =
      (F ⋆[ContinuousLinearMap.lsmul (E := E3 →L[ℝ] ℝ) ℝ ℝ, volume] fderiv ℝ kernel) :=
    conv_derivatives hF kernel_smooth kernel_compact
  have hG₂ := conv_derivatives hF hs₁ (kernel_compact.fderiv ℝ)
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    exact (h₀ f hc).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · rw [norm_iteratedFDeriv_one, hG₁]
    exact (h₁ f hc).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hG₁, hG₂]
    exact (h₂ f hc).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2.estimate
