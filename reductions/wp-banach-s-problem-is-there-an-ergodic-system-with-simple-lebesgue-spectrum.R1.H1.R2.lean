import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1
import Mathlib

/-!
Adapted under Apache License 2.0 from OpenAI, "A smooth three-torus diffeomorphism with simple
Lebesgue spectrum" (2026), repo https://github.com/openai/math,
commit 3344da59991ed94f9ba711217b29c1d760badfa6, path lean/OAI/Dynamics/ThreeTorus,
license Apache-2.0.
Statement wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum credited to
@biondadave; reduction R1 also adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6.
This closed atomic reduction tree packages the 35-module (1.66 MB) formal proof of
`exists_physical_basis` together with a direct bridge to `R1.H1` into 4 reductions and 5 leaf
proofs (each <= 420 KB).
-/


-- === MOD: OAI.Dynamics.ThreeTorus.Basic ===
section

namespace OAI

/-! Genuine torus, smooth local quotient lifts, Haar probability, full mean-zero complex L2, and unconditional conclusion. -/

section TorusInterface
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace ThreeTorus

public abbrev Torus := Fin 3 → UnitAddCircle
public abbrev Cover := Fin 3 → ℝ

public def project (x : Cover) : Torus := fun i => (x i : UnitAddCircle)

public def Smooth (T : Torus → Torus) : Prop :=
  ∀ x : Cover, ∃ U : Set Cover, IsOpen U ∧ x ∈ U ∧
    ∃ F : Cover → Cover, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U ∧
      ∀ y ∈ U, T (project y) = project (F y)

public def μ : Measure Torus := Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)

public instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

public abbrev H : Type := Lp ℂ 2 μ

/-- The full complex subspace defined by zero Lebesgue integral. -/
public def meanZero : Submodule ℂ H where
  carrier := {f | ∫ x, f x ∂μ = 0}
  zero_mem' := by
    change ∫ x, (0 : H) x ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_zero ℂ 2 μ)]
    simp
  add_mem' := by
    intro f g hf hg
    change ∫ x, (f + g) x ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_add f g)]
    change ∫ x, f x + g x ∂μ = 0
    rw [integral_add (MemLp.integrable (by norm_num) (Lp.memLp f))
      (MemLp.integrable (by norm_num) (Lp.memLp g))]
    change (∫ x, f x ∂μ) + (∫ x, g x ∂μ) = 0
    rw [show ∫ x, f x ∂μ = 0 from hf, show ∫ x, g x ∂μ = 0 from hg, add_zero]
  smul_mem' := by
    intro c f hf
    change ∫ x, (c • f) x ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_smul c f)]
    change ∫ x, c • f x ∂μ = 0
    rw [integral_smul]
    rw [show ∫ x, f x ∂μ = 0 from hf, smul_zero]

public abbrev H₀ := ↥meanZero
public abbrev CircleH : Type := Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))

public def IsReal (f : H₀) : Prop := ∀ᵐ x ∂μ, (f.1 x).im = 0

/-- Complete simple Lebesgue spectrum, including the stated consequences. -/
public def MainConclusion : Prop :=
  ∃ T : Equiv.Perm Torus,
    Smooth T ∧ Smooth T.symm ∧ MeasurePreserving T μ μ ∧
    ∃ f : H₀, IsReal f ∧
    ∃ v : ℤ → H₀,
      (∀ n : ℤ, ∀ᵐ x ∂μ, (v n).1 x = f.1 ((T ^ n) x)) ∧
      Orthonormal ℂ v ∧
      Dense (Submodule.span ℂ (Set.range v) : Set H₀) ∧
      Ergodic T μ ∧
      ∃ W : H₀ ≃ₗᵢ[ℂ] CircleH,
        ∀ g : H₀, ∃ h : H₀,
          (∀ᵐ x ∂μ, h.1 x = g.1 (T x)) ∧
          (∀ᵐ z ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
            W h z = fourier 1 z * W g z)

end ThreeTorus
end
end TorusInterface

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.PositiveLaws ===
section

namespace OAI

/-! Positive Fourier laws, compact integral differentiation, affine densities, and prime-sieve signal laws. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
open MeasureTheory Set
open scoped ENNReal Topology
open Set Function Filter
open scoped Topology NNReal
open MeasureTheory Filter Set
open MeasureTheory Set Function
open scoped Topology ENNReal
open scoped Topology BigOperators

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ThreeTorus

/-- Compact-parameter differentiation, used by the exact passage near epsilon=0. -/
lemma hasFDerivAt_compact_integral
    {E : Type} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E × ℝ → G} (hF : ContDiff ℝ 1 F) (a b : ℝ) (x : E) :
    HasFDerivAt (fun y => ∫ t in a..b, F (y,t))
      (∫ t in a..b, (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  let D : E × ℝ → E →L[ℝ] G := fun p =>
    (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hD : Continuous D := hF.continuous_fderiv (by norm_num) |>.clm_comp continuous_const
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hD.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun y t => F (y,t)) (F' := fun y t => D (y,t))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall (fun y => (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro y hy
    exact hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall (fun t y _ => by
      simpa [D,Function.comp_def] using ((hF.differentiable one_ne_zero ((ContinuousLinearMap.inl ℝ E ℝ) y+(0,t))).hasFDerivAt).comp y
        ((ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt.add_const (0,t)))

/-- Smooth parameter integration over a fixed compact interval. -/
lemma contDiff_compact_integral
    {E : Type} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (n : ℕ) {F : E × ℝ → G} (hF : ContDiff ℝ n F) (a b : ℝ) :
    ContDiff ℝ n (fun y => ∫ t in a..b, F (y,t)) := by
  induction n generalizing G with
  | zero =>
    apply contDiff_zero.mpr
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry (fun y t => F (y,t))) from hF.continuous) a b
  | succ n ih =>
    let D : E × ℝ → E →L[ℝ] G := fun p =>
      (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hD : ContDiff ℝ n D := (hF.fderiv_right (by simp)).clm_comp contDiff_const
    have hder (x : E) := hasFDerivAt_compact_integral (hF.of_le (by exact_mod_cast Nat.succ_pos n)) a b x
    rw [show ((n+1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞)+1 by simp, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hder x).differentiableAt, ?_, ?_⟩
    · simp
    · have heq : fderiv ℝ (fun y => ∫ t in a..b, F (y,t)) =
          fun y => ∫ t in a..b, D (y,t) := by
        funext y
        exact (hder y).fderiv
      rw [heq]
      exact ih hD

lemma smooth_compact_integral
    {E : Type} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E × ℝ → G} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (a b : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ∫ t in a..b, F (y,t)) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_compact_integral n (hF.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) a b

/-! The positive Fourier law. The sinc and averaged
baseline below are exactly those of the manuscript, including the scale and
normalization. -/
open scoped FourierTransform Convolution

lemma sinc_eq_integral_cos (x : ℝ) :
    Real.sinc x = ∫ t in (0 : ℝ)..1, Real.cos (x*t) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [intervalIntegral.integral_comp_mul_left _ hx,integral_cos]
    simp only [mul_zero,mul_one,Real.sin_zero,sub_zero,smul_eq_mul]
    rw [Real.sinc_of_ne_zero hx]
    ring

lemma smooth_sinc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.sinc := by
  rw [show Real.sinc = (fun x => ∫ t in (0 : ℝ)..1, Real.cos (x*t)) from
    funext sinc_eq_integral_cos]
  exact smooth_compact_integral (F := fun p : ℝ × ℝ => Real.cos (p.1*p.2)) (by fun_prop) 0 1

public def signalSinc (α R : ℝ) : ℝ := α * Real.sinc (Real.pi*α*R)^2

public def signalAverageRadius (α : ℝ) : ℝ := (2*α)⁻¹

public def signalBaseline (α R : ℝ) : ℝ :=
  (2*signalAverageRadius α)⁻¹ *
    ∫ t in -signalAverageRadius α..signalAverageRadius α, signalSinc α (R-t)

lemma signalSinc_nonneg {α : ℝ} (hα : 0 ≤ α) (R : ℝ) : 0 ≤ signalSinc α R :=
  mul_nonneg hα (sq_nonneg _)

lemma smooth_signalSinc (α : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (signalSinc α) := by
  exact contDiff_const.mul ((smooth_sinc.comp (by fun_prop)).pow 2)

lemma smooth_signalBaseline (α : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (signalBaseline α) := by
  apply contDiff_const.mul
  exact smooth_compact_integral (F := fun p : ℝ × ℝ => signalSinc α (p.1-p.2))
    ((smooth_signalSinc α).comp (by fun_prop)) _ _

lemma sinc_sq_le (x : ℝ) : Real.sinc x ^ 2 ≤ 1 := by
  simpa only [sq_abs,one_pow] using
    (sq_le_sq₀ (abs_nonneg (Real.sinc x)) (by norm_num : (0:ℝ) ≤ 1)).2 (Real.abs_sinc_le_one x)

lemma sin_sq_le_one (x : ℝ) : Real.sin x ^ 2 ≤ 1 := by
  simpa only [sq_abs,one_pow] using
    (sq_le_sq₀ (abs_nonneg (Real.sin x)) (by norm_num : (0:ℝ) ≤ 1)).2 (Real.abs_sin_le_one x)

lemma sinc_sq_mul_sq_le (x : ℝ) : Real.sinc x ^ 2 * x^2 ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    field_simp
    exact sin_sq_le_one x

lemma signalSinc_decay {α : ℝ} (hα : 0 < α) (R : ℝ) :
    signalSinc α R ≤ (α + (Real.pi^2*α)⁻¹) * (1+R^2)⁻¹ := by
  have ha : Real.pi^2*α > 0 := by positivity
  have hsmall : signalSinc α R ≤ α :=
    mul_le_of_le_one_right hα.le (sinc_sq_le _)
  have hlarge : signalSinc α R * R^2 ≤ (Real.pi^2*α)⁻¹ := by
    have := sinc_sq_mul_sq_le (Real.pi*α*R)
    rw [← one_div]
    apply (le_div_iff₀ ha).2
    dsimp [signalSinc]
    nlinarith
  have hd : 0 < 1+R^2 := by positivity
  rw [← div_eq_mul_inv,le_div_iff₀ hd]
  nlinarith

lemma integrable_signalSinc {α : ℝ} (hα : 0 < α) : Integrable (signalSinc α) := by
  apply (integrable_inv_one_add_sq.const_mul (α + (Real.pi^2*α)⁻¹)).mono'
    (smooth_signalSinc α).continuous.aestronglyMeasurable
  filter_upwards [] with R
  rw [Real.norm_eq_abs,abs_of_nonneg (signalSinc_nonneg hα.le R)]
  exact signalSinc_decay hα R

lemma signalAverageRadius_pos {α : ℝ} (hα : 0 < α) : 0 < signalAverageRadius α := by
  dsimp [signalAverageRadius]
  positivity

lemma signalSinc_denominator {α : ℝ} (hα : 0 < α) (R : ℝ) :
    signalSinc α R * (Real.pi^2*α*R^2) = Real.sin (Real.pi*α*R)^2 := by
  by_cases hR : R = 0
  · simp [hR]
  · dsimp [signalSinc]
    rw [Real.sinc_of_ne_zero (by positivity : Real.pi*α*R ≠ 0)]
    field_simp

lemma integral_sin_sq_pi (x : ℝ) :
    ∫ t in x..x+Real.pi, Real.sin t^2 = Real.pi/2 := by
  rw [integral_sin_sq,Real.sin_add_pi,Real.cos_add_pi]
  ring

lemma signal_sin_sq_average {α : ℝ} (hα : 0 < α) (R : ℝ) :
    ∫ t in -signalAverageRadius α..signalAverageRadius α,
      Real.sin (Real.pi*α*(R-t))^2 = signalAverageRadius α := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => Real.sin (Real.pi*α*u)^2) R]
  rw [intervalIntegral.integral_comp_mul_left (fun v => Real.sin v^2)
    (mul_ne_zero Real.pi_ne_zero hα.ne')]
  have hh : Real.pi*α*(R- -signalAverageRadius α) =
      Real.pi*α*(R-signalAverageRadius α)+Real.pi := by
    dsimp [signalAverageRadius]
    field_simp
    ring
  rw [hh,integral_sin_sq_pi,smul_eq_mul]
  dsimp [signalAverageRadius]
  field_simp

lemma signalBaseline_nonneg {α : ℝ} (hα : 0 < α) (R : ℝ) :
    0 ≤ signalBaseline α R := by
  apply mul_nonneg (by dsimp [signalAverageRadius]; positivity)
  apply intervalIntegral.integral_nonneg (by linarith [signalAverageRadius_pos hα])
  intro t _
  exact signalSinc_nonneg hα.le (R-t)

/-- The averaging interval has exactly one sine-square period.  In fact the
manuscript's lower tail estimate holds at every point, including the origin. -/
lemma signalBaseline_lower {α : ℝ} (hα : 0 < α) (R : ℝ) :
    1 / (2*Real.pi^2*α*(|R|+signalAverageRadius α)^2) ≤ signalBaseline α R := by
  let a := signalAverageRadius α
  have ha : 0 < a := signalAverageRadius_pos hα
  have hκ : 0 < Real.pi^2*α*(|R|+a)^2 := by positivity
  have hp : 0 < Real.pi^2*α := by positivity
  have hi :
      a ≤ (Real.pi^2*α*(|R|+a)^2) * ∫ t in -a..a, signalSinc α (R-t) := by
    calc
      a = ∫ t in -a..a, Real.sin (Real.pi*α*(R-t))^2 := (signal_sin_sq_average hα R).symm
      _ ≤ _ := ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous (fun t => Real.sin (Real.pi*α*(R-t))^2)).intervalIntegrable _ _)
      (by exact (continuous_const.mul
        ((smooth_signalSinc α).continuous.comp (by fun_prop))).intervalIntegrable _ _)
    intro t ht
    have ht' : |t| ≤ a := abs_le.mpr ⟨ht.1,ht.2⟩
    have hdist : |R-t| ≤ |R|+a := (abs_sub R t).trans (by linarith)
    have hs : (R-t)^2 ≤ (|R|+a)^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hdist
    rw [← signalSinc_denominator hα (R-t)]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hp.le)
      (signalSinc_nonneg hα.le (R-t))]
  rw [div_le_iff₀ (by positivity : 0 < 2*Real.pi^2*α*(|R|+signalAverageRadius α)^2)]
  dsimp [signalBaseline]
  change 1 ≤ ((2*a)⁻¹ * ∫ t in -a..a, signalSinc α (R-t)) *
    (2*Real.pi^2*α*(|R|+a)^2)
  field_simp
  nlinarith

lemma shifted_quadratic_bound {a R t : ℝ} (ha : 0 ≤ a) (ht : |t| ≤ a) :
    1+R^2 ≤ 2*(1+a^2)*(1+(R-t)^2) := by
  have ht2 : t^2 ≤ a^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ha).2 ht
  nlinarith [sq_nonneg (R-2*t),mul_nonneg (sq_nonneg a) (sq_nonneg (R-t))]

lemma signalBaseline_upper {α : ℝ} (hα : 0 < α) (R : ℝ) :
    signalBaseline α R ≤
      (α+(Real.pi^2*α)⁻¹)* (2*(1+(signalAverageRadius α)^2))* (1+R^2)⁻¹ := by
  let a := signalAverageRadius α
  let C := α+(Real.pi^2*α)⁻¹
  have ha : 0 < a := signalAverageRadius_pos hα
  have hC : 0 < C := by dsimp [C]; positivity
  have hi : (∫ t in -a..a, signalSinc α (R-t)) ≤
      (2*a) * (C * (2*(1+a^2))* (1+R^2)⁻¹) := by
    calc
      _ ≤ ∫ _t in -a..a, C * (2*(1+a^2))* (1+R^2)⁻¹ := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (((smooth_signalSinc α).continuous.comp (by fun_prop)).intervalIntegrable _ _)
          intervalIntegrable_const
        intro t ht
        have hs := shifted_quadratic_bound (R := R) ha.le (abs_le.mpr ⟨ht.1,ht.2⟩)
        have hd : 0 < 1+(R-t)^2 := by positivity
        have hD : 0 < 1+R^2 := by positivity
        calc
          signalSinc α (R-t) ≤ C*(1+(R-t)^2)⁻¹ := signalSinc_decay hα (R-t)
          _ ≤ C*(2*(1+a^2))*(1+R^2)⁻¹ := by
            rw [← div_eq_mul_inv,← div_eq_mul_inv]
            apply (div_le_div_iff₀ hd hD).2
            nlinarith
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  dsimp [signalBaseline]
  change (2*a)⁻¹ * _ ≤ C*(2*(1+a^2))*(1+R^2)⁻¹
  rw [inv_mul_le_iff₀ (by positivity : 0 < 2*a)]
  exact hi

lemma integrable_signalBaseline {α : ℝ} (hα : 0 < α) : Integrable (signalBaseline α) := by
  apply (integrable_inv_one_add_sq.const_mul
    ((α+(Real.pi^2*α)⁻¹)*(2*(1+(signalAverageRadius α)^2)))).mono'
    (smooth_signalBaseline α).continuous.aestronglyMeasurable
  filter_upwards [] with R
  rw [Real.norm_eq_abs,abs_of_nonneg (signalBaseline_nonneg hα R)]
  exact signalBaseline_upper hα R

/-! Exact Fourier support, without assuming an interval inversion formula. -/
public def signalBox (α : ℝ) (x : ℝ) : ℂ := (Icc (-α/2) (α/2)).indicator (fun _ => 1) x

public def signalTriangle (α v : ℝ) : ℂ := ((max (α-|v|) 0 / α : ℝ) : ℂ)

lemma integrable_signalBox (α : ℝ) : Integrable (signalBox α) := by
  exact (integrableOn_const (isCompact_Icc.measure_ne_top) :
    IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Icc (-α/2) (α/2))).integrable_indicator measurableSet_Icc

lemma fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (v : ℝ) :
    𝓕 (fun x => c*f x) v = c*𝓕 f v := by
  simp only [Real.fourier_real_eq,Circle.smul_def,smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

lemma fourier_signalBox {α : ℝ} (hα : 0 < α) (v : ℝ) :
    𝓕 (signalBox α) v = (α * Real.sinc (Real.pi*α*v) : ℝ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have heq : (fun x : ℝ => Complex.exp (↑(-2*Real.pi*x*v)*Complex.I)*signalBox α x) =
      (Icc (-α/2) (α/2)).indicator (fun x => Complex.exp (↑(-2*Real.pi*x*v)*Complex.I)) := by
    funext x
    by_cases hx : x ∈ Icc (-α/2) (α/2) <;> simp [signalBox,Set.indicator,hx]
  rw [heq,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -α/2 ≤ α/2)]
  by_cases hv : v = 0
  · simp [hv,intervalIntegral.integral_const]
    ring
  · let c : ℝ := -2*Real.pi*v
    have hc : c ≠ 0 := by dsimp [c]; positivity
    have he : (fun x : ℝ => Complex.exp (↑(-2*Real.pi*x*v)*Complex.I)) =
        (fun x => Complex.exp (↑(c*x)*Complex.I)) := by
      funext x
      congr 1
      dsimp [c]
      push_cast
      ring
    rw [he,intervalIntegral.integral_comp_mul_left (fun x => Complex.exp (↑x*Complex.I)) hc]
    rw [show c*(-α/2) = -(c*(α/2)) by ring,integral_exp_mul_I_eq_sinc]
    rw [show c*(α/2) = -(Real.pi*α*v) by dsimp [c]; ring,Real.sinc_neg]
    dsimp [c]
    simp only [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
    field_simp [hvC]

lemma signalBox_convolution {α : ℝ} (_hα : 0 < α) (v : ℝ) :
    (signalBox α ⋆[ContinuousLinearMap.mul ℂ ℂ] signalBox α) v =
      (max (α-|v|) 0 : ℝ) := by
  rw [convolution_def]
  change (∫ t : ℝ, signalBox α t * signalBox α (v-t)) = _
  let l := max (-α/2) (v-α/2)
  let u := min (α/2) (v+α/2)
  have heq : (fun t => signalBox α t * signalBox α (v-t)) =
      (Icc l u).indicator (fun _ : ℝ => (1 : ℂ)) := by
    funext t
    have hm : t ∈ Icc l u ↔ t ∈ Icc (-α/2) (α/2) ∧ v-t ∈ Icc (-α/2) (α/2) := by
      dsimp [l,u]
      simp only [mem_Icc,max_le_iff,le_min_iff]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩
        exact ⟨⟨h1,h3⟩,by constructor <;> linarith⟩
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩
        exact ⟨⟨h1,by linarith⟩,h2,by linarith⟩
    by_cases h₁ : t ∈ Icc (-α/2) (α/2) <;>
      by_cases h₂ : v-t ∈ Icc (-α/2) (α/2) <;>
      simp [signalBox,Set.indicator,hm,h₁,h₂]
  rw [heq,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc]
  simp only [Complex.real_smul,mul_one]
  congr 1
  dsimp [l,u]
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv,min_eq_left (by linarith),show max (-α/2) (v-α/2) = v-α/2 from max_eq_right (by linarith)]
    congr 1
    ring
  · rw [abs_of_nonpos (le_of_not_ge hv),min_eq_right (by linarith),show max (-α/2) (v-α/2) = -α/2 from max_eq_left (by linarith)]
    congr 1
    ring

lemma signalTriangle_eq_convolution {α : ℝ} (hα : 0 < α) :
    signalTriangle α = fun v => (α : ℂ)⁻¹ *
      (signalBox α ⋆[ContinuousLinearMap.mul ℂ ℂ] signalBox α) v := by
  funext v
  rw [signalBox_convolution hα]
  simp [signalTriangle,div_eq_mul_inv,mul_comm]

lemma integrable_signalTriangle {α : ℝ} (hα : 0 < α) : Integrable (signalTriangle α) := by
  rw [signalTriangle_eq_convolution hα]
  exact ((integrable_signalBox α).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (integrable_signalBox α)).const_mul _

lemma continuous_signalTriangle (α : ℝ) : Continuous (signalTriangle α) := by
  fun_prop [signalTriangle]

lemma fourier_signalTriangle {α : ℝ} (hα : 0 < α) (R : ℝ) :
    𝓕 (signalTriangle α) R = (signalSinc α R : ℝ) := by
  rw [signalTriangle_eq_convolution hα,fourier_const_mul,
    Real.fourier_mul_convolution_eq (integrable_signalBox α) (integrable_signalBox α),
    fourier_signalBox hα]
  dsimp [signalSinc]
  push_cast
  field_simp

lemma fourierInv_signalSinc {α : ℝ} (hα : 0 < α) :
    𝓕⁻ (fun R => (signalSinc α R : ℂ)) = signalTriangle α := by
  have heq : 𝓕 (signalTriangle α) = (fun R => (signalSinc α R : ℂ)) :=
    funext (fourier_signalTriangle hα)
  rw [← heq]
  exact (continuous_signalTriangle α).fourierInv_fourier_eq (integrable_signalTriangle hα)
    (by rw [heq]; exact (integrable_signalSinc hα).ofReal)

lemma fourier_signalSinc {α : ℝ} (hα : 0 < α) (v : ℝ) :
    𝓕 (fun R => (signalSinc α R : ℂ)) v = signalTriangle α v := by
  have h := congrFun (fourierInv_signalSinc hα) (-v)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg] at h
  simpa only [signalTriangle,abs_neg] using h

lemma signalBaseline_eq_convolution {α : ℝ} (hα : 0 < α) :
    (fun R => (signalBaseline α R : ℂ)) = fun R => ((2*signalAverageRadius α : ℝ) : ℂ)⁻¹ *
      (signalBox (2*signalAverageRadius α) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x => (signalSinc α x : ℂ))) R := by
  funext R
  have ha : 0 < signalAverageRadius α := signalAverageRadius_pos hα
  rw [convolution_def]
  change ↑(signalBaseline α R) = _ * ∫ t, signalBox (2*signalAverageRadius α) t * ↑(signalSinc α (R-t))
  have heq : (fun t => signalBox (2*signalAverageRadius α) t * (signalSinc α (R-t) : ℂ)) =
      (Icc (-signalAverageRadius α) (signalAverageRadius α)).indicator
        (fun t => (signalSinc α (R-t) : ℂ)) := by
    funext t
    have hl : -(2*signalAverageRadius α)/2 = -signalAverageRadius α := by ring
    have hu : 2*signalAverageRadius α/2 = signalAverageRadius α := by ring
    by_cases ht : t ∈ Icc (-signalAverageRadius α) (signalAverageRadius α) <;>
      simp [signalBox,hl,hu,Set.indicator,ht]
  rw [heq,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -signalAverageRadius α ≤ signalAverageRadius α),
    intervalIntegral.integral_ofReal]
  simp only [signalBaseline,Complex.ofReal_mul,Complex.ofReal_inv]

lemma fourier_signalBaseline {α : ℝ} (hα : 0 < α) (v : ℝ) :
    𝓕 (fun R => (signalBaseline α R : ℂ)) v =
      (Real.sinc (Real.pi*(2*signalAverageRadius α)*v) : ℂ)*signalTriangle α v := by
  rw [signalBaseline_eq_convolution hα,fourier_const_mul]
  have hc := Real.fourier_mul_convolution_eq
    (integrable_signalBox (2*signalAverageRadius α)) (integrable_signalSinc hα).ofReal v
  change 𝓕 (signalBox (2*signalAverageRadius α) ⋆[ContinuousLinearMap.mul ℂ ℂ]
    (fun x => (signalSinc α x : ℂ))) v = _ at hc
  rw [hc,fourier_signalBox (mul_pos (by norm_num) (signalAverageRadius_pos hα)) v]
  have hs := fourier_signalSinc hα v
  change 𝓕 (fun x => (signalSinc α x : ℂ)) v = signalTriangle α v at hs
  erw [hs]
  have ha : (2*signalAverageRadius α : ℝ) ≠ 0 := (mul_pos (by norm_num) (signalAverageRadius_pos hα)).ne'
  have haC : ((2*signalAverageRadius α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have ha0 : (signalAverageRadius α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (signalAverageRadius_pos hα).ne'
  push_cast
  field_simp [ha0]

lemma integral_signalBaseline {α : ℝ} (hα : 0 < α) : ∫ R, signalBaseline α R = 1 := by
  have h := fourier_signalBaseline hα 0
  simp [Real.fourier_real_eq,signalTriangle,max_eq_left hα.le,hα.ne'] at h
  apply Complex.ofReal_injective
  calc
    ((∫ R, signalBaseline α R : ℝ) : ℂ) = ∫ R, (signalBaseline α R : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    _ = (1 : ℂ) := h
    _ = ((1 : ℝ) : ℂ) := rfl

lemma signalBaseline_fourier_support {α v : ℝ} (hα : 0 < α) (hv : α ≤ |v|) :
    𝓕 (fun R => (signalBaseline α R : ℂ)) v = 0 := by
  rw [fourier_signalBaseline hα]
  simp [signalTriangle,max_eq_right (sub_nonpos.mpr hv)]

lemma signalBaseline_pos {α : ℝ} (hα : 0 < α) (R : ℝ) : 0 < signalBaseline α R := by
  have ha := signalAverageRadius_pos hα
  exact lt_of_lt_of_le (by positivity) (signalBaseline_lower hα R)

theorem signalBaseline_quadratic_tails {α : ℝ} (hα : 0 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ,
      c/(1+R^2) ≤ signalBaseline α R ∧ signalBaseline α R ≤ C/(1+R^2) := by
  let a := signalAverageRadius α
  have ha : 0 < a := signalAverageRadius_pos hα
  let c := (4*Real.pi^2*α*(1+a^2))⁻¹
  let C := (α+(Real.pi^2*α)⁻¹)*(2*(1+a^2))
  refine ⟨c,C,by dsimp [c]; positivity,by dsimp [C]; positivity,fun R => ⟨?_,?_⟩⟩
  · apply le_trans ?_ (signalBaseline_lower hα R)
    change c/(1+R^2) ≤ 1/(2*Real.pi^2*α*(|R|+a)^2)
    have hD : 0 < 2*Real.pi^2*α*(|R|+a)^2 := by positivity
    have hbig : (|R|+a)^2 ≤ 2*(1+a^2)*(1+R^2) := by
      nlinarith [sq_nonneg (|R|-a),sq_abs R,mul_nonneg (sq_nonneg a) (sq_nonneg R)]
    have hp : 0 < 2*Real.pi^2*α := by positivity
    dsimp [c]
    rw [← one_div,div_div]
    apply one_div_le_one_div_of_le hD
    nlinarith [mul_le_mul_of_nonneg_left hbig hp.le]
  · exact (signalBaseline_upper hα R).trans_eq (by dsimp [C,a]; rw [div_eq_mul_inv])

open scoped ComplexConjugate

lemma fourier_hermitian_real (d : ℝ → ℂ) (hd : ∀ v, d (-v) = conj (d v)) (R : ℝ) :
    conj (𝓕 d R) = 𝓕 d R := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  rw [← integral_conj]
  calc
    (∫ v : ℝ, conj (Complex.exp (↑(-2*Real.pi*v*R)*Complex.I)*d v)) =
        ∫ v : ℝ, Complex.exp (↑(-2*Real.pi*(-v)*R)*Complex.I)*d (-v) := by
      apply integral_congr_ae
      filter_upwards [] with v
      rw [map_mul,← Complex.exp_conj,hd]
      congr 2
      simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
      push_cast
      ring
    _ = ∫ v : ℝ, Complex.exp (↑(-2*Real.pi*v*R)*Complex.I)*d v :=
      integral_neg_eq_self (fun v : ℝ => Complex.exp (↑(-2*Real.pi*v*R)*Complex.I)*d v) volume

public def signalInverse (d : ℝ → ℂ) (R : ℝ) : ℝ := (𝓕 d R).re

lemma signalInverse_complex {d : ℝ → ℂ} (hd : ∀ v, d (-v) = conj (d v)) (R : ℝ) :
    (signalInverse d R : ℂ) = 𝓕 d R :=
  Complex.conj_eq_iff_re.mp (fourier_hermitian_real d hd R)

lemma signalInverse_contDiff {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hc : HasCompactSupport d) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (signalInverse d) := by
  let f := hc.toSchwartzMap hd
  exact Complex.reCLM.contDiff.comp ((𝓕 f).smooth ⊤)

lemma signalInverse_integrable {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hc : HasCompactSupport d) : Integrable (signalInverse d) := by
  let f := hc.toSchwartzMap hd
  exact Complex.reCLM.integrable_comp (𝓕 f).integrable

lemma signalInverse_inversion {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hc : HasCompactSupport d) (hreal : ∀ v, d (-v) = conj (d v)) :
    𝓕⁻ (fun R => (signalInverse d R : ℂ)) = d := by
  have heq : (fun R => (signalInverse d R : ℂ)) = 𝓕 d :=
    funext (signalInverse_complex hreal)
  rw [heq]
  let f := hc.toSchwartzMap hd
  exact hd.continuous.fourierInv_fourier_eq (f.integrable) (𝓕 f).integrable

lemma integral_signalInverse {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hc : HasCompactSupport d) (hreal : ∀ v, d (-v) = conj (d v)) (h0 : d 0 = 0) :
    ∫ R, signalInverse d R = 0 := by
  have h := congrFun (signalInverse_inversion hd hc hreal) 0
  simp [Real.fourierInv_eq,h0] at h
  apply Complex.ofReal_injective
  calc
    ((∫ R, signalInverse d R : ℝ) : ℂ) = ∫ R, (signalInverse d R : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    _ = 0 := h
    _ = ((0 : ℝ) : ℂ) := rfl

lemma signalInverse_quadratic_bound {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hc : HasCompactSupport d) : ∃ G : ℝ, 0 ≤ G ∧ ∀ R, (1+R^2)*|signalInverse d R| ≤ G := by
  let f := hc.toSchwartzMap hd
  let g := 𝓕 f
  refine ⟨SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 2 0 g,by positivity,?_⟩
  intro R
  have h0 := g.norm_le_seminorm ℂ R
  have h2 := g.norm_pow_mul_le_seminorm ℂ 2 R
  have hr : |signalInverse d R| ≤ ‖g R‖ := Complex.abs_re_le_norm (g R)
  rw [Real.norm_eq_abs,sq_abs] at h2
  nlinarith [sq_nonneg R,mul_le_mul_of_nonneg_left hr (sq_nonneg R)]

lemma conj_stdAddChar {P : ℕ} [NeZero P] (h : ZMod P) :
    conj (ZMod.stdAddChar h) = ZMod.stdAddChar (-h) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- The exact Ramanujan coefficient in the joint law of Section 3. -/
public def signalRamanujanC (P : ℕ) [NeZero P] (h : ZMod P) : ℂ :=
  ∑ u : (ZMod P)ˣ, ZMod.stdAddChar (-(u.val*h))

public def signalRamanujan (P : ℕ) [NeZero P] (h : ZMod P) : ℝ :=
  (signalRamanujanC P h).re

lemma conj_signalRamanujanC {P : ℕ} [NeZero P] (h : ZMod P) :
    conj (signalRamanujanC P h) = signalRamanujanC P h := by
  classical
  simp only [signalRamanujanC,map_sum,conj_stdAddChar,neg_neg]
  exact Fintype.sum_equiv (Equiv.neg ((ZMod P)ˣ)) _ _ (by
    intro u
    simp [Equiv.neg_apply,Units.val_neg,neg_mul])

lemma signalRamanujan_complex {P : ℕ} [NeZero P] (h : ZMod P) :
    (signalRamanujan P h : ℂ) = signalRamanujanC P h :=
  Complex.conj_eq_iff_re.mp (conj_signalRamanujanC h)

lemma signalRamanujan_bound {P : ℕ} [NeZero P] (h : ZMod P) :
    |signalRamanujan P h| ≤ Fintype.card (ZMod P)ˣ := by
  apply (Complex.abs_re_le_norm (signalRamanujanC P h)).trans
  calc
    ‖signalRamanujanC P h‖ ≤ ∑ u : (ZMod P)ˣ, ‖ZMod.stdAddChar (-(u.val*h))‖ :=
      norm_sum_le _ _
    _ = Fintype.card (ZMod P)ˣ := by simp [ZMod.stdAddChar_apply,Circle.norm_coe]

lemma sum_stdAddChar_mul {P : ℕ} [NeZero P] (k : ZMod P) :
    ∑ h : ZMod P, ZMod.stdAddChar (k*h) = if k = 0 then (P : ℂ) else 0 := by
  classical
  split_ifs with hk
  · simp [hk]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar P hk)

lemma signalRamanujan_selector {P : ℕ} [NeZero P] (k : ZMod P) :
    ∑ h : ZMod P, signalRamanujanC P h * ZMod.stdAddChar (k*h) =
      if IsUnit k then (P : ℂ) else 0 := by
  classical
  simp only [signalRamanujanC,Finset.sum_mul]
  rw [Finset.sum_comm]
  have heq (u : (ZMod P)ˣ) : ∑ h : ZMod P,
      ZMod.stdAddChar (-(u.val*h))*ZMod.stdAddChar (k*h) =
        if u.val = k then (P : ℂ) else 0 := by
    simp_rw [← AddChar.map_add_eq_mul,show ∀ h : ZMod P, -(u.val*h)+k*h = (k-u.val)*h by intro; ring]
    rw [sum_stdAddChar_mul]
    simp [sub_eq_zero,eq_comm]
  simp_rw [heq]
  split_ifs with hk
  · rw [Finset.sum_eq_single hk.unit]
    · simp
    · intro u _ hne
      simp only [ite_eq_right_iff]
      intro hu
      exfalso
      exact hne (Units.ext (hu.trans hk.unit_spec.symm))
    · simp
  · apply Finset.sum_eq_zero
    intro u _
    rw [if_neg]
    intro hu
    exact hk (hu ▸ u.isUnit)

/-- Joint law; its marginal over the residue coordinate has total mass one. -/
public def signalJoint (α γ : ℝ) (d : ℝ → ℂ) (P : ℕ) [NeZero P] (h : ZMod P) (R : ℝ) : ℝ :=
  (signalBaseline α R+γ*signalRamanujan P h*signalInverse d R)/P

lemma signalJoint_smooth {α : ℝ} (_hα : 0 < α) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hc : HasCompactSupport d)
    (P : ℕ) [NeZero P] (h : ZMod P) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (signalJoint α γ d P h) := by
  exact ((smooth_signalBaseline α).add
    (contDiff_const.mul (signalInverse_contDiff hd hc))).div_const _

lemma signalJoint_integrable {α : ℝ} (hα : 0 < α) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hc : HasCompactSupport d)
    (P : ℕ) [NeZero P] (h : ZMod P) : Integrable (signalJoint α γ d P h) :=
  ((integrable_signalBaseline hα).add
    ((signalInverse_integrable hd hc).const_mul (γ*signalRamanujan P h))).div_const _

lemma integral_signalJoint {α : ℝ} (hα : 0 < α) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hc : HasCompactSupport d)
    (hr : ∀ v, d (-v) = conj (d v)) (h0 : d 0 = 0)
    (P : ℕ) [NeZero P] (h : ZMod P) : ∫ R, signalJoint α γ d P h R = 1/P := by
  simp only [signalJoint]
  rw [integral_div,integral_add (integrable_signalBaseline hα)
    ((signalInverse_integrable hd hc).const_mul _),integral_const_mul,
    integral_signalBaseline hα,integral_signalInverse hd hc hr h0]
  ring

lemma fourier_add_integrable {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (v : ℝ) :
    𝓕 (fun x => f x+g x) v = 𝓕 f v+𝓕 g v := by
  simp only [Real.fourier_eq,smul_add]
  rw [integral_add ((Real.fourierIntegral_convergent_iff v).2 hf)
    ((Real.fourierIntegral_convergent_iff v).2 hg)]

lemma fourierInv_add_integrable {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (v : ℝ) :
    𝓕⁻ (fun x => f x+g x) v = 𝓕⁻ f v+𝓕⁻ g v := by
  simp only [Real.fourierInv_eq_fourier_neg,fourier_add_integrable hf hg]

lemma fourierInv_const_mul (c : ℂ) (f : ℝ → ℂ) (v : ℝ) :
    𝓕⁻ (fun x => c*f x) v = c*𝓕⁻ f v := by
  simp only [Real.fourierInv_eq_fourier_neg,fourier_const_mul]

lemma fourierInv_signalJoint {α : ℝ} (hα : 0 < α) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hc : HasCompactSupport d)
    (hr : ∀ v, d (-v) = conj (d v)) (P : ℕ) [NeZero P] (h : ZMod P) (v : ℝ) :
    𝓕⁻ (fun R => (signalJoint α γ d P h R : ℂ)) v =
      (P : ℂ)⁻¹ * (𝓕⁻ (fun R => (signalBaseline α R : ℂ)) v+
        (γ : ℂ)*signalRamanujanC P h*d v) := by
  have heq : (fun R => (signalJoint α γ d P h R : ℂ)) =
      fun R => (P : ℂ)⁻¹*((signalBaseline α R : ℂ)+
        ((γ : ℂ)*signalRamanujanC P h)*(signalInverse d R : ℂ)) := by
    funext R
    simp only [signalJoint,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_inv,Complex.ofReal_natCast,signalRamanujan_complex]
    ring
  rw [heq,fourierInv_const_mul]
  erw [fourierInv_add_integrable
    (integrable_signalBaseline hα).ofReal (((signalInverse_integrable hd hc).ofReal).const_mul _),
    fourierInv_const_mul,signalInverse_inversion hd hc hr]
  rfl

/-- Exact positive-exponent joint Fourier transform, not a conditional moment assumption. -/
theorem signalJoint_fourier {α : ℝ} (hα : 0 < α) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hc : HasCompactSupport d)
    (hr : ∀ v, d (-v) = conj (d v)) (P : ℕ) [NeZero P] (v : ℝ) (k : ZMod P) :
    ∑ h : ZMod P, (𝓕⁻ (fun R => (signalJoint α γ d P h R : ℂ)) v)*
      ZMod.stdAddChar (k*h) =
      (if k = 0 then 𝓕⁻ (fun R => (signalBaseline α R : ℂ)) v else 0)+
      (if IsUnit k then (γ : ℂ)*d v else 0) := by
  classical
  simp_rw [fourierInv_signalJoint hα γ hd hc hr]
  calc
    _ = (P : ℂ)⁻¹ * ((𝓕⁻ (fun R => (signalBaseline α R : ℂ)) v)*
          (∑ h : ZMod P, ZMod.stdAddChar (k*h))+
        (γ : ℂ)*d v*(∑ h : ZMod P, signalRamanujanC P h*ZMod.stdAddChar (k*h))) := by
      simp only [mul_add,add_mul,Finset.mul_sum,Finset.sum_add_distrib]
      congr 1
      all_goals apply Finset.sum_congr rfl; intro h _; ring
    _ = _ := by
      rw [sum_stdAddChar_mul,signalRamanujan_selector]
      have hP : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
      split_ifs <;> field_simp [hP] <;> ring

/-- Small strengths give the actual positive law, with the source's quantitative
    two-sided domination. The choice is independent of the angular scale B. -/
theorem signalJoint_positive_strength {α : ℝ} (hα : 0 < α) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hc : HasCompactSupport d)
    (P : ℕ) [NeZero P] :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
      (∀ h : ZMod P, ∀ R : ℝ, signalBaseline α R/(2*P) ≤ signalJoint α γ d P h R ∧
        signalJoint α γ d P h R ≤ 3*signalBaseline α R/(2*P)) ∧
      ∀ v : ℝ, 2*γ*‖d v‖ ≤ 1/2 := by
  obtain ⟨c,C,hc0,_hC,htail⟩ := signalBaseline_quadratic_tails hα
  obtain ⟨G,hG,hgb⟩ := signalInverse_quadratic_bound hd hc
  let Cu : ℝ := Fintype.card (ZMod P)ˣ
  have hCu : 0 ≤ Cu := by dsimp [Cu]; positivity
  let f := hc.toSchwartzMap hd
  let D := SchwartzMap.seminorm ℂ 0 0 f
  have hD : 0 ≤ D := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) f
  have hdD (v : ℝ) : ‖d v‖ ≤ D := f.norm_le_seminorm ℂ v
  let γ₀ := min (c/(2*(Cu*G+1))) (1/(4*(D+1)))
  have hCG : 0 < Cu*G+1 := by positivity
  refine ⟨γ₀,by dsimp [γ₀]; positivity,fun γ hγ hγ₀ => ⟨?_,?_⟩⟩
  · intro h R
    have hsmall : γ*(Cu*G+1) ≤ c/2 := by
      have hh := hγ₀.trans (min_le_left (c/(2*(Cu*G+1))) (1/(4*(D+1))))
      have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Cu*G+1))).mp hh
      nlinarith
    have hgb' := hgb R
    have hcb := signalRamanujan_bound h
    have hb : |γ*signalRamanujan P h*signalInverse d R| ≤ signalBaseline α R/2 := by
      have hprod : (1+R^2)*|γ*signalRamanujan P h*signalInverse d R| ≤ γ*Cu*G := by
        rw [abs_mul,abs_mul,abs_of_nonneg hγ]
        calc
          _ = γ*|signalRamanujan P h| *((1+R^2)*|signalInverse d R| ) := by ring
          _ ≤ γ*Cu*G := by gcongr
      have ht := (htail R).1
      have hpos : 0 < 1+R^2 := by positivity
      have ht' := (div_le_iff₀ hpos).mp ht
      nlinarith
    have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
    obtain ⟨hl,hu⟩ := abs_le.mp hb
    dsimp [signalJoint]
    constructor
    · rw [div_le_div_iff₀ (by positivity : 0 < 2*(P : ℝ)) hP]
      nlinarith
    · rw [div_le_div_iff₀ hP (by positivity : 0 < 2*(P : ℝ))]
      nlinarith
  · intro v
    have hh := hγ₀.trans (min_le_right (c/(2*(Cu*G+1))) (1/(4*(D+1))))
    have hh' := (le_div_iff₀ (by positivity : 0 < 4*(D+1))).mp hh
    have hbd := mul_le_mul_of_nonneg_left (hdD v) hγ
    nlinarith

/-- The manuscript's finite sieve modulus, unchanged (not a factorial proxy). -/
public def signalPrimeProduct (L : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (L+1)).filter Nat.Prime, p

lemma signalPrimeProduct_pos (L : ℕ) : 0 < signalPrimeProduct L := by
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

public instance (L : ℕ) : NeZero (signalPrimeProduct L) := ⟨(signalPrimeProduct_pos L).ne'⟩

lemma dvd_signalPrimeProduct {p L : ℕ} (hp : p.Prime) (hL : p ≤ L) :
    p ∣ signalPrimeProduct L := by
  exact Finset.dvd_prod_of_mem (fun p : ℕ => p)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)

lemma signalPrimeProduct_ge_two {L : ℕ} (hL : 2 ≤ L) : 2 ≤ signalPrimeProduct L :=
  Nat.le_of_dvd (signalPrimeProduct_pos L) (dvd_signalPrimeProduct Nat.prime_two hL)

lemma signal_sieve_no_unit {L ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hL : ℓ ≤ L)
    (m : ZMod (signalPrimeProduct L)) : ¬ IsUnit ((ℓ : ZMod (signalPrimeProduct L))*m) := by
  intro h
  have hu := (ZMod.isUnit_iff_coprime ℓ (signalPrimeProduct L)).mp
    (isUnit_of_mul_isUnit_left h)
  have hp := Nat.minFac_prime (n := ℓ) (by omega)
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd ℓ)
    (dvd_signalPrimeProduct hp ((Nat.minFac_le (by omega)).trans hL))) hu

/-- The exact ideal integer moments, with only the first nonzero harmonic. -/
theorem signalJoint_sieved_moments {α b D x : ℝ} (hα : 0 < α) (hαb : α < b)
    (hb : 0 < b) (hx : b ≤ |x|) {L : ℕ} (hL : D/b < L)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hc : HasCompactSupport d) (hr : ∀ v, d (-v) = conj (d v))
    (hs : Function.support d ⊆ Icc (-D) D) (γ : ℝ)
    (m : ZMod (signalPrimeProduct L)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ h : ZMod (signalPrimeProduct L),
      (𝓕⁻ (fun R => (signalJoint α γ d (signalPrimeProduct L) h R : ℂ))) (ℓ*x)*
        ZMod.stdAddChar (((ℓ : ZMod (signalPrimeProduct L))*m)*h) =
      if ℓ = 1 ∧ IsUnit m then (γ : ℂ)*d x else 0 := by
  rw [signalJoint_fourier hα γ hd hc hr]
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hav : α ≤ |(ℓ : ℝ)*x| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg ℓ)]
    nlinarith [abs_nonneg x]
  have hbase : 𝓕⁻ (fun R => (signalBaseline α R : ℂ)) ((ℓ : ℝ)*x) = 0 := by
    rw [Real.fourierInv_eq_fourier_neg]
    exact signalBaseline_fourier_support hα (by simpa only [abs_neg] using hav)
  rw [hbase]
  simp only [ite_self,zero_add]
  by_cases he : ℓ = 1
  · subst ℓ
    simp
  · rw [if_neg (show ¬ (ℓ = 1 ∧ IsUnit m) from fun h => he h.1)]
    by_cases hd0 : d ((ℓ : ℝ)*x) = 0
    · simp [hd0]
    · have hv := hs hd0
      have ha : |(ℓ : ℝ)*x| ≤ D := abs_le.mpr hv
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg ℓ)] at ha
      have hbound : (ℓ : ℝ) < L := by
        have hcL := (div_lt_iff₀ hb).mp hL
        nlinarith
      have hℓL : ℓ ≤ L := (by exact_mod_cast hbound : ℓ < L).le
      rw [if_neg (signal_sieve_no_unit (by omega) hℓL m)]

/-- All choices of the positive-law construction precede the angular scale.
    The interval support used below is the exact compact support condition on d. -/
theorem exists_signal_positive_law {b D : ℝ} (hb : 0 < b)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hc : HasCompactSupport d) (hr : ∀ v, d (-v) = conj (d v))
    (h0 : d 0 = 0) (hs : Function.support d ⊆ Icc (-D) D) :
    ∃ α : ℝ, ∃ L : ℕ, ∃ γ₀ : ℝ,
      0 < α ∧ α < b/2 ∧ 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        (∀ h : ZMod (signalPrimeProduct L),
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (signalJoint α γ d (signalPrimeProduct L) h) ∧
          Integrable (signalJoint α γ d (signalPrimeProduct L) h) ∧
          (∫ R, signalJoint α γ d (signalPrimeProduct L) h R) = 1/(signalPrimeProduct L) ∧
          ∀ R, signalBaseline α R/(2*(signalPrimeProduct L)) ≤
              signalJoint α γ d (signalPrimeProduct L) h R ∧
            signalJoint α γ d (signalPrimeProduct L) h R ≤
              3*signalBaseline α R/(2*(signalPrimeProduct L))) ∧
        (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
        ∀ x, b ≤ |x| → ∀ m : ZMod (signalPrimeProduct L), ∀ ℓ : ℕ, 1 ≤ ℓ →
          ∑ h : ZMod (signalPrimeProduct L),
            (𝓕⁻ (fun R => (signalJoint α γ d (signalPrimeProduct L) h R : ℂ))) (ℓ*x)*
              ZMod.stdAddChar (((ℓ : ZMod (signalPrimeProduct L))*m)*h) =
            if ℓ = 1 ∧ IsUnit m then (γ : ℂ)*d x else 0 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max 2 (D/b))
  have hL2 : 2 ≤ L := by
    have hh : (2 : ℝ) < L := (le_max_left _ _).trans_lt hL
    exact_mod_cast hh.le
  have hLD : D/b < L := (le_max_right _ _).trans_lt hL
  have hα : 0 < b/4 := by positivity
  obtain ⟨γ₀,hγ₀,hγ⟩ := signalJoint_positive_strength hα hd hc (signalPrimeProduct L)
  refine ⟨b/4,L,γ₀,hα,by linarith,hL2,hLD,hγ₀,?_⟩
  intro γ hγpos hγle
  obtain ⟨hbound,hdBound⟩ := hγ γ hγpos.le hγle
  refine ⟨?_,hdBound,?_⟩
  · intro h
    exact ⟨signalJoint_smooth hα γ hd hc _ h,signalJoint_integrable hα γ hd hc _ h,
      integral_signalJoint hα γ hd hc hr h0 _ h,hbound h⟩
  · intro x hx m ℓ hℓ
    exact signalJoint_sieved_moments hα (by linarith) hb hx hLD hd hc hr hs γ m ℓ hℓ

end ThreeTorus

noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform
namespace ThreeTorus

public def affineDensity (q : ℝ → ℝ) (a b y : ℝ) : ℝ := a*q (a*y+b)

lemma integrable_affineDensity {q : ℝ → ℝ} (hq : Integrable q) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) : Integrable (affineDensity q a b) := by
  exact ((integrable_comp_mul_left_iff (fun x => q (x+b)) ha).2
    (hq.comp_add_right b)).const_mul a

lemma integral_affineDensity {q : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ y, affineDensity q a b y) = ∫ y, q y := by
  unfold affineDensity
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => q (y+b)) a,
    integral_add_right_eq_self]
  simp only [smul_eq_mul,abs_of_pos (inv_pos.mpr ha)]
  field_simp

lemma fourierInv_affineDensity {q : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (b v : ℝ) :
    𝓕⁻ (fun y => (affineDensity q a b y : ℂ)) v =
      Complex.exp ((-2*Real.pi*(v*b/a) : ℝ)*Complex.I)*
        𝓕⁻ (fun y => (q y : ℂ)) (v/a) := by
  simp only [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,
    smul_eq_mul]
  let f : ℝ → ℂ := fun x =>
    Complex.exp (((2*Real.pi*v/a)*x : ℝ)*Complex.I)*(q x : ℂ)
  have hf : ∀ y : ℝ,
      Complex.exp (((-2*Real.pi*y*(-v)) : ℝ)*Complex.I)*
        (affineDensity q a b y : ℂ) =
      (a : ℂ)*(Complex.exp ((-2*Real.pi*(v*b/a) : ℝ)*Complex.I)*f (a*y+b)) := by
    intro y
    have hex : (-2*Real.pi*y*(-v)) =
        -2*Real.pi*(v*b/a)+(2*Real.pi*v/a)*(a*y+b) := by
      field_simp [ha.ne']
      ring
    dsimp only [affineDensity,f]
    rw [hex,Complex.ofReal_add,add_mul,Complex.exp_add]
    simp only [Complex.ofReal_mul]
    ring
  simp_rw [hf]
  rw [integral_const_mul,integral_const_mul,Measure.integral_comp_mul_left (fun y => f (y+b)) a,
    integral_add_right_eq_self]
  simp only [abs_of_pos (inv_pos.mpr ha),Complex.real_smul,Complex.ofReal_inv]
  have hg : (fun y : ℝ => Complex.exp (((-2*Real.pi*y*(-(v/a))) : ℝ)*Complex.I)*
      (q y : ℂ)) = f := by
    funext y
    dsimp [f]
    congr 2
    ring_nf
  rw [hg]
  field_simp [show (a : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr ha.ne']

lemma affine_square_bound (a b y : ℝ) :
    1+(a*y+b)^2 ≤ (1+2*a^2+2*b^2)*(1+y^2) := by
  nlinarith [sq_nonneg (a*y-b),sq_nonneg a,sq_nonneg y,
    mul_nonneg (sq_nonneg b) (sq_nonneg y)]

lemma affineDensity_quadratic_tails {q : ℝ → ℝ} {a c C : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (hq : ∀ y, c/(1+y^2) ≤ q y ∧ q y ≤ C/(1+y^2)) (b : ℝ) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ y,
      c'/(1+y^2) ≤ affineDensity q a b y ∧
      affineDensity q a b y ≤ C'/(1+y^2) := by
  let K := 1+2*a^2+2*b^2
  let K' := 1+2*(a⁻¹)^2+2*(-b/a)^2
  have hK : 0 < K := by dsimp [K]; positivity
  have hK' : 0 < K' := by dsimp [K']; positivity
  refine ⟨a*c/K,a*C*K',by positivity,by positivity,fun y => ⟨?_,?_⟩⟩
  · have hbnd := affine_square_bound a b y
    have hp : 0 < 1+y^2 := by positivity
    have hp' : 0 < 1+(a*y+b)^2 := by positivity
    have he : a*c/K/(1+y^2) ≤ a*(c/(1+(a*y+b)^2)) := by
      rw [div_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hp' (by simpa [K] using hbnd)
    exact he.trans (mul_le_mul_of_nonneg_left (hq _).1 ha.le)
  · have hbnd := affine_square_bound a⁻¹ (-b/a) (a*y+b)
    have he : a⁻¹*(a*y+b)+ -b/a = y := by field_simp [ha.ne']; ring
    rw [he] at hbnd
    have hp : 0 < 1+y^2 := by positivity
    have hp' : 0 < 1+(a*y+b)^2 := by positivity
    apply (mul_le_mul_of_nonneg_left (hq _).2 ha.le).trans
    rw [← mul_div_assoc,div_le_div_iff₀ hp' hp]
    have hh := mul_le_mul_of_nonneg_left hbnd (show 0 ≤ a*C by positivity)
    dsimp [K'] at *
    nlinarith

end ThreeTorus

noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform
namespace ThreeTorus

lemma finite_sum_quadratic_tails {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ι → ℝ → ℝ}
    (hq : ∀ i, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y,
      c/(1+y^2) ≤ q i y ∧ q i y ≤ C/(1+y^2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y,
      c/(1+y^2) ≤ ∑ i, q i y ∧ ∑ i, q i y ≤ C/(1+y^2) := by
  classical
  choose c C hc hC hbound using hq
  refine ⟨∑ i, c i,∑ i, C i,
    Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty,
    Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty,?_⟩
  intro y
  constructor
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (hbound i y).1
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (hbound i y).2

/-- Density of J_*=(R/B+h/P)/c; the finite representatives are h.val. -/
public def signalJitter (α γ : ℝ) (d : ℝ → ℂ) (P : ℕ) [NeZero P]
    (B c y : ℝ) : ℝ :=
  c*B*∑ h : ZMod P, signalJoint α γ d P h (B*(c*y-h.val/P))

lemma signalJitter_affine (α γ : ℝ) (d : ℝ → ℂ) (P : ℕ) [NeZero P]
    (B c y : ℝ) :
    signalJitter α γ d P B c y =
      ∑ h : ZMod P, affineDensity (signalJoint α γ d P h) (c*B) (-B*h.val/P) y := by
  classical
  simp only [signalJitter,Finset.mul_sum,affineDensity]
  apply Finset.sum_congr rfl
  intro h _
  congr 2
  ring

lemma signalJitter_smooth {α : ℝ} (hα : 0 < α) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hc : HasCompactSupport d)
    (P : ℕ) [NeZero P] (B c : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (signalJitter α γ d P B c) := by
  classical
  apply contDiff_const.mul
  apply ContDiff.sum
  intro h _
  exact (signalJoint_smooth hα γ hd hc P h).comp (by fun_prop)

lemma signalJitter_integrable {α B c : ℝ} (hα : 0 < α) (hB : 0 < B) (hc : 0 < c)
    (γ : ℝ) {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hcomp : HasCompactSupport d) (P : ℕ) [NeZero P] :
    Integrable (signalJitter α γ d P B c) := by
  simp only [show signalJitter α γ d P B c = fun y =>
    ∑ h : ZMod P, affineDensity (signalJoint α γ d P h) (c*B) (-B*h.val/P) y from
      funext (signalJitter_affine α γ d P B c)]
  exact integrable_finsetSum _ (fun h _ => integrable_affineDensity
    (signalJoint_integrable hα γ hd hcomp P h) (mul_pos hc hB).ne' _)

lemma integral_signalJitter {α B c : ℝ} (hα : 0 < α) (hB : 0 < B) (hc : 0 < c)
    (γ : ℝ) {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hcomp : HasCompactSupport d) (hr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (h0 : d 0 = 0) (P : ℕ) [NeZero P] :
    (∫ y, signalJitter α γ d P B c y) = 1 := by
  simp_rw [signalJitter_affine]
  rw [integral_finsetSum _ (fun h _ => integrable_affineDensity
    (signalJoint_integrable hα γ hd hcomp P h) (mul_pos hc hB).ne' _)]
  simp_rw [integral_affineDensity (mul_pos hc hB),integral_signalJoint hα γ hd hcomp hr h0]
  simp [ZMod.card P,NeZero.ne P]

lemma signalJitter_quadratic_tails {α B c γ : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hc : 0 < c) {d : ℝ → ℂ} (P : ℕ) [NeZero P]
    (hbound : ∀ h R, signalBaseline α R/(2*P) ≤ signalJoint α γ d P h R ∧
      signalJoint α γ d P h R ≤ 3*signalBaseline α R/(2*P)) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ y,
      a/(1+y^2) ≤ signalJitter α γ d P B c y ∧
      signalJitter α γ d P B c y ≤ A/(1+y^2) := by
  obtain ⟨a,A,ha,hA,hq⟩ := signalBaseline_quadratic_tails hα
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have ht (h : ZMod P) : ∀ y, (a/(2*P))/(1+y^2) ≤ signalJoint α γ d P h y ∧
      signalJoint α γ d P h y ≤ (3*A/(2*P))/(1+y^2) := by
    intro y
    constructor
    · have hh := div_le_div_of_nonneg_right (hq y).1 (show 0 ≤ 2*(P:ℝ) by positivity)
      have hh' : a/(2*P)/(1+y^2) ≤ signalBaseline α y/(2*P) := by
        have h1 : a/(2*P)/(1+y^2) = a/(1+y^2)/(2*P) := (by ring); rw [h1]; exact hh
      exact hh'.trans (hbound h y).1
    · have hh := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hq y).2 (show 0 ≤ (3:ℝ) by norm_num))
        (show 0 ≤ 2*(P:ℝ) by positivity)
      exact (hbound h y).2.trans (by have h2 : 3*(A/(1+y^2))/(2*P) = 3*A/(2*P)/(1+y^2) := (by ring); rw [← h2]; exact hh)
  obtain ⟨a',A',ha',hA',hbnd⟩ := finite_sum_quadratic_tails
    (fun h : ZMod P => affineDensity_quadratic_tails (mul_pos hc hB)
      (show 0 < a/(2*P) by positivity) (show 0 < 3*A/(2*P) by positivity) (ht h)
      (-B*h.val/P))
  exact ⟨a',A',ha',hA',fun y => by simpa only [signalJitter_affine] using hbnd y⟩

lemma signalJitter_pos {α B c γ : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hc : 0 < c) {d : ℝ → ℂ} (P : ℕ) [NeZero P]
    (hbound : ∀ h R, signalBaseline α R/(2*P) ≤ signalJoint α γ d P h R ∧
      signalJoint α γ d P h R ≤ 3*signalBaseline α R/(2*P)) (y : ℝ) :
    0 < signalJitter α γ d P B c y := by
  obtain ⟨a,A,ha,_hA,hbnd⟩ := signalJitter_quadratic_tails hα hB hc P hbound
  exact lt_of_lt_of_le (by positivity : 0 < a/(1+y^2)) (hbnd y).1

lemma fourierInv_finsetSum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ S, Integrable (f i)) (v : ℝ) :
    𝓕⁻ (fun y => ∑ i ∈ S, f i y) v = ∑ i ∈ S, 𝓕⁻ (f i) v := by
  simp only [Real.fourierInv_eq_fourier_neg,Real.fourier_eq,Finset.smul_sum]
  exact integral_finsetSum S (fun i hi => (Real.fourierIntegral_convergent_iff (-v)).2 (hf i hi))

lemma signalJitter_fourierInv {α B c : ℝ} (hα : 0 < α) (hB : 0 < B) (hc : 0 < c)
    (γ : ℝ) {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hcomp : HasCompactSupport d) (P : ℕ) [NeZero P] (v : ℝ) :
    𝓕⁻ (fun y => (signalJitter α γ d P B c y : ℂ)) v =
      ∑ h : ZMod P, Complex.exp ((2*Real.pi*(v*h.val/(c*P)) : ℝ)*Complex.I)*
        𝓕⁻ (fun y => (signalJoint α γ d P h y : ℂ)) (v/(c*B)) := by
  classical
  have he : (fun y => (signalJitter α γ d P B c y : ℂ)) = fun y =>
      ∑ h : ZMod P, (affineDensity (signalJoint α γ d P h) (c*B) (-B*h.val/P) y : ℂ) := by
    funext y
    rw [signalJitter_affine]
    push_cast
    rfl
  rw [he]
  erw [fourierInv_finsetSum _ (fun h _ =>
    (integrable_affineDensity (signalJoint_integrable hα γ hd hcomp P h)
      (mul_pos hc hB).ne' _).ofReal)]
  apply Finset.sum_congr rfl
  intro h _
  erw [fourierInv_affineDensity (mul_pos hc hB)]
  congr 3
  field_simp [hB.ne',hc.ne',show (P : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne P)]

lemma signal_character (P : ℕ) [NeZero P] (n : ℤ) (h : ZMod P) :
    ZMod.stdAddChar ((n : ZMod P)*h) =
      Complex.exp ((2*Real.pi*((n:ℝ)*h.val/P) : ℝ)*Complex.I) := by
  have he := ZMod.stdAddChar_coe (N := P) (n*(h.val:ℤ))
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at he
  rw [he]
  push_cast
  congr 1
  ring

lemma signalJitter_integer_moments {α B c : ℝ} (hα : 0 < α) (hB : 0 < B) (hc : 0 < c)
    (γ : ℝ) {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hcomp : HasCompactSupport d) (P : ℕ) [NeZero P] (n : ℤ) :
    𝓕⁻ (fun y => (signalJitter α γ d P B c y : ℂ)) ((n:ℝ)*c) =
      ∑ h : ZMod P, (𝓕⁻ (fun y => (signalJoint α γ d P h y : ℂ))) ((n:ℝ)/B)*
        ZMod.stdAddChar ((n : ZMod P)*h) := by
  rw [signalJitter_fourierInv hα hB hc γ hd hcomp]
  have he : (n:ℝ)*c/(c*B) = (n:ℝ)/B := by field_simp
  rw [he]
  apply Finset.sum_congr rfl
  intro h _
  rw [signal_character,mul_comm]
  congr 3
  field_simp

lemma signalJitter_sieved_moments {α B c b D : ℝ}
    (hα : 0 < α) (hαb : α < b) (hB : 0 < B) (hc : 0 < c) (hb : 0 < b)
    {L : ℕ} (hL : D/b < L) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hcomp : HasCompactSupport d)
    (hr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hs : Function.support d ⊆ Icc (-D) D) (m : ℤ) (hm : b ≤ |(m:ℝ)/B|)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    𝓕⁻ (fun y => (signalJitter α γ d (signalPrimeProduct L) B c y : ℂ))
      ((ℓ:ℝ)*(m:ℝ)*c) =
      if ℓ = 1 ∧ IsUnit (m : ZMod (signalPrimeProduct L)) then (γ : ℂ)*d ((m:ℝ)/B) else 0 := by
  have he := signalJitter_integer_moments hα hB hc γ hd hcomp (signalPrimeProduct L)
    ((ℓ:ℤ)*m)
  push_cast at he
  rw [he]
  have hh := signalJoint_sieved_moments hα hαb hb hm hL hd hcomp hr hs γ
    (m : ZMod (signalPrimeProduct L)) ℓ hℓ
  convert hh using 1
  congr 2
  ring_nf

end ThreeTorus

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology FourierTransform
namespace ThreeTorus

/-- Density under multiplication by a nonzero real scale, including negative scales. -/
public def scaledDensity (q : ℝ → ℝ) (s y : ℝ) : ℝ := |s|⁻¹*q (y/s)

lemma integrable_scaledDensity {q : ℝ → ℝ} (hq : Integrable q) {s : ℝ} (hs : s ≠ 0) :
    Integrable (scaledDensity q s) := by
  have hi := ((integrable_comp_mul_left_iff q (inv_ne_zero hs)).2 hq).const_mul |s|⁻¹
  change Integrable (fun y => |s|⁻¹*q (y/s))
  simpa only [div_eq_mul_inv,mul_comm] using hi

lemma integral_scaledDensity {q : ℝ → ℝ} {s : ℝ} (hs : s ≠ 0) :
    (∫ y, scaledDensity q s y) = ∫ y, q y := by
  simp only [scaledDensity,div_eq_mul_inv]
  rw [integral_const_mul,Measure.integral_comp_mul_right]
  simp only [inv_inv,smul_eq_mul]
  field_simp

lemma fourierInv_scaledDensity {q : ℝ → ℝ} {s : ℝ} (hs : s ≠ 0) (v : ℝ) :
    𝓕⁻ (fun y => (scaledDensity q s y : ℂ)) v =
      𝓕⁻ (fun y => (q y : ℂ)) (v*s) := by
  simp only [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,
    smul_eq_mul]
  let f : ℝ → ℂ := fun x => Complex.exp (((-2*Real.pi*x*(-(v*s))) : ℝ)*Complex.I)*(q x : ℂ)
  have he : ∀ y : ℝ,
      Complex.exp (((-2*Real.pi*y*(-v)) : ℝ)*Complex.I)*(scaledDensity q s y : ℂ) =
        ((|s| : ℝ) : ℂ)⁻¹*f (s⁻¹*y) := by
    intro y
    have harg : -2*Real.pi*(s⁻¹*y)*(-(v*s)) = -2*Real.pi*y*(-v) := by
      field_simp [hs]
    dsimp only [f,scaledDensity]
    rw [harg]
    simp only [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
    rw [mul_comm s⁻¹ y]
    ring
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left]
  simp only [inv_inv,Complex.real_smul]
  have hsC : ((|s| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hs)
  field_simp
  apply integral_congr_ae
  filter_upwards [] with x
  dsimp only [f]
  congr 3
  ring_nf

lemma fourier_scaledDensity {q : ℝ → ℝ} {s : ℝ} (hs : s ≠ 0) (v : ℝ) :
    𝓕 (fun y => (scaledDensity q s y : ℂ)) v = 𝓕 (fun y => (q y : ℂ)) (v*s) := by
  have hh := fourierInv_scaledDensity (q := q) hs (-v)
  simpa only [Real.fourierInv_eq_fourier_neg,neg_neg,neg_mul,neg_neg] using hh

lemma scaledDensity_quadratic_bound {q : ℝ → ℝ} {C s : ℝ} (hC : 0 ≤ C) (hs : s ≠ 0)
    (hq : ∀ y, |q y| ≤ C/(1+y^2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y, |scaledDensity q s y| ≤ D/(1+y^2) := by
  let K := 1+2*s^2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨|s|⁻¹*C*K,by positivity,fun y => ?_⟩
  have hsq : y^2 = s^2*(y/s)^2 := by field_simp
  have hbnd : 1+y^2 ≤ K*(1+(y/s)^2) := by
    dsimp [K]
    nlinarith [sq_nonneg s,sq_nonneg (y/s)]
  calc
    |scaledDensity q s y| = |s|⁻¹*|q (y/s)| := by
      simp only [scaledDensity,abs_mul,abs_inv,abs_abs]
    _ ≤ |s|⁻¹*(C/(1+(y/s)^2)) := mul_le_mul_of_nonneg_left (hq _) (by positivity)
    _ ≤ (|s|⁻¹*C*K)/(1+y^2) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hbnd (show 0 ≤ |s|⁻¹*C by positivity)]

lemma quadratic_norm_isBigO {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ y, ‖f y‖ ≤ C/(1+y^2)) :
    f =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-(2:ℝ))) := by
  apply IsBigO.of_bound C
  filter_upwards [(isCompact_Icc (a := (-1:ℝ)) (b := 1)).compl_mem_cocompact] with y hy
  have h0 : y ≠ 0 := by intro h; subst y; simp at hy
  have hsq : 0 < y^2 := sq_pos_of_ne_zero h0
  have hr : |y| ^ (-(2:ℝ)) = (y^2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg y),Real.rpow_two,sq_abs]
  rw [hr,Real.norm_eq_abs,abs_of_nonneg (by positivity),← div_eq_mul_inv]
  exact (hf y).trans (div_le_div_of_nonneg_left hC hsq (by nlinarith))

lemma summable_lattice_of_bounded_support {f : ℝ → ℂ} {D : ℝ}
    (hf : ∀ v, D < |v| → f v = 0) : Summable (fun n : ℤ => f (n:ℝ)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt D
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(N:ℤ)) N)
  intro n hn
  apply hf
  by_contra! hh
  have hab := abs_le.mp (hh.trans hN.le)
  exact hn (Finset.mem_Icc.mpr ⟨by exact_mod_cast hab.1,by exact_mod_cast hab.2⟩)

/-- Exact Poisson expansion for every continuously bandlimited quadratic-tail law. -/
theorem periodization_fourier {q : ℝ → ℝ} (hq : Continuous q) {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ y, |q y| ≤ C/(1+y^2)) {D : ℝ}
    (hF : ∀ v, D < |v| → 𝓕 (fun y => (q y : ℂ)) v = 0) (x : ℝ) :
    ∑' n : ℤ, (q (x+n) : ℂ) =
      ∑' n : ℤ, 𝓕 (fun y => (q y : ℂ)) (n:ℝ)*fourier n (x : UnitAddCircle) := by
  apply Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (Complex.continuous_ofReal.comp hq) (b := 2) (by norm_num)
  · exact quadratic_norm_isBigO hC (fun y => by simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using hbnd y)
  · exact summable_lattice_of_bounded_support hF

lemma fourierInv_real_neg (q : ℝ → ℝ) (v : ℝ) :
    𝓕⁻ (fun y => (q y : ℂ)) (-v) = starRingEnd ℂ (𝓕⁻ (fun y => (q y : ℂ)) v) := by
  simp only [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,
    smul_eq_mul,← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I]
  congr 2
  push_cast
  ring

lemma periodization_three_modes {q : ℝ → ℝ} (hq : Continuous q) {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ y, |q y| ≤ C/(1+y^2)) (a : ℂ)
    (hmom : ∀ n : ℤ, 𝓕⁻ (fun y => (q y : ℂ)) (n:ℝ) =
      if n = 0 then 1 else if n = 1 then a else if n = -1 then starRingEnd ℂ a else 0)
    (x : ℝ) :
    ∑' n : ℤ, (q (x+n) : ℂ) = 1 + 2*((a * fourier (-1) (x : UnitAddCircle)).re : ℂ) := by
  have hF (n : ℤ) : 𝓕 (fun y => (q y : ℂ)) (n:ℝ) =
      if n = 0 then 1 else if n = 1 then starRingEnd ℂ a else if n = -1 then a else 0 := by
    have hh := hmom (-n)
    simp only [Int.cast_neg,Real.fourierInv_eq_fourier_neg,neg_neg] at hh
    rw [hh]
    by_cases h0 : n = 0
    · simp [h0]
    by_cases h1 : n = 1
    · simp [h1]
    by_cases hn1 : n = -1
    · simp [hn1]
    have hh1 : -n ≠ 1 := by omega
    have hh2 : -n ≠ -1 := by omega
    simp [h0,h1,hn1,hh1,hh2]
  have hs : Summable (fun n : ℤ => 𝓕 (fun y => (q y : ℂ)) (n:ℝ)) := by
    apply summable_of_ne_finset_zero (s := {-1,0,1})
    intro n hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    simp [hF,hn.1,hn.2.1,hn.2.2]
  have hh := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (Complex.continuous_ofReal.comp hq) (b := 2) (by norm_num)
    (quadratic_norm_isBigO hC (fun y => by
      simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using hbnd y)) hs x
  simp only [Function.comp_def] at hh
  erw [hh]
  rw [tsum_eq_sum (s := {-1,0,1}) (fun n hn => by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    simp [hF,hn.1,hn.2.1,hn.2.2])]
  simp only [Finset.sum_insert,Finset.sum_singleton,show (-1 : ℤ) ∉ ({0,1} : Finset ℤ) by decide,
    show (0 : ℤ) ∉ ({1} : Finset ℤ) by decide,not_false_eq_true,hF]
  norm_num only [fourier_zero,Int.reduceNeg,Int.reduceEq,ite_true,ite_false,one_mul,mul_one]
  rw [fourier_neg]
  have he : a * starRingEnd ℂ (fourier 1 (x : UnitAddCircle)) +
      starRingEnd ℂ a * fourier 1 (x : UnitAddCircle) =
      2*((a * starRingEnd ℂ (fourier 1 (x : UnitAddCircle))).re : ℂ) := by
    simpa only [map_mul,starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] using
      Complex.add_conj (a * starRingEnd ℂ (fourier 1 (x : UnitAddCircle)))
  linear_combination he

/-- A compact Fourier bandwidth supplies a shared finite series near any nonzero scale. -/
lemma periodization_scaled_finite {q : ℝ → ℝ} (hq : Continuous q)
    {C : ℝ} (hC : 0 ≤ C) (hbnd : ∀ y, |q y| ≤ C/(1+y^2))
    {D ε : ℝ} (hε : 0 < ε) (hF : ∀ v, D < |v| → 𝓕 (fun y => (q y : ℂ)) v = 0)
    {N : ℕ} (hN : D < N*ε) {s : ℝ} (hs : ε ≤ |s|) (x : ℝ) :
    ∑' n : ℤ, (scaledDensity q s (x+n) : ℂ) =
      ∑ n ∈ Finset.Icc (-(N:ℤ)) N,
        𝓕 (fun y => (q y : ℂ)) ((n:ℝ)*s)*fourier n (x : UnitAddCircle) := by
  have hs0 : s ≠ 0 := by intro hh; simp [hh] at hs; linarith
  obtain ⟨C',hC',hbound⟩ := scaledDensity_quadratic_bound hC hs0 hbnd
  have hcont : Continuous (scaledDensity q s) :=
    continuous_const.mul (hq.comp (continuous_id.div_const _))
  have hband (n : ℤ) (hn : n ∉ Finset.Icc (-(N:ℤ)) N) :
      𝓕 (fun y => (q y : ℂ)) ((n:ℝ)*s) = 0 := by
    apply hF
    have hn' : (N : ℝ) < |(n:ℝ)| := by
      by_contra! hab
      have hle := abs_le.mp hab
      apply hn
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1,by exact_mod_cast hle.2⟩
    rw [abs_mul]
    exact hN.trans_le (mul_le_mul (le_of_lt hn') hs hε.le (abs_nonneg _))
  have hsumm : Summable (fun n : ℤ => 𝓕 (fun y => (scaledDensity q s y : ℂ)) (n:ℝ)) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (-(N:ℤ)) N)
    intro n hn
    rw [fourier_scaledDensity hs0]
    exact hband n hn
  have he := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (Complex.continuous_ofReal.comp hcont) (b := 2) (by norm_num)
    (quadratic_norm_isBigO hC' (fun y => by
      simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using hbound y)) hsumm x
  simp only [Function.comp_def] at he
  erw [he]
  simp_rw [fourier_scaledDensity hs0]
  exact tsum_eq_sum (fun n hn => by rw [hband n hn,zero_mul])

lemma periodization_scaled_tendstoUniformly {q : ℝ → ℝ} (hq : Continuous q)
    (hqi : Integrable q) {C : ℝ} (hC : 0 ≤ C) (hbnd : ∀ y, |q y| ≤ C/(1+y^2))
    {D : ℝ} (hF : ∀ v, D < |v| → 𝓕 (fun y => (q y : ℂ)) v = 0)
    {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    TendstoUniformly (fun s x => ∑' n : ℤ, (scaledDensity q s (x+n) : ℂ))
      (fun x => ∑' n : ℤ, (scaledDensity q s₀ (x+n) : ℂ)) (𝓝 s₀) := by
  let ε := |s₀|/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (D/ε)
  have hN' : D < (N:ℝ)*ε := (div_lt_iff₀ hε).mp hN
  let S := Finset.Icc (-(N:ℤ)) N
  let F : ℝ → ℂ := 𝓕 (fun y => (q y : ℂ))
  have hFc : Continuous F := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hqi.ofReal
  let G : ℝ → UnitAddCircle → ℂ := fun s x => ∑ n ∈ S, F ((n:ℝ)*s)*fourier n x
  have hGc : Continuous ↿G := by
    change Continuous (fun p : ℝ × UnitAddCircle => ∑ n ∈ S, F ((n:ℝ)*p.1)*fourier n p.2)
    apply continuous_finsetSum _
    intro n _
    exact (hFc.comp (continuous_const.mul continuous_fst)).mul
      ((fourier n).continuous.comp continuous_snd)
  have hu := Continuous.tendstoUniformly G hGc s₀
  have hnear : ∀ᶠ s : ℝ in 𝓝 s₀, ε ≤ |s| := by
    have hh : ε < |s₀| := by dsimp [ε]; linarith [abs_pos.mpr hs₀]
    exact ((continuous_abs.tendsto s₀).eventually (eventually_gt_nhds hh)).mono
      (fun _ h => h.le)
  have hs₀' : ε ≤ |s₀| := by dsimp [ε]; linarith [abs_nonneg s₀]
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformly_iff.mp hu δ hδ,hnear] with s hs hs'
  intro x
  rw [periodization_scaled_finite hq hC hbnd hε hF hN' hs' x,
    periodization_scaled_finite hq hC hbnd hε hF hN' hs₀' x]
  exact hs (x : UnitAddCircle)

lemma fourierInv_real_zero (q : ℝ → ℝ) :
    𝓕⁻ (fun y => (q y : ℂ)) 0 = ((∫ y, q y : ℝ) : ℂ) := by
  simp only [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,
    neg_zero,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
  exact integral_ofReal

lemma fourierInv_real_int_moments {q : ℝ → ℝ} (hmass : (∫ y, q y) = 1) (a : ℂ)
    (hpos : ∀ ℓ : ℕ, 1 ≤ ℓ → 𝓕⁻ (fun y => (q y : ℂ)) (ℓ:ℝ) = if ℓ = 1 then a else 0)
    (n : ℤ) :
    𝓕⁻ (fun y => (q y : ℂ)) (n:ℝ) =
      if n = 0 then 1 else if n = 1 then a else if n = -1 then starRingEnd ℂ a else 0 := by
  by_cases h0 : n = 0
  · rw [h0,Int.cast_zero,if_pos rfl,fourierInv_real_zero,hmass,Complex.ofReal_one]
  rcases lt_or_gt_of_ne h0 with hn | hn
  · have hneg : 0 ≤ -n := by omega
    let k := (-n).toNat
    have hk : (k : ℤ) = -n := Int.toNat_of_nonneg hneg
    have hkpos : 1 ≤ k := by omega
    have hnk : n = -(k : ℤ) := by omega
    rw [hnk,Int.cast_neg,Int.cast_natCast,fourierInv_real_neg,hpos k hkpos]
    by_cases hk1 : k = 1
    · simp [hk1]
    · have hk0 : k ≠ 0 := by omega
      have hn1 : -(k:ℤ) ≠ 1 := by omega
      have hnm1 : -(k:ℤ) ≠ -1 := by omega
      simp [hk1,hk0,hn1,hnm1]
  · lift n to ℕ using hn.le with k hk
    have hkpos : 1 ≤ k := by omega
    rw [Int.cast_natCast,hpos k hkpos]
    by_cases hk1 : k = 1
    · simp [hk1]
    · have hk0 : k ≠ 0 := by omega
      have hkn1 : (k:ℤ) ≠ -1 := by omega
      simp [hk1,hk0,hkn1]

end ThreeTorus

namespace ThreeTorus

lemma signalJitter_fourierInv_support {α B c D : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hc : 0 < c) (hαD : α ≤ D) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hcomp : HasCompactSupport d)
    (hr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hs : Function.support d ⊆ Icc (-D) D) (P : ℕ) [NeZero P] {v : ℝ}
    (hv : c*B*D < |v|) :
    𝓕⁻ (fun y => (signalJitter α γ d P B c y : ℂ)) v = 0 := by
  rw [signalJitter_fourierInv hα hB hc γ hd hcomp]
  have hdiv : D < |v/(c*B)| := by
    rw [abs_div,abs_of_pos (mul_pos hc hB),lt_div_iff₀ (mul_pos hc hB)]
    nlinarith
  apply Finset.sum_eq_zero
  intro h _
  rw [fourierInv_signalJoint hα γ hd hcomp hr]
  have hbase : 𝓕⁻ (fun y => (signalBaseline α y : ℂ)) (v/(c*B)) = 0 := by
    rw [Real.fourierInv_eq_fourier_neg]
    exact signalBaseline_fourier_support hα (by simpa only [abs_neg] using hαD.trans hdiv.le)
  have hd0 : d (v/(c*B)) = 0 := by
    apply Function.notMem_support.mp
    intro hn
    have hh := hs hn
    exact (not_le_of_gt hdiv) (abs_le.mpr ⟨hh.1,hh.2⟩)
  rw [hbase,hd0,mul_zero,add_zero,mul_zero,mul_zero]

lemma signalJitter_scale_cancel {α γ : ℝ} (d : ℝ → ℂ) (P : ℕ) [NeZero P]
    (B : ℝ) {c : ℝ} (hc : 0 < c) (m y : ℝ) :
    scaledDensity (signalJitter α γ d P B c) (m*c) y =
      scaledDensity (signalJitter α γ d P B 1) m y := by
  simp only [scaledDensity,signalJitter,abs_mul,abs_of_pos hc,mul_inv_rev,one_mul]
  by_cases hm : m = 0
  · simp [hm]
  have he : c*(y/(m*c)) = y/m := by field_simp
  rw [he]
  field_simp

lemma signalJitter_periodic_ideal {α B c b D : ℝ}
    (hα : 0 < α) (hαb : α < b) (hB : 0 < B) (hc : 0 < c) (hb : 0 < b)
    {L : ℕ} (hL : D/b < L) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hcomp : HasCompactSupport d)
    (hr : ∀ v, d (-v) = starRingEnd ℂ (d v)) (h0 : d 0 = 0)
    (hs : Function.support d ⊆ Icc (-D) D) (m : ℤ) (hm : b ≤ |(m:ℝ)/B|)
    (hbound : ∀ h R, signalBaseline α R/(2*signalPrimeProduct L) ≤
        signalJoint α γ d (signalPrimeProduct L) h R ∧
      signalJoint α γ d (signalPrimeProduct L) h R ≤
        3*signalBaseline α R/(2*signalPrimeProduct L)) (y : ℝ) :
    ∑' k : ℤ, (scaledDensity (signalJitter α γ d (signalPrimeProduct L) B c)
      ((m:ℝ)*c) (y+k) : ℂ) =
      1 + 2*((((if IsUnit (m : ZMod (signalPrimeProduct L)) then (γ:ℂ)*d ((m:ℝ)/B) else 0) *
        fourier (-1) (y : UnitAddCircle)).re) : ℂ) := by
  have hm0 : (m:ℝ) ≠ 0 := by intro hh; rw [hh,zero_div,abs_zero] at hm; linarith
  have hmc : (m:ℝ)*c ≠ 0 := mul_ne_zero hm0 hc.ne'
  obtain ⟨a,A,_ha,hA,hbnd⟩ := signalJitter_quadratic_tails hα hB hc
    (signalPrimeProduct L) hbound
  have hqb : ∀ y, |signalJitter α γ d (signalPrimeProduct L) B c y| ≤ A/(1+y^2) := by
    intro y
    rw [abs_of_pos (signalJitter_pos hα hB hc _ hbound y)]
    exact (hbnd y).2
  obtain ⟨C,hC,hCb⟩ := scaledDensity_quadratic_bound hA.le hmc hqb
  have hcq : Continuous (scaledDensity (signalJitter α γ d (signalPrimeProduct L) B c)
      ((m:ℝ)*c)) := continuous_const.mul
    ((signalJitter_smooth hα γ hd hcomp _ B c).continuous.comp (continuous_id.div_const _))
  apply periodization_three_modes hcq hC hCb
  apply fourierInv_real_int_moments
  · rw [integral_scaledDensity hmc,integral_signalJitter hα hB hc γ hd hcomp hr h0]
  · intro ℓ hℓ
    erw [fourierInv_scaledDensity hmc]
    have he : (ℓ:ℝ)*((m:ℝ)*c) = (ℓ:ℝ)*(m:ℝ)*c := by ring
    rw [he,signalJitter_sieved_moments hα hαb hB hc hb hL γ hd hcomp hr hs m hm ℓ hℓ]
    split_ifs <;> simp_all

end ThreeTorus

namespace ThreeTorus

/-- The finite-c approximation is uniform on every fixed old speed range.
The exact ideal law is independent of c after scaling, as required in section 3. -/
lemma periodization_scaled_uniform_perturbation {q : ℝ → ℝ} (hq : Continuous q)
    (hqi : Integrable q) {C : ℝ} (hC : 0 ≤ C) (hbnd : ∀ y, |q y| ≤ C/(1+y^2))
    {D : ℝ} (hF : ∀ v, D < |v| → 𝓕 (fun y => (q y : ℂ)) v = 0)
    {s₀ : ℝ} (hs₀ : s₀ ≠ 0) (V : ℝ) :
    ∀ ε > 0, ∀ᶠ c : ℝ in atTop, ∀ v : ℝ, |v| ≤ V → ∀ y : ℝ,
      dist (∑' n : ℤ, (scaledDensity q (s₀*(1+v/c)) (y+n) : ℂ))
        (∑' n : ℤ, (scaledDensity q s₀ (y+n) : ℂ)) < ε := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendstoUniformly_iff.mp
      (periodization_scaled_tendstoUniformly hq hqi hC hbnd hF hs₀) ε hε)
  filter_upwards [eventually_gt_atTop (|s₀| * |V|/δ+1)] with c hc
  intro v hv y
  have hc0 : 0 < c := lt_trans (by positivity) hc
  have hv' : |v| ≤ |V| := hv.trans (le_abs_self V)
  have hnear : dist (s₀*(1+v/c)) s₀ < δ := by
    rw [Real.dist_eq,show s₀*(1+v/c)-s₀ = s₀*v/c by ring,
      abs_div,abs_mul,abs_of_pos hc0]
    apply (div_lt_iff₀ hc0).mpr
    have hh : |s₀| * |V| < δ*c := by
      have h := (div_lt_iff₀ hδ).mp (lt_trans (lt_add_one _) hc)
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv' (abs_nonneg _)) hh
  simpa only [dist_comm] using hd hnear y

end ThreeTorus

namespace ThreeTorus

/-- The actual finite-c signal law, uniform in the bounded old speed and in
all phases. The modulus and strength are the exact fixed ones of the manuscript. -/
lemma signalJitter_periodic_approximation {α B b D : ℝ}
    (hα : 0 < α) (hαb : α < b) (hαD : α ≤ D) (hB : 0 < B) (hb : 0 < b)
    {L : ℕ} (hL : D/b < L) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hcomp : HasCompactSupport d)
    (hr : ∀ v, d (-v) = starRingEnd ℂ (d v)) (h0 : d 0 = 0)
    (hs : Function.support d ⊆ Icc (-D) D) (m : ℤ) (hm : b ≤ |(m:ℝ)/B|)
    (hbound : ∀ h R, signalBaseline α R/(2*signalPrimeProduct L) ≤
        signalJoint α γ d (signalPrimeProduct L) h R ∧
      signalJoint α γ d (signalPrimeProduct L) h R ≤
        3*signalBaseline α R/(2*signalPrimeProduct L)) (V : ℝ) :
    ∀ ε > 0, ∀ᶠ c : ℝ in atTop, ∀ v : ℝ, |v| ≤ V → ∀ y : ℝ,
      dist (∑' k : ℤ, (scaledDensity (signalJitter α γ d (signalPrimeProduct L) B c)
        ((m:ℝ)*(c+v)) (y+k) : ℂ))
      (1 + 2*((((if IsUnit (m : ZMod (signalPrimeProduct L)) then (γ:ℂ)*d ((m:ℝ)/B) else 0) *
        fourier (-1) (y : UnitAddCircle)).re) : ℂ)) < ε := by
  have hm0 : (m:ℝ) ≠ 0 := by intro hh; rw [hh,zero_div,abs_zero] at hm; linarith
  obtain ⟨a,A,_ha,hA,hbnd⟩ := signalJitter_quadratic_tails hα hB zero_lt_one
    (signalPrimeProduct L) hbound
  have hqb : ∀ y, |signalJitter α γ d (signalPrimeProduct L) B 1 y| ≤ A/(1+y^2) := by
    intro y
    rw [abs_of_pos (signalJitter_pos hα hB zero_lt_one _ hbound y)]
    exact (hbnd y).2
  have hF : ∀ v, B*D < |v| →
      𝓕 (fun y => (signalJitter α γ d (signalPrimeProduct L) B 1 y : ℂ)) v = 0 := by
    intro v hv
    have hh := signalJitter_fourierInv_support hα hB zero_lt_one hαD γ hd hcomp hr hs
      (signalPrimeProduct L) (v := -v) (by simpa only [one_mul,abs_neg] using hv)
    simpa only [Real.fourierInv_eq_fourier_neg,neg_neg] using hh
  intro ε hε
  have he := periodization_scaled_uniform_perturbation
    (signalJitter_smooth hα γ hd hcomp _ B 1).continuous
    (signalJitter_integrable hα hB zero_lt_one γ hd hcomp _)
    hA.le hqb hF hm0 V ε hε
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with c hc hc0
  intro v hv y
  have hscale : (m:ℝ)*(c+v) = ((m:ℝ)*(1+v/c))*c := by field_simp
  simp_rw [hscale,signalJitter_scale_cancel d (signalPrimeProduct L) B hc0]
  have hideal := signalJitter_periodic_ideal hα hαb hB zero_lt_one hb hL γ hd hcomp hr h0 hs
    m hm hbound y
  simp only [mul_one] at hideal
  rw [← hideal]
  exact hc v hv y

end ThreeTorus

end

end

end

end

end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.Twists ===
section

namespace OAI

/-! Product torus, exact angular packets, all integer twist iterates, and measure-preserving passage charts. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace ThreeTorus
public abbrev TripleTorus := UnitAddCircle × UnitAddCircle × UnitAddCircle
public abbrev slowVolume : Measure (UnitAddCircle × UnitAddCircle) :=
  AddCircle.haarAddCircle.prod AddCircle.haarAddCircle
public abbrev tripleVolume : Measure TripleTorus := AddCircle.haarAddCircle.prod slowVolume

/-- The actual angular packet, in the volume preserving coordinates of section 2. -/
public def packet (m : ℤ) (A : UnitAddCircle × UnitAddCircle → ℂ) (x : TripleTorus) : ℂ :=
  A x.2 * fourier m x.1

/-- All integer powers of an intermediate twist in its coordinates. -/
public def twistIter (φ : UnitAddCircle → UnitAddCircle) (n : ℤ) (x : TripleTorus) : TripleTorus :=
  (x.1+n • φ x.2.1,x.2)

lemma twistIter_add (φ : UnitAddCircle → UnitAddCircle) (n k : ℤ) (x : TripleTorus) :
    twistIter φ (n+k) x = twistIter φ n (twistIter φ k x) := by
  dsimp [twistIter]
  simp only [add_zsmul]
  congr 1
  abel

lemma fourier_zsmul (m n : ℤ) (x : UnitAddCircle) :
    fourier m (n • x) = fourier n (m • x) := by
  simp only [fourier_apply,smul_smul,mul_comm]

lemma packet_twistIter (φ : UnitAddCircle → UnitAddCircle) (n m : ℤ)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (x : TripleTorus) :
    packet m A (twistIter φ n x) = fourier n (m • φ x.2.1) * packet m A x := by
  change A x.2 * fourier m (x.1+n • φ x.2.1) =
    fourier n (m • φ x.2.1)*(A x.2*fourier m x.1)
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,smul_smul]
  rw [mul_comm n m]
  ring

lemma continuous_packet {m : ℤ} {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : Continuous A) : Continuous (packet m A) :=
  (hA.comp continuous_snd).mul ((fourier m).continuous.comp continuous_fst)

lemma integral_fourier_pair (m k : ℤ) :
    (∫ θ : UnitAddCircle, starRingEnd ℂ (fourier m θ)*fourier k θ
      ∂AddCircle.haarAddCircle) = if m = k then 1 else 0 := by
  have hh := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ)))) m k
  rw [ContinuousMap.inner_toLp] at hh
  simpa only [RCLike.inner_apply,mul_comm] using hh

/-- Exact packet orthogonality, before stationary phase or any passage limit. -/
lemma integral_packet_pair {A B : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : Continuous A) (hB : Continuous B) (m k : ℤ) :
    (∫ x : TripleTorus, starRingEnd ℂ (packet m A x)*packet k B x ∂tripleVolume) =
      if m = k then ∫ ua, starRingEnd ℂ (A ua)*B ua ∂slowVolume else 0 := by
  have hi : Integrable (fun x : TripleTorus =>
      starRingEnd ℂ (packet m A x)*packet k B x) tripleVolume :=
    ((Complex.continuous_conj.comp (continuous_packet hA)).mul
      (continuous_packet hB)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hi]
  have he (ua : UnitAddCircle × UnitAddCircle) :
      (∫ θ : UnitAddCircle, starRingEnd ℂ (packet m A (θ,ua))*packet k B (θ,ua)
        ∂AddCircle.haarAddCircle) =
      (starRingEnd ℂ (A ua)*B ua)*(if m = k then 1 else 0) := by
    simp only [packet,map_mul]
    have hr (θ : UnitAddCircle) :
        starRingEnd ℂ (A ua)*starRingEnd ℂ (fourier m θ)*(B ua*fourier k θ) =
        (starRingEnd ℂ (A ua)*B ua)*(starRingEnd ℂ (fourier m θ)*fourier k θ) := by ring
    simp_rw [hr]
    rw [integral_const_mul,integral_fourier_pair]
  simp_rw [he]
  split_ifs <;> simp

lemma normSq_complex (z : ℂ) : starRingEnd ℂ z*z = (‖z‖^2 : ℝ) := by
  simp only [Complex.conj_mul',Complex.ofReal_pow]

/-- Exact correlation formula for a packet under every positive or negative power. -/
lemma packet_correlation {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : Continuous A) {φ : UnitAddCircle → UnitAddCircle} (hφ : Continuous φ)
    (m n : ℤ) :
    (∫ x : TripleTorus, starRingEnd ℂ (packet m A x)*
      packet m A (twistIter φ n x) ∂tripleVolume) =
    ∫ ua : UnitAddCircle × UnitAddCircle,
      fourier n (m • φ ua.1)*(‖A ua‖^2 : ℝ) ∂slowVolume := by
  let B : UnitAddCircle × UnitAddCircle → ℂ :=
    fun ua => fourier n (m • φ ua.1)*A ua
  have hB : Continuous B := ((fourier n).continuous.comp
    ((hφ.comp continuous_fst).const_smul m)).mul hA
  have he : ∀ x, packet m A (twistIter φ n x) = packet m B x := by
    intro x
    rw [packet_twistIter]
    dsimp [packet,B]
    ring
  simp_rw [he]
  rw [integral_packet_pair hA hB,if_pos rfl]
  apply integral_congr_ae
  filter_upwards [] with ua
  dsimp only [B]
  rw [show starRingEnd ℂ (A ua)*(fourier n (m • φ ua.1)*A ua) =
    fourier n (m • φ ua.1)*(starRingEnd ℂ (A ua)*A ua) by ring,normSq_complex]

/-- Packet spectral measure is the precise pushforward stated in (2.3). -/
public def packetSpectralMeasure (φ : UnitAddCircle → UnitAddCircle) (m : ℤ)
    (A : UnitAddCircle × UnitAddCircle → ℂ) : Measure UnitAddCircle :=
  Measure.map (fun ua : UnitAddCircle × UnitAddCircle => m • φ ua.1)
    (slowVolume.withDensity (fun ua => ENNReal.ofReal (‖A ua‖^2)))

lemma packet_spectral_moment {φ : UnitAddCircle → UnitAddCircle} (hφ : Continuous φ)
    {A : UnitAddCircle × UnitAddCircle → ℂ} (hA : Continuous A) (m n : ℤ) :
    (∫ z, fourier n z ∂packetSpectralMeasure φ m A) =
      ∫ x : TripleTorus, starRingEnd ℂ (packet m A x)*
        packet m A (twistIter φ n x) ∂tripleVolume := by
  rw [packet_correlation hA hφ]
  unfold packetSpectralMeasure
  erw [integral_map ((hφ.measurable.comp measurable_fst).const_smul m).aemeasurable
    (fourier n).continuous.aestronglyMeasurable]
  erw [integral_withDensity_eq_integral_toReal_smul
    (hA.norm.pow 2).measurable.ennreal_ofReal (by filter_upwards [] with ua; finiteness)]
  apply integral_congr_ae
  filter_upwards [] with ua
  simp only [Pi.pow_apply,Function.comp_apply,Pi.smul_apply]
  rw [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,mul_comm]

lemma continuous_fourier_parseval {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    ∑' j : ℤ, ‖fourierCoeff f j‖^2 =
      ∫ θ : UnitAddCircle, ‖f θ‖^2 ∂AddCircle.haarAddCircle := by
  let F : C(UnitAddCircle,ℂ) := ⟨f,hf⟩
  have hh := tsum_sq_fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F)
  simp_rw [fourierCoeff_toLp] at hh
  erw [hh]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) AddCircle.haarAddCircle F] with θ hθ
  rw [hθ]
  rfl

/-- Exact Parseval identity for arbitrary finite smooth coefficient cutoffs. -/
lemma Fourier_cutoff_error {f : UnitAddCircle → ℂ} (hf : Continuous f)
    (S : Finset ℤ) (χ : ℤ → ℂ) :
    (∫ θ : UnitAddCircle,
      ‖f θ-∑ j ∈ S, χ j*fourierCoeff f j*fourier j θ‖^2 ∂AddCircle.haarAddCircle) =
    ∑' j : ℤ, ‖(1-(if j ∈ S then χ j else 0))*fourierCoeff f j‖^2 := by
  classical
  let g : UnitAddCircle → ℂ := fun θ =>
    f θ-∑ j ∈ S, χ j*fourierCoeff f j*fourier j θ
  have hg : Continuous g := hf.sub (continuous_finsetSum _
    (fun j _hj => continuous_const.mul (fourier j).continuous))
  rw [← continuous_fourier_parseval hg]
  congr 1
  funext j
  congr 1
  have hcoeff : fourierCoeff g j =
      fourierCoeff f j - (if j ∈ S then χ j else 0)*fourierCoeff f j := by
    change (∫ θ : UnitAddCircle, fourier (-j) θ*(f θ-
      ∑ k ∈ S, χ k*fourierCoeff f k*fourier k θ) ∂AddCircle.haarAddCircle) =
      (∫ θ : UnitAddCircle, fourier (-j) θ*f θ ∂AddCircle.haarAddCircle) -
        (if j ∈ S then χ j else 0)*fourierCoeff f j
    simp only [mul_sub,Finset.mul_sum]
    have hif : Integrable (fun θ : UnitAddCircle => fourier (-j) θ*f θ)
        AddCircle.haarAddCircle :=
      ((fourier (-j)).continuous.mul hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have his : Integrable (fun θ : UnitAddCircle => ∑ k ∈ S,
        fourier (-j) θ*(χ k*fourierCoeff f k*fourier k θ)) AddCircle.haarAddCircle :=
      (continuous_finsetSum _ (fun k _ => (fourier (-j)).continuous.mul
        (continuous_const.mul (fourier k).continuous))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hif his]
    rw [integral_finsetSum]
    · congr 1
      have he (k : ℤ) :
          (∫ θ : UnitAddCircle, fourier (-j) θ*(χ k*fourierCoeff f k*fourier k θ)
            ∂AddCircle.haarAddCircle) = (χ k*fourierCoeff f k)*(if j = k then 1 else 0) := by
        simp_rw [show ∀ θ : UnitAddCircle,
          fourier (-j) θ*(χ k*fourierCoeff f k*fourier k θ) =
          (χ k*fourierCoeff f k)*(starRingEnd ℂ (fourier j θ)*fourier k θ) by
            intro θ; rw [fourier_neg]; ring]
        rw [integral_const_mul,integral_fourier_pair]
      simp_rw [he]
      by_cases hj : j ∈ S
      · rw [if_pos hj,Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · exact fun hh => (hh hj).elim
      · rw [if_neg hj,zero_mul]
        apply Finset.sum_eq_zero
        intro k hk
        have hh : j ≠ k := by intro he; subst k; exact hj hk
        simp [hh]
    · intro k _
      exact ((fourier (-j)).continuous.mul (continuous_const.mul
        (fourier k).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  rw [hcoeff]
  ring_nf

/-- The exact cutoff energy is bounded by coefficient-mass error; the model
mass need not be a Fourier coefficient of any function. -/
lemma cutoff_normSq_le_mass_error {c : ℂ} {χ w : ℝ}
    (hχ : 0 ≤ χ ∧ χ ≤ 1) (hw : w ≠ 0 → χ = 1) :
    ‖(1-(χ:ℂ))*c‖^2 ≤ |‖c‖^2-w| := by
  by_cases hc : χ = 1
  · simp only [hc,Complex.ofReal_one,sub_self,zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact abs_nonneg _
  have hw0 : w = 0 := by_contra fun hh => hc (hw hh)
  have hnorm : ‖(1-(χ:ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    linarith [hχ.1,hχ.2]
  rw [hw0,sub_zero,abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
  have hs : ‖(1-(χ:ℂ))‖^2 ≤ 1 := by nlinarith [norm_nonneg (1-(χ:ℂ))]
  nlinarith [sq_nonneg ‖c‖]

lemma Fourier_cutoff_le_mass_error {f : UnitAddCircle → ℂ} (hf : Continuous f)
    (S : Finset ℤ) (χ W : ℤ → ℝ) (hχ : ∀ j, 0 ≤ χ j ∧ χ j ≤ 1)
    (hW : ∀ j, W j ≠ 0 → j ∈ S ∧ χ j = 1)
    (hE : Summable (fun j => |‖fourierCoeff f j‖^2-W j|)) :
    (∫ θ : UnitAddCircle,
      ‖f θ-∑ j ∈ S, (χ j:ℂ)*fourierCoeff f j*fourier j θ‖^2
        ∂AddCircle.haarAddCircle) ≤ ∑' j : ℤ, |‖fourierCoeff f j‖^2-W j| := by
  classical
  rw [Fourier_cutoff_error hf]
  have hb (j : ℤ) :
      ‖(1-(if j ∈ S then (χ j:ℂ) else 0))*fourierCoeff f j‖^2 ≤
        |‖fourierCoeff f j‖^2-W j| := by
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      exact cutoff_normSq_le_mass_error (hχ j) (fun hw => (hW j hw).2)
    · rw [if_neg hj]
      have hw : W j = 0 := by_contra fun hh => hj (hW j hh).1
      simp only [sub_zero,one_mul,hw]
      exact le_abs_self _
  exact Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb hE) hE

/-- Tonelli in real form for a summable nonnegative array. -/
lemma integrable_nonneg_tsum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {E : ι → Ω → ℝ} (hE : ∀ j, Integrable (E j) μ)
    (h0 : ∀ j a, 0 ≤ E j a) (hp : ∀ᵐ a ∂μ, Summable (fun j => E j a))
    (hs : Summable (fun j => ∫ a, E j a ∂μ)) :
    Integrable (fun a => ∑' j, E j a) μ := by
  refine ⟨(AEMeasurable.tsum (fun j => (hE j).aemeasurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun a => tsum_nonneg (fun j => h0 j a)))]
  calc
    (∫⁻ a, ENNReal.ofReal (∑' j, E j a) ∂μ) =
        ∫⁻ a, ∑' j, ENNReal.ofReal (E j a) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hp] with a ha
      exact ENNReal.ofReal_tsum_of_nonneg (fun j => h0 j a) ha
    _ = ∑' j, ∫⁻ a, ENNReal.ofReal (E j a) ∂μ :=
      lintegral_tsum (fun j => (hE j).aemeasurable.ennreal_ofReal)
    _ = ∑' j, ENNReal.ofReal (∫ a, E j a ∂μ) := by
      congr 1; funext j
      exact (ofReal_integral_eq_lintegral_ofReal (hE j)
        (Filter.Eventually.of_forall (h0 j))).symm
    _ = ENNReal.ofReal (∑' j, ∫ a, E j a ∂μ) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (h0 j)) hs).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Integrating the genuine Fourier reconstruction error preserves the summed
stationary mass bound from (2.14), with no assertion of an L² leading phase. -/
lemma integrated_Fourier_cutoff_le_mass_error {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → UnitAddCircle → ℂ} (hf : ∀ a, Continuous (f a))
    (S : Finset ℤ) (χ W : ℤ → Ω → ℝ)
    (hχ : ∀ j a, 0 ≤ χ j a ∧ χ j a ≤ 1)
    (hW : ∀ j a, W j a ≠ 0 → j ∈ S ∧ χ j a = 1)
    (hE : ∀ j, Integrable (fun a => |‖fourierCoeff (f a) j‖^2-W j a|) μ)
    (hp : ∀ᵐ a ∂μ, Summable (fun j => |‖fourierCoeff (f a) j‖^2-W j a|))
    (hs : Summable (fun j => ∫ a, |‖fourierCoeff (f a) j‖^2-W j a| ∂μ)) :
    (∫ a, ∫ θ : UnitAddCircle,
      ‖f a θ-∑ j ∈ S, (χ j a:ℂ)*fourierCoeff (f a) j*fourier j θ‖^2
        ∂AddCircle.haarAddCircle ∂μ) ≤
      ∑' j : ℤ, ∫ a, |‖fourierCoeff (f a) j‖^2-W j a| ∂μ := by
  have hsum := integrable_nonneg_tsum hE (fun _ _ => abs_nonneg _) hp hs
  have hs' : Summable (fun j => ∫ a, ‖|‖fourierCoeff (f a) j‖^2-W j a|‖ ∂μ) := by
    simpa only [Real.norm_eq_abs,abs_abs] using hs
  rw [integral_tsum_of_summable_integral_norm hE hs']
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _))) hsum
  filter_upwards [hp] with a ha
  exact Fourier_cutoff_le_mass_error (hf a) S (fun j => χ j a) (fun j => W j a)
    (fun j => hχ j a) (fun j => hW j a) ha

end ThreeTorus

namespace ThreeTorus
public def circleCycle : TripleTorus ≃ TripleTorus where
  toFun x := (x.2.1,x.2.2,x.1)
  invFun x := (x.2.2,x.1,x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

public def circleThetaShear (H : UnitAddCircle → UnitAddCircle) : TripleTorus ≃ TripleTorus where
  toFun x := (x.1+H x.2.1,x.2)
  invFun x := (x.1-H x.2.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

public def passageChart (H : UnitAddCircle → UnitAddCircle) : TripleTorus ≃ TripleTorus :=
  (circleThetaShear (fun u => -H u)).trans circleCycle

public def passageTwist (σ : UnitAddCircle → UnitAddCircle) : TripleTorus ≃ TripleTorus :=
  circleThetaShear σ

public def passageMap (H σ : UnitAddCircle → UnitAddCircle) : TripleTorus ≃ TripleTorus where
  toFun x := (x.1+H (x.2.1+σ x.2.2)-H x.2.1, x.2.1+σ x.2.2, x.2.2)
  invFun x := (x.1-H x.2.1+H (x.2.1-σ x.2.2), x.2.1-σ x.2.2, x.2.2)
  left_inv x := by
    simp only [add_sub_cancel_right]
    ext <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  right_inv x := by
    simp only [sub_add_cancel]
    ext <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

lemma passage_conjugacy (H σ : UnitAddCircle → UnitAddCircle) (x : TripleTorus) :
    passageChart H (passageMap H σ ((passageChart H).symm x)) = passageTwist σ x := by
  simp only [passageChart, passageMap, passageTwist, circleThetaShear, circleCycle,
    Equiv.trans_apply, Equiv.symm_trans_apply]
  ext <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

lemma measurePreserving_circleCycle :
    MeasurePreserving circleCycle tripleVolume tripleVolume := by
  exact (measurePreserving_prodAssoc AddCircle.haarAddCircle AddCircle.haarAddCircle
    AddCircle.haarAddCircle).comp Measure.measurePreserving_swap

lemma measurePreserving_fiberTranslate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {g : Ω → UnitAddCircle} (hg : Measurable g) :
    MeasurePreserving (fun p : Ω × UnitAddCircle => (p.1,p.2+g p.1))
      (μ.prod AddCircle.haarAddCircle) (μ.prod AddCircle.haarAddCircle) := by
  exact (MeasurePreserving.id μ).skew_product (measurable_snd.add (hg.comp measurable_fst))
    (Filter.Eventually.of_forall (fun x => (measurePreserving_add_right AddCircle.haarAddCircle (g x)).map_eq))

lemma measurePreserving_circleThetaShear {H : UnitAddCircle → UnitAddCircle} (hH : Measurable H) :
    MeasurePreserving (circleThetaShear H) tripleVolume tripleVolume := by
  exact Measure.measurePreserving_swap.comp
    ((measurePreserving_fiberTranslate (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
      (hH.comp measurable_fst)).comp Measure.measurePreserving_swap)

lemma measurePreserving_passageChart {H : UnitAddCircle → UnitAddCircle} (hH : Measurable H) :
    MeasurePreserving (passageChart H) tripleVolume tripleVolume :=
  measurePreserving_circleCycle.comp (measurePreserving_circleThetaShear hH.neg)

lemma passageChart_inverse_measurable {H : UnitAddCircle → UnitAddCircle} (hH : Measurable H) :
    Measurable (passageChart H).symm := by
  change Measurable (fun x : TripleTorus => (x.2.2-(-H x.1),x.1,x.2.1))
  exact (measurable_snd.snd.sub (hH.comp measurable_fst).neg).prodMk
    (measurable_fst.prodMk measurable_snd.fst)

lemma measurePreserving_passageChart_inverse {H : UnitAddCircle → UnitAddCircle} (hH : Measurable H) :
    MeasurePreserving (passageChart H).symm tripleVolume tripleVolume := by
  let e : TripleTorus ≃ᵐ TripleTorus :=
    { toEquiv := passageChart H
      measurable_toFun := (measurePreserving_passageChart hH).measurable
      measurable_invFun := passageChart_inverse_measurable hH }
  exact MeasurePreserving.symm e (measurePreserving_passageChart hH)

lemma passage_as_conjugate (H σ : UnitAddCircle → UnitAddCircle) :
    (passageMap H σ : TripleTorus → TripleTorus) =
      (passageChart H).symm ∘ passageTwist σ ∘ passageChart H := by
  funext x
  have hh := passage_conjugacy H σ (passageChart H x)
  simpa only [Equiv.symm_apply_apply, Function.comp_apply] using
    congrArg (passageChart H).symm hh

lemma measurePreserving_passageMap {H σ : UnitAddCircle → UnitAddCircle}
    (hH : Measurable H) (hσ : Measurable σ) :
    MeasurePreserving (passageMap H σ) tripleVolume tripleVolume := by
  rw [passage_as_conjugate]
  exact (measurePreserving_passageChart_inverse hH).comp
    ((measurePreserving_circleThetaShear hσ).comp (measurePreserving_passageChart hH))

end ThreeTorus

end

end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.Geometry ===
section

namespace OAI

/-! Torus coordinate equivalence, smooth passage geometry, and all-jet passage convergence. -/

section

/-! Torus coordinate equivalence and retained passage geometry. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace ThreeTorus

end ThreeTorus

noncomputable section
open MeasureTheory Set
open scoped Topology
namespace ThreeTorus

public def torusTriple : Torus ≃ᵐ TripleTorus :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0).trans
    ((MeasurableEquiv.refl UnitAddCircle).prodCongr
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)))

lemma torusTriple_apply (x : Torus) : torusTriple x = (x 0,x 1,x 2) := rfl

lemma torusTriple_symm_apply (x : TripleTorus) : torusTriple.symm x = ![x.1,x.2.1,x.2.2] := by
  ext i
  fin_cases i <;> rfl

lemma measurePreserving_torusTriple : MeasurePreserving torusTriple μ tripleVolume := by
  exact ((MeasurePreserving.id AddCircle.haarAddCircle).prod
    (measurePreserving_piFinTwo (fun _ : Fin 2 => AddCircle.haarAddCircle))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => AddCircle.haarAddCircle) 0)

public def torusPassage (h s : UnitAddCircle → UnitAddCircle) : Equiv.Perm Torus :=
  (torusTriple.toEquiv.trans (passageMap h s)).trans torusTriple.symm.toEquiv

lemma torusPassage_apply (h s : UnitAddCircle → UnitAddCircle) (x : Torus) :
    torusPassage h s x = ![x 0+h (x 1+s (x 2))-h (x 1),x 1+s (x 2),x 2] := by
  rw [torusPassage,Equiv.trans_apply,Equiv.trans_apply]
  rw [show torusTriple.toEquiv x = (x 0,x 1,x 2) from rfl]
  exact torusTriple_symm_apply _

lemma torusPassage_symm_apply (h s : UnitAddCircle → UnitAddCircle) (x : Torus) :
    (torusPassage h s).symm x = ![x 0-h (x 1)+h (x 1-s (x 2)),x 1-s (x 2),x 2] := by
  change torusTriple.symm ((passageMap h s).symm (torusTriple x)) = _
  rw [torusTriple_apply,torusTriple_symm_apply]
  rfl

lemma measurePreserving_torusPassage {h s : UnitAddCircle → UnitAddCircle}
    (hh : Measurable h) (hs : Measurable s) : MeasurePreserving (torusPassage h s) μ μ := by
  exact (MeasurePreserving.symm torusTriple measurePreserving_torusTriple).comp
    ((measurePreserving_passageMap hh hs).comp measurePreserving_torusTriple)

public def passageLift (h s : ℝ → ℝ) (x : Cover) : Cover :=
  ![x 0+h (x 1+s (x 2))-h (x 1),x 1+s (x 2),x 2]

public def passageInverseLift (h s : ℝ → ℝ) (x : Cover) : Cover :=
  ![x 0-h (x 1)+h (x 1-s (x 2)),x 1-s (x 2),x 2]

lemma contDiff_passageLift {h s : ℝ → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (passageLift h s) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((contDiff_apply ℝ ℝ 0).add (hh.comp ((contDiff_apply ℝ ℝ 1).add (hs.comp (contDiff_apply ℝ ℝ 2))))).sub
      (hh.comp (contDiff_apply ℝ ℝ 1))
  · exact (contDiff_apply ℝ ℝ 1).add (hs.comp (contDiff_apply ℝ ℝ 2))
  · exact contDiff_apply ℝ ℝ 2

lemma contDiff_passageInverseLift {h s : ℝ → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (passageInverseLift h s) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((contDiff_apply ℝ ℝ 0).sub (hh.comp (contDiff_apply ℝ ℝ 1))).add
      (hh.comp ((contDiff_apply ℝ ℝ 1).sub (hs.comp (contDiff_apply ℝ ℝ 2))))
  · exact (contDiff_apply ℝ ℝ 1).sub (hs.comp (contDiff_apply ℝ ℝ 2))
  · exact contDiff_apply ℝ ℝ 2

lemma smooth_torusPassage {h s : UnitAddCircle → UnitAddCircle} {H S : ℝ → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S)
    (hH : ∀ x : ℝ, h (x : UnitAddCircle) = (H x : UnitAddCircle))
    (hS : ∀ x : ℝ, s (x : UnitAddCircle) = (S x : UnitAddCircle)) :
    Smooth (torusPassage h s) := by
  intro x
  refine ⟨Set.univ,isOpen_univ,Set.mem_univ x,passageLift H S,
    (contDiff_passageLift hh hs).contDiffOn,?_⟩
  intro y _
  rw [torusPassage_apply]
  ext i
  fin_cases i <;> simp only [project,passageLift,hS,← AddCircle.coe_add,hH,← AddCircle.coe_sub] <;> rfl

lemma smooth_torusPassage_symm {h s : UnitAddCircle → UnitAddCircle} {H S : ℝ → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S)
    (hH : ∀ x : ℝ, h (x : UnitAddCircle) = (H x : UnitAddCircle))
    (hS : ∀ x : ℝ, s (x : UnitAddCircle) = (S x : UnitAddCircle)) :
    Smooth (torusPassage h s).symm := by
  intro x
  refine ⟨Set.univ,isOpen_univ,Set.mem_univ x,passageInverseLift H S,
    (contDiff_passageInverseLift hh hs).contDiffOn,?_⟩
  intro y _
  rw [torusPassage_symm_apply]
  ext i
  fin_cases i <;> simp only [project,passageInverseLift,hS,← AddCircle.coe_sub,hH,← AddCircle.coe_add] <;> rfl

end ThreeTorus

noncomputable section
open MeasureTheory Set Function
open scoped Topology
namespace ThreeTorus

lemma contDiff_real_primitive {v : ℝ → ℝ}
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ t in 0..x, v t) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨intervalIntegral.differentiable_integral_of_continuous hv.continuous,?_⟩
  have hd : deriv (fun x => ∫ t in 0..x, v t) = v := by
    funext x
    exact (intervalIntegral.integral_hasDerivAt_right (hv.continuous.intervalIntegrable 0 x)
      hv.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuous.continuousAt).deriv
  rw [hd]
  exact hv

lemma primitive_translate_one {v : ℝ → ℝ} (hv : Function.Periodic v 1)
    (hc : Continuous v) (x : ℝ) :
    (∫ t in 0..x+1, v t) = (∫ t in 0..x, v t)+(∫ t in 0..1, v t) := by
  simpa only [zero_add] using hv.intervalIntegral_add_eq_add 0 x (fun a b => hc.intervalIntegrable a b)

lemma periodic_primitive_mod {v : ℝ → ℝ} (hv : Function.Periodic v 1)
    (hc : Continuous v) {k : ℤ} (hk : (∫ t in 0..1, v t) = k) :
    Function.Periodic (fun x => (↑(∫ t in 0..x, v t):UnitAddCircle)) 1 := by
  intro x
  dsimp only
  rw [primitive_translate_one hv hc,hk,AddCircle.coe_add]
  have hk0 : ((k:ℝ):UnitAddCircle) = 0 := by
    rw [show (k:ℝ) = k • (1:ℝ) by simp,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  rw [hk0,add_zero]

lemma continuous_periodic_lift {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    (hf : Function.Periodic f 1) (hc : Continuous f) : Continuous hf.lift := by
  exact hc.quotient_lift _

/-- The precise globally defined circle-valued primitive used by a passage. -/
public def circlePrimitive {v : ℝ → ℝ} (hv : Function.Periodic v 1)
    (hc : Continuous v) {k : ℤ} (hk : (∫ t in 0..1, v t) = k) : UnitAddCircle → UnitAddCircle :=
  (periodic_primitive_mod hv hc hk).lift

lemma circlePrimitive_coe {v : ℝ → ℝ} (hv : Function.Periodic v 1)
    (hc : Continuous v) {k : ℤ} (hk : (∫ t in 0..1, v t) = k) (x : ℝ) :
    circlePrimitive hv hc hk (x:UnitAddCircle) = (↑(∫ t in 0..x, v t):UnitAddCircle) := rfl

lemma continuous_circlePrimitive {v : ℝ → ℝ} (hv : Function.Periodic v 1)
    (hc : Continuous v) {k : ℤ} (hk : (∫ t in 0..1, v t) = k) :
    Continuous (circlePrimitive hv hc hk) := by
  exact continuous_periodic_lift _ ((AddCircle.continuous_mk' 1).comp
    (intervalIntegral.differentiable_integral_of_continuous hc).continuous)

public def circleSpeed {s : ℝ → ℝ} (hs : Function.Periodic s 1) : UnitAddCircle → UnitAddCircle :=
  fun z => (hs.lift z : UnitAddCircle)

lemma circleSpeed_coe {s : ℝ → ℝ} (hs : Function.Periodic s 1) (x : ℝ) :
    circleSpeed hs (x:UnitAddCircle) = (s x:UnitAddCircle) := rfl

lemma continuous_circleSpeed {s : ℝ → ℝ} (hs : Function.Periodic s 1) (hc : Continuous s) :
    Continuous (circleSpeed hs) := by
  exact (AddCircle.continuous_mk' 1).comp (continuous_periodic_lift hs hc)

/-- Global C-infinity, inverse C-infinity, and exact Haar preservation for the
manuscript passage, without assuming any geometric conclusion. -/
lemma primitive_passage_properties {v s : ℝ → ℝ}
    (hv : Function.Periodic v 1) (hs : Function.Periodic s 1)
    (hvc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hsc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s)
    {k : ℤ} (hk : (∫ t in 0..1, v t) = k) :
    let T := torusPassage (circlePrimitive hv hvc.continuous hk) (circleSpeed hs)
    Smooth T ∧ Smooth T.symm ∧ MeasurePreserving T μ μ := by
  exact ⟨smooth_torusPassage (contDiff_real_primitive hvc) hsc
      (circlePrimitive_coe hv hvc.continuous hk) (circleSpeed_coe hs),
    smooth_torusPassage_symm (contDiff_real_primitive hvc) hsc
      (circlePrimitive_coe hv hvc.continuous hk) (circleSpeed_coe hs),
    measurePreserving_torusPassage (continuous_circlePrimitive hv hvc.continuous hk).measurable
      (continuous_circleSpeed hs hsc.continuous).measurable⟩

end ThreeTorus

noncomputable section
open MeasureTheory Set Function
open scoped Topology
namespace ThreeTorus

/-- The bounded winding correction; no subsequence of passage integers is needed. -/
lemma passage_rounding (A : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ d : ℝ, ∃ k : ℤ, |d| ≤ (N:ℝ)⁻¹ ∧ (N:ℝ)*(A+d) = k := by
  let k : ℤ := ⌊(N:ℝ)*A⌋
  let d : ℝ := ((k:ℝ)-(N:ℝ)*A)/(N:ℝ)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨d,k,?_,?_⟩
  · have hk1 : (k:ℝ) ≤ (N:ℝ)*A := Int.floor_le _
    have hk2 : (N:ℝ)*A-1 ≤ (k:ℝ) := (Int.sub_one_lt_floor _).le
    dsimp [d]
    rw [abs_div,abs_of_pos hn,abs_of_nonpos (sub_nonpos.mpr hk1),← one_div]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  · dsimp [d]
    field_simp
    ring

lemma passage_rounded_slope {v : ℝ → ℝ}
    (hv : Function.Periodic v 1) (hc : Continuous v) (N : ℕ) (d : ℝ) {k : ℤ}
    (hk : (N:ℝ)*((∫ t in 0..1, v t)+d) = k) :
    Function.Periodic (fun x => (N:ℝ)*(v x+d)) 1 ∧
    (∫ t in 0..1, (N:ℝ)*(v t+d)) = k := by
  constructor
  · intro x
    dsimp only
    rw [hv x]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const]
    simpa using hk

lemma passage_speed_smooth {J : ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (N : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J x) := by fun_prop

/-- Existence of the exact smooth Haar-preserving passage for each integer N>0.
The map is the manuscript formula with H_N'=N(V+Delta_N) and
sigma_N=1/N+J/N^2. -/
lemma exists_rounded_passage {v J : ℝ → ℝ}
    (hv : Function.Periodic v 1) (hJ : Function.Periodic J 1)
    (hvc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hJc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J)
    {N : ℕ} (hN : 0 < N) :
    ∃ d : ℝ, ∃ T : Equiv.Perm Torus,
      |d| ≤ (N:ℝ)⁻¹ ∧ Smooth T ∧ Smooth T.symm ∧ MeasurePreserving T μ μ ∧
      ∀ x : Cover, T (project x) = project (passageLift
        (fun u => ∫ t in 0..u, (N:ℝ)*(v t+d))
        (fun a => (N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) x) := by
  obtain ⟨d,k,hd,hk⟩ := passage_rounding (∫ t in 0..1, v t) hN
  obtain ⟨hp,hi⟩ := passage_rounded_slope hv hvc.continuous N d hk
  have hsc := passage_speed_smooth hJc N
  have hsp : Function.Periodic (fun a => (N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) 1 := by
    intro x
    dsimp only
    rw [hJ x]
  have hpc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (N:ℝ)*(v x+d)) := by fun_prop
  let H := circlePrimitive hp hpc.continuous hi
  let S := circleSpeed hsp
  let T := torusPassage H S
  have ht := primitive_passage_properties hp hsp hpc hsc hi
  refine ⟨d,T,hd,ht.1,ht.2.1,ht.2.2,?_⟩
  intro x
  rw [torusPassage_apply]
  ext i
  fin_cases i <;> simp only [project,passageLift,H,S,circleSpeed_coe,
    ← AddCircle.coe_add,circlePrimitive_coe,← AddCircle.coe_sub] <;> rfl

end ThreeTorus

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ThreeTorus

lemma iteratedFDeriv_slice
    {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : P × E → G} {n : ℕ} (hF : ContDiff ℝ n F) (p : P) (x : E) :
    iteratedFDeriv ℝ n (fun y => F (p,y)) x =
      (iteratedFDeriv ℝ n F (p,x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P E) := by
  have hh : ContDiff ℝ n (fun q : P × E => F ((p,0)+q)) :=
    hF.comp (contDiff_const.add contDiff_id)
  have he := (ContinuousLinearMap.inr ℝ P E).iteratedFDeriv_comp_right hh x (le_refl (n:WithTop ℕ∞))
  simpa only [Function.comp_def,ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk,add_zero,zero_add,iteratedFDeriv_comp_add_left] using he

lemma continuous_iteratedFDeriv_slice
    {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : P × E → G} {n : ℕ} (hF : ContDiff ℝ n F) :
    Continuous (fun q : P × E => iteratedFDeriv ℝ n (fun y => F (q.1,y)) q.2) := by
  simp_rw [iteratedFDeriv_slice hF]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin n => ContinuousLinearMap.inr ℝ P E)).continuous.comp
      hF.continuous_iteratedFDeriv'

/-- Joint smoothness gives convergence in every C^k seminorm on compact sets. -/
lemma smooth_parameter_jets_tendsto
    {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : P × E → G} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (p : P) {K : Set E} (hK : IsCompact K) (n : ℕ) :
    TendstoUniformlyOn (fun a x => iteratedFDeriv ℝ n (fun y => F (a,y)) x)
      (fun x => iteratedFDeriv ℝ n (fun y => F (p,y)) x) (𝓝 p) K := by
  have hc := continuous_iteratedFDeriv_slice (hF.of_le
    (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤)))
  have hu := ((isCompact_closedBall p 1).prod hK).uniformContinuousOn_of_continuous hc.continuousOn
  have ht := UniformContinuousOn.tendstoUniformlyOn
    (F := fun a x => iteratedFDeriv ℝ n (fun y => F (a,y)) x)
    hu (by simp : p ∈ Metric.closedBall p (1:ℝ))
  simpa only [nhdsWithin_eq_nhds.mpr (Metric.closedBall_mem_nhds p (by norm_num : (0:ℝ)<1))] using ht

end ThreeTorus

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ThreeTorus

/-- A nonsingular two-parameter form of the exact passage lift (both signs). -/
public def passageFamily (v J : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) (x : Cover) : Cover :=
  let s := r*p.1*(1+p.1*J (x 2))
  ![x 0+r*(1+p.1*J (x 2))*(∫ t in (0:ℝ)..1, v (x 1+t*s)+p.2),
    x 1+s,x 2]

lemma smooth_passageFamily {v J : ℝ → ℝ}
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (r : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : (ℝ × ℝ) × Cover => passageFamily v J r q.1 q.2) := by
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ((ℝ × ℝ) × Cover) × ℝ =>
        v (q.1.2 1+q.2*(r*q.1.1.1*(1+q.1.1.1*J (q.1.2 2))))+q.1.1.2) := by
    fun_prop
  have hi := smooth_compact_integral hc 0 1
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : (ℝ × ℝ) × Cover =>
      q.2 0+r*(1+q.1.1*J (q.2 2))*(∫ t in (0:ℝ)..1,
        v (q.2 1+t*(r*q.1.1*(1+q.1.1*J (q.2 2))))+q.1.2))
    exact (by fun_prop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : (ℝ × ℝ) × Cover => q.2 0)).add
      ((by fun_prop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : (ℝ × ℝ) × Cover => r*(1+q.1.1*J (q.2 2)))).mul hi)
  · change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : (ℝ × ℝ) × Cover =>
      q.2 1+r*q.1.1*(1+q.1.1*J (q.2 2)))
    fun_prop
  · change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : (ℝ × ℝ) × Cover => q.2 2)
    fun_prop

lemma passageFamily_zero (v J : ℝ → ℝ) (r : ℝ) :
    passageFamily v J r (0,0) = fun x : Cover => ![x 0+r*v (x 1),x 1,x 2] := by
  funext x
  simp [passageFamily]

lemma passageFamily_increment {v J : ℝ → ℝ} (hv : Continuous v)
    {N : ℕ} (hN : 0 < N) (d r u a : ℝ) :
    (∫ t in 0..u+r*((N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a), (N:ℝ)*(v t+d))
      -(∫ t in 0..u, (N:ℝ)*(v t+d)) =
    r*(1+(N:ℝ)⁻¹*J a)*(∫ t in (0:ℝ)..1,
      v (u+t*(r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)))+d) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => (N:ℝ)*(v t+d)) volume a b :=
    fun a b => (continuous_const.mul (hv.add continuous_const)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u _), add_sub_cancel_left]
  rw [intervalIntegral.integral_const_mul]
  have hs : r*((N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) = r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a) := by ring
  rw [hs]
  have he := intervalIntegral.smul_integral_comp_add_mul (fun t => v t+d)
    (a := (0:ℝ)) (b := 1) (r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)) u
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at he
  rw [← he]
  have hf : (fun t => v (u+t*(r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)))+d) =
      (fun t => v (u+r*(N:ℝ)⁻¹*(1+(N:ℝ)⁻¹*J a)*t)+d) := by
    funext t
    rw [mul_comm t]
  rw [hf]
  field_simp

/-- The passage and inverse are specializations of the same smooth family. -/
lemma passageLift_eq_family {v J : ℝ → ℝ} (hv : Continuous v)
    {N : ℕ} (hN : 0 < N) (d : ℝ) :
    passageLift (fun u => ∫ t in 0..u, (N:ℝ)*(v t+d))
      (fun a => (N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) = passageFamily v J 1 ((N:ℝ)⁻¹,d) ∧
    passageInverseLift (fun u => ∫ t in 0..u, (N:ℝ)*(v t+d))
      (fun a => (N:ℝ)⁻¹+(N:ℝ)⁻¹^2*J a) = passageFamily v J (-1) ((N:ℝ)⁻¹,d) := by
  have h1 (u a : ℝ) := passageFamily_increment (J := J) hv hN d 1 u a
  have h2 (u a : ℝ) := passageFamily_increment (J := J) hv hN d (-1) u a
  constructor
  · funext x i
    fin_cases i
    · dsimp [passageLift,passageFamily]
      simp only [one_mul] at h1 ⊢
      linarith [h1 (x 1) (x 2)]
    · dsimp [passageLift,passageFamily]
      ring
    · rfl
  · funext x i
    fin_cases i
    · dsimp [passageInverseLift,passageFamily]
      simp only [neg_one_mul,← sub_eq_add_neg] at h2 ⊢
      linarith [h2 (x 1) (x 2)]
    · dsimp [passageInverseLift,passageFamily]
      ring
    · rfl

lemma passage_parameters_tendsto {d : ℕ → ℝ}
    (hd : ∀ N : ℕ, 0 < N → |d N| ≤ (N:ℝ)⁻¹) :
    Tendsto (fun N : ℕ => ((N:ℝ)⁻¹,d N)) atTop (𝓝 (0,0)) := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnd : Tendsto d atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hn
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact hd N hN
  exact hn.prodMk_nhds hnd

/-- All spatial derivatives of each sign of the passage converge uniformly on
any fixed compact set. This is genuine C-infinity convergence, not C-zero. -/
lemma passage_Cinfty_limit {v J : ℝ → ℝ}
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J)
    {d : ℕ → ℝ} (hd : ∀ N : ℕ, 0 < N → |d N| ≤ (N:ℝ)⁻¹)
    (r : ℝ) {K : Set Cover} (hK : IsCompact K) (n : ℕ) :
    TendstoUniformlyOn
      (fun (N : ℕ) x => iteratedFDeriv ℝ n (passageFamily v J r ((N:ℝ)⁻¹,d N)) x)
      (fun x => iteratedFDeriv ℝ n (fun y : Cover => ![y 0+r*v (y 1),y 1,y 2]) x)
      atTop K := by
  have ht := smooth_parameter_jets_tendsto (smooth_passageFamily hv hJ r) (0,0) hK n
  simp only [passageFamily_zero] at ht
  intro U hU
  exact (passage_parameters_tendsto hd).eventually (ht U hU)

end ThreeTorus
end
end
end
end
end
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.Cutoffs ===
section

namespace OAI

/-! Smooth cylinder cutoffs, circle periodization, and regularity of covering lifts. -/

section

/-! Smooth compact supported cutoffs on the actual real-frequency/slow-circle
cylinder, used for the disjoint stationary images in the passage lemma. -/
noncomputable section
open Set Function Filter Topology
open scoped Topology Manifold
namespace ThreeTorus

/-- A compactly supported Euclidean cutoff, equal to one on a neighborhood
of the prescribed compact set, not merely on the set itself. -/
lemma compact_smooth_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∀ x ∈ K, f =ᶠ[𝓝 x] 1 := by
  obtain ⟨O,hO,hKO,hOc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V,hV,hKV,hVU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hO).mem_nhdsSet.mpr (subset_inter hKU hKO))
  have hcV : IsCompact (closure V) := hOc.of_isClosed_subset isClosed_closure
    (fun x hx => subset_closure (hVU hx).2)
  obtain ⟨W,hW,hKW,hWV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  obtain ⟨f,hf,hfr,hfs,hf1⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := 𝓘(ℝ,E)) (n := (⊤ : ℕ∞)) hV isClosed_closure hWV
  refine ⟨f,hf.contDiff,?_,?_,?_,?_⟩
  · simpa only [HasCompactSupport, tsupport, hfs] using hcV
  · rw [tsupport, hfs]
    intro x hx
    exact (hVU hx).1
  · intro x
    exact hfr (mem_range_self x)
  · intro x hx
    filter_upwards [hW.mem_nhds (hKW hx)] with y hy
    exact (hf1 y).mp (subset_closure hy)

/-- Periodization only in the circle coordinate. -/
public def cylinderPeriodize (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ᶠ k : ℤ, f (p.1,p.2+k)

lemma cylinderPeriodize_periodic (f : ℝ × ℝ → ℝ) (s : ℝ) :
    Periodic (fun a => cylinderPeriodize f (s,a)) 1 := by
  intro a
  have hh := finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k : ℤ => f (s,a+k))
  simpa [cylinderPeriodize,add_comm,add_left_comm,add_assoc] using hh

lemma cylinderPeriodize_local_support {f : ℝ × ℝ → ℝ}
    (hc : HasCompactSupport f) (p : ℝ × ℝ) :
    ∃ S : Finset ℤ, ∀ᶠ q in 𝓝 p, support (fun k : ℤ => f (q.1,q.2+k)) ⊆ (S : Set ℤ) := by
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt (R+|p.2|+1)
  refine ⟨Finset.Icc (-(N:ℤ)) N,?_⟩
  filter_upwards [continuous_snd.tendsto p (Metric.ball_mem_nhds p.2 (by norm_num : (0:ℝ)<1))] with q hq
  intro k hk
  have hq' : |q.2| < |p.2|+1 := by
    have hh := abs_add_le (q.2-p.2) p.2
    have hi : |q.2-p.2| < 1 := hq
    simpa only [sub_add_cancel] using hh.trans_lt (by linarith : |q.2-p.2|+|p.2| < |p.2|+1)
  have hk' : |q.2+(k:ℝ)| ≤ R :=
    (norm_snd_le (q.1,q.2+(k:ℝ))).trans (hR _ (subset_tsupport f hk))
  have hz : |(k:ℝ)| < (N:ℝ) := calc
    |(k:ℝ)| = |(q.2+k)-q.2| := by congr 1; ring
    _ ≤ |q.2+k|+|q.2| := abs_sub _ _
    _ < (N:ℝ) := by linarith
  rw [Finset.mem_coe,Finset.mem_Icc]
  exact_mod_cast (abs_le.mp hz.le)

lemma contDiff_cylinderPeriodize {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cylinderPeriodize f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨S,hS⟩ := cylinderPeriodize_local_support hc p
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × ℝ => ∑ k ∈ S, f (q.1,q.2+k)) :=
    ContDiff.sum (fun _ _ => hf.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)))
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hS] with q hq
  exact finsum_eq_sum_of_support_subset _ hq

/-- The covering map for the real-frequency/slow-circle cylinder. -/
public def cylinderProjection (p : ℝ × ℝ) : ℝ × UnitAddCircle := (p.1,(p.2 : UnitAddCircle))

lemma continuous_cylinderProjection : Continuous cylinderProjection :=
  continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd)

lemma cylinderProjection_surjective : Surjective cylinderProjection := by
  rintro ⟨s,a⟩
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk_surjective a
  exact ⟨(s,b),Prod.ext rfl hb⟩

lemma isOpenMap_cylinderProjection : IsOpenMap cylinderProjection := by
  exact IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe

lemma isQuotientMap_cylinderProjection : IsQuotientMap cylinderProjection :=
  isOpenMap_cylinderProjection.isQuotientMap continuous_cylinderProjection cylinderProjection_surjective

/-- Smoothness on this cylinder is smoothness of the periodic covering lift. -/
public def CylinderSmooth (f : ℝ × UnitAddCircle → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ cylinderProjection)

lemma CylinderSmooth.continuous {f : ℝ × UnitAddCircle → ℝ} (hf : CylinderSmooth f) :
    Continuous f := isQuotientMap_cylinderProjection.continuous_iff.mpr (ContDiff.continuous hf)

/-- Periodization with a smooth saturation gives a [0,1]-valued cylinder function. -/
public def cylinderCutoff (f : ℝ × ℝ → ℝ) (p : ℝ × UnitAddCircle) : ℝ :=
  Real.smoothTransition ((cylinderPeriodize_periodic f p.1).lift p.2)

@[simp] lemma cylinderCutoff_coe (f : ℝ × ℝ → ℝ) (s a : ℝ) :
    cylinderCutoff f (s,(a : UnitAddCircle)) =
      Real.smoothTransition (cylinderPeriodize f (s,a)) := rfl

lemma cylinderCutoff_smooth {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    CylinderSmooth (cylinderCutoff f) :=
  Real.smoothTransition.contDiff.comp (contDiff_cylinderPeriodize hf hc)

lemma cylinderCutoff_mem_Icc (f : ℝ × ℝ → ℝ) (p : ℝ × UnitAddCircle) :
    0 ≤ cylinderCutoff f p ∧ cylinderCutoff f p ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma cylinderPeriodize_finite {f : ℝ × ℝ → ℝ} (hc : HasCompactSupport f) (p : ℝ × ℝ) :
    HasFiniteSupport (fun k : ℤ => f (p.1,p.2+k)) := by
  obtain ⟨S,hS⟩ := cylinderPeriodize_local_support hc p
  exact S.finite_toSet.subset (hS.self_of_nhds)

lemma cylinderCutoff_one_of_eq_one {f : ℝ × ℝ → ℝ} (hc : HasCompactSupport f)
    (hf : ∀ p, 0 ≤ f p) {p : ℝ × ℝ} (hp : f p = 1) :
    cylinderCutoff f (cylinderProjection p) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  change 1 ≤ ∑ᶠ k : ℤ, f (p.1,p.2+k)
  have hfin : (support (fun k : ℤ => f (p.1,p.2+k))).Finite :=
    cylinderPeriodize_finite hc p
  rw [finsum_eq_sum _ hfin]
  have hz : (0:ℤ) ∈ hfin.toFinset := by simp [mem_support, hp]
  simpa [hp] using Finset.single_le_sum (fun (k : ℤ) _ => hf (p.1,p.2+k)) hz

lemma cylinderCutoff_support_subset {f : ℝ × ℝ → ℝ} :
    support (cylinderCutoff f) ⊆ cylinderProjection '' support f := by
  intro p hp
  obtain ⟨q,rfl⟩ := cylinderProjection_surjective p
  have hh : cylinderPeriodize f q ≠ 0 := by
    intro hz
    exact hp (by simp [cylinderProjection,cylinderCutoff_coe,hz])
  obtain ⟨k,hk⟩ : ∃ k : ℤ, f (q.1,q.2+k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hh (by simp [cylinderPeriodize,h])
  refine ⟨(q.1,q.2+k),hk,?_⟩
  dsimp [cylinderProjection]
  congr 1
  simp

lemma cylinderCutoff_tsupport_subset {f : ℝ × ℝ → ℝ} (hc : HasCompactSupport f) :
    tsupport (cylinderCutoff f) ⊆ cylinderProjection '' tsupport f := by
  apply closure_minimal
  · exact cylinderCutoff_support_subset.trans (image_mono subset_closure)
  · exact (hc.image continuous_cylinderProjection).isClosed

lemma cylinderCutoff_compactSupport {f : ℝ × ℝ → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (cylinderCutoff f) :=
  (hc.image continuous_cylinderProjection).of_isClosed_subset isClosed_closure
    (cylinderCutoff_tsupport_subset hc)

lemma cylinderCutoff_one_near {f : ℝ × ℝ → ℝ} (hc : HasCompactSupport f)
    (hf : ∀ p, 0 ≤ f p) {p : ℝ × ℝ} (hp : f =ᶠ[𝓝 p] 1) :
    cylinderCutoff f =ᶠ[𝓝 (cylinderProjection p)] 1 := by
  obtain ⟨V,hV,hVo,hpV⟩ := mem_nhds_iff.mp hp
  apply Filter.mem_of_superset
    ((isOpenMap_cylinderProjection _ hVo).mem_nhds (mem_image_of_mem _ hpV))
  rintro _ ⟨q,hq,rfl⟩
  exact cylinderCutoff_one_of_eq_one hc hf (hV hq)

lemma compact_cylinder_lift {K : Set (ℝ × UnitAddCircle)} (hK : IsCompact K) :
    ∃ L : Set (ℝ × ℝ), IsCompact L ∧ cylinderProjection '' L = K := by
  obtain ⟨R,hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
  let B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 1
  let L := B ∩ cylinderProjection ⁻¹' K
  refine ⟨L,(isCompact_Icc.prod isCompact_Icc).inter_right
    (hK.isClosed.preimage continuous_cylinderProjection),?_⟩
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  · intro p hp
    obtain ⟨a,ha,hae⟩ := AddCircle.eq_coe_Ico p.2
    have hs : p.1 ∈ Icc (-R) R := abs_le.mp (hR _ (mem_image_of_mem _ hp))
    refine ⟨(p.1,a),⟨⟨hs,⟨ha.1,ha.2.le⟩⟩,?_⟩,?_⟩
    · simpa [cylinderProjection,hae] using hp
    · exact Prod.ext rfl hae

/-- The exact smooth cutoff needed for a compact stationary image in the cylinder.
The support may be placed in an arbitrary prescribed open neighborhood. -/
theorem compact_cylinder_cutoff {K U : Set (ℝ × UnitAddCircle)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : ℝ × UnitAddCircle → ℝ, CylinderSmooth χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) ∧
      ∀ p ∈ K, χ =ᶠ[𝓝 p] 1 := by
  obtain ⟨L,hL,hLK⟩ := compact_cylinder_lift hK
  obtain ⟨f,hf,hfc,hfs,hfr,hf1⟩ := compact_smooth_cutoff hL
    (hU.preimage continuous_cylinderProjection)
    (fun p hp => hKU (hLK ▸ mem_image_of_mem cylinderProjection hp))
  refine ⟨cylinderCutoff f,cylinderCutoff_smooth hf hfc,
    cylinderCutoff_compactSupport hfc,?_,cylinderCutoff_mem_Icc f,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := cylinderCutoff_tsupport_subset hfc hp
    exact hfs hq
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := hLK.symm ▸ hp
    exact cylinderCutoff_one_near hfc (fun q => (hfr q).1) (hf1 q hq)

/-- Finite disjoint compact stationary images admit simultaneous smooth
cutoffs with disjoint compact supports, in any prescribed neighborhoods. -/
theorem finite_disjoint_cylinder_cutoffs {ι : Type*} [Finite ι]
    (K U : ι → Set (ℝ × UnitAddCircle))
    (hK : ∀ i, IsCompact (K i)) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ U i) (hdisj : Pairwise (Disjoint on K)) :
    ∃ χ : ι → ℝ × UnitAddCircle → ℝ,
      (∀ i, CylinderSmooth (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ U i ∧
        (∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧ ∀ p ∈ K i, χ i =ᶠ[𝓝 p] 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) := by
  have hd : Pairwise (fun i j => Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j))) :=
    fun i j hij => disjoint_nhdsSet_nhdsSet (hK i).isClosed (hK j).isClosed (hdisj hij)
  obtain ⟨O,hO,hOd⟩ := hd.exists_mem_filter_of_disjoint
  have hv i : K i ⊆ interior (O i) ∩ U i :=
    subset_inter (subset_interior_iff_mem_nhdsSet.mpr (hO i)) (hKU i)
  choose χ hχ using fun i => compact_cylinder_cutoff (hK i)
    (isOpen_interior.inter (hU i)) (hv i)
  refine ⟨χ,fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1.trans inter_subset_right,
    (hχ i).2.2.2⟩,?_⟩
  intro i j hij
  exact (hOd hij).mono ((hχ i).2.2.1.trans (inter_subset_left.trans interior_subset))
    ((hχ j).2.2.1.trans (inter_subset_left.trans interior_subset))

/-- Compact support away from the zero frequency leaves finitely many
nonzero angular indices at every positive integral scale. -/
lemma cylinder_cutoff_finite_indices {χ : ℝ × UnitAddCircle → ℝ}
    (hc : HasCompactSupport χ) (hzero : ∀ a, χ (0,a) = 0) (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset ℤ, (0:ℤ) ∉ S ∧ ∀ j ∉ S, ∀ a, χ ((j:ℝ)/n,a) = 0 := by
  classical
  obtain ⟨R,hR⟩ := (hc.image continuous_fst).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt ((n:ℝ)*R)
  refine ⟨(Finset.Icc (-(N:ℤ)) N).erase 0,Finset.notMem_erase _ _,?_⟩
  intro j hj a
  by_contra ha
  have hj0 : j ≠ 0 := by intro hz; subst j; simp [hzero] at ha
  have hb : |(j:ℝ)/(n:ℝ)| ≤ R :=
    hR _ (mem_image_of_mem Prod.fst (subset_tsupport χ ha))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_div,abs_of_pos hn'] at hb
  have hjN : |(j:ℝ)| < N := ((div_le_iff₀ hn').mp hb).trans_lt (by nlinarith)
  apply hj
  rw [Finset.mem_erase,Finset.mem_Icc]
  exact ⟨hj0,by exact_mod_cast (abs_le.mp hjN.le)⟩

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter Topology
open scoped Topology BigOperators
namespace ThreeTorus

/-- Periodization in the REAL coordinate of a compact cylinder cutoff. -/
public def cylinderFirstPeriodize (χ : ℝ × UnitAddCircle → ℝ) (p : ℝ × UnitAddCircle) : ℝ :=
  ∑ᶠ k : ℤ, χ (p.1+k,p.2)

lemma cylinderFirstPeriodize_periodic (χ : ℝ × UnitAddCircle → ℝ) (a : UnitAddCircle) :
    Periodic (fun u => cylinderFirstPeriodize χ (u,a)) 1 := by
  intro u
  have hh := finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k : ℤ => χ (u+k,a))
  simpa [cylinderFirstPeriodize,add_comm,add_left_comm,add_assoc] using hh

lemma cylinderFirstPeriodize_local_support {χ : ℝ × UnitAddCircle → ℝ}
    (hc : HasCompactSupport χ) (p : ℝ × ℝ) :
    ∃ S : Finset ℤ, ∀ᶠ q in 𝓝 p,
      support (fun k : ℤ => χ (q.1+k,(q.2:UnitAddCircle))) ⊆ (S : Set ℤ) := by
  obtain ⟨R,hR⟩ := (hc.image continuous_fst).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt (R+|p.1|+1)
  refine ⟨Finset.Icc (-(N:ℤ)) N,?_⟩
  filter_upwards [continuous_fst.tendsto p (Metric.ball_mem_nhds p.1 (by norm_num : (0:ℝ)<1))] with q hq
  intro k hk
  have hq' : |q.1| < |p.1|+1 := by
    have hh := abs_add_le (q.1-p.1) p.1
    have hi : |q.1-p.1| < 1 := hq
    simpa only [sub_add_cancel] using hh.trans_lt (by linarith : |q.1-p.1|+|p.1| < |p.1|+1)
  have hk' : |q.1+(k:ℝ)| ≤ R := hR _ (mem_image_of_mem _ (subset_tsupport χ hk))
  have hz : |(k:ℝ)| < (N:ℝ) := calc
    |(k:ℝ)| = |(q.1+k)-q.1| := by congr 1; ring
    _ ≤ |q.1+k|+|q.1| := abs_sub _ _
    _ < (N:ℝ) := by linarith
  rw [Finset.mem_coe,Finset.mem_Icc]
  exact_mod_cast (abs_le.mp hz.le)

lemma cylinderFirstPeriodize_smooth {χ : ℝ × UnitAddCircle → ℝ}
    (hχ : CylinderSmooth χ) (hc : HasCompactSupport χ) :
    CylinderSmooth (cylinderFirstPeriodize χ) := by
  classical
  rw [CylinderSmooth, contDiff_iff_contDiffAt]
  intro p
  obtain ⟨S,hS⟩ := cylinderFirstPeriodize_local_support hc p
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × ℝ => ∑ k ∈ S, χ (q.1+k,(q.2:UnitAddCircle))) :=
    ContDiff.sum (fun _ _ => hχ.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd))
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hS] with q hq
  exact finsum_eq_sum_of_support_subset _ hq

/-- The cutoff on the actual two-torus, not a chart-only surrogate. -/
public def cylinderTorusCutoff (χ : ℝ × UnitAddCircle → ℝ) (p : UnitAddCircle × UnitAddCircle) : ℝ :=
  (cylinderFirstPeriodize_periodic χ p.2).lift p.1

@[simp] lemma cylinderTorusCutoff_coe (χ : ℝ × UnitAddCircle → ℝ) (u : ℝ) (a : UnitAddCircle) :
    cylinderTorusCutoff χ ((u:UnitAddCircle),a) = cylinderFirstPeriodize χ (u,a) := rfl

lemma cylinderTorusCutoff_smooth {χ : ℝ × UnitAddCircle → ℝ}
    (hχ : CylinderSmooth χ) (hc : HasCompactSupport χ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => cylinderTorusCutoff χ ((p.1:UnitAddCircle),(p.2:UnitAddCircle))) :=
  cylinderFirstPeriodize_smooth hχ hc

lemma cylinderTorusCutoff_continuous {χ : ℝ × UnitAddCircle → ℝ}
    (hχ : CylinderSmooth χ) (hc : HasCompactSupport χ) :
    Continuous (cylinderTorusCutoff χ) := by
  have hq : IsQuotientMap (fun p : ℝ × UnitAddCircle => ((p.1:UnitAddCircle),p.2)) :=
    (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id).isQuotientMap
      (QuotientAddGroup.continuous_mk.prodMap continuous_id)
      (QuotientAddGroup.mk_surjective.prodMap surjective_id)
  apply hq.continuous_iff.mpr
  exact (cylinderFirstPeriodize_smooth hχ hc).continuous

lemma cylinderFirstPeriodize_eq {χ : ℝ × UnitAddCircle → ℝ} {o : ℝ}
    (hs : support χ ⊆ Ioo o (o+1) ×ˢ univ) {u : ℝ} (hu : u ∈ Ioc o (o+1))
    (a : UnitAddCircle) : cylinderFirstPeriodize χ (u,a) = χ (u,a) := by
  classical
  unfold cylinderFirstPeriodize
  have hz : ∀ k : ℤ, k ≠ 0 → χ (u+k,a) = 0 := by
    intro k hk
    apply notMem_support.mp
    intro hh
    have h := (hs hh).1
    rcases lt_or_gt_of_ne hk with hk' | hk'
    · have hk'' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [h.1,hu.2]
    · have hk'' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith [h.2,hu.1]
  rw [finsum_eq_single _ 0 (fun k hk => hz k hk)]
  simp

lemma cylinderTorusCutoff_eq {χ : ℝ × UnitAddCircle → ℝ} {o : ℝ}
    (hs : support χ ⊆ Ioo o (o+1) ×ˢ univ) {u : ℝ} (hu : u ∈ Ioc o (o+1))
    (a : UnitAddCircle) : cylinderTorusCutoff χ ((u:UnitAddCircle),a) = χ (u,a) :=
  cylinderFirstPeriodize_eq hs hu a

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter Topology
open scoped Topology
namespace ThreeTorus

/-- Cover smoothness supplies the parameter-continuous first derivatives
needed by stationary phase on a cylinder; it is not an additional regularity
assumption on the clipped packets. -/
lemma cylinder_smooth_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × UnitAddCircle → E}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ cylinderProjection)) :
    (∀ a, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => f (x,a))) ∧
    Continuous f ∧ Continuous (fun p : ℝ × UnitAddCircle => deriv (fun x => f (x,p.2)) p.1) := by
  have ht a : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => f (x,a)) := by
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective a
    exact hf.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨ht,isQuotientMap_cylinderProjection.continuous_iff.mpr hf.continuous,?_⟩
  apply isQuotientMap_cylinderProjection.continuous_iff.mpr
  have he (p : ℝ × ℝ) : deriv (fun x : ℝ => f (x,(p.2:UnitAddCircle))) p.1 =
      fderiv ℝ (f ∘ cylinderProjection) p (1,0) := by
    have hd : HasFDerivAt (f ∘ cylinderProjection) (fderiv ℝ (f ∘ cylinderProjection) p) p :=
      (hf.differentiable (by simp) p).hasFDerivAt
    have hh := hd.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    simpa only [Function.comp_def,cylinderProjection,id_eq] using hh.deriv
  change Continuous (fun p : ℝ × ℝ => deriv (fun x : ℝ => f (x,(p.2:UnitAddCircle))) p.1)
  simp_rw [he]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.Averaging ===
section

namespace OAI

/-! Real-frequency fast averaging on the compact slow circle. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
open MeasureTheory Set
open scoped ENNReal Topology
open Set Function Filter
open scoped Topology NNReal
open MeasureTheory Filter Set
open MeasureTheory Set Function
open scoped Topology ENNReal

noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace ThreeTorus

private abbrev fastHaar : Measure UnitAddCircle := AddCircle.haarAddCircle
private abbrev fastProduct : Measure (UnitAddTorus (Fin 2)) :=
  Measure.pi (fun _ => fastHaar)

private lemma fast_integral_character (k : ℤ) :
    (∫ z : UnitAddCircle, fourier k z ∂fastHaar) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    exact integral_eq_zero_of_add_right_eq_neg (μ := fastHaar)
      (fourier_add_half_inv_index hk (by norm_num))

private lemma fast_integral_mFourier (nu : Fin 2 → ℤ) :
    (∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier nu z ∂fastProduct) =
      if nu = 0 then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin 2))) 0 nu
  simpa only [UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, map_one, mul_one,
    eq_comm, MeasureSpace.pi, instMeasureSpaceUnitAddCircle] using! h

public def fastOrbit (n : ℕ) (beta : UnitAddCircle) (z : UnitAddCircle) : UnitAddTorus (Fin 2) :=
  ![z,(n:ℤ) • z+beta]

lemma continuous_fastOrbit (n : ℕ) (beta : UnitAddCircle) : Continuous (fastOrbit n beta) := by
  unfold fastOrbit
  fun_prop

private lemma fast_integrable_diag (F : C(UnitAddTorus (Fin 2),ℂ)) (n : ℕ) (beta : UnitAddCircle) :
    Integrable (fun z => F (fastOrbit n beta z)) fastHaar :=
  (F.continuous.comp (continuous_fastOrbit n beta)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma fast_integrable_prod (F : C(UnitAddTorus (Fin 2),ℂ)) :
    Integrable F fastProduct := F.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma fast_mFourier_diagonal (nu : Fin 2 → ℤ) (n : ℕ) (beta z : UnitAddCircle) :
    UnitAddTorus.mFourier nu (fastOrbit n beta z) =
      fourier (nu 1) beta * fourier (nu 0+nu 1*(n:ℤ)) z := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,
    fastOrbit,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [fourier_apply,zsmul_add,smul_smul,AddCircle.toCircle_add,Circle.coe_mul,
    add_zsmul]
  ring

lemma fast_mFourier_limit (nu : Fin 2 → ℤ) (beta : ℕ → UnitAddCircle) :
    Tendsto (fun n => ∫ z, UnitAddTorus.mFourier nu (fastOrbit n (beta n) z) ∂fastHaar)
      atTop (𝓝 (∫ z, UnitAddTorus.mFourier nu z ∂fastProduct)) := by
  classical
  simp_rw [fast_mFourier_diagonal,integral_const_mul,fast_integral_character]
  rw [fast_integral_mFourier]
  by_cases hz : nu = 0
  · subst nu
    simp
  · rw [if_neg hz]
    have hf : ∀ᶠ n : ℕ in atTop, nu 0+nu 1*(n:ℤ) ≠ 0 := by
      by_cases h1 : nu 1 = 0
      · have h0 : nu 0 ≠ 0 := by
          intro h0
          apply hz
          ext i
          fin_cases i <;> assumption
        exact Eventually.of_forall (fun n => by simpa [h1] using h0)
      · have hinj : Function.Injective (fun n : ℕ => nu 0+nu 1*(n:ℤ)) := by
          intro a b hab
          exact_mod_cast mul_left_cancel₀ h1 (add_left_cancel hab)
        have ht := hinj.tendsto_cofinite
        rw [Nat.cofinite_eq_atTop] at ht
        exact ht.eventually (eventually_cofinite_ne 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [hf] with n hn
    simp [hn]

lemma fast_polynomial_limit (F : C(UnitAddTorus (Fin 2),ℂ))
    (hF : F ∈ Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin 2))))
    (beta : ℕ → UnitAddCircle) :
    Tendsto (fun n => ∫ z, F (fastOrbit n (beta n) z) ∂fastHaar)
      atTop (𝓝 (∫ z, F z ∂fastProduct)) := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨nu,rfl⟩ := h
    exact fast_mFourier_limit nu beta
  | zero => simp
  | add F G _ _ ihF ihG =>
    simp only [ContinuousMap.add_apply]
    simp_rw [integral_add (fast_integrable_diag F _ _) (fast_integrable_diag G _ _)]
    rw [integral_add (fast_integrable_prod F) (fast_integrable_prod G)]
    exact ihF.add ihG
  | smul a F _ ih =>
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    simp_rw [integral_const_mul]
    exact tendsto_const_nhds.mul ih

lemma fast_average_diagonal_dist (F G : C(UnitAddTorus (Fin 2),ℂ))
    (n : ℕ) (beta : UnitAddCircle) :
    dist (∫ z, F (fastOrbit n beta z) ∂fastHaar) (∫ z, G (fastOrbit n beta z) ∂fastHaar) ≤
      dist F G := by
  rw [dist_eq_norm,dist_eq_norm,← integral_sub (fast_integrable_diag F n beta)
    (fast_integrable_diag G n beta)]
  apply (norm_integral_le_of_norm_le_const (C := ‖F-G‖) ?_).trans_eq (by simp)
  exact Eventually.of_forall (fun z => (F-G).norm_coe_le_norm (fastOrbit n beta z))

lemma fast_average_product_dist (F G : C(UnitAddTorus (Fin 2),ℂ)) :
    dist (∫ z, F z ∂fastProduct) (∫ z, G z ∂fastProduct) ≤ dist F G := by
  rw [dist_eq_norm,dist_eq_norm,← integral_sub (fast_integrable_prod F) (fast_integrable_prod G)]
  apply (norm_integral_le_of_norm_le_const (C := ‖F-G‖) ?_).trans_eq (by simp)
  exact Eventually.of_forall (fun z => (F-G).norm_coe_le_norm z)

/-- Fast averaging on the two-torus, uniform over any sequence of offsets.
This is the compact quotient form of source Lemma `fast-average`. -/
lemma fast_average_torus (F : C(UnitAddTorus (Fin 2),ℂ)) (beta : ℕ → UnitAddCircle) :
    Tendsto (fun n => ∫ z, F (fastOrbit n (beta n) z) ∂fastHaar)
      atTop (𝓝 (∫ z, F z ∂fastProduct)) := by
  have hd : F ∈ closure (↑(Submodule.span ℂ (range
      (UnitAddTorus.mFourier (d := Fin 2)))) : Set C(UnitAddTorus (Fin 2),ℂ)) := by
    rw [← Submodule.topologicalClosure_coe,UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨G,hG,hdist⟩ := Metric.mem_closure_iff.mp hd (eps/3) (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (fast_polynomial_limit G hG beta) (eps/3) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have h1 := fast_average_diagonal_dist F G n (beta n)
  have h2 := fast_average_product_dist G F
  have h3 := hN n hn
  have h4 := dist_triangle (∫ z, F (fastOrbit n (beta n) z) ∂fastHaar)
    (∫ z, G (fastOrbit n (beta n) z) ∂fastHaar) (∫ z, F z ∂fastProduct)
  have h5 := dist_triangle (∫ z, G (fastOrbit n (beta n) z) ∂fastHaar)
    (∫ z, G z ∂fastProduct) (∫ z, F z ∂fastProduct)
  rw [dist_comm G F] at h2
  linarith

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Filter Set Function
open scoped Topology BigOperators

/-- Rescale a compactly supported real frequency variable to one fundamental
interval. Its endpoints vanish, so the quotient is genuinely continuous. -/
public def compactRealTorus (H : ℝ × UnitAddCircle → ℂ) (hH : Continuous H) (M : ℕ) :
    UnitAddCircle → C(UnitAddCircle,ℂ) :=
  AddCircle.liftIoc 1 0 (fun x : ℝ =>
    (ContinuousMap.curry ⟨H,hH⟩) ((2*(M:ℝ))*x-M))

lemma continuous_compactRealTorus {H : ℝ × UnitAddCircle → ℂ} (hH : Continuous H)
    {M : ℕ} (hS : ∀ s y, (M:ℝ) ≤ |s| → H (s,y) = 0) :
    Continuous (compactRealTorus H hH M) := by
  apply AddCircle.liftIoc_zero_continuous
  · ext y
    change H ((2*(M:ℝ))*0-M,y) = H ((2*(M:ℝ))*1-M,y)
    rw [show (2*(M:ℝ))*0-M = -(M:ℝ) by ring,
      show (2*(M:ℝ))*1-M = (M:ℝ) by ring]
    rw [hS _ _ (by simp),hS _ _ (by simp)]
  · exact ((ContinuousMap.curry ⟨H,hH⟩).continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn

lemma compactRealTorus_coe {H : ℝ × UnitAddCircle → ℂ} (hH : Continuous H)
    (M : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 1) (y : UnitAddCircle) :
    compactRealTorus H hH M (x:UnitAddCircle) y = H ((2*(M:ℝ))*x-M,y) := by
  rw [compactRealTorus,AddCircle.liftIoc_coe_apply (by simpa using hx)]
  rfl

lemma compact_rescale_integral {f : ℝ → ℂ} {M : ℕ} (hM : 0 < M)
    (hS : ∀ s, (M:ℝ) ≤ |s| → f s = 0) :
    (2*(M:ℝ)) • (∫ x in Ioc (0:ℝ) 1, f ((2*(M:ℝ))*x-M)) = ∫ s, f s := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have he := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) f
    (by positivity : 2*(M:ℝ) ≠ 0) (-(M:ℝ))
  simp only [mul_zero,zero_add,mul_one,show 2*(M:ℝ)+ -(M:ℝ) = (M:ℝ) by ring] at he
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp_rw [sub_eq_add_neg]
  rw [he,smul_smul,mul_inv_cancel₀ (by positivity : 2*(M:ℝ) ≠ 0),one_smul,
    intervalIntegral.integral_of_le (by linarith : -(M:ℝ) ≤ M)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  apply hS
  by_contra hn
  have hh := abs_lt.mp (lt_of_not_ge hn)
  exact hs ⟨hh.1,hh.2.le⟩

lemma circle_fast_rescale (n M : ℕ) (x : ℝ) :
    (((n:ℝ)*((2*(M:ℝ))*x-M) : ℝ):UnitAddCircle) =
      ((n*(2*M):ℕ):ℤ) • (x:UnitAddCircle) := by
  have he : (n:ℝ)*((2*(M:ℝ))*x-M) = ((n*(2*M):ℕ):ℝ)*x-((n*M:ℕ):ℝ) := by
    push_cast
    ring
  rw [he,AddCircle.coe_sub]
  have hz : (((n*M:ℕ):ℝ):UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨(n*M:ℕ),by simp⟩
  rw [hz,sub_zero]
  simpa only [zsmul_eq_mul,Int.cast_natCast] using
    (AddCircle.coe_zsmul (p := (1:ℝ)) (n := ((n*(2*M):ℕ):ℤ)) (x := x))

lemma compactRealTorus_integral {H : ℝ × UnitAddCircle → ℂ} (hH : Continuous H)
    {M : ℕ} (hM : 0 < M) (hS : ∀ s y, (M:ℝ) ≤ |s| → H (s,y) = 0)
    (n : ℕ) (β : UnitAddCircle) :
    (2*(M:ℝ)) • (∫ x, compactRealTorus H hH M x
      (((n*(2*M):ℕ):ℤ) • x+β) ∂AddCircle.haarAddCircle) =
      ∫ s, H (s,(((n:ℝ)*s:ℝ):UnitAddCircle)+β) := by
  have he := AddCircle.integral_preimage 1 0 (fun x => compactRealTorus H hH M x
    (((n*(2*M):ℕ):ℤ) • x+β))
  simp only [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] at he
  rw [← he]
  convert compact_rescale_integral (M := M) hM
    (f := fun s => H (s,(((n:ℝ)*s:ℝ):UnitAddCircle)+β)) (fun s hs => hS s _ hs) using 1
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [compactRealTorus_coe hH M hx,circle_fast_rescale]

lemma compactRealTorus_marginal {H : ℝ × UnitAddCircle → ℂ} (hH : Continuous H)
    {M : ℕ} (hM : 0 < M) (hS : ∀ s y, (M:ℝ) ≤ |s| → H (s,y) = 0) :
    (2*(M:ℝ)) • (∫ x, ∫ y, compactRealTorus H hH M x y
      ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle) =
      ∫ s, ∫ y, H (s,y) ∂AddCircle.haarAddCircle := by
  have he := AddCircle.integral_preimage 1 0 (fun x => ∫ y, compactRealTorus H hH M x y
    ∂AddCircle.haarAddCircle)
  simp only [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] at he
  rw [← he]
  convert compact_rescale_integral (M := M) hM
    (f := fun s => ∫ y, H (s,y) ∂AddCircle.haarAddCircle)
    (fun s hs => by simp only [hS s _ hs,integral_zero]) using 1
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  apply integral_congr_ae
  exact ae_of_all _ (fun y => compactRealTorus_coe hH M hx y)

/-- Source fast averaging on the real frequency axis, for compactly supported
continuous data and every sequence of circle offsets. The frequency parameter
is the actual passage integer, not a synthetic independent variable. -/
lemma fast_average_real_compact {H : ℝ × UnitAddCircle → ℂ} (hH : Continuous H)
    {M : ℕ} (hM : 0 < M) (hS : ∀ s y, (M:ℝ) ≤ |s| → H (s,y) = 0)
    (β : ℕ → UnitAddCircle) :
    Tendsto (fun n : ℕ => ∫ s, H (s,(((n:ℝ)*s:ℝ):UnitAddCircle)+β n)) atTop
      (𝓝 (∫ s, ∫ y, H (s,y) ∂AddCircle.haarAddCircle)) := by
  have hc := continuous_compactRealTorus hH hS
  let G : C(UnitAddTorus (Fin 2),ℂ) := ⟨fun z => compactRealTorus H hH M (z 0) (z 1),
    (hc.comp (continuous_apply 0)).eval (continuous_apply 1)⟩
  have hfreq : Tendsto (fun n : ℕ => n*(2*M)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n (by omega)) tendsto_id
  have ht := ((fast_average_torus G (fun k => β (k/(2*M)))).comp hfreq).const_smul (2*(M:ℝ))
  have hi : (∫ z, G z ∂(Measure.pi fun _ : Fin 2 => AddCircle.haarAddCircle)) =
      ∫ x, ∫ y, compactRealTorus H hH M x y
      ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := by
    calc
      _ = ∫ p : UnitAddCircle × UnitAddCircle, compactRealTorus H hH M p.1 p.2
          ∂AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :=
        (measurePreserving_finTwoArrow AddCircle.haarAddCircle).integral_comp
          MeasurableEquiv.finTwoArrow.measurableEmbedding _
      _ = _ := integral_prod _ (((hc.comp continuous_fst).eval continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have htarget : (2*(M:ℝ)) • (∫ z, G z ∂(Measure.pi fun _ : Fin 2 => AddCircle.haarAddCircle)) =
      ∫ s, ∫ y, H (s,y) ∂AddCircle.haarAddCircle := by
    rw [hi]
    exact compactRealTorus_marginal hH hM hS
  rw [← htarget]
  apply ht.congr'
  filter_upwards [] with n
  change (2*(M:ℝ)) • (∫ x, compactRealTorus H hH M x
    (((n*(2*M):ℕ):ℤ) • x+β (n*(2*M)/(2*M))) ∂AddCircle.haarAddCircle) = _
  rw [Nat.mul_div_left n (by omega : 0 < 2*M)]
  exact compactRealTorus_integral hH hM hS n (β n)

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Filter
open scoped Topology

lemma fast_average_real_compact_real {H : ℝ × UnitAddCircle → ℝ} (hH : Continuous H)
    {M : ℕ} (hM : 0 < M) (hS : ∀ s y, (M:ℝ) ≤ |s| → H (s,y) = 0)
    (β : ℕ → UnitAddCircle) :
    Tendsto (fun n : ℕ => ∫ s, H (s,(((n:ℝ)*s:ℝ):UnitAddCircle)+β n)) atTop
      (𝓝 (∫ s, ∫ y, H (s,y) ∂AddCircle.haarAddCircle)) := by
  have ht := fast_average_real_compact (Complex.continuous_ofReal.comp hH) hM
    (fun s y hs => by simp only [Function.comp_apply,hS s y hs,Complex.ofReal_zero]) β
  simp only [Function.comp_apply,integral_complex_ofReal] at ht
  simpa only [Function.comp_def,Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp ht

end ThreeTorus

end

end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.Jitter ===
section

namespace OAI

/-! Cumulative distribution, smooth quantile inverse, and positive smooth neutral jitter laws. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
open MeasureTheory Set
open scoped ENNReal Topology
open Set Function Filter
open scoped Topology NNReal
open MeasureTheory Filter Set
open MeasureTheory Set Function
open scoped Topology ENNReal
open scoped Topology BigOperators
open MeasureTheory Set Filter
open scoped Topology FourierTransform
open MeasureTheory Set Filter Asymptotics

/-! Approximation of a positive smooth law.
The cumulative distribution and its local smooth inverse are constructed from
the positive smooth density, not assumed as an additional hypothesis. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace ThreeTorus

/-- The manuscript's distribution function, without a normalization convention
for non-probability inputs. -/
public def cumulative (ρ : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in Iic y, ρ x

lemma cumulative_sub (ρ : ℝ → ℝ) (hi : Integrable ρ) (x y : ℝ) :
    cumulative ρ y - cumulative ρ x = ∫ t in x..y, ρ t :=
  intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn

lemma cumulative_eq_primitive (ρ : ℝ → ℝ) (hi : Integrable ρ) :
    cumulative ρ = fun y => cumulative ρ 0 + ∫ t in 0..y, ρ t := by
  funext y
  linarith [cumulative_sub ρ hi 0 y]

lemma hasDerivAt_cumulative {ρ : ℝ → ℝ} (hc : Continuous ρ) (hi : Integrable ρ) (y : ℝ) :
    HasDerivAt (cumulative ρ) (ρ y) y := by
  rw [cumulative_eq_primitive ρ hi]
  convert (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (cumulative ρ 0) using 1

lemma contDiff_cumulative {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cumulative ρ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun y => (hasDerivAt_cumulative hρ.continuous hi y).differentiableAt, ?_⟩
  have hd : deriv (cumulative ρ) = ρ := funext fun y =>
    (hasDerivAt_cumulative hρ.continuous hi y).deriv
  rw [hd]
  exact hρ

lemma strictMono_cumulative {ρ : ℝ → ℝ} (hc : Continuous ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) : StrictMono (cumulative ρ) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_cumulative hc hi) hp

lemma cumulative_atBot {ρ : ℝ → ℝ} :
    Tendsto (cumulative ρ) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

lemma cumulative_atTop {ρ : ℝ → ℝ} (hi : Integrable ρ) (hm : ∫ y, ρ y = 1) :
    Tendsto (cumulative ρ) atTop (𝓝 1) := by
  change Tendsto (fun y : ℝ => ∫ x in Iic y, ρ x) atTop (𝓝 1)
  simpa only [hm, id_eq] using
    (aecover_Iic (μ := (volume : Measure ℝ)) tendsto_id).integral_tendsto_of_countably_generated hi

lemma cumulative_mem_Ioo {ρ : ℝ → ℝ} (hc : Continuous ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) (y : ℝ) :
    cumulative ρ y ∈ Ioo (0 : ℝ) 1 := by
  have hs := strictMono_cumulative hc hi hp
  constructor
  · exact (hs.monotone.le_of_tendsto cumulative_atBot (y-1)).trans_lt
      (hs (by linarith : y-1 < y))
  · exact (hs (by linarith : y < y+1)).trans_le
      (hs.monotone.ge_of_tendsto (cumulative_atTop hi hm) (y+1))

lemma range_cumulative {ρ : ℝ → ℝ} (hc : Continuous ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) :
    range (cumulative ρ) = Ioo (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    exact cumulative_mem_Ioo hc hi hp hm y
  · intro z hz
    obtain ⟨a,ha⟩ := (cumulative_atBot.eventually (gt_mem_nhds hz.1)).exists
    obtain ⟨b,hb⟩ := ((cumulative_atTop hi hm).eventually (lt_mem_nhds hz.2)).exists
    exact intermediate_value_univ a b
      (continuous_iff_continuousAt.mpr fun y => (hasDerivAt_cumulative hc hi y).continuousAt)
      ⟨ha.le,hb.le⟩

/-- The inverse is only used on (0,1); its arbitrary values elsewhere are killed
by a smooth compactly supported cutoff. -/
public def quantile (ρ : ℝ → ℝ) : ℝ → ℝ := invFun (cumulative ρ)

lemma cumulative_quantile {ρ : ℝ → ℝ} (hc : Continuous ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    cumulative ρ (quantile ρ a) = a := by
  apply invFun_eq
  change a ∈ range (cumulative ρ)
  rw [range_cumulative hc hi hp hm]
  exact ha

lemma quantile_cumulative {ρ : ℝ → ℝ} (hc : Continuous ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (y : ℝ) :
    quantile ρ (cumulative ρ y) = y :=
  leftInverse_invFun (strictMono_cumulative hc hi hp).injective y

lemma contDiffAt_invFun_of_deriv_ne_zero {F : ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hinj : Injective F)
    {x d : ℝ} (hd : HasDerivAt F d x) (hd0 : d ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (invFun F) (F x) := by
  let e := hF.contDiffAt.toOpenPartialHomeomorph F (hd.hasFDerivAt_equiv hd0) (by simp)
  have hx : x ∈ e.source := hF.contDiffAt.mem_toOpenPartialHomeomorph_source
    (hd.hasFDerivAt_equiv hd0) (by simp)
  have he : (e : ℝ → ℝ) = F := rfl
  have hy : F x ∈ e.target := by simpa only [he] using e.map_source hx
  have hs : e.symm (F x) = x := by simpa only [he] using e.left_inv hx
  have hi : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e.symm (F x) := by
    apply e.contDiffAt_symm_deriv hd0 hy
    · simpa only [he, hs] using hd
    · simpa only [he, hs] using hF.contDiffAt (x := x)
  apply hi.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hy] with y hy'
  apply hinj
  have hr : F (e.symm y) = y := by simpa only [he] using e.right_inv hy'
  rw [invFun_eq ⟨e.symm y,hr⟩, hr]

lemma contDiffOn_quantile {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (quantile ρ) (Ioo (0 : ℝ) 1) := by
  intro a ha
  have hh := contDiffAt_invFun_of_deriv_ne_zero (contDiff_cumulative hρ hi)
    (strictMono_cumulative hρ.continuous hi hp).injective
    (hasDerivAt_cumulative hρ.continuous hi (quantile ρ a)) (hp _).ne'
  rw [cumulative_quantile hρ.continuous hi hp hm ha] at hh
  exact hh.contDiffWithinAt

lemma hasDerivAt_quantile {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (quantile ρ) (ρ (quantile ρ a))⁻¹ a := by
  apply HasDerivAt.of_local_left_inverse
    ((contDiffOn_quantile hρ hi hp hm).contDiffAt (isOpen_Ioo.mem_nhds ha)).continuousAt
    (hasDerivAt_cumulative hρ.continuous hi _) (hp _).ne'
  filter_upwards [isOpen_Ioo.mem_nhds ha] with y hy
  exact cumulative_quantile hρ.continuous hi hp hm hy

/-- Periodize by a locally finite sum. Unlike a raw `fract` expression this
also makes smoothness at the identified endpoints explicit. -/
public def periodize (f : ℝ → ℝ) (x : ℝ) : ℝ := ∑ᶠ k : ℤ, f (x + k)

lemma periodize_periodic (f : ℝ → ℝ) : Periodic (periodize f) 1 := by
  intro x
  have hh := finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k : ℤ => f (x + k))
  simpa [periodize, add_comm, add_left_comm, add_assoc] using hh

lemma contDiff_periodize {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (periodize f) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt (R + |x| + 1)
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hs : ∀ᶠ y in 𝓝 x, support (fun k : ℤ => f (y+k)) ⊆ (s : Set ℤ) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
    intro k hk
    have hy' : |y| < |x| + 1 := by
      have := abs_add_le (y-x) x
      have hy'' : |y-x| < 1 := hy
      simpa only [sub_add_cancel] using this.trans_lt (by linarith : |y-x|+|x| < |x|+1)
    have hk' : |y+(k : ℝ)| ≤ R := by
      simpa only [Real.norm_eq_abs] using hR (y+k) (subset_tsupport f hk)
    have hz : |(k : ℝ)| < (N : ℝ) := calc
      |(k : ℝ)| = |(y+k)-y| := by congr 1; ring
      _ ≤ |y+k| + |y| := abs_sub _ _
      _ < ↑N := by linarith
    have hh : -(N : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ ↑N := (abs_le.mp hz.le)
    show k ∈ Finset.Icc (-(N : ℤ)) N
    rw [Finset.mem_Icc]
    exact_mod_cast hh
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ∑ k ∈ s, f (y+k)) :=
    ContDiff.sum fun k _ => hf.comp (contDiff_id.add contDiff_const)
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hs] with y hy
  exact finsum_eq_sum_of_support_subset _ hy

lemma periodize_eq_on_unit {f : ℝ → ℝ} (hs : support f ⊆ Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : periodize f x = f x := by
  unfold periodize
  convert finsum_eq_single (fun k : ℤ => f (x+k)) 0 ?_ using 1
  · simp
  · intro k hk
    by_contra hn
    have hh := hs (show x+(k : ℝ) ∈ support f from hn)
    have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [hx.2, hh.1]
    have h2 : (k : ℝ) < (1 : ℝ) := by linarith [hx.1, hh.2]
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    omega

lemma periodize_eq_fract {f : ℝ → ℝ} (hs : support f ⊆ Ioo (0 : ℝ) 1) (x : ℝ) :
    periodize f x = f (Int.fract x) := by
  have hh := (periodize_periodic f).sub_zsmul_eq (x := x) ⌊x⌋
  have he : periodize f (Int.fract x) = periodize f x := by
    simpa only [Int.fract, zsmul_eq_mul, mul_one] using hh
  rw [← he]
  exact periodize_eq_on_unit hs ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

lemma contDiff_cutoff_quantile {ρ ξ : ℝ → ℝ}
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (hs : tsupport ξ ⊆ Ioo (0 : ℝ) 1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a => ξ a * quantile ρ a) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  by_cases ha : a ∈ tsupport ξ
  · exact hξ.contDiffAt.mul ((contDiffOn_quantile hρ hi hp hm).contDiffAt
      (isOpen_Ioo.mem_nhds (hs ha)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ha] with b hb
    simp only [Pi.zero_apply] at hb
    simp only [hb, zero_mul]

/-- The two actual smooth cutoffs used by the manuscript's quantile construction. -/
public structure LawCutoffs (δ : ℝ) where
  ξ : ℝ → ℝ
  ψ : ℝ → ℝ
  ξ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ
  ψ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ
  ξ_compact : HasCompactSupport ξ
  ψ_compact : HasCompactSupport ψ
  ξ_support : tsupport ξ ⊆ Ioo (0 : ℝ) 1
  ψ_support : tsupport ψ ⊆ Ioo δ (1-δ)
  ξ_one : ∀ a ∈ Icc δ (1-δ), ξ a = 1
  ψ_one : ∀ a ∈ Icc (2*δ) (1-2*δ), ψ a = 1
  ψ_nonneg : ∀ a, 0 ≤ ψ a
  ψ_le_one : ∀ a, ψ a ≤ 1

public def lawCutoffs (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/8) : LawCutoffs δ := by
  let ξ : ContDiffBump (1/2 : ℝ) :=
    ⟨1/2-δ, 1/2-3*δ/4, by linarith, by linarith⟩
  let ψ : ContDiffBump (1/2 : ℝ) :=
    ⟨1/2-2*δ, 1/2-3*δ/2, by linarith, by linarith⟩
  refine ⟨ξ, ψ, ξ.contDiff, ψ.contDiff, ξ.hasCompactSupport, ψ.hasCompactSupport,
    ?_, ?_, ?_, ?_, fun _ => ψ.nonneg, fun _ => ψ.le_one⟩
  · intro a ha
    rw [ξ.tsupport_eq] at ha
    change |a-1/2| ≤ 1/2-3*δ/4 at ha
    have hh := abs_le.mp ha
    constructor <;> linarith
  · intro a ha
    rw [ψ.tsupport_eq] at ha
    change |a-1/2| ≤ 1/2-3*δ/2 at ha
    have hh := abs_le.mp ha
    constructor <;> linarith
  · intro a ha
    apply ξ.one_of_mem_closedBall
    change |a-1/2| ≤ 1/2-δ
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2]
  · intro a ha
    apply ψ.one_of_mem_closedBall
    change |a-1/2| ≤ 1/2-2*δ
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2]

public def lawJitter (ρ : ℝ → ℝ) {δ : ℝ} (c : LawCutoffs δ) : ℝ → ℝ :=
  periodize (fun a => c.ξ a * quantile ρ a)

public def lawPsi {δ : ℝ} (c : LawCutoffs δ) : ℝ → ℝ := periodize c.ψ

public def lawDensity (ρ : ℝ → ℝ) {δ : ℝ} (c : LawCutoffs δ) (y : ℝ) : ℝ :=
  ρ y * c.ψ (cumulative ρ y) ^ 2

lemma lawJitter_smooth {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lawJitter ρ c) :=
  contDiff_periodize (contDiff_cutoff_quantile hρ hi hp hm c.ξ_smooth c.ξ_support)
    c.ξ_compact.mul_right

lemma lawJitter_eq_quantile {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hδ : 0 < δ) {a : ℝ} (ha : a ∈ Icc δ (1-δ)) :
    lawJitter ρ c a = quantile ρ a := by
  rw [lawJitter, periodize_eq_on_unit, c.ξ_one a ha, one_mul]
  · exact (support_mul_subset_left _ _).trans ((subset_tsupport _).trans c.ξ_support)
  · constructor <;> linarith [ha.1,ha.2]

lemma lawJitter_deriv_pos {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) (hδ : 0 < δ)
    {a : ℝ} (ha : a ∈ Ioo δ (1-δ)) :
    HasDerivAt (lawJitter ρ c) (ρ (quantile ρ a))⁻¹ a ∧
      0 < (ρ (quantile ρ a))⁻¹ := by
  refine ⟨?_, inv_pos.mpr (hp _)⟩
  apply (hasDerivAt_quantile hρ hi hp hm
    (show a ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [ha.1], by linarith [ha.2]⟩)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
  exact lawJitter_eq_quantile c hδ ⟨hb.1.le,hb.2.le⟩

lemma lawPsi_smooth {δ : ℝ} (c : LawCutoffs δ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lawPsi c) :=
  contDiff_periodize c.ψ_smooth c.ψ_compact

lemma lawPsi_eq {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : lawPsi c a = c.ψ a := by
  apply periodize_eq_on_unit _ ha
  intro x hx
  have hh := c.ψ_support (subset_tsupport _ hx)
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

lemma lawPsi_bounds {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (a : ℝ) :
    0 ≤ lawPsi c a ∧ lawPsi c a ≤ 1 := by
  have hs : support c.ψ ⊆ Ioo (0 : ℝ) 1 := fun x hx => by
    have hh := c.ψ_support (subset_tsupport _ hx)
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [lawPsi, periodize_eq_fract hs]
  exact ⟨c.ψ_nonneg _, c.ψ_le_one _⟩

lemma lawDensity_smooth {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lawDensity ρ c) :=
  hρ.mul ((c.ψ_smooth.comp (contDiff_cumulative hρ hi)).pow 2)

lemma lawDensity_bounds {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hp : ∀ y, 0 < ρ y) (y : ℝ) :
    0 ≤ lawDensity ρ c y ∧ lawDensity ρ c y ≤ ρ y := by
  have hh : c.ψ (cumulative ρ y)^2 ≤ 1 := by
    nlinarith [c.ψ_nonneg (cumulative ρ y), c.ψ_le_one (cumulative ρ y)]
  exact ⟨mul_nonneg (hp y).le (sq_nonneg _), by
    simpa only [lawDensity, mul_one] using mul_le_mul_of_nonneg_left hh (hp y).le⟩

lemma lawDensity_compact {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) (hδ : 0 < δ) (hδ' : δ < 1/8) :
    HasCompactSupport (lawDensity ρ c) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := quantile ρ δ) (b := quantile ρ (1-δ)))
  intro y hy
  have hn : c.ψ (cumulative ρ y) ≠ 0 := by
    intro hh
    exact hy (by simp only [lawDensity, hh, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero])
  have hh := c.ψ_support (subset_tsupport _ hn)
  have hs := strictMono_cumulative hρ.continuous hi hp
  have hleft : cumulative ρ (quantile ρ δ) = δ :=
    cumulative_quantile hρ.continuous hi hp hm ⟨hδ, by linarith⟩
  have hright : cumulative ρ (quantile ρ (1-δ)) = 1-δ :=
    cumulative_quantile hρ.continuous hi hp hm ⟨by linarith, by linarith⟩
  constructor
  · apply hs.le_iff_le.mp
    rw [hleft]
    exact hh.1.le
  · apply hs.le_iff_le.mp
    rw [hright]
    exact hh.2.le

lemma lawDensity_integrable {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) : Integrable (lawDensity ρ c) := by
  apply hi.mono' (lawDensity_smooth c hρ hi).continuous.aestronglyMeasurable
  filter_upwards [] with y
  rw [Real.norm_eq_abs, abs_of_nonneg (lawDensity_bounds c hp y).1]
  exact (lawDensity_bounds c hp y).2

lemma integral_lawDensity {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) :
    (∫ y, lawDensity ρ c y) = ∫ a in Ioo (0 : ℝ) 1, c.ψ a^2 := by
  have hh := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun y _ => (hasDerivAt_cumulative hρ.continuous hi y).hasDerivWithinAt)
    (strictMono_cumulative hρ.continuous hi hp).injective.injOn (fun a => c.ψ a^2)
  rw [image_univ, range_cumulative hρ.continuous hi hp hm, Measure.restrict_univ] at hh
  rw [hh]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [lawDensity, abs_of_pos (hp y), smul_eq_mul]

lemma integral_cutoff_lower {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8) :
    1-4*δ ≤ ∫ a in Ioo (0 : ℝ) 1, c.ψ a^2 := by
  have hs : HasCompactSupport (fun a : ℝ => c.ψ a^2) :=
    c.ψ_compact.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  have hi : Integrable (fun a : ℝ => c.ψ a^2) :=
    (c.ψ_smooth.continuous.pow 2).integrable_of_hasCompactSupport hs
  calc
    1-4*δ = ∫ a in Icc (2*δ) (1-2*δ), (1 : ℝ) := by
      simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-2*δ-2*δ)]
      ring
    _ = ∫ a in Icc (2*δ) (1-2*δ), c.ψ a^2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro a ha
      change 1 = c.ψ a^2
      rw [c.ψ_one a ha, one_pow]
    _ ≤ ∫ a in Ioo (0 : ℝ) 1, c.ψ a^2 := by
      apply setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      exact Eventually.of_forall fun a ha => ⟨by linarith [ha.1], by linarith [ha.2]⟩

lemma lawDensity_error {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) (hδ : 0 < δ) (hδ' : δ < 1/8) :
    (∫ y, |ρ y - lawDensity ρ c y|) = 1-∫ a in Ioo (0 : ℝ) 1, c.ψ a^2 ∧
      (∫ y, |ρ y - lawDensity ρ c y|) ≤ 4*δ := by
  have he : (∫ y, |ρ y - lawDensity ρ c y|) = 1-∫ a in Ioo (0 : ℝ) 1, c.ψ a^2 := by
    rw [integral_congr_ae (Eventually.of_forall fun y =>
      abs_of_nonneg (sub_nonneg.mpr (lawDensity_bounds c hp y).2))]
    rw [integral_sub hi (lawDensity_integrable c hρ hi hp), hm,
      integral_lawDensity c hρ hi hp hm]
  refine ⟨he, ?_⟩
  rw [he]
  linarith [integral_cutoff_lower c hδ hδ']

/-- Exact weighted pushforward, in a unit-interval representative of the circle.
The cutoff is not renormalized. -/
lemma lawDensity_pushforward {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) (hδ : 0 < δ) :
    Measure.map (lawJitter ρ c)
      ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun a => ENNReal.ofReal (c.ψ a^2))) =
      volume.withDensity (fun y => ENNReal.ofReal (lawDensity ρ c y)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hj : Measurable (lawJitter ρ c) := (lawJitter_smooth c hρ hi hp hm).continuous.measurable
  have hψ : Measurable (fun a : ℝ => ENNReal.ofReal (c.ψ a^2)) :=
    (c.ψ_smooth.continuous.pow 2).measurable.ennreal_ofReal
  have hc : Measurable (fun a => g (lawJitter ρ c a)) := hg.comp hj
  have hd : Measurable (fun y => ENNReal.ofReal (lawDensity ρ c y)) :=
    (lawDensity_smooth c hρ hi).continuous.measurable.ennreal_ofReal
  rw [lintegral_map hg hj, lintegral_withDensity_eq_lintegral_mul _ hψ hc,
    lintegral_withDensity_eq_lintegral_mul _ hd hg]
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun y _ => (hasDerivAt_cumulative hρ.continuous hi y).hasDerivWithinAt)
    (strictMono_cumulative hρ.continuous hi hp).injective.injOn
    (fun a => ENNReal.ofReal (c.ψ a^2) * g (lawJitter ρ c a))
  rw [image_univ, range_cumulative hρ.continuous hi hp hm, Measure.restrict_univ] at hh
  change (∫⁻ a in Ioo (0 : ℝ) 1, ENNReal.ofReal (c.ψ a^2) * g (lawJitter ρ c a)) = _
  rw [hh]
  apply lintegral_congr_ae
  filter_upwards [] with y
  change ENNReal.ofReal |ρ y| * (ENNReal.ofReal (c.ψ (cumulative ρ y)^2) *
    g (lawJitter ρ c (cumulative ρ y))) = ENNReal.ofReal (lawDensity ρ c y) * g y
  rw [lawDensity, ENNReal.ofReal_mul (hp y).le, abs_of_pos (hp y), mul_assoc]
  by_cases hz : c.ψ (cumulative ρ y) = 0
  · simp only [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, zero_mul, mul_zero]
  · have ha := c.ψ_support (subset_tsupport _ hz)
    rw [lawJitter_eq_quantile c hδ ⟨ha.1.le,ha.2.le⟩,
      quantile_cumulative hρ.continuous hi hp y]

lemma missing_cutoff_mass {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8) :
    (∫ a in Ioo (0 : ℝ) 1, (1-c.ψ a^2)) ≤ 4*δ := by
  have hs : HasCompactSupport (fun a : ℝ => c.ψ a^2) :=
    c.ψ_compact.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  have hψ : Integrable (fun a : ℝ => c.ψ a^2) :=
    (c.ψ_smooth.continuous.pow 2).integrable_of_hasCompactSupport hs
  have hunit : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_sub hunit hψ.integrableOn]
  have he : (∫ a in Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
  rw [he]
  linarith [integral_cutoff_lower c hδ hδ']

/-- Source Lemma `law-approx`, using a compactly supported representative ψ of
its circle cutoff on (0,1). Its smooth periodic extension is `periodize ψ`;
`periodize_eq_on_unit` proves that this does not change the weighted measure.
The output density is deliberately a subprobability, not normalized. -/
theorem realize_jitter_law (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (J ψ ρ' : ℝ → ℝ),
      0 < δ ∧ δ < 1/8 ∧ 2*δ < ε ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J ∧ Periodic J 1 ∧
      (∀ a ∈ Ioo δ (1-δ), 0 < deriv J a) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo δ (1-δ) ∧ (∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ' ∧ HasCompactSupport ρ' ∧
      (∀ y, 0 ≤ ρ' y ∧ ρ' y ≤ ρ y) ∧ Integrable ρ' ∧
      Measure.map J ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun a => ENNReal.ofReal (ψ a^2))) =
        volume.withDensity (fun y => ENNReal.ofReal (ρ' y)) ∧
      (∫ y, |ρ y-ρ' y|) < ε ∧ (∫ a in Ioo (0 : ℝ) 1, (1-ψ a^2)) < ε := by
  obtain ⟨δ,hδ,hδb⟩ := exists_between
    (show (0 : ℝ) < min (1/8) (ε/4) from lt_min (by norm_num) (by positivity))
  have hδ' : δ < 1/8 := hδb.trans_le (min_le_left _ _)
  have hδε : 4*δ < ε := by have := hδb.trans_le (min_le_right _ _); linarith
  let c := lawCutoffs δ hδ hδ'
  refine ⟨δ,lawJitter ρ c,c.ψ,lawDensity ρ c,hδ,hδ',by linarith,
    lawJitter_smooth c hρ hi hp hm, periodize_periodic _, ?_, c.ψ_smooth,c.ψ_compact,
    c.ψ_support,fun a => ⟨c.ψ_nonneg a,c.ψ_le_one a⟩,
    lawDensity_smooth c hρ hi,lawDensity_compact c hρ hi hp hm hδ hδ',
    lawDensity_bounds c hp,lawDensity_integrable c hρ hi hp,
    lawDensity_pushforward c hρ hi hp hm hδ,
    (lawDensity_error c hρ hi hp hm hδ hδ').2.trans_lt hδε,
    (missing_cutoff_mass c hδ hδ').trans_lt hδε⟩
  intro a ha
  obtain ⟨hd,hdp⟩ := lawJitter_deriv_pos c hρ hi hp hm hδ ha
  rw [hd.deriv]
  exact hdp

end ThreeTorus

namespace ThreeTorus
open Set Function MeasureTheory
open scoped Topology

/-- A bounded smooth periodic jitter that is exactly affine on the fixed
large good arc. The cutoff and good arc do not depend on the slope. -/
public def neutralJitterReal {δ : ℝ} (c : LawCutoffs δ) (L β : ℝ) : ℝ → ℝ :=
  periodize (fun a => c.ξ a*(L*a+β))

lemma neutralJitterReal_smooth {δ : ℝ} (c : LawCutoffs δ) (L β : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (neutralJitterReal c L β) :=
  contDiff_periodize (c.ξ_smooth.mul (contDiff_const.mul contDiff_id |>.add contDiff_const))
    c.ξ_compact.mul_right

lemma neutralJitterReal_periodic {δ : ℝ} (c : LawCutoffs δ) (L β : ℝ) :
    Periodic (neutralJitterReal c L β) 1 := periodize_periodic _

lemma neutralJitterReal_affine {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (L β : ℝ)
    {a : ℝ} (ha : a ∈ Icc δ (1-δ)) : neutralJitterReal c L β a = L*a+β := by
  unfold neutralJitterReal
  rw [periodize_eq_on_unit (fun x hx => c.ξ_support (subset_tsupport _ (left_ne_zero_of_mul hx)))
    (show a ∈ Icc (0:ℝ) 1 from ⟨by linarith [ha.1],by linarith [ha.2]⟩),c.ξ_one a ha,one_mul]

lemma neutralJitterReal_deriv {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (L β : ℝ)
    {a : ℝ} (ha : a ∈ Ioo δ (1-δ)) : deriv (neutralJitterReal c L β) a = L := by
  have he : neutralJitterReal c L β =ᶠ[𝓝 a] (fun x => L*x+β) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    exact neutralJitterReal_affine c hδ L β ⟨hb.1.le,hb.2.le⟩
  rw [he.deriv_eq]
  simp

public def neutralJitter {δ : ℝ} (c : LawCutoffs δ) (L β : ℝ) : UnitAddCircle → ℝ :=
  (neutralJitterReal_periodic c L β).lift

lemma neutralJitter_coe {δ : ℝ} (c : LawCutoffs δ) (L β a : ℝ) :
    neutralJitter c L β (a : UnitAddCircle) = neutralJitterReal c L β a := rfl

lemma continuous_neutralJitter {δ : ℝ} (c : LawCutoffs δ) (L β : ℝ) :
    Continuous (neutralJitter c L β) :=
by
  apply Continuous.quotient_lift
  exact (neutralJitterReal_smooth c L β).continuous

public def neutralCircleCutoff {δ : ℝ} (c : LawCutoffs δ) : UnitAddCircle → ℝ :=
  (periodize_periodic c.ψ).lift

lemma neutralCircleCutoff_coe {δ : ℝ} (c : LawCutoffs δ) (a : ℝ) :
    neutralCircleCutoff c (a : UnitAddCircle) = lawPsi c a := rfl

lemma continuous_neutralCircleCutoff {δ : ℝ} (c : LawCutoffs δ) :
    Continuous (neutralCircleCutoff c) :=
by
  apply Continuous.quotient_lift
  exact (lawPsi_smooth c).continuous

lemma neutralCircleCutoff_bounds {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ)
    (a : UnitAddCircle) : 0 ≤ neutralCircleCutoff c a ∧ neutralCircleCutoff c a ≤ 1 := by
  induction a using Quotient.inductionOn with
  | h a => exact lawPsi_bounds c hδ a

lemma neutralCircleCutoff_error {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8) :
    (∫ a, (1-neutralCircleCutoff c a^2) ∂AddCircle.haarAddCircle) ≤ 4*δ := by
  have he := AddCircle.integral_preimage 1 0 (fun a => (1-neutralCircleCutoff c a^2))
  simp only [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] at he
  rw [← he]
  change (∫ a in Ioc (0:ℝ) 1, (1-lawPsi c a^2)) ≤ 4*δ
  have hi : (∫ a in Ioc (0:ℝ) 1, (1-lawPsi c a^2)) =
      ∫ a in Ioo (0:ℝ) 1, (1-c.ψ a^2) := by
    rw [integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro a ha
    dsimp only
    rw [lawPsi_eq c hδ ⟨ha.1.le,ha.2.le⟩]
  rw [hi]
  exact missing_cutoff_mass c hδ hδ'

end ThreeTorus

end

end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.StationaryPhase ===
section

namespace OAI

/-! Uniform signed stationary phase, oscillatory integral estimates, and summed coefficient-mass control. -/

noncomputable section

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
namespace ThreeTorus

lemma quadratic_gaussian_pairing (f : 𝓢(ℝ, ℂ)) {b : ℂ} (hb : 0 < b.re) :
    (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * x ^ 2)) =
      (1 / b ^ (1 / 2 : ℂ)) * (∫ ξ : ℝ, (𝓕⁻ f) ξ *
        Complex.exp (-Real.pi / b * ξ ^ 2)) := by
  have hi : Integrable (fun x : ℝ => Complex.exp (-Real.pi * b * x ^ 2)) := by
    have hb' : 0 < ((Real.pi : ℂ) * b).re := by
      simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using mul_pos Real.pi_pos hb
    simpa only [neg_mul, mul_zero, zero_mul, add_zero] using
      integrable_cexp_quadratic hb' 0 0
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner (𝓕⁻ f).integrable hi
  have hinv : (𝓕 ((𝓕⁻ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) = (f : ℝ → ℂ) := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have h' : (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * x ^ 2)) =
      ∫ x : ℝ, (𝓕⁻ f) x * (𝓕 fun y : ℝ => Complex.exp (-Real.pi * b * y ^ 2)) x := by
    rw [flip_innerₗ] at h
    change (∫ x : ℝ, (𝓕 ((𝓕⁻ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) x •
      Complex.exp (-Real.pi * b * x ^ 2)) = _ at h
    simpa only [hinv, smul_eq_mul] using! h
  rw [h', fourier_gaussian_pi hb, ← integral_const_mul]
  congr 1
  ext x
  ring

lemma norm_quadratic_exp_le_one {b : ℂ} (hb : 0 ≤ b.re) (x : ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * b * x ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have he : (-(Real.pi : ℂ) * b * (x : ℂ) ^ 2).re = -Real.pi * b.re * x ^ 2 := by
    simp [mul_re, mul_im, pow_two]
  rw [he]
  have := mul_nonneg (mul_nonneg Real.pi_pos.le hb) (sq_nonneg x)
  linarith

/-- The Gaussian identity extends to the imaginary boundary after pairing with
an integrable Schwartz amplitude. This uses dominated convergence, never a
non-absolutely convergent Bochner integral for a bare Fresnel kernel. -/
lemma quadratic_boundary_pairing (f : 𝓢(ℝ, ℂ)) {b : ℂ}
    (hb : 0 ≤ b.re) (hbslit : b ∈ Complex.slitPlane) :
    (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * x ^ 2)) =
      (1 / b ^ (1 / 2 : ℂ)) * (∫ ξ : ℝ, (𝓕⁻ f) ξ *
        Complex.exp (-Real.pi / b * ξ ^ 2)) := by
  have hb0 : b ≠ 0 := Complex.slitPlane_ne_zero hbslit
  have hparam : Tendsto (fun ε : ℝ => b + (ε : ℂ)) (𝓝[>] 0) (𝓝 b) := by
    have hcast : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using hcast.const_add b
  have heps : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hre : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (b + (ε : ℂ)).re := by
    filter_upwards [heps] with ε hε
    simp only [add_re, ofReal_re]
    linarith
  have hleft : Tendsto (fun ε : ℝ => ∫ x : ℝ,
      f x * Complex.exp (-Real.pi * (b + (ε : ℂ)) * x ^ 2)) (𝓝[>] 0)
        (𝓝 (∫ x : ℝ, f x * Complex.exp (-Real.pi * b * x ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      ?_ ?_ f.integrable.norm ?_
    · exact Eventually.of_forall (fun ε => by apply Continuous.aestronglyMeasurable; fun_prop)
    · filter_upwards [hre] with ε hε
      filter_upwards [] with x
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_quadratic_exp_le_one hε.le x)
        (norm_nonneg (f x))).trans_eq (mul_one _)
    · filter_upwards [] with x
      exact tendsto_const_nhds.mul (((hparam.const_mul _).mul_const _).cexp)
  have hintegral : Tendsto (fun ε : ℝ => ∫ x : ℝ,
      (𝓕⁻ f) x * Complex.exp (-Real.pi / (b + (ε : ℂ)) * x ^ 2)) (𝓝[>] 0)
        (𝓝 (∫ x : ℝ, (𝓕⁻ f) x * Complex.exp (-Real.pi / b * x ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖(𝓕⁻ f) x‖)
      ?_ ?_ (𝓕⁻ f).integrable.norm ?_
    · exact Eventually.of_forall (fun ε => by apply Continuous.aestronglyMeasurable; fun_prop)
    · filter_upwards [hre] with ε hε
      filter_upwards [] with x
      rw [norm_mul, div_eq_mul_inv]
      have hb' : 0 ≤ (b + (ε : ℂ))⁻¹.re := by
        rw [Complex.inv_re]
        exact div_nonneg hε.le (Complex.normSq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (norm_quadratic_exp_le_one hb' x)
        (norm_nonneg ((𝓕⁻ f) x))).trans_eq (mul_one _)
    · filter_upwards [] with x
      exact tendsto_const_nhds.mul (((tendsto_const_nhds.div hparam hb0).mul_const _).cexp)
  have hpow : Tendsto (fun ε : ℝ => 1 / (b + (ε : ℂ)) ^ (1 / 2 : ℂ))
      (𝓝[>] 0) (𝓝 (1 / b ^ (1 / 2 : ℂ))) := by
    apply tendsto_const_nhds.div
    · exact (continuousAt_cpow_const hbslit).tendsto.comp hparam
    · exact cpow_ne_zero_iff.mpr (Or.inl hb0)
  have hr := hpow.mul hintegral
  have hright := hr.congr' (hre.mono (fun ε hε => (quadratic_gaussian_pairing f hε).symm))
  exact tendsto_nhds_unique hleft hright

lemma cpow_pos_mul {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((t : ℂ) * z) ^ w = (t : ℂ) ^ w * z ^ w := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr ht.ne') hz),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'),
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul ht hz,
    ← Complex.ofReal_log ht.le, add_mul, Complex.exp_add]

lemma quadratic_factor {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) / ((t : ℂ) * (-I)) ^ (1 / 2 : ℂ) =
      Complex.exp ((Real.pi : ℂ) / 4 * I) := by
  have hs : (Real.sqrt t : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
    norm_num
  rw [cpow_pos_mul ht (neg_ne_zero.mpr I_ne_zero), hs, div_mul_eq_div_div,
    div_self (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr ht.ne'))),
    Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), Complex.log_neg_I,
    one_div, ← Complex.exp_neg]
  congr 1
  ring

lemma integral_fourierInv (f : 𝓢(ℝ, ℂ)) : (∫ x : ℝ, (𝓕⁻ f) x) = f 0 := by
  have he : (𝓕 ((𝓕⁻ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) 0 = f 0 := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  simpa [Real.fourier_eq] using he

lemma quadratic_stationary_identity (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) * (∫ x : ℝ, f x * Complex.exp (I * (Real.pi * t * x^2 : ℝ))) =
      Complex.exp ((Real.pi : ℂ) / 4 * I) *
        (∫ ξ : ℝ, (𝓕⁻ f) ξ * Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ))) := by
  have hb : 0 ≤ ((t : ℂ) * (-I)).re := by simp
  have hslit : (t : ℂ) * (-I) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simpa using ht.ne'
  have he := quadratic_boundary_pairing f hb hslit
  have hleft : ∀ x : ℝ, Complex.exp (-(Real.pi : ℂ) * ((t : ℂ) * (-I)) * x^2) =
      Complex.exp (I * (Real.pi * t * x^2 : ℝ)) := by
    intro x
    congr 1
    push_cast
    ring
  have hright : ∀ x : ℝ, Complex.exp (-(Real.pi : ℂ) / ((t : ℂ) * (-I)) * x^2) =
      Complex.exp (I * (-Real.pi / t * x^2 : ℝ)) := by
    intro x
    congr 1
    push_cast
    field_simp
    simp [I_sq]
    ring
  simp only [hleft, hright] at he
  rw [he, ← mul_assoc, ← div_eq_mul_one_div, quadratic_factor ht]

lemma quadratic_stationary_error (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    ‖(Real.sqrt t : ℂ) * (∫ x : ℝ, f x * Complex.exp (I * (Real.pi * t * x^2 : ℝ))) -
      Complex.exp ((Real.pi : ℂ) / 4 * I) * f 0‖ ≤
        (Real.pi / t) * (∫ ξ : ℝ, ξ^2 * ‖(𝓕⁻ f) ξ‖) := by
  rw [quadratic_stationary_identity f ht, ← mul_sub, norm_mul]
  have hnorm : ‖Complex.exp ((Real.pi : ℂ) / 4 * I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hnorm, one_mul, ← integral_fourierInv f]
  have hi : Integrable (fun ξ : ℝ => (𝓕⁻ f) ξ *
      Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ))) := by
    apply ((𝓕⁻ f).integrable (μ := volume)).mul_bdd
    · apply Continuous.aestronglyMeasurable
      fun_prop
    · filter_upwards [] with ξ
      have he : ‖Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ))‖ = 1 := by
        rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
      exact he.le
  rw [← integral_sub hi (𝓕⁻ f).integrable]
  have hd : Integrable (fun ξ : ℝ => ξ^2 * ‖(𝓕⁻ f) ξ‖) := by
    have hh := (𝓕⁻ f).integrable_pow_mul volume 2
    simpa only [Real.norm_eq_abs, sq_abs] using hh
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hd.const_mul (Real.pi / t))
  filter_upwards [] with ξ
  have heq : (𝓕⁻ f) ξ * Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ)) - (𝓕⁻ f) ξ =
      (𝓕⁻ f) ξ * (Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ)) - 1) := by ring
  rw [heq, norm_mul]
  have he := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -Real.pi / t * ξ^2)
  have he' : ‖Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ)) - 1‖ ≤
      Real.pi / t * ξ^2 := by
    convert he using 1
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_pos ht, abs_of_nonneg (sq_nonneg ξ)]
  calc
    ‖(𝓕⁻ f) ξ‖ * ‖Complex.exp (I * (-Real.pi / t * ξ^2 : ℝ)) - 1‖ ≤
        ‖(𝓕⁻ f) ξ‖ * (Real.pi / t * ξ^2) :=
      mul_le_mul_of_nonneg_left he' (norm_nonneg _)
    _ = _ := by ring

lemma quadratic_stationary_limit (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        (∫ x : ℝ, f x * Complex.exp (I * (Real.pi * t * x^2 : ℝ)))) atTop
      (𝓝 (Complex.exp ((Real.pi : ℂ) / 4 * I) * f 0)) := by
  have hlim : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
      (∫ x : ℝ, f x * Complex.exp (I * (Real.pi * t * x^2 : ℝ))) -
        Complex.exp ((Real.pi : ℂ) / 4 * I) * f 0) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact quadratic_stationary_error f ht
    · simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const
        (∫ ξ : ℝ, ξ^2 * ‖(𝓕⁻ f) ξ‖)
  simpa using hlim.add_const (Complex.exp ((Real.pi : ℂ) / 4 * I) * f 0)

lemma quadratic_stationary_uniform {A : Type*} (f : A → 𝓢(ℝ, ℂ)) (M : ℝ)
    (hM : ∀ a, (∫ ξ : ℝ, ξ^2 * ‖(𝓕⁻ (f a)) ξ‖) ≤ M) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
        (∫ x : ℝ, f a x * Complex.exp (I * (Real.pi * t * x^2 : ℝ))))
      (fun a => Complex.exp ((Real.pi : ℂ) / 4 * I) * f a 0) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hlim : Tendsto (fun t : ℝ => (Real.pi / t) * M) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const M
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds hε)] with t ht hεt
  intro a
  rw [dist_comm, dist_eq_norm]
  exact ((quadratic_stationary_error (f a) ht).trans
    (mul_le_mul_of_nonneg_left (hM a) (div_pos Real.pi_pos ht).le)).trans_lt hεt

lemma quadratic_stationary_compact {f : ℝ → ℂ} (hf : HasCompactSupport f)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        (∫ x : ℝ, f x * Complex.exp (I * (Real.pi * t * x^2 : ℝ)))) atTop
      (𝓝 (Complex.exp ((Real.pi : ℂ) / 4 * I) * f 0)) :=
  quadratic_stationary_limit (hf.toSchwartzMap hsm)

lemma continuous_stationary_constant :
    Continuous (fun f : 𝓢(ℝ, ℂ) => ∫ ξ : ℝ, ξ^2 * ‖(𝓕⁻ f) ξ‖) := by
  have hg : Function.HasTemperateGrowth (fun ξ : ℝ => ξ^2) := by fun_prop
  have he (f : 𝓢(ℝ, ℂ)) : (∫ ξ : ℝ, ξ^2 * ‖(𝓕⁻ f) ξ‖) =
      ‖((SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ => ξ^2)) (𝓕⁻ f)).toLp 1 volume‖ := by
    rw [SchwartzMap.norm_toLp_one]
    apply integral_congr_ae
    filter_upwards [] with ξ
    rw [SchwartzMap.smulLeftCLM_apply hg, norm_smul]
    simp [Real.norm_eq_abs]
  simp_rw [he]
  fun_prop

lemma quadratic_stationary_uniform_compact {A : Type*} [TopologicalSpace A]
    [CompactSpace A] (f : A → 𝓢(ℝ, ℂ)) (hf : Continuous f) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
        (∫ x : ℝ, f a x * Complex.exp (I * (Real.pi * t * x^2 : ℝ))))
      (fun a => Complex.exp ((Real.pi : ℂ) / 4 * I) * f a 0) atTop := by
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image
    (continuous_stationary_constant.comp hf).continuousOn
  apply quadratic_stationary_uniform f M
  intro a
  apply hM
  exact ⟨a, mem_univ a, rfl⟩

lemma quadratic_stationary_limit_neg (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        (∫ x : ℝ, f x * Complex.exp (-I * (Real.pi * t * x^2 : ℝ)))) atTop
      (𝓝 (Complex.exp (-(Real.pi : ℂ) / 4 * I) * f 0)) := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f
  have h := Complex.continuous_conj.continuousAt.tendsto.comp (quadratic_stationary_limit g)
  have hg (x : ℝ) : (starRingEnd ℂ) (g x) = f x := by
    simp [g, SchwartzMap.postcompCLM_apply]
  have he : (starRingEnd ℂ) (Complex.exp ((Real.pi : ℂ) / 4 * I)) =
      Complex.exp (-(Real.pi : ℂ) / 4 * I) := by
    rw [← Complex.exp_conj]
    congr 1
    have hm : (starRingEnd ℂ) (4 : ℂ) = 4 := by
      exact_mod_cast Complex.conj_ofReal (4 : ℝ)
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, hm]
    ring
  have hexp (r : ℝ) : (starRingEnd ℂ) (Complex.exp (I * (r : ℂ))) =
      Complex.exp (-I * (r : ℂ)) := by
    rw [← Complex.exp_conj]
    simp
  simpa only [Function.comp_def, map_mul, Complex.conj_ofReal, ← integral_conj,
    hg, he, hexp] using h

lemma quadratic_stationary_compact_neg {f : ℝ → ℂ} (hf : HasCompactSupport f)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        (∫ x : ℝ, f x * Complex.exp (-I * (Real.pi * t * x^2 : ℝ)))) atTop
      (𝓝 (Complex.exp (-(Real.pi : ℂ) / 4 * I) * f 0)) :=
  quadratic_stationary_limit_neg (hf.toSchwartzMap hsm)

lemma oscillatory_integral_parts {a b t : ℝ} (ht : t ≠ 0)
    {φ φ' : ℝ → ℝ} {B B' : ℝ → ℂ}
    (hφ : ∀ x ∈ uIcc a b, HasDerivAt φ (φ' x) x)
    (hB : ∀ x ∈ uIcc a b, HasDerivAt B (B' x) x)
    (hφ' : ContinuousOn φ' (uIcc a b))
    (hB' : IntervalIntegrable B' volume a b) :
    (∫ x in a..b, B x * (φ' x : ℂ) * Complex.exp (I * (t * φ x : ℝ))) =
      (1 / (I * (t : ℂ))) *
        (B b * Complex.exp (I * (t * φ b : ℝ)) -
          B a * Complex.exp (I * (t * φ a : ℝ)) -
            ∫ x in a..b, B' x * Complex.exp (I * (t * φ x : ℝ))) := by
  have hv (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun x => Complex.exp (I * (t * φ x : ℝ)))
        (Complex.exp (I * (t * φ x : ℝ)) * (I * (t * φ' x : ℝ))) x := by
    exact (((hφ x hx).const_mul t).ofReal_comp.const_mul I).cexp
  have hφc : ContinuousOn φ (uIcc a b) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hvi : IntervalIntegrable
      (fun x => Complex.exp (I * (t * φ x : ℝ)) * (I * (t * φ' x : ℝ))) volume a b := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul hB hv hB' hvi
  have hj : (∫ x in a..b, B x * (Complex.exp (I * (t * φ x : ℝ)) *
      (I * (t * φ' x : ℝ)))) = (I * (t : ℂ)) *
        (∫ x in a..b, B x * (φ' x : ℂ) * Complex.exp (I * (t * φ x : ℝ))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    ring
  rw [hj] at he
  rw [← he]
  field_simp [ofReal_ne_zero.mpr ht]

lemma oscillatory_integral_bound {a b t : ℝ} (hab : a ≤ b) (ht : t ≠ 0)
    {φ φ' : ℝ → ℝ} {B B' : ℝ → ℂ}
    (hφ : ∀ x ∈ uIcc a b, HasDerivAt φ (φ' x) x)
    (hB : ∀ x ∈ uIcc a b, HasDerivAt B (B' x) x)
    (hφ' : ContinuousOn φ' (uIcc a b))
    (hB' : IntervalIntegrable B' volume a b) :
    ‖∫ x in a..b, B x * (φ' x : ℂ) * Complex.exp (I * (t * φ x : ℝ))‖ ≤
      (1 / |t|) * (‖B b‖ + ‖B a‖ + ∫ x in a..b, ‖B' x‖) := by
  rw [oscillatory_integral_parts ht hφ hB hφ' hB', norm_mul]
  have he (r : ℝ) : ‖Complex.exp (I * (r : ℂ))‖ = 1 := by
    rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
  have hc : ‖1 / (I * (t : ℂ))‖ = 1 / |t| := by simp
  rw [hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ‖B b * Complex.exp (I * (t * φ b : ℝ)) -
      B a * Complex.exp (I * (t * φ a : ℝ)) -
        ∫ x in a..b, B' x * Complex.exp (I * (t * φ x : ℝ))‖ ≤
      ‖B b * Complex.exp (I * (t * φ b : ℝ)) -
        B a * Complex.exp (I * (t * φ a : ℝ))‖ +
          ‖∫ x in a..b, B' x * Complex.exp (I * (t * φ x : ℝ))‖ := norm_sub_le _ _
    _ ≤ (‖B b‖ + ‖B a‖) + ∫ x in a..b, ‖B' x‖ := by
      apply add_le_add
      · simpa only [norm_mul, he, mul_one] using
          norm_sub_le (B b * Complex.exp (I * (t * φ b : ℝ)))
            (B a * Complex.exp (I * (t * φ a : ℝ)))
      · simpa only [norm_mul, he, mul_one] using
          intervalIntegral.norm_integral_le_integral_norm hab
            (f := fun x => B' x * Complex.exp (I * (t * φ x : ℝ)))

lemma reciprocal_variation {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {q q' : ℝ → ℝ}
    (hq : ∀ x ∈ Icc a b, HasDerivAt q (q' x) x)
    (hqc : ContinuousOn q' (Icc a b))
    (hsep : ∀ x ∈ Icc a b, r ≤ |q x|) :
    (∫ x in a..b, q' x / q x ^ 2) = (q a)⁻¹ - (q b)⁻¹ ∧
      (∫ x in a..b, q' x / q x ^ 2) ≤ 2 / r := by
  have hne (x : ℝ) (hx : x ∈ Icc a b) : q x ≠ 0 := by
    intro hz
    have := hsep x hx
    simp only [hz, abs_zero] at this
    linarith
  have hc : ContinuousOn q (Icc a b) :=
    fun x hx => (hq x hx).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun x => q' x / q x ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hqc.div (hc.pow 2) (fun x hx => pow_ne_zero _ (hne x hx))
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => -(q x)⁻¹) (q' x / q x ^ 2) x := by
    rw [uIcc_of_le hab]
    intro x hx
    simpa only [Pi.neg_apply, Pi.inv_apply, neg_div, neg_neg] using!
      ((hq x hx).inv (hne x hx)).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simp only [sub_neg_eq_add, neg_add_eq_sub] at he
  refine ⟨he, ?_⟩
  rw [he]
  have bound (x : ℝ) (hx : x ∈ Icc a b) : |(q x)⁻¹| ≤ 1 / r := by
    rw [abs_inv, one_div]
    exact inv_anti₀ hr (hsep x hx)
  calc
    (q a)⁻¹ - (q b)⁻¹ ≤ |(q a)⁻¹| + |(q b)⁻¹| := by
      linarith [le_abs_self ((q a)⁻¹), neg_le_abs ((q b)⁻¹)]
    _ ≤ 1 / r + 1 / r := add_le_add (bound a ⟨le_rfl, hab⟩) (bound b ⟨hab, le_rfl⟩)
    _ = 2 / r := by ring

lemma nonstationary_monotone_bound {a b t r C₀ C₁ : ℝ}
    (hab : a ≤ b) (ht : t ≠ 0) (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {φ q q' : ℝ → ℝ} {A A' : ℝ → ℂ}
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (q x) x)
    (hq : ∀ x ∈ Icc a b, HasDerivAt q (q' x) x)
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (A' x) x)
    (hqc : ContinuousOn q' (Icc a b)) (hAc : ContinuousOn A' (Icc a b))
    (hqpos : ∀ x ∈ Icc a b, 0 ≤ q' x)
    (hsep : ∀ x ∈ Icc a b, r ≤ |q x|)
    (hAb : ∀ x ∈ Icc a b, ‖A x‖ ≤ C₀)
    (hA'b : ∀ x ∈ Icc a b, ‖A' x‖ ≤ C₁) :
    ‖∫ x in a..b, A x * Complex.exp (I * (t * φ x : ℝ))‖ ≤
      (4 * C₀ + (b - a) * C₁) / (|t| * r) := by
  have hne (x : ℝ) (hx : x ∈ Icc a b) : q x ≠ 0 := by
    intro hz
    have := hsep x hx
    simp only [hz, abs_zero] at this
    linarith
  have hc : ContinuousOn q (Icc a b) :=
    fun x hx => (hq x hx).continuousAt.continuousWithinAt
  have hAf : ContinuousOn A (Icc a b) :=
    fun x hx => (hA x hx).continuousAt.continuousWithinAt
  let B := fun x => A x / (q x : ℂ)
  let B' := fun x => A' x / (q x : ℂ) - A x * (q' x / q x ^ 2 : ℝ)
  have hB : ∀ x ∈ uIcc a b, HasDerivAt B (B' x) x := by
    rw [uIcc_of_le hab]
    intro x hx
    have he : B' x = (A' x * (q x : ℂ) - A x * (q' x : ℂ)) / (q x : ℂ)^2 := by
      dsimp only [B']
      push_cast
      field_simp [ofReal_ne_zero.mpr (hne x hx)]
    rw [he]
    exact (hA x hx).div (hq x hx).ofReal_comp (ofReal_ne_zero.mpr (hne x hx))
  have hBc : ContinuousOn B' (Icc a b) := by
    dsimp [B']
    exact (hAc.div (Complex.continuous_ofReal.comp_continuousOn hc) (fun x hx => ofReal_ne_zero.mpr (hne x hx))).sub
      (hAf.mul (Complex.continuous_ofReal.comp_continuousOn
        (hqc.div (hc.pow 2) (fun x hx => pow_ne_zero _ (hne x hx)))))
  have hBi : IntervalIntegrable B' volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hBc
  have hbound (x : ℝ) (hx : x ∈ Icc a b) : ‖B x‖ ≤ C₀ / r := by
    dsimp [B]
    rw [norm_div, norm_real, Real.norm_eq_abs]
    exact div_le_div₀ hC₀ (hAb x hx) hr (hsep x hx)
  have hbound' (x : ℝ) (hx : x ∈ Icc a b) :
      ‖B' x‖ ≤ C₁ / r + C₀ * (q' x / q x ^ 2) := by
    dsimp [B']
    calc
      ‖A' x / (q x : ℂ) - A x * (q' x / q x ^ 2 : ℝ)‖ ≤
        ‖A' x / (q x : ℂ)‖ + ‖A x * (q' x / q x ^ 2 : ℝ)‖ := norm_sub_le _ _
      _ ≤ C₁ / r + C₀ * (q' x / q x ^ 2) := by
        apply add_le_add
        · rw [norm_div, norm_real, Real.norm_eq_abs]
          exact div_le_div₀ hC₁ (hA'b x hx) hr (hsep x hx)
        · rw [norm_mul, norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (hqpos x hx) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hAb x hx)
            (div_nonneg (hqpos x hx) (sq_nonneg _))
  have hiq : IntervalIntegrable (fun x => q' x / q x ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hqc.div (hc.pow 2) (fun x hx => pow_ne_zero _ (hne x hx))
  have hint : (∫ x in a..b, ‖B' x‖) ≤ (b - a) * (C₁ / r) + C₀ * (2 / r) := by
    calc
      (∫ x in a..b, ‖B' x‖) ≤ (∫ x in a..b, C₁ / r + C₀ * (q' x / q x ^ 2)) :=
        intervalIntegral.integral_mono_on hab hBi.norm
          ((intervalIntegrable_const).add (hiq.const_mul C₀)) hbound'
      _ = (b - a) * (C₁ / r) + C₀ * (∫ x in a..b, q' x / q x ^ 2) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hiq.const_mul C₀),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
        (reciprocal_variation hab hr hq hqc hsep).2 hC₀) _
  have heq : (∫ x in a..b, B x * (q x : ℂ) * Complex.exp (I * (t * φ x : ℝ))) =
      (∫ x in a..b, A x * Complex.exp (I * (t * φ x : ℝ))) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    simp only [B, div_mul_cancel₀ (A x) (ofReal_ne_zero.mpr (hne x hx))]
  have hh := oscillatory_integral_bound hab ht
    (φ := φ) (φ' := q) (B := B) (B' := B')
    (by simpa only [uIcc_of_le hab] using hφ) hB
    (by simpa only [uIcc_of_le hab] using hc) hBi
  rw [heq] at hh
  calc
    _ ≤ _ := hh
    _ ≤ (1 / |t|) * (C₀ / r + C₀ / r + ((b-a) * (C₁/r) + C₀ * (2/r))) := by
      gcongr
      · exact hbound b ⟨hab, le_rfl⟩
      · exact hbound a ⟨le_rfl, hab⟩
    _ = _ := by ring

lemma cubic_taylor_estimate {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ)
    {v x M : ℝ} (hv : deriv φ v = 0)
    (hM : ∀ u ∈ uIcc v x, |iteratedDeriv 3 φ u| ≤ M) :
    |φ x - φ v - (iteratedDeriv 2 φ v) / 2 * (x - v)^2| ≤
      M * |x - v|^3 / 6 := by
  by_cases h : v = x
  · subst x
    simp
  have hu := uniqueDiffOn_uIcc h
  have ht : taylorWithinEval φ 2 (uIcc v x) v x =
      φ v + (iteratedDeriv 2 φ v) / 2 * (x - v)^2 := by
    rw [taylorWithinEval_succ φ 1, taylorWithinEval_succ φ 0, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.of_le (by norm_num)).contDiffAt (left_mem_uIcc),
      iteratedDerivWithin_eq_iteratedDeriv hu (hφ.of_le (by norm_num)).contDiffAt (left_mem_uIcc)]
    simp only [iteratedDeriv_one, hv, zero_add, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, Nat.cast_zero, one_mul, pow_one, smul_eq_mul, mul_zero, add_zero]
    ring
  obtain ⟨u, hu', he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) h hφ.contDiffOn
  rw [ht] at he
  have hu'' : u ∈ uIcc v x := ⟨hu'.1.le, hu'.2.le⟩
  norm_num at he
  rw [show φ x - φ v - iteratedDeriv 2 φ v / 2 * (x-v)^2 =
    φ x - (φ v + iteratedDeriv 2 φ v / 2 * (x-v)^2) by ring, he,
      abs_div, abs_mul, abs_pow]
  norm_num
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM u hu'') (by positivity)) (by norm_num)

lemma norm_exp_imag_sub_le (s t : ℝ) :
    ‖Complex.exp (I * (s : ℂ)) - Complex.exp (I * (t : ℂ))‖ ≤ |s - t| := by
  have he : Complex.exp (I * (s : ℂ)) - Complex.exp (I * (t : ℂ)) =
      Complex.exp (I * (t : ℂ)) * (Complex.exp (I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := s-t)

lemma local_stationary_comparison {φ : ℝ → ℝ} {A : ℝ → ℂ}
    (hφ : ContDiff ℝ 3 φ) (hA : ContDiff ℝ 1 A)
    {r t C₀ C₁ M : ℝ} (hr : 0 ≤ r) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hzero : φ 0 = 0) (hcrit : deriv φ 0 = 0) (hsecond : iteratedDeriv 2 φ 0 = 2 * Real.pi)
    (hM : ∀ x ∈ Icc (-r) r, |iteratedDeriv 3 φ x| ≤ M)
    (hAb : ‖A 0‖ ≤ C₀) (hA'b : ∀ x ∈ Icc (-r) r, ‖deriv A x‖ ≤ C₁) :
    ‖(∫ x in -r..r, A x * Complex.exp (I * (t * φ x : ℝ))) -
        A 0 * (∫ x in -r..r, Complex.exp (I * (Real.pi * t * x^2 : ℝ)))‖ ≤
      2 * r * (C₁ * r + C₀ * (|t| * M * r^3 / 6)) := by
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr⟩
  have ha (x : ℝ) (hx : x ∈ Icc (-r) r) : ‖A x - A 0‖ ≤ C₁ * r := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hA.differentiable (by norm_num) x) hA'b (convex_Icc (-r) r) h0 hx
    simp only [sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hC₁)
  have hp (x : ℝ) (hx : x ∈ Icc (-r) r) : |φ x - Real.pi * x^2| ≤ M * r^3 / 6 := by
    have h := cubic_taylor_estimate hφ hcrit (fun u hu => hM u (uIcc_subset_Icc h0 hx hu))
    simp only [hzero, hsecond, sub_zero, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    calc
      |φ x - Real.pi * x^2| ≤ M * |x|^3 / 6 := by convert h using 1
      _ ≤ _ := by gcongr; exact abs_le.mpr hx
  have hc₁ : IntervalIntegrable (fun x => A x * Complex.exp (I * (t * φ x : ℝ))) volume (-r) r := by
    apply Continuous.intervalIntegrable
    have := hA.continuous
    have := hφ.continuous
    fun_prop
  have hc₂ : IntervalIntegrable (fun x => A 0 * Complex.exp (I * (Real.pi * t * x^2 : ℝ))) volume (-r) r := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc₁ hc₂]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -r) (b := r) (C := C₁*r + C₀*(|t| *M*r^3/6))
    (f := fun x => A x * Complex.exp (I * (t * φ x : ℝ)) -
      A 0 * Complex.exp (I * (Real.pi * t * x^2 : ℝ)))
  have hpoint (x : ℝ) (hx : x ∈ Icc (-r) r) :
      ‖A x * Complex.exp (I * (t * φ x : ℝ)) -
        A 0 * Complex.exp (I * (Real.pi * t * x^2 : ℝ))‖ ≤
          C₁*r + C₀*(|t| *M*r^3/6) := by
    have heq : A x * Complex.exp (I * (t * φ x : ℝ)) -
        A 0 * Complex.exp (I * (Real.pi * t * x^2 : ℝ)) =
        (A x - A 0) * Complex.exp (I * (t * φ x : ℝ)) +
        A 0 * (Complex.exp (I * (t * φ x : ℝ)) -
          Complex.exp (I * (Real.pi * t * x^2 : ℝ))) := by ring
    rw [heq]
    calc
      _ ≤ ‖(A x - A 0) * Complex.exp (I * (t * φ x : ℝ))‖ +
        ‖A 0 * (Complex.exp (I * (t * φ x : ℝ)) -
          Complex.exp (I * (Real.pi * t * x^2 : ℝ)))‖ := norm_add_le _ _
      _ ≤ C₁*r + C₀*(|t| *M*r^3/6) := by
        apply add_le_add
        · rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact ha x hx
        · rw [norm_mul]
          apply mul_le_mul hAb _ (norm_nonneg _) hC₀
          calc
            _ ≤ |t * φ x - Real.pi * t * x^2| := norm_exp_imag_sub_le _ _
            _ = |t| * |φ x - Real.pi * x^2| := by rw [← abs_mul]; congr 1; ring
            _ ≤ |t| * (M*r^3/6) := mul_le_mul_of_nonneg_left (hp x hx) (abs_nonneg _)
            _ = _ := by ring
  specialize hh (fun x hx => hpoint x (by
    rw [uIoc_of_le (by linarith : -r ≤ r)] at hx
    exact ⟨hx.1.le, hx.2⟩))
  convert hh using 1
  rw [abs_of_nonneg (by linarith : 0 ≤ r - -r)]
  ring

lemma derivative_coercive {q : ℝ → ℝ} {R c : ℝ}
    (hR : 0 ≤ R) (hq : Differentiable ℝ q) (hq0 : q 0 = 0)
    (hc : ∀ x ∈ Icc (-R) R, c ≤ deriv q x) :
    ∀ x ∈ Icc (-R) R, c * |x| ≤ |q x| := by
  intro x hx
  have h := (convex_Icc (-R) R).mul_sub_le_image_sub_of_le_deriv
    hq.continuous.continuousOn hq.differentiableOn
    (fun x hx => hc x (interior_subset hx))
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
  rcases le_total 0 x with hp | hn
  · have hh := h 0 h0 x hx hp
    rw [hq0, sub_zero, sub_zero] at hh
    rw [abs_of_nonneg hp]
    exact hh.trans (le_abs_self _)
  · have hh := h x hx 0 h0 hn
    rw [hq0, zero_sub, zero_sub] at hh
    rw [abs_of_nonpos hn]
    exact hh.trans (neg_le_abs _)

lemma normalized_phase_tail {φ : ℝ → ℝ} {A : ℝ → ℂ}
    (hφ : ContDiff ℝ 3 φ) (hA : ContDiff ℝ 2 A)
    {a b R c r t C₀ C₁ : ℝ}
    (hab : a ≤ b) (ha : -R ≤ a) (hb : b ≤ R) (ht : t ≠ 0) (hr : 0 < r)
    (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hcrit : deriv φ 0 = 0)
    (hsecond : ∀ x ∈ Icc (-R) R, c ≤ iteratedDeriv 2 φ x)
    (hsep : ∀ x ∈ Icc a b, r ≤ |x|)
    (hAb : ∀ x ∈ Icc (-R) R, ‖A x‖ ≤ C₀)
    (hA'b : ∀ x ∈ Icc (-R) R, ‖deriv A x‖ ≤ C₁) :
    ‖∫ x in a..b, A x * Complex.exp (I * (t * φ x : ℝ))‖ ≤
      (4 * C₀ + 2 * R * C₁) / (|t| * (c * r)) := by
  have hR : 0 ≤ R := by linarith
  have hsub : Icc a b ⊆ Icc (-R) R := Icc_subset_Icc ha hb
  have hq : ContDiff ℝ 2 (deriv φ) := by simpa using (hφ.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).deriv'
  have hqa : Differentiable ℝ (deriv φ) := hq.differentiable (by norm_num)
  have hd : ∀ x, deriv (deriv φ) x = iteratedDeriv 2 φ x := by
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hco := derivative_coercive hR hqa hcrit (by simpa only [hd] using hsecond)
  have h := nonstationary_monotone_bound hab ht (mul_pos hc hr) hC₀ hC₁
    (φ := φ) (q := deriv φ) (q' := deriv (deriv φ)) (A := A) (A' := deriv A)
    (fun x _ => (hφ.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hqa x).hasDerivAt)
    (fun x _ => (hA.differentiable (by norm_num) x).hasDerivAt)
    (hq.continuous_deriv (by norm_num)).continuousOn
    (hA.continuous_deriv (by norm_num)).continuousOn
    (fun x hx => hc.le.trans (by simpa only [hd] using hsecond x (hsub hx)))
    (fun x hx => (mul_le_mul_of_nonneg_left (hsep x hx) hc.le).trans (hco x (hsub hx)))
    (fun x hx => hAb x (hsub hx)) (fun x hx => hA'b x (hsub hx))
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr
  linarith

lemma quadratic_phase_deriv (x : ℝ) : deriv (fun x : ℝ => Real.pi*x^2) x = 2*Real.pi*x := by
  convert ((hasDerivAt_id x).pow 2).const_mul Real.pi |>.deriv using 1 <;>
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, mul_one]; ring

lemma quadratic_phase_second (x : ℝ) : iteratedDeriv 2 (fun x : ℝ => Real.pi*x^2) x = 2*Real.pi := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [show deriv (fun x : ℝ => Real.pi*x^2) = fun x => 2*Real.pi*x from funext quadratic_phase_deriv]
  exact ((hasDerivAt_id x).const_mul (2*Real.pi)).deriv.trans (mul_one _)

lemma interval_three_parts {F : ℝ → ℂ} (hF : Continuous F) (R r : ℝ) :
    (∫ x in -R..R, F x) = ((∫ x in -R..-r, F x) + (∫ x in -r..r, F x)) +
      (∫ x in r..R, F x) := by
  rw [intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]

lemma stationary_interval_comparison {φ : ℝ → ℝ} {A : ℝ → ℂ}
    (hφ : ContDiff ℝ 3 φ) (hA : ContDiff ℝ 2 A)
    {R c r t C₀ C₁ M : ℝ} (hr : 0 < r) (hrR : r ≤ R) (ht : t ≠ 0)
    (hc : 0 < c) (hπ : c ≤ 2 * Real.pi)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hzero : φ 0 = 0) (hcrit : deriv φ 0 = 0)
    (hsecond0 : iteratedDeriv 2 φ 0 = 2 * Real.pi)
    (hsecond : ∀ x ∈ Icc (-R) R, c ≤ iteratedDeriv 2 φ x)
    (hM : ∀ x ∈ Icc (-R) R, |iteratedDeriv 3 φ x| ≤ M)
    (hAb : ∀ x ∈ Icc (-R) R, ‖A x‖ ≤ C₀)
    (hA'b : ∀ x ∈ Icc (-R) R, ‖deriv A x‖ ≤ C₁) :
    ‖(∫ x in -R..R, A x * Complex.exp (I * (t * φ x : ℝ))) -
        A 0 * (∫ x in -R..R, Complex.exp (I * (Real.pi * t * x^2 : ℝ)))‖ ≤
      2 * r * (C₁ * r + C₀ * (|t| * M * r^3 / 6)) +
        4 * ((4*C₀ + 2*R*C₁) / (|t| * (c*r))) := by
  have hR : 0 ≤ R := hr.le.trans hrR
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
  have hsub : Icc (-r) r ⊆ Icc (-R) R := Icc_subset_Icc (neg_le_neg hrR) hrR
  let F : ℝ → ℂ := fun x => A x * Complex.exp (I * (t * φ x : ℝ))
  let Q : ℝ → ℂ := fun x => A 0 * Complex.exp (I * (t * (Real.pi * x^2) : ℝ))
  let K := (4*C₀ + 2*R*C₁) / (|t| * (c*r))
  have hFc : Continuous F := by have := hA.continuous; have := hφ.continuous; fun_prop
  have hQc : Continuous Q := by fun_prop
  have hFL : ‖∫ x in -R..-r, F x‖ ≤ K :=
    normalized_phase_tail hφ hA (neg_le_neg hrR) le_rfl (by linarith) ht hr hc hC₀ hC₁
      hcrit hsecond (fun x hx => by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]) hAb hA'b
  have hFR : ‖∫ x in r..R, F x‖ ≤ K :=
    normalized_phase_tail hφ hA hrR (by linarith) le_rfl ht hr hc hC₀ hC₁
      hcrit hsecond (fun x hx => (le_abs_self x).trans' hx.1) hAb hA'b
  have hqsm : ContDiff ℝ 3 (fun x : ℝ => Real.pi*x^2) := by fun_prop
  have hq0 : deriv (fun x : ℝ => Real.pi*x^2) 0 = 0 := by rw [quadratic_phase_deriv]; ring
  have hqsec : ∀ x ∈ Icc (-R) R, c ≤ iteratedDeriv 2 (fun x : ℝ => Real.pi*x^2) x := by
    intro x _; rwa [quadratic_phase_second]
  have hB : ContDiff ℝ 2 (fun _ : ℝ => A 0) := contDiff_const
  have hBb : ∀ x ∈ Icc (-R) R, ‖(fun _ : ℝ => A 0) x‖ ≤ C₀ := fun _ _ => hAb 0 h0
  have hB'b : ∀ x ∈ Icc (-R) R, ‖deriv (fun _ : ℝ => A 0) x‖ ≤ C₁ := by
    intro x _; simpa using hC₁
  have hQL : ‖∫ x in -R..-r, Q x‖ ≤ K :=
    normalized_phase_tail hqsm hB (neg_le_neg hrR) le_rfl (by linarith) ht hr hc hC₀ hC₁
      hq0 hqsec (fun x hx => by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]) hBb hB'b
  have hQR : ‖∫ x in r..R, Q x‖ ≤ K :=
    normalized_phase_tail hqsm hB hrR (by linarith) le_rfl ht hr hc hC₀ hC₁
      hq0 hqsec (fun x hx => (le_abs_self x).trans' hx.1) hBb hB'b
  have hlocal := local_stationary_comparison hφ (hA.of_le (by norm_num))
    hr.le hC₀ hC₁ hM₀ hzero hcrit hsecond0
    (fun x hx => hM x (hsub hx)) (hAb 0 h0) (fun x hx => hA'b x (hsub hx)) (t := t)
  have heQ (a b : ℝ) : (∫ x in a..b, Q x) =
      A 0 * (∫ x in a..b, Complex.exp (I * (Real.pi * t * x^2 : ℝ))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _; dsimp [Q]; congr 3; ring_nf
  rw [← heQ, interval_three_parts hFc R r, interval_three_parts hQc R r]
  rw [← heQ (-r) r] at hlocal
  have he : ((∫ x in -R..-r, F x) + (∫ x in -r..r, F x) + (∫ x in r..R, F x)) -
      ((∫ x in -R..-r, Q x) + (∫ x in -r..r, Q x) + (∫ x in r..R, Q x)) =
      ((∫ x in -r..r, F x) - (∫ x in -r..r, Q x)) +
        ((∫ x in -R..-r, F x) - (∫ x in -R..-r, Q x)) +
        ((∫ x in r..R, F x) - (∫ x in r..R, Q x)) := by ring
  rw [he]
  calc
    _ ≤ (‖(∫ x in -r..r, F x) - (∫ x in -r..r, Q x)‖ +
      ‖(∫ x in -R..-r, F x) - (∫ x in -R..-r, Q x)‖) +
      ‖(∫ x in r..R, F x) - (∫ x in r..R, Q x)‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2*r*(C₁*r+C₀*(|t| *M*r^3/6)) + (K+K)) + (K+K) := by
      exact add_le_add (add_le_add hlocal ((norm_sub_le _ _).trans (add_le_add hFL hQL)))
        ((norm_sub_le _ _).trans (add_le_add hFR hQR))
    _ = _ := by dsimp [K]; ring

lemma stationary_interval_scaled_comparison {φ : ℝ → ℝ} {A : ℝ → ℂ}
    (hφ : ContDiff ℝ 3 φ) (hA : ContDiff ℝ 2 A)
    {R c s C₀ C₁ M : ℝ} (hs : 0 < s) (hrR : 1/s^4 ≤ R)
    (hc : 0 < c) (hπ : c ≤ 2 * Real.pi)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hzero : φ 0 = 0) (hcrit : deriv φ 0 = 0)
    (hsecond0 : iteratedDeriv 2 φ 0 = 2 * Real.pi)
    (hsecond : ∀ x ∈ Icc (-R) R, c ≤ iteratedDeriv 2 φ x)
    (hM : ∀ x ∈ Icc (-R) R, |iteratedDeriv 3 φ x| ≤ M)
    (hAb : ∀ x ∈ Icc (-R) R, ‖A x‖ ≤ C₀)
    (hA'b : ∀ x ∈ Icc (-R) R, ‖deriv A x‖ ≤ C₁) :
    ‖(Real.sqrt (s^10) : ℂ) * ((∫ x in -R..R, A x * Complex.exp (I * (s^10 * φ x : ℝ))) -
        A 0 * (∫ x in -R..R, Complex.exp (I * (Real.pi * s^10 * x^2 : ℝ))))‖ ≤
      2*C₁/s^3 + C₀*M/(3*s) + 4*(4*C₀+2*R*C₁)/(c*s) := by
  have he : Real.sqrt (s^10) = s^5 := by
    rw [show s^10 = (s^5)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [norm_mul, norm_real, Real.norm_eq_abs, he, abs_of_pos (pow_pos hs 5)]
  have h := stationary_interval_comparison hφ hA (by positivity : 0 < 1/s^4) hrR
    (pow_ne_zero 10 hs.ne') hc hπ hC₀ hC₁ hM₀ hzero hcrit hsecond0 hsecond hM hAb hA'b
  have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s^5)
  refine hh.trans_eq ?_
  rw [abs_of_pos (pow_pos hs 10)]
  field_simp
  ring

lemma stationary_interval_comparison_uniform {α : Type*} {φ : α → ℝ → ℝ} {A : α → ℝ → ℂ}
    (hφ : ∀ a, ContDiff ℝ 3 (φ a)) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {R c C₀ C₁ M : ℝ} (hR : 0 < R) (hc : 0 < c) (hπ : c ≤ 2 * Real.pi)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hzero : ∀ a, φ a 0 = 0) (hcrit : ∀ a, deriv (φ a) 0 = 0)
    (hsecond0 : ∀ a, iteratedDeriv 2 (φ a) 0 = 2 * Real.pi)
    (hsecond : ∀ a x, x ∈ Icc (-R) R → c ≤ iteratedDeriv 2 (φ a) x)
    (hM : ∀ a x, x ∈ Icc (-R) R → |iteratedDeriv 3 (φ a) x| ≤ M)
    (hAb : ∀ a x, x ∈ Icc (-R) R → ‖A a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc (-R) R → ‖deriv (A a) x‖ ≤ C₁) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
      ((∫ x in -R..R, A a x * Complex.exp (I * (t * φ a x : ℝ))) -
        A a 0 * (∫ x in -R..R, Complex.exp (I * (Real.pi * t * x^2 : ℝ)))))
      (fun _ => 0) atTop := by
  let s : ℝ → ℝ := fun t => t ^ ((10 : ℝ)⁻¹)
  have hst : Tendsto s atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hr : Tendsto (fun t : ℝ => 1/(s t)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hst)
  have hlim : Tendsto (fun t : ℝ =>
      2*C₁/(s t)^3 + C₀*M/(3*(s t)) + 4*(4*C₀+2*R*C₁)/(c*(s t))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun t => 2*C₁/(s t)^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hst)
    have h₂ : Tendsto (fun t => C₀*M/(3*(s t))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) hst)
    have h₃ : Tendsto (fun t => 4*(4*C₀+2*R*C₁)/(c*(s t))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hc hst)
    simpa only [add_zero] using Tendsto.add (Tendsto.add h₁ h₂) h₃
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hr.eventually (gt_mem_nhds hR),
    hlim.eventually (gt_mem_nhds hε)] with t ht htR htε
  intro a
  have hs : 0 < s t := Real.rpow_pos_of_pos ht _
  have he : (s t)^10 = t := Real.rpow_inv_natCast_pow ht.le (by norm_num)
  rw [dist_comm, dist_zero_right]
  have hh := stationary_interval_scaled_comparison (hφ a) (hA a) hs htR.le hc hπ hC₀ hC₁ hM₀
    (hzero a) (hcrit a) (hsecond0 a) (hsecond a) (hM a) (hAb a) (hA'b a)
  rw [he] at hh
  exact hh.trans_lt htε

lemma quadratic_phase_third (x : ℝ) : iteratedDeriv 3 (fun x : ℝ => Real.pi*x^2) x = 0 := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 2 (fun x : ℝ => Real.pi*x^2) = fun _ => 2*Real.pi from funext quadratic_phase_second]
  exact deriv_const x (2*Real.pi)

lemma quadratic_interval_limit {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
      (∫ x in -R..R, Complex.exp (I * (Real.pi * t * x^2 : ℝ)))) atTop
      (𝓝 (Complex.exp ((Real.pi : ℂ) / 4 * I))) := by
  let b : ContDiffBump (0 : ℝ) := ⟨R/4, R/2, by positivity, by linarith⟩
  let B : ℝ → ℂ := fun x => (b x : ℂ)
  have hBsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B := by
    exact Complex.ofRealCLM.contDiff.comp b.contDiff
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have hB0 : B 0 = 1 := by
    dsimp [B]
    rw [b.one_of_mem_closedBall (by simp [b]; positivity)]
    exact ofReal_one
  have hBb (x : ℝ) : ‖B x‖ ≤ 1 := by
    simp only [B, norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact b.le_one
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hBsm.continuous_deriv (by norm_num)).continuousOn (s := Icc (-R) R)
  have hC₁pos : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 h0)
  have hQsm : ContDiff ℝ 3 (fun x : ℝ => Real.pi*x^2) := by fun_prop
  have hQ0 : deriv (fun x : ℝ => Real.pi*x^2) 0 = 0 := by rw [quadratic_phase_deriv]; ring
  have hu := stationary_interval_comparison_uniform
    (α := Unit) (φ := fun _ x => Real.pi*x^2) (A := fun _ => B)
    (fun _ => hQsm) (fun _ => hBsm.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) hR
    (c := 2*Real.pi) (by positivity) le_rfl (C₀ := 1) (by norm_num) hC₁pos
    (M := 0) (by norm_num) (fun _ => by simp) (fun _ => hQ0)
    (fun _ => quadratic_phase_second 0)
    (fun _ x _ => by rw [quadratic_phase_second])
    (fun _ x _ => by rw [quadratic_phase_third]; simp)
    (fun _ x _ => hBb x) (fun _ x hx => hC₁ x hx)
  have hdiff := hu.tendsto_at ()
  simp only [hB0, one_mul] at hdiff
  have hsupport : Function.support B ⊆ Ioc (-R) R := by
    intro x hx
    have hbx : x ∈ Function.support (b : ℝ → ℝ) := by
      simpa only [Function.mem_support, B, ofReal_ne_zero] using hx
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hbx
    dsimp [b] at hbx
    exact ⟨by linarith [hbx.1], by linarith [hbx.2]⟩
  have hint (t : ℝ) : (∫ x in -R..R, B x * Complex.exp (I * (Real.pi*t*x^2 : ℝ))) =
      (∫ x : ℝ, B x * Complex.exp (I * (Real.pi*t*x^2 : ℝ))) :=
    intervalIntegral.integral_eq_integral_of_support_subset
      ((Function.support_mul_subset_left _ _).trans hsupport)
  have hbcomp : HasCompactSupport B := b.hasCompactSupport.comp_left ofReal_zero
  have hBlim := quadratic_stationary_compact hbcomp hBsm
  simp only [hB0, mul_one] at hBlim
  simp_rw [← hint] at hBlim
  have he (t x : ℝ) : t*(Real.pi*x^2) = Real.pi*t*x^2 := by ring
  simp only [he] at hdiff
  have hh := hBlim.sub hdiff
  simp only [sub_zero] at hh
  convert hh using 1
  ext t
  ring

lemma stationary_normalized_uniform {α : Type*} {φ : α → ℝ → ℝ} {A : α → ℝ → ℂ}
    (hφ : ∀ a, ContDiff ℝ 3 (φ a)) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {R c C₀ C₁ M : ℝ} (hR : 0 < R) (hc : 0 < c) (hπ : c ≤ 2 * Real.pi)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hzero : ∀ a, φ a 0 = 0) (hcrit : ∀ a, deriv (φ a) 0 = 0)
    (hsecond0 : ∀ a, iteratedDeriv 2 (φ a) 0 = 2 * Real.pi)
    (hsecond : ∀ a x, x ∈ Icc (-R) R → c ≤ iteratedDeriv 2 (φ a) x)
    (hM : ∀ a x, x ∈ Icc (-R) R → |iteratedDeriv 3 (φ a) x| ≤ M)
    (hAb : ∀ a x, x ∈ Icc (-R) R → ‖A a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc (-R) R → ‖deriv (A a) x‖ ≤ C₁) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
      (∫ x in -R..R, A a x * Complex.exp (I * (t * φ a x : ℝ))))
      (fun a => A a 0 * Complex.exp ((Real.pi : ℂ) / 4 * I)) atTop := by
  have hu := stationary_interval_comparison_uniform hφ hA hR hc hπ hC₀ hC₁ hM₀
    hzero hcrit hsecond0 hsecond hM hAb hA'b
  have hQ := quadratic_interval_limit hR
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hε' : 0 < ε / (2 * (C₀ + 1)) := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε/2) (by positivity),
    (tendsto_def.mp hQ) _ (Metric.ball_mem_nhds _ hε')] with t ht hQt
  intro a
  change dist _ _ < _ at hQt
  rw [dist_eq_norm] at hQt
  have hh := ht a
  rw [dist_comm, dist_zero_right] at hh
  rw [dist_comm, dist_eq_norm]
  have he : (Real.sqrt t : ℂ) *
      (∫ x in -R..R, A a x * Complex.exp (I * (t * φ a x : ℝ))) -
      A a 0 * Complex.exp ((Real.pi : ℂ)/4*I) =
    (Real.sqrt t : ℂ) * ((∫ x in -R..R, A a x * Complex.exp (I * (t * φ a x : ℝ))) -
      A a 0 * (∫ x in -R..R, Complex.exp (I * (Real.pi*t*x^2 : ℝ)))) +
      A a 0 * ((Real.sqrt t : ℂ) * (∫ x in -R..R, Complex.exp (I * (Real.pi*t*x^2 : ℝ))) -
        Complex.exp ((Real.pi : ℂ)/4*I)) := by ring
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  have hprod : ‖A a 0 * ((Real.sqrt t : ℂ) *
      (∫ x in -R..R, Complex.exp (I * (Real.pi*t*x^2 : ℝ))) -
        Complex.exp ((Real.pi : ℂ)/4*I))‖ < ε/2 := by
    rw [norm_mul]
    calc
      _ ≤ C₀ * ‖(Real.sqrt t : ℂ) *
        (∫ x in -R..R, Complex.exp (I * (Real.pi*t*x^2 : ℝ))) -
          Complex.exp ((Real.pi : ℂ)/4*I)‖ := mul_le_mul_of_nonneg_right (hAb a 0 h0) (norm_nonneg _)
      _ < (C₀+1) * (ε/(2*(C₀+1))) := by
        exact (mul_le_mul_of_nonneg_right (by linarith : C₀ ≤ C₀+1) (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hQt (by positivity))
      _ = ε/2 := by field_simp
  linarith

lemma uniform_rescale {α : Type*} {F : ℝ → α → ℂ} {f b : α → ℂ} {k : α → ℝ}
    (hF : TendstoUniformly F f atTop) {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hk : ∀ a, κ ≤ k a) (hb : ∀ a, ‖b a‖ ≤ C) :
    TendstoUniformly (fun t : ℝ => fun a => b a * F (t*k a) a)
      (fun a => b a * f a) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have he : 0 < ε/(C+1) := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hF (ε/(C+1)) he)
  filter_upwards [eventually_ge_atTop (max 0 (T/κ))] with t ht
  intro a
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have htk : T ≤ t*k a := by
    calc
      T = (T/κ)*κ := by field_simp
      _ ≤ t*κ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ht) hκ.le
      _ ≤ t*k a := mul_le_mul_of_nonneg_left (hk a) ht0
  have h := hT (t*k a) htk a
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  rw [dist_eq_norm] at h
  calc
    _ ≤ (C+1) * ‖f a - F (t*k a) a‖ :=
      mul_le_mul_of_nonneg_right ((hb a).trans (by linarith)) (norm_nonneg _)
    _ < (C+1) * (ε/(C+1)) := mul_lt_mul_of_pos_left h (by positivity)
    _ = ε := by field_simp

lemma stationary_positive_uniform {α : Type*} {φ : α → ℝ → ℝ} {A : α → ℝ → ℂ}
    {k : α → ℝ} (hφ : ∀ a, ContDiff ℝ 3 (φ a)) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {R c κ C₀ C₁ M : ℝ} (hR : 0 < R) (hc : 0 < c) (hπ : c ≤ 2 * Real.pi)
    (hκ : 0 < κ) (hk : ∀ a, κ ≤ k a)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hzero : ∀ a, φ a 0 = 0) (hcrit : ∀ a, deriv (φ a) 0 = 0)
    (hsecond0 : ∀ a, iteratedDeriv 2 (φ a) 0 = 2 * Real.pi * k a)
    (hsecond : ∀ a x, x ∈ Icc (-R) R → c*k a ≤ iteratedDeriv 2 (φ a) x)
    (hM : ∀ a x, x ∈ Icc (-R) R → |iteratedDeriv 3 (φ a) x| ≤ M*k a)
    (hAb : ∀ a x, x ∈ Icc (-R) R → ‖A a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc (-R) R → ‖deriv (A a) x‖ ≤ C₁) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
      (∫ x in -R..R, A a x * Complex.exp (I * (t * φ a x : ℝ))))
      (fun a => (Real.sqrt (k a) : ℂ)⁻¹ * (A a 0 * Complex.exp ((Real.pi : ℂ) / 4 * I))) atTop := by
  have hkpos (a : α) : 0 < k a := hκ.trans_le (hk a)
  let ψ : α → ℝ → ℝ := fun a x => (k a)⁻¹ * φ a x
  have hψ (a : α) : ContDiff ℝ 3 (ψ a) := contDiff_const.mul (hφ a)
  have hψ0 (a : α) : ψ a 0 = 0 := by simp [ψ, hzero]
  have hψcrit (a : α) : deriv (ψ a) 0 = 0 := by
    simp only [ψ, deriv_const_mul_field, hcrit, mul_zero]
  have hψsecond0 (a : α) : iteratedDeriv 2 (ψ a) 0 = 2 * Real.pi := by
    simp only [ψ, iteratedDeriv_const_mul_field, hsecond0]
    field_simp [(hkpos a).ne']
  have hψsecond (a : α) (x : ℝ) (hx : x ∈ Icc (-R) R) : c ≤ iteratedDeriv 2 (ψ a) x := by
    dsimp only [ψ]
    rw [iteratedDeriv_const_mul_field, inv_mul_eq_div]
    exact (le_div_iff₀ (hkpos a)).mpr (hsecond a x hx)
  have hψM (a : α) (x : ℝ) (hx : x ∈ Icc (-R) R) : |iteratedDeriv 3 (ψ a) x| ≤ M := by
    dsimp only [ψ]
    rw [iteratedDeriv_const_mul_field, inv_mul_eq_div, abs_div, abs_of_pos (hkpos a)]
    exact (div_le_iff₀ (hkpos a)).mpr (hM a x hx)
  have hu := stationary_normalized_uniform hψ hA hR hc hπ hC₀ hC₁ hM₀
    hψ0 hψcrit hψsecond0 hψsecond hψM hAb hA'b
  have hb (a : α) : ‖(Real.sqrt (k a) : ℂ)⁻¹‖ ≤ (Real.sqrt κ)⁻¹ := by
    rw [norm_inv, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_anti₀ (Real.sqrt_pos.mpr hκ) (Real.sqrt_le_sqrt (hk a))
  have hv := uniform_rescale hu hκ (by positivity : 0 ≤ (Real.sqrt κ)⁻¹) hk hb
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hv ε hε, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  intro a
  have he (x : ℝ) : (t*k a) * ψ a x = t * φ a x := by
    dsimp [ψ]
    field_simp [(hkpos a).ne']
  have hs : (Real.sqrt (k a) : ℂ)⁻¹ * (Real.sqrt (t*k a) : ℂ) = (Real.sqrt t : ℂ) := by
    rw [Real.sqrt_mul ht0, ofReal_mul]
    field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hkpos a)).ne']
  have hh := ht a
  simp_rw [he] at hh
  simpa only [← mul_assoc, hs] using hh

lemma stationary_positive_error_uniform {α : Type*} {φ : α → ℝ → ℝ} {A : α → ℝ → ℂ}
    {k : α → ℝ} (hφ : ∀ a, ContDiff ℝ 3 (φ a)) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {R c κ C₀ C₁ M : ℝ} (hR : 0 < R) (hc : 0 < c) (hπ : c ≤ 2 * Real.pi)
    (hκ : 0 < κ) (hk : ∀ a, κ ≤ k a)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hcrit : ∀ a, deriv (φ a) 0 = 0)
    (hsecond0 : ∀ a, iteratedDeriv 2 (φ a) 0 = 2 * Real.pi * k a)
    (hsecond : ∀ a x, x ∈ Icc (-R) R → c*k a ≤ iteratedDeriv 2 (φ a) x)
    (hM : ∀ a x, x ∈ Icc (-R) R → |iteratedDeriv 3 (φ a) x| ≤ M*k a)
    (hAb : ∀ a x, x ∈ Icc (-R) R → ‖A a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc (-R) R → ‖deriv (A a) x‖ ≤ C₁) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
      (∫ x in -R..R, A a x * Complex.exp (I * (t * φ a x : ℝ))) -
      Complex.exp (I * (t * φ a 0 : ℝ)) * ((Real.sqrt (k a) : ℂ)⁻¹ *
        (A a 0 * Complex.exp ((Real.pi : ℂ) / 4 * I))))
      (fun _ => 0) atTop := by
  let ψ : α → ℝ → ℝ := fun a x => φ a x - φ a 0
  have hψ (a : α) : ContDiff ℝ 3 (ψ a) := (hφ a).sub contDiff_const
  have hψD (a : α) : deriv (ψ a) 0 = 0 := by
    dsimp only [ψ]; rw [deriv_sub_const, hcrit]
  have hψDD (a : α) (n : ℕ) (hn : 0 < n) (x : ℝ) :
      iteratedDeriv n (ψ a) x = iteratedDeriv n (φ a) x := by
    simpa only [ψ, sub_eq_add_neg, add_comm] using
      (iteratedDeriv_const_add (f := φ a) (x := x) hn (-φ a 0))
  have hu := stationary_positive_uniform hψ hA hR hc hπ hκ hk hC₀ hC₁ hM₀
    (fun a => sub_self _) hψD (by simpa only [hψDD _ 2 (by norm_num)] using hsecond0)
    (by simpa only [hψDD _ 2 (by norm_num)] using hsecond)
    (by simpa only [hψDD _ 3 (by norm_num)] using hM) hAb hA'b
  have hi (a : α) (t : ℝ) :
      (∫ x in -R..R, A a x * Complex.exp (I * (t * φ a x : ℝ))) =
      Complex.exp (I * (t * φ a 0 : ℝ)) *
        (∫ x in -R..R, A a x * Complex.exp (I * (t * ψ a x : ℝ))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [show Complex.exp (I * (t * φ a 0 : ℝ)) *
      (A a x * Complex.exp (I * (t * ψ a x : ℝ))) = A a x *
        (Complex.exp (I * (t * φ a 0 : ℝ)) * Complex.exp (I * (t * ψ a x : ℝ))) by ring,
      ← Complex.exp_add]
    congr 2
    dsimp [ψ]
    push_cast
    ring
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with t ht
  intro a
  rw [dist_comm, dist_zero_right, hi]
  have he : (Real.sqrt t : ℂ) * (Complex.exp (I * (t * φ a 0 : ℝ)) *
        (∫ x in -R..R, A a x * Complex.exp (I * (t * ψ a x : ℝ)))) -
      Complex.exp (I * (t * φ a 0 : ℝ)) * ((Real.sqrt (k a) : ℂ)⁻¹ *
        (A a 0 * Complex.exp ((Real.pi : ℂ)/4*I))) =
      Complex.exp (I * (t * φ a 0 : ℝ)) * ((Real.sqrt t : ℂ) *
        (∫ x in -R..R, A a x * Complex.exp (I * (t * ψ a x : ℝ))) -
        (Real.sqrt (k a) : ℂ)⁻¹ * (A a 0 * Complex.exp ((Real.pi : ℂ)/4*I))) := by ring
  rw [he, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [dist_eq_norm, norm_sub_rev] using ht a

lemma deriv_conj_real {A : ℝ → ℂ} (hA : Differentiable ℝ A) (x : ℝ) :
    deriv (fun x => (starRingEnd ℂ) (A x)) x = (starRingEnd ℂ) (deriv A x) :=
  (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hA x).hasDerivAt).deriv

lemma intervalIntegral_conj {a b : ℝ} (F : ℝ → ℂ) :
    (∫ x in a..b, (starRingEnd ℂ) (F x)) = (starRingEnd ℂ) (∫ x in a..b, F x) := by
  simp only [intervalIntegral, integral_conj, map_sub]

lemma stationary_negative_error_uniform {α : Type*} {φ : α → ℝ → ℝ} {A : α → ℝ → ℂ}
    {k : α → ℝ} (hφ : ∀ a, ContDiff ℝ 3 (φ a)) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {R c κ C₀ C₁ M : ℝ} (hR : 0 < R) (hc : 0 < c) (hπ : c ≤ 2 * Real.pi)
    (hκ : 0 < κ) (hk : ∀ a, κ ≤ k a)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hcrit : ∀ a, deriv (φ a) 0 = 0)
    (hsecond0 : ∀ a, iteratedDeriv 2 (φ a) 0 = -(2 * Real.pi * k a))
    (hsecond : ∀ a x, x ∈ Icc (-R) R → iteratedDeriv 2 (φ a) x ≤ -(c*k a))
    (hM : ∀ a x, x ∈ Icc (-R) R → |iteratedDeriv 3 (φ a) x| ≤ M*k a)
    (hAb : ∀ a x, x ∈ Icc (-R) R → ‖A a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc (-R) R → ‖deriv (A a) x‖ ≤ C₁) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
      (∫ x in -R..R, A a x * Complex.exp (I * (t * φ a x : ℝ))) -
      Complex.exp (I * (t * φ a 0 : ℝ)) * ((Real.sqrt (k a) : ℂ)⁻¹ *
        (A a 0 * Complex.exp (-((Real.pi : ℂ) / 4 * I)))))
      (fun _ => 0) atTop := by
  let ψ : α → ℝ → ℝ := fun a x => -(φ a x)
  let B : α → ℝ → ℂ := fun a x => (starRingEnd ℂ) (A a x)
  have hψ (a : α) : ContDiff ℝ 3 (ψ a) := (hφ a).neg
  have hB (a : α) : ContDiff ℝ 2 (B a) := Complex.conjCLE.contDiff.comp (hA a)
  have hu := stationary_positive_error_uniform hψ hB hR hc hπ hκ hk hC₀ hC₁ hM₀
    (by intro a; simp [ψ, hcrit])
    (by intro a; simp [ψ, hsecond0])
    (by intro a x hx; simpa [ψ] using neg_le_neg (hsecond a x hx))
    (by simpa [ψ] using hM)
    (by simpa [B] using hAb)
    (by intro a x hx; simpa [B, deriv_conj_real ((hA a).differentiable (by norm_num))]
          using hA'b a x hx)
  have he (a : α) (t : ℝ) :
      (starRingEnd ℂ) ((Real.sqrt t : ℂ) * (∫ x in -R..R, B a x * Complex.exp (I * (t * ψ a x : ℝ))) -
        Complex.exp (I * (t * ψ a 0 : ℝ)) * ((Real.sqrt (k a) : ℂ)⁻¹ *
          (B a 0 * Complex.exp ((Real.pi : ℂ) / 4 * I)))) =
      (Real.sqrt t : ℂ) * (∫ x in -R..R, A a x * Complex.exp (I * (t * φ a x : ℝ))) -
        Complex.exp (I * (t * φ a 0 : ℝ)) * ((Real.sqrt (k a) : ℂ)⁻¹ *
          (A a 0 * Complex.exp (-((Real.pi : ℂ) / 4 * I)))) := by
    simp only [map_sub, map_mul, map_inv₀, conj_ofReal, ← intervalIntegral_conj,
      ← Complex.exp_conj, ψ, B, conj_conj, conj_I, map_div₀, map_ofNat]
    simp only [neg_mul, mul_neg, ofReal_neg, neg_neg]
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with t ht
  intro a
  rw [← he, dist_zero_left, Complex.norm_conj]
  simpa only [dist_zero_left] using ht a

lemma nonstationary_scaled_uniform {α : Type*} {φ : α → ℝ → ℝ} {A : α → ℝ → ℂ}
    (hφ : ∀ a, ContDiff ℝ 3 (φ a)) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {l u : α → ℝ} {r C₀ C₁ D : ℝ} (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hlu : ∀ a, l a ≤ u a) (hD : ∀ a, u a - l a ≤ D)
    (hsecond : ∀ a x, x ∈ Icc (l a) (u a) → 0 ≤ iteratedDeriv 2 (φ a) x)
    (hsep : ∀ a x, x ∈ Icc (l a) (u a) → r ≤ |deriv (φ a) x|)
    (hAb : ∀ a x, x ∈ Icc (l a) (u a) → ‖A a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc (l a) (u a) → ‖deriv (A a) x‖ ≤ C₁) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
      (∫ x in l a..u a, A a x * Complex.exp (I * (t * φ a x : ℝ))))
      (fun _ => 0) atTop := by
  have hbound (a : α) {t : ℝ} (ht : 0 < t) :
      ‖(Real.sqrt t : ℂ) * (∫ x in l a..u a, A a x * Complex.exp (I * (t * φ a x : ℝ)))‖ ≤
        ((4*C₀+D*C₁)/r) / Real.sqrt t := by
    have hq : ContDiff ℝ 2 (deriv (φ a)) := by
      simpa using ((hφ a).of_le (by norm_num : (2 : WithTop ℕ∞)+1 ≤ 3)).deriv'
    have hh := nonstationary_monotone_bound (hlu a) ht.ne' hr hC₀ hC₁
      (φ := φ a) (q := deriv (φ a)) (q' := deriv (deriv (φ a))) (A := A a) (A' := deriv (A a))
      (fun x _ => ((hφ a).differentiable (by norm_num) x).hasDerivAt)
      (fun x _ => (hq.differentiable (by norm_num) x).hasDerivAt)
      (fun x _ => ((hA a).differentiable (by norm_num) x).hasDerivAt)
      (hq.continuous_deriv (by norm_num)).continuousOn
      ((hA a).continuous_deriv (by norm_num)).continuousOn
      (by simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hsecond a)
      (hsep a) (hAb a) (hA'b a)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
    calc
      _ ≤ Real.sqrt t * ((4*C₀+(u a-l a)*C₁)/(|t| * r)) :=
        mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg t)
      _ ≤ Real.sqrt t * ((4*C₀+D*C₁)/(t*r)) := by
        rw [abs_of_pos ht]
        gcongr
        exact hD a
      _ = _ := by
        have hs := Real.sq_sqrt ht.le
        have hs0 := (Real.sqrt_pos.mpr ht).ne'
        field_simp
        rw [hs]
        ring
  have hlim := Real.tendsto_sqrt_atTop.const_div_atTop ((4*C₀+D*C₁)/r)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℝ)] with t ht ht0
  intro a
  rw [dist_zero_left]
  exact (hbound a ht0).trans_lt ht

lemma derivative_coercive_center {q : ℝ → ℝ} {l u v c : ℝ}
    (hq : Differentiable ℝ q) (hv : v ∈ Icc l u) (hqv : q v = 0)
    (hc : ∀ x ∈ Icc l u, c ≤ deriv q x) :
    ∀ x ∈ Icc l u, c * |x-v| ≤ |q x| := by
  intro x hx
  have h := (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv
    hq.continuous.continuousOn hq.differentiableOn
    (fun x hx => hc x (interior_subset hx))
  rcases le_total v x with hp | hn
  · have hh := h v hv x hx hp
    rw [hqv, sub_zero] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    exact hh.trans (le_abs_self _)
  · have hh := h x hx v hv hn
    rw [hqv, zero_sub, ← neg_sub x v, mul_neg] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr hn)]
    simpa only [mul_neg] using hh.trans (neg_le_abs _)

lemma stationary_positive_moving_uniform {α : Type*} {φ : α → ℝ → ℝ} {A : α → ℝ → ℂ}
    {k v : α → ℝ} (hφ : ∀ a, ContDiff ℝ 3 (φ a)) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {l u R c κ C₀ C₁ M : ℝ} (hR : 0 < R) (hc : 0 < c) (hπ : c ≤ 2 * Real.pi)
    (hκ : 0 < κ) (hk : ∀ a, κ ≤ k a)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hv : ∀ a, l+R ≤ v a ∧ v a ≤ u-R)
    (hcrit : ∀ a, deriv (φ a) (v a) = 0)
    (hsecond0 : ∀ a, iteratedDeriv 2 (φ a) (v a) = 2 * Real.pi * k a)
    (hsecond : ∀ a x, x ∈ Icc l u → c*k a ≤ iteratedDeriv 2 (φ a) x)
    (hM : ∀ a x, x ∈ Icc l u → |iteratedDeriv 3 (φ a) x| ≤ M*k a)
    (hAb : ∀ a x, x ∈ Icc l u → ‖A a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc l u → ‖deriv (A a) x‖ ≤ C₁) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
      (∫ x in l..u, A a x * Complex.exp (I * (t * φ a x : ℝ))) -
      Complex.exp (I * (t * φ a (v a) : ℝ)) * ((Real.sqrt (k a) : ℂ)⁻¹ *
        (A a (v a) * Complex.exp ((Real.pi : ℂ) / 4 * I))))
      (fun _ => 0) atTop := by
  let ψ : α → ℝ → ℝ := fun a x => φ a (x+v a)
  let B : α → ℝ → ℂ := fun a x => A a (x+v a)
  have hψ (a : α) : ContDiff ℝ 3 (ψ a) := (hφ a).comp (contDiff_id.add contDiff_const)
  have hB (a : α) : ContDiff ℝ 2 (B a) := (hA a).comp (contDiff_id.add contDiff_const)
  have hi (a : α) (x : ℝ) (hx : x ∈ Icc (-R) R) : x+v a ∈ Icc l u := by
    constructor <;> have := hv a <;> rcases hx with ⟨hx₁,hx₂⟩ <;> linarith
  have hcenter := stationary_positive_error_uniform hψ hB hR hc hπ hκ hk hC₀ hC₁ hM₀
    (by intro a; simpa only [ψ, deriv_comp_add_const, zero_add] using hcrit a)
    (by intro a; simpa only [ψ, iteratedDeriv_comp_add_const, zero_add] using hsecond0 a)
    (by intro a x hx; simpa only [ψ, iteratedDeriv_comp_add_const] using hsecond a (x+v a) (hi a x hx))
    (by intro a x hx; simpa only [ψ, iteratedDeriv_comp_add_const] using hM a (x+v a) (hi a x hx))
    (by intro a x hx; exact hAb a (x+v a) (hi a x hx))
    (by intro a x hx; simpa only [B, deriv_comp_add_const] using hA'b a (x+v a) (hi a x hx))
  have htt (a : α) (t : ℝ) : (∫ x in -R..R, B a x * Complex.exp (I * (t * ψ a x : ℝ))) =
      ∫ x in v a-R..v a+R, A a x * Complex.exp (I * (t * φ a x : ℝ)) := by
    simpa only [B, ψ, neg_add_eq_sub, add_comm R (v a)] using
      intervalIntegral.integral_comp_add_right (a := -R) (b := R)
        (fun x => A a x * Complex.exp (I * (t * φ a x : ℝ))) (v a)
  simp_rw [htt] at hcenter
  have hpos (a : α) (x : ℝ) (hx : x ∈ Icc l u) : 0 ≤ iteratedDeriv 2 (φ a) x :=
    (mul_pos hc (hκ.trans_le (hk a))).le.trans (hsecond a x hx)
  have hco (a : α) (x : ℝ) (hx : x ∈ Icc l u) : c*κ*|x-v a| ≤ |deriv (φ a) x| := by
    apply derivative_coercive_center
      (((hφ a).deriv' : ContDiff ℝ 2 (deriv (φ a))).differentiable (by norm_num))
      (c := c*κ) (v := v a) (by constructor <;> have := hv a <;> linarith) (hcrit a) _ x hx
    intro y hy
    have := (mul_le_mul_of_nonneg_left (hk a) hc.le).trans (hsecond a y hy)
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using this
  have hleftsub (a : α) : Icc l (v a-R) ⊆ Icc l u :=
    Icc_subset_Icc le_rfl (by have := hv a; linarith)
  have hrightsub (a : α) : Icc (v a+R) u ⊆ Icc l u :=
    Icc_subset_Icc (by have := hv a; linarith) le_rfl
  have hleft := nonstationary_scaled_uniform hφ hA (mul_pos (mul_pos hc hκ) hR) hC₀ hC₁
    (l := fun _ => l) (u := fun a => v a-R) (D := u-l)
    (by intro a; have := hv a; linarith) (by intro a; have := hv a; linarith)
    (fun a x hx => hpos a x (hleftsub a hx))
    (by intro a x hx
        apply le_trans _ (hco a x (hleftsub a hx))
        apply mul_le_mul_of_nonneg_left _ (mul_pos hc hκ).le
        rw [abs_of_nonpos (by rcases hx with ⟨h₁,h₂⟩; linarith)]
        rcases hx with ⟨h₁,h₂⟩; linarith)
    (fun a x hx => hAb a x (hleftsub a hx)) (fun a x hx => hA'b a x (hleftsub a hx))
  have hright := nonstationary_scaled_uniform hφ hA (mul_pos (mul_pos hc hκ) hR) hC₀ hC₁
    (l := fun a => v a+R) (u := fun _ => u) (D := u-l)
    (by intro a; have := hv a; linarith) (by intro a; have := hv a; linarith)
    (fun a x hx => hpos a x (hrightsub a hx))
    (by intro a x hx
        apply le_trans _ (hco a x (hrightsub a hx))
        apply mul_le_mul_of_nonneg_left _ (mul_pos hc hκ).le
        rw [abs_of_nonneg (by rcases hx with ⟨h₁,h₂⟩; linarith)]
        rcases hx with ⟨h₁,h₂⟩; linarith)
    (fun a x hx => hAb a x (hrightsub a hx)) (fun a x hx => hA'b a x (hrightsub a hx))
  convert (hleft.add hcenter).add hright using 1
  · ext t a
    dsimp only [Pi.add_apply, B, ψ, zero_add]
    have hF : Continuous (fun x => A a x * Complex.exp (I * (t * φ a x : ℝ))) := by fun_prop
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) (a := l) (b := v a-R))
      (hF.intervalIntegrable (μ := volume) (a := v a-R) (b := v a+R))
    have hs' := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) (a := l) (b := v a+R))
      (hF.intervalIntegrable (μ := volume) (a := v a+R) (b := u))
    rw [← hs', ← hs]
    ring_nf
  · ext a; simp

lemma stationary_negative_moving_uniform {α : Type*} {φ : α → ℝ → ℝ} {A : α → ℝ → ℂ}
    {k v : α → ℝ} (hφ : ∀ a, ContDiff ℝ 3 (φ a)) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {l u R c κ C₀ C₁ M : ℝ} (hR : 0 < R) (hc : 0 < c) (hπ : c ≤ 2 * Real.pi)
    (hκ : 0 < κ) (hk : ∀ a, κ ≤ k a)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hv : ∀ a, l+R ≤ v a ∧ v a ≤ u-R)
    (hcrit : ∀ a, deriv (φ a) (v a) = 0)
    (hsecond0 : ∀ a, iteratedDeriv 2 (φ a) (v a) = -(2 * Real.pi * k a))
    (hsecond : ∀ a x, x ∈ Icc l u → iteratedDeriv 2 (φ a) x ≤ -(c*k a))
    (hM : ∀ a x, x ∈ Icc l u → |iteratedDeriv 3 (φ a) x| ≤ M*k a)
    (hAb : ∀ a x, x ∈ Icc l u → ‖A a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc l u → ‖deriv (A a) x‖ ≤ C₁) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
      (∫ x in l..u, A a x * Complex.exp (I * (t * φ a x : ℝ))) -
      Complex.exp (I * (t * φ a (v a) : ℝ)) * ((Real.sqrt (k a) : ℂ)⁻¹ *
        (A a (v a) * Complex.exp (-((Real.pi : ℂ) / 4 * I)))))
      (fun _ => 0) atTop := by
  let ψ : α → ℝ → ℝ := fun a x => -(φ a x)
  let B : α → ℝ → ℂ := fun a x => (starRingEnd ℂ) (A a x)
  have hψ (a : α) : ContDiff ℝ 3 (ψ a) := (hφ a).neg
  have hB (a : α) : ContDiff ℝ 2 (B a) := Complex.conjCLE.contDiff.comp (hA a)
  have hu := stationary_positive_moving_uniform hψ hB hR hc hπ hκ hk hC₀ hC₁ hM₀ hv
    (by intro a; simp [ψ, hcrit])
    (by intro a; simp [ψ, hsecond0])
    (by intro a x hx; simpa [ψ] using neg_le_neg (hsecond a x hx))
    (by simpa [ψ] using hM)
    (by simpa [B] using hAb)
    (by intro a x hx; simpa [B, deriv_conj_real ((hA a).differentiable (by norm_num))]
          using hA'b a x hx)
  have he (a : α) (t : ℝ) :
      (starRingEnd ℂ) ((Real.sqrt t : ℂ) * (∫ x in l..u, B a x * Complex.exp (I * (t * ψ a x : ℝ))) -
        Complex.exp (I * (t * ψ a (v a) : ℝ)) * ((Real.sqrt (k a) : ℂ)⁻¹ *
          (B a (v a) * Complex.exp ((Real.pi : ℂ) / 4 * I)))) =
      (Real.sqrt t : ℂ) * (∫ x in l..u, A a x * Complex.exp (I * (t * φ a x : ℝ))) -
        Complex.exp (I * (t * φ a (v a) : ℝ)) * ((Real.sqrt (k a) : ℂ)⁻¹ *
          (A a (v a) * Complex.exp (-((Real.pi : ℂ) / 4 * I)))) := by
    simp only [map_sub, map_mul, map_inv₀, conj_ofReal, ← intervalIntegral_conj,
      ← Complex.exp_conj, ψ, B, conj_conj, conj_I, map_div₀, map_ofNat]
    simp only [neg_mul, mul_neg, ofReal_neg, neg_neg]
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with t ht
  intro a
  rw [← he, dist_zero_left, Complex.norm_conj]
  simpa only [dist_zero_left] using ht a

/-- Uniform stationary phase with ordinary lower and upper curvature bounds. -/
lemma stationary_positive_moving_of_bounds {α : Type*} {φ : α → ℝ → ℝ} {A : α → ℝ → ℂ}
    {v : α → ℝ} (hφ : ∀ a, ContDiff ℝ 3 (φ a)) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {l u R d D C₀ C₁ M : ℝ} (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hv : ∀ a, l+R ≤ v a ∧ v a ≤ u-R)
    (hcrit : ∀ a, deriv (φ a) (v a) = 0)
    (hsecond : ∀ a x, x ∈ Icc l u → d ≤ iteratedDeriv 2 (φ a) x)
    (hupper : ∀ a x, x ∈ Icc l u → iteratedDeriv 2 (φ a) x ≤ D)
    (hM : ∀ a x, x ∈ Icc l u → |iteratedDeriv 3 (φ a) x| ≤ M)
    (hAb : ∀ a x, x ∈ Icc l u → ‖A a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc l u → ‖deriv (A a) x‖ ≤ C₁) :
    TendstoUniformly (fun t : ℝ => fun a => (Real.sqrt t : ℂ) *
      (∫ x in l..u, A a x * Complex.exp (I * (t * φ a x : ℝ))) -
      Complex.exp (I * (t * φ a (v a) : ℝ)) *
        ((Real.sqrt (iteratedDeriv 2 (φ a) (v a) / (2*Real.pi)) : ℂ)⁻¹ *
          (A a (v a) * Complex.exp ((Real.pi : ℂ) / 4 * I))))
      (fun _ => 0) atTop := by
  have hπ : 0 < 2*Real.pi := by positivity
  have hD : 0 < D := hd.trans_le hdD
  have hv' (a : α) : v a ∈ Icc l u := by
    constructor <;> have := hv a <;> linarith
  let k : α → ℝ := fun a => iteratedDeriv 2 (φ a) (v a)/(2*Real.pi)
  have hk (a : α) : d/(2*Real.pi) ≤ k a :=
    div_le_div_of_nonneg_right (hsecond a (v a) (hv' a)) hπ.le
  have hk' (a : α) : k a ≤ D/(2*Real.pi) :=
    div_le_div_of_nonneg_right (hupper a (v a) (hv' a)) hπ.le
  refine stationary_positive_moving_uniform hφ hA hR (c := d*(2*Real.pi)/D)
    (div_pos (mul_pos hd hπ) hD) ?_ (div_pos hd hπ) hk hC₀ hC₁
    (M := M/(d/(2*Real.pi))) (div_nonneg hM₀ (div_pos hd hπ).le) hv hcrit ?_ ?_ ?_ hAb hA'b
  · exact (div_le_iff₀ hD).mpr (by nlinarith)
  · intro a
    field_simp
  · intro a x hx
    calc
      d*(2*Real.pi)/D*k a ≤ d*(2*Real.pi)/D*(D/(2*Real.pi)) :=
        mul_le_mul_of_nonneg_left (hk' a) (by positivity)
      _ = d := by field_simp
      _ ≤ _ := hsecond a x hx
  · intro a x hx
    apply (hM a x hx).trans
    calc
      M = (M/(d/(2*Real.pi)))*(d/(2*Real.pi)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hk a) (by positivity)

lemma deriv_sub_linear_phase {Φ : ℝ → ℝ} (hΦ : Differentiable ℝ Φ) (s x : ℝ) :
    deriv (fun x => Φ x-s*x) x = deriv Φ x-s := by
  rw [deriv_fun_sub (f := Φ) (g := fun x => s*x) (hΦ x) (by fun_prop)]
  simp

lemma iteratedDeriv_sub_linear_phase {Φ : ℝ → ℝ} {n : ℕ}
    (hΦ : ContDiff ℝ n Φ) (hn : 2 ≤ n) (s x : ℝ) :
    iteratedDeriv n (fun x => Φ x-s*x) x = iteratedDeriv n Φ x := by
  rw [iteratedDeriv_fun_sub (f := Φ) (g := fun x => s*x) hΦ.contDiffAt (by fun_prop)]
  have hl : iteratedDeriv n (fun x : ℝ => s*x) x = 0 := by
    calc
      _ = s * iteratedDeriv n (id : ℝ → ℝ) x := iteratedDeriv_const_mul_field s id
      _ = 0 := by simp [iteratedDeriv_id, show n ≠ 0 by omega, show n ≠ 1 by omega]
  rw [hl, sub_zero]

/-- Actual stationary leading term: zero outside the derivative branch. -/
public def stationaryLeading (Φ : ℝ → ℝ) (A : ℝ → ℂ) (l u s t : ℝ) : ℂ :=
  if s ∈ Icc (deriv Φ l) (deriv Φ u) then
    let v := Function.invFunOn (deriv Φ) (Icc l u) s
    Complex.exp (I * (t*(Φ v-s*v) : ℝ)) *
      ((Real.sqrt (iteratedDeriv 2 Φ v/(2*Real.pi)) : ℂ)⁻¹ *
        (A v * Complex.exp ((Real.pi : ℂ)/4*I)))
  else 0

lemma stationary_branch_center {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {a b : ℝ} (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc (deriv Φ a) (deriv Φ b)) :
    Function.invFunOn (deriv Φ) (Icc a b) s ∈ Icc a b ∧
      deriv Φ (Function.invFunOn (deriv Φ) (Icc a b) s) = s := by
  have hh := intermediate_value_Icc hab (hΦ.continuous_deriv (by norm_num)).continuousOn hs
  exact Function.invFunOn_pos hh

lemma intervalIntegral_phase_of_support {A : ℝ → ℂ} {a b : ℝ}
    (hA : Function.support A ⊆ Ioc a b) (Φ : ℝ → ℝ) (t : ℝ) :
    (∫ x in a..b, A x * Complex.exp (I * (t*Φ x : ℝ))) =
      ∫ x, A x * Complex.exp (I * (t*Φ x : ℝ)) := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  apply hA
  exact (mul_ne_zero_iff.mp hx).1

lemma phase_nonstationary_off_branch {α : Type*} {Φ : ℝ → ℝ} {A : α → ℝ → ℂ}
    (hΦ : ContDiff ℝ 3 Φ) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {a b R d C₀ C₁ : ℝ} (hab : a ≤ b) (hR : 0 < R) (hd : 0 < d)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsecond : ∀ x ∈ Icc (a-2*R) (b+2*R), d ≤ iteratedDeriv 2 Φ x)
    (hAb : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖deriv (A z) x‖ ≤ C₁)
    (hsupp : ∀ z, Function.support (A z) ⊆ Ioc a b) :
    TendstoUniformly (fun t : ℝ => fun p : α ×
      {s : ℝ // s ∉ Icc (deriv Φ (a-R)) (deriv Φ (b+R))} =>
      (Real.sqrt t : ℂ) * (∫ x, A p.1 x * Complex.exp (I * (t*(Φ x-p.2.val*x) : ℝ))))
        (fun _ => 0) atTop := by
  let β := α × {s : ℝ // s ∉ Icc (deriv Φ (a-R)) (deriv Φ (b+R))}
  let φ : β → ℝ → ℝ := fun p x => Φ x-p.2.val*x
  let B : β → ℝ → ℂ := fun p => A p.1
  have hφ (p : β) : ContDiff ℝ 3 (φ p) := hΦ.sub (contDiff_const.mul contDiff_id)
  have hB (p : β) : ContDiff ℝ 2 (B p) := hA p.1
  have hi : Icc a b ⊆ Icc (a-2*R) (b+2*R) := by
    apply Icc_subset_Icc <;> linarith
  have hq : Differentiable ℝ (deriv Φ) :=
    (hΦ.deriv' : ContDiff ℝ 2 (deriv Φ)).differentiable (by norm_num)
  have hmv := (convex_Icc (a-2*R) (b+2*R)).mul_sub_le_image_sub_of_le_deriv
    hq.continuous.continuousOn hq.differentiableOn
    (fun x hx => show d ≤ deriv (deriv Φ) x from by
      simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
        hsecond x (interior_subset hx))
  have hlo : a-R ∈ Icc (a-2*R) (b+2*R) := by constructor <;> linarith
  have hhi : b+R ∈ Icc (a-2*R) (b+2*R) := by constructor <;> linarith
  have hsep (p : β) (x : ℝ) (hx : x ∈ Icc a b) : d*R ≤ |deriv (φ p) x| := by
    rw [deriv_sub_linear_phase (hΦ.differentiable (by norm_num))]
    have hp := p.2.property
    simp only [mem_Icc, not_and_or, not_le] at hp
    rcases hp with hp | hp
    · have hm := hmv (a-R) hlo x (hi hx) (by rcases hx with ⟨h₁,h₂⟩; linarith)
      have hd' : d*R ≤ deriv Φ x-p.2.val := by
        have hxx : R ≤ x-(a-R) := by rcases hx with ⟨h₁,h₂⟩; linarith
        have := mul_le_mul_of_nonneg_left hxx hd.le
        linarith
      exact hd'.trans (le_abs_self _)
    · have hm := hmv x (hi hx) (b+R) hhi (by rcases hx with ⟨h₁,h₂⟩; linarith)
      have hd' : d*R ≤ -(deriv Φ x-p.2.val) := by
        have hxx : R ≤ b+R-x := by rcases hx with ⟨h₁,h₂⟩; linarith
        have := mul_le_mul_of_nonneg_left hxx hd.le
        linarith
      exact hd'.trans (neg_le_abs _)
  have hu := nonstationary_scaled_uniform hφ hB (mul_pos hd hR) hC₀ hC₁
    (l := fun _ => a) (u := fun _ => b) (D := b-a)
    (fun _ => hab) (fun _ => le_rfl)
    (by intro p x hx
        rw [iteratedDeriv_sub_linear_phase (hΦ.of_le (by norm_num)) (by norm_num)]
        exact hd.le.trans (hsecond x (hi hx))) hsep
    (fun p x hx => hAb p.1 x (hi hx)) (fun p x hx => hA'b p.1 x (hi hx))
  convert hu using 1
  ext t p
  rw [intervalIntegral_phase_of_support (hsupp p.1)]

lemma phase_stationary_on_branch {α : Type*} {Φ : ℝ → ℝ} {A : α → ℝ → ℂ}
    (hΦ : ContDiff ℝ 3 Φ) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {a b R d D C₀ C₁ M : ℝ} (hab : a ≤ b) (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hsecond : ∀ x ∈ Icc (a-2*R) (b+2*R), d ≤ iteratedDeriv 2 Φ x)
    (hupper : ∀ x ∈ Icc (a-2*R) (b+2*R), iteratedDeriv 2 Φ x ≤ D)
    (hM : ∀ x ∈ Icc (a-2*R) (b+2*R), |iteratedDeriv 3 Φ x| ≤ M)
    (hAb : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖deriv (A z) x‖ ≤ C₁)
    (hsupp : ∀ z, Function.support (A z) ⊆ Ioc a b) :
    TendstoUniformly (fun t : ℝ => fun p : α ×
      {s : ℝ // s ∈ Icc (deriv Φ (a-R)) (deriv Φ (b+R))} =>
      (Real.sqrt t : ℂ) * (∫ x, A p.1 x * Complex.exp (I * (t*(Φ x-p.2.val*x) : ℝ))) -
        stationaryLeading Φ (A p.1) (a-R) (b+R) p.2.val t)
        (fun _ => 0) atTop := by
  let β := α × {s : ℝ // s ∈ Icc (deriv Φ (a-R)) (deriv Φ (b+R))}
  let φ : β → ℝ → ℝ := fun p x => Φ x-p.2.val*x
  let B : β → ℝ → ℂ := fun p => A p.1
  let v : β → ℝ := fun p => Function.invFunOn (deriv Φ) (Icc (a-R) (b+R)) p.2.val
  have hv (p : β) : v p ∈ Icc (a-R) (b+R) ∧ deriv Φ (v p) = p.2.val :=
    stationary_branch_center (hΦ.of_le (by norm_num)) (by linarith) p.2.property
  have hφ (p : β) : ContDiff ℝ 3 (φ p) := hΦ.sub (contDiff_const.mul contDiff_id)
  have hB (p : β) : ContDiff ℝ 2 (B p) := hA p.1
  have h2 (p : β) (x : ℝ) : iteratedDeriv 2 (φ p) x = iteratedDeriv 2 Φ x :=
    iteratedDeriv_sub_linear_phase (hΦ.of_le (by norm_num)) (by norm_num) p.2.val x
  have h3 (p : β) (x : ℝ) : iteratedDeriv 3 (φ p) x = iteratedDeriv 3 Φ x :=
    iteratedDeriv_sub_linear_phase hΦ (by norm_num) p.2.val x
  have hu := stationary_positive_moving_of_bounds hφ hB hR hd hdD hC₀ hC₁ hM₀
    (l := a-2*R) (u := b+2*R) (v := v)
    (by intro p; constructor <;> have := (hv p).1 <;> rcases this with ⟨h₁,h₂⟩ <;> linarith)
    (by intro p; rw [deriv_sub_linear_phase (hΦ.differentiable (by norm_num)), (hv p).2, sub_self])
    (by intro p x hx; rw [h2]; exact hsecond x hx)
    (by intro p x hx; rw [h2]; exact hupper x hx)
    (by intro p x hx; rw [h3]; exact hM x hx)
    (fun p x hx => hAb p.1 x hx) (fun p x hx => hA'b p.1 x hx)
  have hs (p : β) : Function.support (B p) ⊆ Ioc (a-2*R) (b+2*R) := by
    intro x hx
    have hh := hsupp p.1 hx
    constructor <;> rcases hh with ⟨h₁,h₂⟩ <;> linarith
  simp_rw [intervalIntegral_phase_of_support (hs _), h2] at hu
  convert hu using 1
  ext t p
  simp only [stationaryLeading, if_pos p.2.property]
  rfl

/-- Compactly supported, parameter-uniform stationary phase, including the
noncritical region and zero amplitudes. No weak-convergence replacement is used. -/
lemma compact_support_stationary_uniform {α : Type*} {Φ : ℝ → ℝ} {A : α → ℝ → ℂ}
    (hΦ : ContDiff ℝ 3 Φ) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {a b R d D C₀ C₁ M : ℝ} (hab : a ≤ b) (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hsecond : ∀ x ∈ Icc (a-2*R) (b+2*R), d ≤ iteratedDeriv 2 Φ x)
    (hupper : ∀ x ∈ Icc (a-2*R) (b+2*R), iteratedDeriv 2 Φ x ≤ D)
    (hM : ∀ x ∈ Icc (a-2*R) (b+2*R), |iteratedDeriv 3 Φ x| ≤ M)
    (hAb : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖deriv (A z) x‖ ≤ C₁)
    (hsupp : ∀ z, Function.support (A z) ⊆ Ioc a b) :
    TendstoUniformly (fun t : ℝ => fun p : α × ℝ =>
      (Real.sqrt t : ℂ) * (∫ x, A p.1 x * Complex.exp (I * (t*(Φ x-p.2*x) : ℝ))) -
        stationaryLeading Φ (A p.1) (a-R) (b+R) p.2 t)
        (fun _ => 0) atTop := by
  have hin := phase_stationary_on_branch hΦ hA hab hR hd hdD hC₀ hC₁ hM₀
    hsecond hupper hM hAb hA'b hsupp
  have hout := phase_nonstationary_off_branch hΦ hA hab hR hd hC₀ hC₁ hsecond hAb hA'b hsupp
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hin ε hε,
    Metric.tendstoUniformly_iff.mp hout ε hε] with t ht₁ ht₂
  intro p
  by_cases hp : p.2 ∈ Icc (deriv Φ (a-R)) (deriv Φ (b+R))
  · exact ht₁ (p.1, ⟨p.2,hp⟩)
  · simpa only [stationaryLeading, if_neg hp, sub_zero] using ht₂ (p.1, ⟨p.2,hp⟩)

/-- Negative curvature follows by conjugation, with the same unaltered phase. -/
lemma compact_support_stationary_negative_uniform {α : Type*} {Φ : ℝ → ℝ} {A : α → ℝ → ℂ}
    (hΦ : ContDiff ℝ 3 Φ) (hA : ∀ a, ContDiff ℝ 2 (A a))
    {a b R d D C₀ C₁ M : ℝ} (hab : a ≤ b) (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hsecond : ∀ x ∈ Icc (a-2*R) (b+2*R), iteratedDeriv 2 Φ x ≤ -d)
    (hupper : ∀ x ∈ Icc (a-2*R) (b+2*R), -D ≤ iteratedDeriv 2 Φ x)
    (hM : ∀ x ∈ Icc (a-2*R) (b+2*R), |iteratedDeriv 3 Φ x| ≤ M)
    (hAb : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖deriv (A z) x‖ ≤ C₁)
    (hsupp : ∀ z, Function.support (A z) ⊆ Ioc a b) :
    TendstoUniformly (fun t : ℝ => fun p : α × ℝ =>
      (Real.sqrt t : ℂ) * (∫ x, A p.1 x * Complex.exp (I * (t*(Φ x-p.2*x) : ℝ))) -
        (starRingEnd ℂ) (stationaryLeading (fun x => -Φ x)
          (fun x => (starRingEnd ℂ) (A p.1 x)) (a-R) (b+R) (-p.2) t))
        (fun _ => 0) atTop := by
  let B : α → ℝ → ℂ := fun z x => (starRingEnd ℂ) (A z x)
  have hB (z : α) : ContDiff ℝ 2 (B z) := Complex.conjCLE.contDiff.comp (hA z)
  have hu := compact_support_stationary_uniform hΦ.neg hB hab hR hd hdD hC₀ hC₁ hM₀
    (by intro x hx; simpa using neg_le_neg (hsecond x hx))
    (by intro x hx; simpa using neg_le_neg (hupper x hx))
    (by simpa using hM) (by simpa [B] using hAb)
    (by intro z x hx; simpa [B, deriv_conj_real ((hA z).differentiable (by norm_num))]
          using hA'b z x hx)
    (by intro z; simpa [B, Function.support] using hsupp z)
  have he (t s : ℝ) (z : α) :
      (starRingEnd ℂ) ((Real.sqrt t : ℂ) *
        (∫ x, B z x * Complex.exp (I * (t*(-Φ x-(-s)*x) : ℝ)))) =
      (Real.sqrt t : ℂ) * (∫ x, A z x * Complex.exp (I * (t*(Φ x-s*x) : ℝ))) := by
    simp only [map_mul, conj_ofReal, ← integral_conj, B, conj_conj, ← exp_conj, conj_I]
    congr 2
    funext x
    congr 1
    congr 1
    push_cast
    ring
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with t ht
  intro p
  have hh := ht (p.1,-p.2)
  rw [dist_zero_left] at hh ⊢
  rw [← he, ← map_sub, Complex.norm_conj]
  exact hh

lemma norm_stationaryLeading {Φ : ℝ → ℝ} {A : ℝ → ℂ} {l u s t : ℝ}
    (hs : s ∈ Icc (deriv Φ l) (deriv Φ u)) :
    ‖stationaryLeading Φ A l u s t‖ =
      (Real.sqrt (iteratedDeriv 2 Φ (Function.invFunOn (deriv Φ) (Icc l u) s) /
        (2*Real.pi)))⁻¹ * ‖A (Function.invFunOn (deriv Φ) (Icc l u) s)‖ := by
  simp only [stationaryLeading, if_pos hs, norm_mul, norm_inv]
  simp [Complex.norm_exp, mul_re, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma stationaryLeading_norm_time (Φ : ℝ → ℝ) (A : ℝ → ℂ) (l u s t t' : ℝ) :
    ‖stationaryLeading Φ A l u s t‖ = ‖stationaryLeading Φ A l u s t'‖ := by
  by_cases hs : s ∈ Icc (deriv Φ l) (deriv Φ u)
  · rw [norm_stationaryLeading hs, norm_stationaryLeading hs]
  · simp only [stationaryLeading, if_neg hs]

lemma stationaryLeading_bound {Φ : ℝ → ℝ} {A : ℝ → ℂ} {l u s t d C : ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hlu : l ≤ u) (hd : 0 < d) (hC : 0 ≤ C)
    (hsecond : ∀ x ∈ Icc l u, d ≤ iteratedDeriv 2 Φ x)
    (hA : ∀ x ∈ Icc l u, ‖A x‖ ≤ C) :
    ‖stationaryLeading Φ A l u s t‖ ≤ C / Real.sqrt (d/(2*Real.pi)) := by
  by_cases hs : s ∈ Icc (deriv Φ l) (deriv Φ u)
  · rw [norm_stationaryLeading hs]
    have hv := (stationary_branch_center hΦ hlu hs).1
    have hd' : 0 < d/(2*Real.pi) := by positivity
    have hroot : Real.sqrt (d/(2*Real.pi)) ≤
        Real.sqrt (iteratedDeriv 2 Φ (Function.invFunOn (deriv Φ) (Icc l u) s)/(2*Real.pi)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hsecond _ hv) (by positivity))
    calc
      _ ≤ (Real.sqrt (iteratedDeriv 2 Φ (Function.invFunOn (deriv Φ) (Icc l u) s)/(2*Real.pi)))⁻¹ * C :=
        mul_le_mul_of_nonneg_left (hA _ hv) (by positivity)
      _ ≤ (Real.sqrt (d/(2*Real.pi)))⁻¹ * C := mul_le_mul_of_nonneg_right
        (by simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd') hroot) hC
      _ = _ := by ring
  · simp only [stationaryLeading, if_neg hs, norm_zero]
    positivity

lemma compact_phase_tail_bound {Φ : ℝ → ℝ} {A : ℝ → ℂ}
    (hΦ : ContDiff ℝ 3 Φ) (hA : ContDiff ℝ 2 A)
    {a b t s M C₀ C₁ : ℝ} (hab : a ≤ b) (ht : 0 < t) (hs : s ≠ 0)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsM : 2*M ≤ |s|)
    (hfirst : ∀ x ∈ Icc a b, |deriv Φ x| ≤ M)
    (hsecond : ∀ x ∈ Icc a b, 0 ≤ iteratedDeriv 2 Φ x)
    (hAb : ∀ x ∈ Icc a b, ‖A x‖ ≤ C₀)
    (hA'b : ∀ x ∈ Icc a b, ‖deriv A x‖ ≤ C₁)
    (hsupp : Function.support A ⊆ Ioc a b) :
    ‖∫ x, A x * Complex.exp (I * (t*(Φ x-s*x) : ℝ))‖ ≤
      2*(4*C₀+(b-a)*C₁)/(t*|s|) := by
  let φ : ℝ → ℝ := fun x => Φ x-s*x
  have hφ : ContDiff ℝ 3 φ := hΦ.sub (contDiff_const.mul contDiff_id)
  have hq : ContDiff ℝ 2 (deriv φ) := hφ.deriv'
  have hsep (x : ℝ) (hx : x ∈ Icc a b) : |s|/2 ≤ |deriv φ x| := by
    rw [deriv_sub_linear_phase (hΦ.differentiable (by norm_num))]
    have htri : |s| ≤ |deriv Φ x-s|+|deriv Φ x| := by
      calc
        _ = |deriv Φ x-(deriv Φ x-s)| := by congr 1; ring
        _ ≤ |deriv Φ x|+|deriv Φ x-s| := by simpa only [Real.norm_eq_abs] using norm_sub_le (deriv Φ x) (deriv Φ x-s)
        _ = _ := by ring
    have hh := hfirst x hx
    linarith
  have hh := nonstationary_monotone_bound hab ht.ne' (half_pos (abs_pos.mpr hs)) hC₀ hC₁
    (φ := φ) (q := deriv φ) (q' := deriv (deriv φ)) (A := A) (A' := deriv A)
    (fun x _ => (hφ.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hq.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hA.differentiable (by norm_num) x).hasDerivAt)
    (hq.continuous_deriv (by norm_num)).continuousOn
    (hA.continuous_deriv (by norm_num)).continuousOn
    (by intro x hx
        have hh := hsecond x hx
        have he := iteratedDeriv_sub_linear_phase (hΦ.of_le (by norm_num)) (by norm_num : 2 ≤ 2) s x
        simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hh.trans he.ge)
    hsep hAb hA'b
  rw [intervalIntegral_phase_of_support hsupp] at hh
  convert hh using 1
  rw [abs_of_pos ht]
  field_simp

end ThreeTorus
noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology
namespace ThreeTorus

lemma norm_sq_difference_bound (z w : ℂ) {ε L : ℝ} (hε : 0 ≤ ε) (_hL : 0 ≤ L)
    (he : ‖z-w‖ ≤ ε) (hw : ‖w‖ ≤ L) :
    |‖z‖^2-‖w‖^2| ≤ ε*(ε+2*L) := by
  have hz : ‖z‖ ≤ ε+L := by
    calc
      ‖z‖ ≤ ‖z-w‖+‖w‖ := by simpa [norm_sub_rev, add_comm] using norm_le_insert w z
      _ ≤ _ := add_le_add he hw
  calc
    _ = |‖z‖-‖w‖| *(‖z‖+‖w‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z‖+‖w‖)]
      ring
    _ ≤ ε*(ε+2*L) := mul_le_mul ((abs_norm_sub_norm_le z w).trans he)
      (by linarith) (by positivity) hε

lemma stationary_pointwise_mass_bound (z w : ℂ) {N ε L : ℝ} (hN : 0 < N)
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (he : ‖(Real.sqrt N : ℂ)*z-w‖ ≤ ε) (hw : ‖w‖ ≤ L) :
    |‖z‖^2-N⁻¹*‖w‖^2| ≤ (ε*(ε+2*L))/N := by
  have h := norm_sq_difference_bound ((Real.sqrt N : ℂ)*z) w hε hL he hw
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hN.le] at h
  apply (le_div_iff₀ hN).mpr
  calc
    _ = |N*‖z‖^2-‖w‖^2| := by
      calc
        _ = |(‖z‖^2-N⁻¹*‖w‖^2)*N| := by rw [abs_mul, abs_of_pos hN]
        _ = _ := by congr 1; field_simp
    _ ≤ _ := h

lemma stationary_integrated_mass_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C Ld : Ω → ℂ} {N ε L : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hi : Integrable (fun x => |‖C x‖^2-N⁻¹*‖Ld x‖^2|) μ)
    (he : ∀ x, ‖(Real.sqrt N : ℂ)*C x-Ld x‖ ≤ ε) (hw : ∀ x, ‖Ld x‖ ≤ L) :
    (∫ x, |‖C x‖^2-N⁻¹*‖Ld x‖^2| ∂μ) ≤ ε*(ε+2*L)/N := by
  calc
    _ ≤ ∫ _ : Ω, ε*(ε+2*L)/N ∂μ := integral_mono hi (integrable_const _)
      (fun x => stationary_pointwise_mass_bound (C x) (Ld x) hN hε hL (he x) (hw x))
    _ = _ := by simp

lemma integer_band_card_bound (K n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc (-(K*n : ℤ)) (K*n)).card : ℝ) ≤ (2*(K:ℝ)+1)*(n:ℝ) := by
  rw [Int.card_Icc]
  have he : ((K*n : ℤ)+1-(-(K*n : ℤ))).toNat = 2*K*n+1 := by
    have he' : (K*n : ℤ)+1-(-(K*n : ℤ)) = ((2*K*n+1 : ℕ) : ℤ) := by push_cast; ring
    rw [he']
    exact Int.toNat_natCast _
  rw [he]
  push_cast
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma stationary_band_mass_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C Ld : ℤ → Ω → ℂ} {ε L : ℝ}
    (K n : ℕ) (hn : 1 ≤ n) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hi : ∀ j, Integrable (fun x => |‖C j x‖^2-(n:ℝ)⁻¹*‖Ld j x‖^2|) μ)
    (he : ∀ j x, ‖(Real.sqrt n : ℂ)*C j x-Ld j x‖ ≤ ε)
    (hw : ∀ j x, ‖Ld j x‖ ≤ L) :
    (∑ j ∈ Finset.Icc (-(K*n : ℤ)) (K*n), ∫ x, |‖C j x‖^2-(n:ℝ)⁻¹*‖Ld j x‖^2| ∂μ)
      ≤ (2*(K:ℝ)+1)*(ε*(ε+2*L)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc
    _ ≤ ∑ j ∈ Finset.Icc (-(K*n : ℤ)) (K*n), ε*(ε+2*L)/(n:ℝ) :=
      Finset.sum_le_sum (fun j _ => stationary_integrated_mass_bound hn' hε hL (hi j) (he j) (hw j))
    _ = ((Finset.Icc (-(K*n : ℤ)) (K*n)).card : ℝ)*(ε*(ε+2*L)/(n:ℝ)) := by simp
    _ ≤ ((2*(K:ℝ)+1)*(n:ℝ))*(ε*(ε+2*L)/(n:ℝ)) :=
      mul_le_mul_of_nonneg_right (integer_band_card_bound K n hn) (by positivity)
    _ = _ := by field_simp

lemma integer_band_exhausts (K : ℕ) (hK : 1 ≤ K) (j : ℤ) :
    ∀ᶠ n : ℕ in atTop, j ∈ Finset.Icc (-(K*n : ℤ)) (K*n) := by
  filter_upwards [eventually_ge_atTop j.natAbs] with n hn
  have hab : |j| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hn
  have hkn : (n : ℤ) ≤ (K : ℤ)*n := by
    have hKn : n ≤ K*n := by nlinarith
    exact_mod_cast hKn
  simpa only [Finset.mem_Icc] using abs_le.mp (hab.trans hkn)

lemma stationary_tail_mass_tendsto {E : ℕ → ℤ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    {B : ℤ → ℝ} (hB : Summable B)
    (hE0 : ∀ n j, 0 ≤ E n j)
    (hEB : ∀ᶠ n : ℕ in atTop, ∀ j, j ∉ Finset.Icc (-(K*n : ℤ)) (K*n) → E n j ≤ B j) :
    Tendsto (fun n : ℕ => ∑' j : ℤ,
      if j ∈ Finset.Icc (-(K*n : ℤ)) (K*n) then 0 else E n j) atTop (𝓝 0) := by
  classical
  have hB' : Summable (fun j => |B j|) := hB.abs
  have hh := tendsto_tsum_of_dominated_convergence (bound := fun j => |B j|) hB'
    (f := fun n : ℕ => fun j : ℤ => if j ∈ Finset.Icc (-(K*n : ℤ)) (K*n) then 0 else E n j)
    (g := fun _ : ℤ => (0 : ℝ))
    (fun j => tendsto_const_nhds.congr' (by
      filter_upwards [integer_band_exhausts K hK j] with n hn
      simp only [if_pos hn]))
    (by filter_upwards [hEB] with n hn
        intro j
        split_ifs with hj
        · simp only [norm_zero]; exact abs_nonneg _
        · rw [Real.norm_eq_abs, abs_of_nonneg (hE0 n j)]
          exact (hn j hj).trans (le_abs_self _))
  simpa only [tsum_zero] using hh

lemma stationary_tail_square_bound_summable (D : ℝ) :
    Summable (fun j : ℤ => D^2/(j:ℝ)^2) := by
  simpa only [mul_one_div] using
    ((Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left (D^2))

lemma stationary_band_mass_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C Ld : ℕ → ℤ → Ω → ℂ} {L : ℝ}
    (K : ℕ) (hL : 0 ≤ L)
    (hi : ∀ n j, Integrable (fun x => |‖C n j x‖^2-(n:ℝ)⁻¹*‖Ld n j x‖^2|) μ)
    (he : TendstoUniformly (fun n : ℕ => fun p : ℤ × Ω =>
      (Real.sqrt n : ℂ)*C n p.1 p.2-Ld n p.1 p.2) (fun _ => 0) atTop)
    (hw : ∀ n j x, ‖Ld n j x‖ ≤ L) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc (-(K*n : ℤ)) (K*n),
      ∫ x, |‖C n j x‖^2-(n:ℝ)⁻¹*‖Ld n j x‖^2| ∂μ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c : ℝ := 2*(K:ℝ)+1
  have hc : 0 < c := by dsimp [c]; positivity
  let δ : ℝ := min 1 (ε/(2*c*(1+2*L)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε/(2*c*(1+2*L)) := min_le_right _ _
  have hbound : c*(δ*(δ+2*L)) < ε := by
    calc
      _ ≤ c*(δ*(1+2*L)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith : δ+2*L ≤ 1+2*L) hδ.le) hc.le
      _ ≤ c*((ε/(2*c*(1+2*L)))*(1+2*L)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hδ2 (by positivity)) hc.le
      _ = ε/2 := by field_simp
      _ < ε := by linarith
  filter_upwards [Metric.tendstoUniformly_iff.mp he δ hδ,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hb := stationary_band_mass_bound K n hn1 hδ.le hL (hi n)
    (fun j x => by simpa only [dist_zero_left] using (hn (j,x)).le) (hw n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hb.trans_lt hbound

lemma tsum_band_tail_decomposition {E B : ℤ → ℝ} (S : Finset ℤ)
    (hE : ∀ j, 0 ≤ E j) (hB : Summable B) (hEB : ∀ j ∉ S, E j ≤ B j) :
    (∑' j, E j) = (∑ j ∈ S, E j) + ∑' j, if j ∈ S then 0 else E j := by
  classical
  have hs : HasSum (fun j => if j ∈ S then E j else 0) (∑ j ∈ S, E j) := by
    convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (s := S)
      (fun j hj => show (if j ∈ S then E j else 0) = 0 by simp [hj]) using 1
    exact Finset.sum_congr rfl (fun j hj => by simp [hj])
  have ht : Summable (fun j => if j ∈ S then 0 else E j) := by
    apply hB.abs.of_norm_bounded
    intro j
    split_ifs with hj
    · simp
    · rw [Real.norm_eq_abs, abs_of_nonneg (hE j)]
      exact (hEB j hj).trans (le_abs_self _)
  have hh := hs.add ht.hasSum
  have he (j : ℤ) : (if j ∈ S then E j else 0) + (if j ∈ S then 0 else E j) = E j := by
    split_ifs <;> simp
  exact (hh.congr_fun (fun j => (he j).symm)).tsum_eq

lemma tsum_tendsto_zero_of_band_and_tail {E : ℕ → ℤ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    {B : ℤ → ℝ} (hB : Summable B) (hE0 : ∀ n j, 0 ≤ E n j)
    (hEB : ∀ᶠ n : ℕ in atTop, ∀ j, j ∉ Finset.Icc (-(K*n : ℤ)) (K*n) → E n j ≤ B j)
    (hc : Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc (-(K*n : ℤ)) (K*n), E n j) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑' j : ℤ, E n j) atTop (𝓝 0) := by
  have ht := stationary_tail_mass_tendsto hK hB hE0 hEB
  have hh := hc.add ht
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [hEB] with n hn
  exact (tsum_band_tail_decomposition _ (hE0 n) hB hn).symm

/-- Summed L¹ coefficient-mass conclusion; unlike weak convergence this controls
all retained index subarrays and their pushforwards. -/
lemma summed_stationary_mass {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {C Ld : ℕ → ℤ → Ω → ℂ} {L D : ℝ}
    (K : ℕ) (hK : 1 ≤ K) (hL : 0 ≤ L)
    (hi : ∀ n j, Integrable (fun x => |‖C n j x‖^2-(n:ℝ)⁻¹*‖Ld n j x‖^2|) μ)
    (he : TendstoUniformly (fun n : ℕ => fun p : ℤ × Ω =>
      (Real.sqrt n : ℂ)*C n p.1 p.2-Ld n p.1 p.2) (fun _ => 0) atTop)
    (hw : ∀ n j x, ‖Ld n j x‖ ≤ L)
    (ht : ∀ᶠ n : ℕ in atTop, ∀ j, j ∉ Finset.Icc (-(K*n : ℤ)) (K*n) →
      (∫ x, |‖C n j x‖^2-(n:ℝ)⁻¹*‖Ld n j x‖^2| ∂μ) ≤ D^2/(j:ℝ)^2) :
    Tendsto (fun n : ℕ => ∑' j : ℤ,
      ∫ x, |‖C n j x‖^2-(n:ℝ)⁻¹*‖Ld n j x‖^2| ∂μ) atTop (𝓝 0) := by
  exact tsum_tendsto_zero_of_band_and_tail hK (stationary_tail_square_bound_summable D)
    (by intros; positivity) ht (stationary_band_mass_tendsto K hL hi he hw)

end ThreeTorus

namespace ThreeTorus

/-- Rounding is in the slow Fourier slope, not a translation of the fast variable. -/
public def passageSlope (κ : ℝ) (α : ℕ → ℝ) (n : ℕ) (j : ℤ) : ℝ := κ*(j:ℝ)/(n:ℝ)-α n

public def passageCoefficient {Ω : Type*} (Φ : ℝ → ℝ) (A : Ω → ℝ → ℂ)
    (κ : ℝ) (α : ℕ → ℝ) (n : ℕ) (j : ℤ) (z : Ω) : ℂ :=
  ∫ x, A z x * Complex.exp (I * ((n:ℝ)*(Φ x-passageSlope κ α n j*x) : ℝ))

public def passageLeading {Ω : Type*} (Φ : ℝ → ℝ) (A : Ω → ℝ → ℂ)
    (a b R κ : ℝ) (α : ℕ → ℝ) (n : ℕ) (j : ℤ) (z : Ω) : ℂ :=
  stationaryLeading Φ (A z) (a-R) (b+R) (passageSlope κ α n j) n

lemma passage_uniform_error {Ω : Type*} {Φ : ℝ → ℝ} {A : Ω → ℝ → ℂ}
    (hΦ : ContDiff ℝ 3 Φ) (hA : ∀ z, ContDiff ℝ 2 (A z))
    {a b R d D C₀ C₁ M : ℝ} (hab : a ≤ b) (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M)
    (hsecond : ∀ x ∈ Icc (a-2*R) (b+2*R), d ≤ iteratedDeriv 2 Φ x)
    (hupper : ∀ x ∈ Icc (a-2*R) (b+2*R), iteratedDeriv 2 Φ x ≤ D)
    (hM : ∀ x ∈ Icc (a-2*R) (b+2*R), |iteratedDeriv 3 Φ x| ≤ M)
    (hAb : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖deriv (A z) x‖ ≤ C₁)
    (hsupp : ∀ z, Function.support (A z) ⊆ Ioc a b) (κ : ℝ) (α : ℕ → ℝ) :
    TendstoUniformly (fun n : ℕ => fun p : ℤ × Ω =>
      (Real.sqrt n : ℂ)*passageCoefficient Φ A κ α n p.1 p.2 -
        passageLeading Φ A a b R κ α n p.1 p.2) (fun _ => 0) atTop := by
  have hh := compact_support_stationary_uniform hΦ hA hab hR hd hdD hC₀ hC₁ hM₀
    hsecond hupper hM hAb hA'b hsupp
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ))
    (Metric.tendstoUniformly_iff.mp hh ε hε)] with n hn
  intro p
  exact hn (p.2, passageSlope κ α n p.1)

lemma passageSlope_large {κ C M : ℝ} {α : ℕ → ℝ} {K n : ℕ} {j : ℤ}
    (hκ : 0 < κ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hK : 2*(C+M+1) ≤ κ*K)
    (hn : 1 ≤ n) (hα : |α n| ≤ C) (hj : j ∉ Finset.Icc (-(K*n : ℤ)) (K*n)) :
    2*M < |passageSlope κ α n j| ∧
      κ*|(j:ℝ)|/(2*(n:ℝ)) ≤ |passageSlope κ α n j| ∧ j ≠ 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj' : (K:ℝ)*n < |(j:ℝ)| := by
    have hji : (K:ℤ)*n < |j| := by
      simpa only [Finset.mem_Icc, ← abs_le, not_le] using hj
    exact_mod_cast hji
  have hv : κ*K < κ*|(j:ℝ)|/(n:ℝ) := by
    apply (lt_div_iff₀ hn').mpr
    nlinarith
  have htri : κ*|(j:ℝ)|/(n:ℝ)-C ≤ |passageSlope κ α n j| := by
    have ht := abs_sub_abs_le_abs_sub (κ*(j:ℝ)/(n:ℝ)) (α n)
    rw [abs_div, abs_mul, abs_of_pos hκ, abs_of_pos hn'] at ht
    dsimp [passageSlope]
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [show κ*|(j:ℝ)|/(2*(n:ℝ)) = (κ*|(j:ℝ)|/(n:ℝ))/2 by ring]
    linarith
  · intro he
    subst j
    simp only [Int.cast_zero, abs_zero] at hj'
    have : 0 ≤ (K:ℝ)*n := by positivity
    linarith

lemma passage_arrays_tail {Ω : Type*} {Φ : ℝ → ℝ} {A : Ω → ℝ → ℂ}
    (hΦ : ContDiff ℝ 3 Φ) (hA : ∀ z, ContDiff ℝ 2 (A z))
    {a b R d C₀ C₁ M C κ : ℝ} {α : ℕ → ℝ} {K n : ℕ} {j : ℤ}
    (hab : a ≤ b) (hR : 0 < R) (hd : 0 < d) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hκ : 0 < κ) (hK : 2*(C+M+1) ≤ κ*K)
    (hn : 1 ≤ n) (hα : |α n| ≤ C)
    (hfirst : ∀ x ∈ Icc (a-2*R) (b+2*R), |deriv Φ x| ≤ M)
    (hsecond : ∀ x ∈ Icc (a-2*R) (b+2*R), d ≤ iteratedDeriv 2 Φ x)
    (hAb : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖deriv (A z) x‖ ≤ C₁)
    (hsupp : ∀ z, Function.support (A z) ⊆ Ioc a b)
    (hj : j ∉ Finset.Icc (-(K*n:ℤ)) (K*n)) (z : Ω) :
    passageLeading Φ A a b R κ α n j z = 0 ∧
      ‖passageCoefficient Φ A κ α n j z‖ ≤ (4*(4*C₀+(b-a)*C₁)/κ)/|(j:ℝ)| := by
  obtain ⟨hlarge,hlower,hj0⟩ := passageSlope_large hκ hC hM hK hn hα hj
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsub : Icc a b ⊆ Icc (a-2*R) (b+2*R) := by intro x hx; constructor <;> linarith [hx.1,hx.2]
  have hleft : a-R ∈ Icc (a-2*R) (b+2*R) := by constructor <;> linarith
  have hright : b+R ∈ Icc (a-2*R) (b+2*R) := by constructor <;> linarith
  have hnot : passageSlope κ α n j ∉ Icc (deriv Φ (a-R)) (deriv Φ (b+R)) := by
    intro hh
    have hl := abs_le.mp (hfirst _ hleft)
    have hr := abs_le.mp (hfirst _ hright)
    have hh' : |passageSlope κ α n j| ≤ M := abs_le.mpr ⟨hl.1.trans hh.1,hh.2.trans hr.2⟩
    linarith
  refine ⟨by simp only [passageLeading, stationaryLeading, if_neg hnot], ?_⟩
  have hs : passageSlope κ α n j ≠ 0 := abs_pos.mp (lt_of_le_of_lt (by positivity : 0 ≤ 2*M) hlarge)
  have hb := compact_phase_tail_bound hΦ (hA z) hab hn' hs hC₀ hC₁ hlarge.le
    (fun x hx => hfirst x (hsub hx)) (fun x hx => hd.le.trans (hsecond x (hsub hx)))
    (fun x hx => hAb z x (hsub hx)) (fun x hx => hA'b z x (hsub hx)) (hsupp z)
  apply hb.trans
  have hjpos : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj0)
  have hnum : 0 ≤ 2*(4*C₀+(b-a)*C₁) := by positivity
  calc
    _ ≤ (2*(4*C₀+(b-a)*C₁))/((n:ℝ)*(κ*|(j:ℝ)|/(2*(n:ℝ)))) :=
      div_le_div_of_nonneg_left hnum (by positivity) (mul_le_mul_of_nonneg_left hlower hn'.le)
    _ = _ := by field_simp; ring

/-- The strong summed mass estimate used in the passage lemma. -/
lemma passage_summed_mass {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Φ : ℝ → ℝ} {A : Ω → ℝ → ℂ}
    (hΦ : ContDiff ℝ 3 Φ) (hA : ∀ z, ContDiff ℝ 2 (A z))
    {a b R d D C₀ C₁ M M₁ C κ : ℝ} {α : ℕ → ℝ}
    (hab : a ≤ b) (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M) (hM₁ : 0 ≤ M₁)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hα : ∀ n, |α n| ≤ C)
    (hfirst : ∀ x ∈ Icc (a-2*R) (b+2*R), |deriv Φ x| ≤ M₁)
    (hsecond : ∀ x ∈ Icc (a-2*R) (b+2*R), d ≤ iteratedDeriv 2 Φ x)
    (hupper : ∀ x ∈ Icc (a-2*R) (b+2*R), iteratedDeriv 2 Φ x ≤ D)
    (hM : ∀ x ∈ Icc (a-2*R) (b+2*R), |iteratedDeriv 3 Φ x| ≤ M)
    (hAb : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖A z x‖ ≤ C₀)
    (hA'b : ∀ z x, x ∈ Icc (a-2*R) (b+2*R) → ‖deriv (A z) x‖ ≤ C₁)
    (hsupp : ∀ z, Function.support (A z) ⊆ Ioc a b)
    (hi : ∀ n j, Integrable (fun z => |‖passageCoefficient Φ A κ α n j z‖^2 -
      (n:ℝ)⁻¹*‖passageLeading Φ A a b R κ α n j z‖^2|) μ) :
    Tendsto (fun n : ℕ => ∑' j : ℤ, ∫ z,
      |‖passageCoefficient Φ A κ α n j z‖^2 -
        (n:ℝ)⁻¹*‖passageLeading Φ A a b R κ α n j z‖^2| ∂μ) atTop (𝓝 0) := by
  obtain ⟨K₀,hK₀⟩ := exists_nat_ge (2*(C+M₁+1)/κ)
  let K := max K₀ 1
  have hK : 2*(C+M₁+1) ≤ κ*K := by
    have hh : (K₀:ℝ) ≤ K := by exact_mod_cast (le_max_left K₀ 1)
    have hh' := (div_le_iff₀ hκ).mp (hK₀.trans hh)
    nlinarith
  have hK1 : 1 ≤ K := le_max_right _ _
  have hsub : Icc (a-R) (b+R) ⊆ Icc (a-2*R) (b+2*R) := by
    intro x hx; constructor <;> linarith [hx.1,hx.2]
  apply summed_stationary_mass K hK1 (L := C₀ / Real.sqrt (d/(2*Real.pi)))
    (D := 4*(4*C₀+(b-a)*C₁)/κ) (by positivity) hi
    (passage_uniform_error hΦ hA hab hR hd hdD hC₀ hC₁ hM₀ hsecond hupper hM hAb hA'b hsupp κ α)
  · intro n j z
    exact stationaryLeading_bound (hΦ.of_le (by norm_num)) (by linarith) hd hC₀
      (fun x hx => hsecond x (hsub hx)) (fun x hx => hAb z x (hsub hx))
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    intro j hj
    have hb := passage_arrays_tail hΦ hA hab hR hd hC₀ hC₁ hM₁ hC hκ hK hn (hα n)
      hfirst hsecond hAb hA'b hsupp hj
    calc
      _ ≤ ∫ _ : Ω, (4*(4*C₀+(b-a)*C₁)/κ)^2/(j:ℝ)^2 ∂μ :=
        integral_mono (hi n j) (integrable_const _) (by
          intro z
          dsimp only
          rw [(hb z).1, norm_zero, zero_pow (by omega), mul_zero, sub_zero,
            abs_of_nonneg (sq_nonneg _)]
          have hh := sq_le_sq₀ (norm_nonneg (passageCoefficient Φ A κ α n j z)) (by positivity : 0 ≤ (4*(4*C₀+(b-a)*C₁)/κ)/|(j:ℝ)|)
          have hh' := hh.mpr (hb z).2
          simpa only [div_pow, sq_abs] using hh')
      _ = _ := by simp

end ThreeTorus

end

end

end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.PassageMass ===
section

namespace OAI

/-! Actual Fourier passage coefficients, branch Jacobians, rounding removal, and integrated stationary mass. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
open MeasureTheory Set
open scoped ENNReal Topology

namespace ThreeTorus

lemma continuous_fourierCoeff_param {Ω : Type*} [TopologicalSpace Ω]
    [FirstCountableTopology Ω] [LocallyCompactSpace Ω]
    {f : Ω → UnitAddCircle → ℂ} (hf : Continuous f.uncurry) (j : ℤ) :
    Continuous (fun a => fourierCoeff (f a) j) := by
  have hh : Continuous (fun p : Ω × UnitAddCircle => fourier (-j) p.2*f p.1 p.2) :=
    ((fourier (-j)).continuous.comp continuous_snd).mul hf
  simpa only [fourierCoeff,smul_eq_mul,setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := AddCircle.haarAddCircle)
      (f := fun a θ => fourier (-j) θ*f a θ) hh isCompact_univ)

/-- The precise old-amplitude Fourier coefficients in the passage chart. -/
public def passageFourierInput (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (a θ : UnitAddCircle) : ℂ :=
  A (θ,a)*fourier m (H θ)

public def exactPassageCoeff (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (j : ℤ) (a : UnitAddCircle) : ℂ :=
  fourierCoeff (passageFourierInput m H A a) j

public def retainedPassage (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (S : Finset ℤ)
    (χ : ℤ → UnitAddCircle → ℝ) (ψ : UnitAddCircle → ℝ) (x : TripleTorus) : ℂ :=
  ∑ j ∈ S, (ψ x.2.1:ℂ)*(χ j x.2.1:ℂ)*exactPassageCoeff m H A j x.2.1*
    fourier m x.2.2*fourier j x.1

lemma continuous_passageFourierInput {m : ℤ} {H : UnitAddCircle → UnitAddCircle}
    {A : UnitAddCircle × UnitAddCircle → ℂ} (hH : Continuous H) (hA : Continuous A) :
    Continuous (passageFourierInput m H A).uncurry := by
  exact (hA.comp continuous_swap).mul ((fourier m).continuous.comp (hH.comp continuous_snd))

lemma continuous_exactPassageCoeff {m : ℤ} {H : UnitAddCircle → UnitAddCircle}
    {A : UnitAddCircle × UnitAddCircle → ℂ} (hH : Continuous H) (hA : Continuous A) (j : ℤ) :
    Continuous (exactPassageCoeff m H A j) :=
  continuous_fourierCoeff_param (continuous_passageFourierInput hH hA) j

lemma packet_in_passage_chart (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (x : TripleTorus) :
    packet m A ((passageChart H).symm x) =
      passageFourierInput m H A x.2.1 x.1*fourier m x.2.2 := by
  change A (x.1,x.2.1)*fourier m (x.2.2-(-H x.1)) =
    (A (x.1,x.2.1)*fourier m (H x.1))*fourier m x.2.2
  simp only [sub_neg_eq_add,fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  ring

lemma retainedPassage_error_norm (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (S : Finset ℤ)
    (χ : ℤ → UnitAddCircle → ℝ) (ψ : UnitAddCircle → ℝ) (x : TripleTorus) :
    ‖(ψ x.2.1:ℂ)*packet m A ((passageChart H).symm x)-
      retainedPassage m H A S χ ψ x‖^2 =
    ψ x.2.1^2*‖passageFourierInput m H A x.2.1 x.1-
      ∑ j ∈ S, (χ j x.2.1:ℂ)*exactPassageCoeff m H A j x.2.1*fourier j x.1‖^2 := by
  rw [packet_in_passage_chart]
  have he : (ψ x.2.1:ℂ)*
      (passageFourierInput m H A x.2.1 x.1*fourier m x.2.2)-
      retainedPassage m H A S χ ψ x =
      (ψ x.2.1:ℂ)*fourier m x.2.2*(passageFourierInput m H A x.2.1 x.1-
        ∑ j ∈ S, (χ j x.2.1:ℂ)*exactPassageCoeff m H A j x.2.1*fourier j x.1) := by
    unfold retainedPassage
    rw [mul_sub,Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _; ring
  rw [he,norm_mul,norm_mul,show ‖fourier m x.2.2‖ = 1 from Circle.norm_coe _,mul_one,
    mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma integrated_retainedPassage_error {m : ℤ} {H : UnitAddCircle → UnitAddCircle}
    {A : UnitAddCircle × UnitAddCircle → ℂ} (hH : Continuous H) (hA : Continuous A)
    (S : Finset ℤ) (χ : ℤ → UnitAddCircle → ℝ) (hχ : ∀ j, Continuous (χ j))
    (ψ : UnitAddCircle → ℝ) (hψ : Continuous ψ) :
    (∫ x : TripleTorus,
      ‖(ψ x.2.1:ℂ)*packet m A ((passageChart H).symm x)-
        retainedPassage m H A S χ ψ x‖^2 ∂tripleVolume) =
    ∫ a : UnitAddCircle, ψ a^2*(∫ θ : UnitAddCircle,
      ‖passageFourierInput m H A a θ-
        ∑ j ∈ S, (χ j a:ℂ)*exactPassageCoeff m H A j a*fourier j θ‖^2
          ∂AddCircle.haarAddCircle) ∂AddCircle.haarAddCircle := by
  let E : UnitAddCircle → UnitAddCircle → ℝ := fun a θ => ψ a^2*
    ‖passageFourierInput m H A a θ-
      ∑ j ∈ S, (χ j a:ℂ)*exactPassageCoeff m H A j a*fourier j θ‖^2
  have hE : Continuous E.uncurry := by
    apply ((hψ.comp continuous_fst).pow 2).mul
    apply Continuous.pow
    apply Continuous.norm
    apply (continuous_passageFourierInput hH hA).sub
    apply continuous_finsetSum
    intro j _hj
    exact (((Complex.continuous_ofReal.comp (hχ j)).comp continuous_fst).mul
      ((continuous_exactPassageCoeff hH hA j).comp continuous_fst)).mul
      ((fourier j).continuous.comp continuous_snd)
  simp_rw [retainedPassage_error_norm]
  change (∫ x : TripleTorus, E x.2.1 x.1 ∂tripleVolume) = _
  have hit : Integrable (fun x : TripleTorus => E x.2.1 x.1) tripleVolume :=
    (hE.comp (continuous_snd.fst.prodMk continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hit]
  have hinner (θ : UnitAddCircle) :
      (∫ p : UnitAddCircle × UnitAddCircle, E p.1 θ ∂slowVolume) =
        ∫ a : UnitAddCircle, E a θ ∂AddCircle.haarAddCircle := by
    rw [integral_prod]
    · simp
    · exact (hE.comp (continuous_fst.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [hinner]
  rw [integral_integral_swap]
  · congr 1; funext a
    exact integral_const_mul _ _
  · exact (hE.comp continuous_swap).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end ThreeTorus

namespace ThreeTorus

/-- The exact torus coefficient as a compactly supported real oscillatory integral.
The support hypothesis is the lifted good-arc support, not a Fourier approximation. -/
lemma exactPassageCoeff_real_integral {m j : ℤ} {H : UnitAddCircle → UnitAddCircle}
    {A : UnitAddCircle × UnitAddCircle → ℂ} {a : UnitAddCircle} {o : ℝ}
    {H₀ : ℝ → ℝ} {A₀ : ℝ → ℂ}
    (hH : ∀ x : ℝ, H (x : UnitAddCircle) = (H₀ x : UnitAddCircle))
    (hA : ∀ x ∈ Ioc o (o+1), A ((x : UnitAddCircle),a) = A₀ x)
    (hAs : Function.support A₀ ⊆ Ioc o (o+1)) :
    exactPassageCoeff m H A j a =
      ∫ x : ℝ, A₀ x*Complex.exp (Complex.I*((2*Real.pi*((m:ℝ)*H₀ x-j*x)):ℝ)) := by
  unfold exactPassageCoeff
  rw [fourierCoeff_eq_intervalIntegral _ _ o]
  simp only [one_div,inv_one,one_smul]
  have he (x : ℝ) (hx : x ∈ Ioc o (o+1)) :
      fourier (-j) (x : UnitAddCircle) • passageFourierInput m H A a (x : UnitAddCircle) =
        A₀ x*Complex.exp (Complex.I*((2*Real.pi*((m:ℝ)*H₀ x-j*x)):ℝ)) := by
    simp only [passageFourierInput,hA x hx,hH x,smul_eq_mul,fourier_coe_apply]
    simp only [Complex.ofReal_one,div_one,Int.cast_neg]
    rw [show Complex.exp (2*Real.pi*Complex.I*(-(j:ℂ))*(x:ℂ))*
        (A₀ x*Complex.exp (2*Real.pi*Complex.I*(m:ℂ)*(H₀ x:ℂ))) =
        A₀ x*(Complex.exp (2*Real.pi*Complex.I*(-(j:ℂ))*(x:ℂ))*
          Complex.exp (2*Real.pi*Complex.I*(m:ℂ)*(H₀ x:ℂ))) by ring,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  calc
    _ = ∫ x in o..o+1, A₀ x*Complex.exp (Complex.I*((2*Real.pi*((m:ℝ)*H₀ x-j*x)):ℝ)) := by
      rw [intervalIntegral.integral_of_le (by linarith : o ≤ o+1),
        intervalIntegral.integral_of_le (by linarith : o ≤ o+1)]
      exact setIntegral_congr_fun measurableSet_Ioc he
    _ = _ := intervalIntegral.integral_eq_integral_of_support_subset (by
      intro x hx
      exact hAs (mul_ne_zero_iff.mp hx).1)

/-- No approximation occurs when the rounded primitive is inserted in the phase.
This is the normalization needed by the compact-support stationary-phase proof. -/
lemma rounded_phase_normalization (m j : ℤ) {n : ℕ} (hn : n ≠ 0)
    (P : ℝ → ℝ) (δ : ℕ → ℝ) (x : ℝ) :
    2*Real.pi*((m:ℝ)*((n:ℝ)*(P x+δ n*x))-(j:ℝ)*x) =
      (n:ℝ)*((2*Real.pi*(m:ℝ)*P x)-
        ((2*Real.pi)*(j:ℝ)/(n:ℝ)-(2*Real.pi*(m:ℝ)*δ n))*x) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

end ThreeTorus

namespace ThreeTorus

lemma continuous_compact_phase_integral {Ω : Type*} [TopologicalSpace Ω]
    [FirstCountableTopology Ω] [LocallyCompactSpace Ω]
    {A : Ω → ℝ → ℂ} {Φ : ℝ → ℝ} {l u : ℝ}
    (hA : Continuous A.uncurry) (hΦ : Continuous Φ) (hlu : l ≤ u)
    (hs : ∀ a, Function.support (A a) ⊆ Ioc l u) (t : ℝ) :
    Continuous (fun a => ∫ x, A a x*Complex.exp (Complex.I*((t*Φ x):ℝ))) := by
  have hf : Continuous (fun p : Ω × ℝ => A p.1 p.2*Complex.exp (Complex.I*((t*Φ p.2):ℝ))) := by
    fun_prop
  have hh := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure ℝ)) (f := fun a x => A a x*Complex.exp (Complex.I*((t*Φ x):ℝ)))
    hf (isCompact_Icc (a := l) (b := u))
  have he (a : Ω) : (∫ x in Icc l u, A a x*Complex.exp (Complex.I*((t*Φ x):ℝ))) =
      ∫ x, A a x*Complex.exp (Complex.I*((t*Φ x):ℝ)) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlu]
    exact intervalIntegral_phase_of_support (hs a) Φ t
  simpa only [he] using hh

lemma continuous_passageCoefficient {A : UnitAddCircle → ℝ → ℂ} {Φ : ℝ → ℝ}
    {l u : ℝ} (hA : Continuous A.uncurry) (hΦ : Continuous Φ) (hlu : l ≤ u)
    (hs : ∀ a, Function.support (A a) ⊆ Ioc l u)
    (κ : ℝ) (α : ℕ → ℝ) (n : ℕ) (j : ℤ) :
    Continuous (passageCoefficient Φ A κ α n j) :=
  continuous_compact_phase_integral hA (hΦ.sub (continuous_const.mul continuous_id)) hlu hs n

lemma continuous_passageLeading {A : UnitAddCircle → ℝ → ℂ} {Φ : ℝ → ℝ}
    (hA : Continuous A.uncurry) (l u R κ : ℝ) (α : ℕ → ℝ) (n : ℕ) (j : ℤ) :
    Continuous (passageLeading Φ A l u R κ α n j) := by
  unfold passageLeading stationaryLeading
  split_ifs
  · fun_prop
  · exact continuous_const

/-- Strong summed stationary mass for the actual torus passage coefficients.
All integrability in the slow parameter is derived from compact smooth data. -/
lemma exactPassageCoeff_summed_mass
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {P : ℝ → ℝ} {m : ℤ} {δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R d D C₀ C₁ M M₁ C : ℝ}
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(P x+δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hsupp : ∀ a, Function.support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u)
    (hΦ : ContDiff ℝ 3 (fun x => 2*Real.pi*(m:ℝ)*P x))
    (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M) (hM₁ : 0 ≤ M₁) (hC : 0 ≤ C)
    (hδ : ∀ n, |2*Real.pi*(m:ℝ)*δ n| ≤ C)
    (hfirst : ∀ x ∈ Icc (l-2*R) (u+2*R), |deriv (fun x => 2*Real.pi*(m:ℝ)*P x) x| ≤ M₁)
    (hsecond : ∀ x ∈ Icc (l-2*R) (u+2*R), d ≤ iteratedDeriv 2 (fun x => 2*Real.pi*(m:ℝ)*P x) x)
    (hupper : ∀ x ∈ Icc (l-2*R) (u+2*R), iteratedDeriv 2 (fun x => 2*Real.pi*(m:ℝ)*P x) x ≤ D)
    (hM : ∀ x ∈ Icc (l-2*R) (u+2*R), |iteratedDeriv 3 (fun x => 2*Real.pi*(m:ℝ)*P x) x| ≤ M)
    (hAb : ∀ a x, x ∈ Icc (l-2*R) (u+2*R) → ‖A₀ a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc (l-2*R) (u+2*R) → ‖deriv (A₀ a) x‖ ≤ C₁) :
    Tendsto (fun n : ℕ => ∑' j : ℤ, ∫ a : UnitAddCircle,
      |‖exactPassageCoeff m (H n) A j a‖^2-
        (n:ℝ)⁻¹*‖passageLeading (fun x => 2*Real.pi*(m:ℝ)*P x) A₀ l u R (2*Real.pi)
          (fun n => 2*Real.pi*(m:ℝ)*δ n) n j a‖^2| ∂AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
  let Φ : ℝ → ℝ := fun x => 2*Real.pi*(m:ℝ)*P x
  let α : ℕ → ℝ := fun n => 2*Real.pi*(m:ℝ)*δ n
  have hi (n : ℕ) (j : ℤ) : Integrable (fun a =>
      |‖passageCoefficient Φ A₀ (2*Real.pi) α n j a‖^2-
        (n:ℝ)⁻¹*‖passageLeading Φ A₀ l u R (2*Real.pi) α n j a‖^2|)
      AddCircle.haarAddCircle := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (((continuous_passageCoefficient hAc hΦ.continuous hlu hsupp _ _ n j).norm.pow 2).sub
      ((continuous_const.mul ((continuous_passageLeading hAc l u R _ α n j).norm.pow 2)))).abs
  have ht := passage_summed_mass (μ := AddCircle.haarAddCircle) hΦ hA₀ hlu hR hd hdD
    hC₀ hC₁ hM₀ hM₁ hC (by positivity : 0 < 2*Real.pi) hδ
    hfirst hsecond hupper hM hAb hA'b hsupp hi
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  congr 1; funext j
  apply integral_congr_ae
  filter_upwards [] with a
  have hs : Function.support (A₀ a) ⊆ Ioc o (o+1) :=
    (hsupp a).trans (Ioc_subset_Ioc hlo huo)
  have he := exactPassageCoeff_real_integral (m := m) (j := j) (H := H n) (A := A)
    (a := a) (hH n) (hA a) hs
  rw [he]
  congr 3
  unfold passageCoefficient passageSlope
  apply congrArg norm
  apply integral_congr_ae
  filter_upwards [] with x
  rw [rounded_phase_normalization m j (by omega : n ≠ 0) P δ x]

open Function
/-- Zero-extended Jacobian density on a single injective good arc. -/
public def branchDensity (I : Set ℝ) (J g D q : ℝ → ℝ) (y : ℝ) : ℝ :=
  (J '' I).indicator (fun y => q (g y)/|D (g y)|) y

lemma branchDensity_on {I : Set ℝ} {J g D q : ℝ → ℝ}
    (hg : ∀ x ∈ I, g (J x) = x) {x : ℝ} (hx : x ∈ I) :
    branchDensity I J g D q (J x) = q x/|D x| := by
  simp only [branchDensity,indicator_of_mem (mem_image_of_mem J hx),hg x hx]

/-- The normalized physical-frequency mass used in (W-definition). -/
public def stationaryWeight (I : Set ℝ) (J : ℝ → ℝ) (A : ℝ → ℂ) : ℝ → ℝ :=
  branchDensity I J (invFunOn J I) (deriv J) (fun u => ‖A u‖^2)

lemma stationaryLeading_norm_sq_weight {Φ J : ℝ → ℝ} {A : ℝ → ℂ} {l u : ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hJ : Continuous J) (hlu : l ≤ u)
    (hfirst : ∀ x, deriv Φ x = 2*Real.pi*J x)
    (hsecond : ∀ x, iteratedDeriv 2 Φ x = 2*Real.pi*deriv J x)
    (hpos : ∀ x ∈ Icc l u, 0 < deriv J x) (s t : ℝ) :
    ‖stationaryLeading Φ A l u (2*Real.pi*s) t‖^2 = stationaryWeight (Icc l u) J A s := by
  have hk : 0 < 2*Real.pi := by positivity
  have hmono : StrictMonoOn J (Icc l u) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hJ.continuousOn (fun x hx => hpos x (interior_subset hx))
  have himage : J '' Icc l u = Icc (J l) (J u) :=
    hJ.continuousOn.image_Icc_of_monotoneOn hlu hmono.monotoneOn
  have hsiff : 2*Real.pi*s ∈ Icc (deriv Φ l) (deriv Φ u) ↔ s ∈ J '' Icc l u := by
    rw [hfirst l,hfirst u,himage]
    simp only [mem_Icc,mul_le_mul_iff_right₀ hk]
  by_cases hs : s ∈ J '' Icc l u
  · have hsΦ := hsiff.mpr hs
    let v := invFunOn J (Icc l u) s
    have hv : v ∈ Icc l u := (invFunOn_pos hs).1
    have hvJ : J v = s := (invFunOn_pos hs).2
    have hw := stationary_branch_center hΦ hlu hsΦ
    have hinv : invFunOn (deriv Φ) (Icc l u) (2*Real.pi*s) = v := by
      apply hmono.injOn hw.1 hv
      rw [hfirst] at hw
      exact (mul_left_cancel₀ hk.ne' hw.2).trans hvJ.symm
    have hp := hpos v hv
    have hb : iteratedDeriv 2 Φ v/(2*Real.pi) = deriv J v := by
      rw [hsecond]
      field_simp
    rw [norm_stationaryLeading hsΦ,hinv,hb,mul_pow,inv_pow,Real.sq_sqrt hp.le]
    simp only [stationaryWeight,branchDensity,indicator_of_mem hs,abs_of_pos hp,v]
    ring
  · have hsΦ := mt hsiff.mp hs
    simp only [stationaryLeading,if_neg hsΦ,norm_zero,zero_pow (by norm_num : 2 ≠ 0),
      stationaryWeight,branchDensity,indicator_of_notMem hs]

/-- Normalization of the phase derivative agrees exactly with the old speed.
This computes the manuscript's W under the ordinary derivative identity P'=V. -/
lemma phase_speed_derivatives {P V : ℝ → ℝ} {m : ℝ}
    (hP : Differentiable ℝ P) (hV : Differentiable ℝ V) (hPV : deriv P = V) :
    (∀ x, deriv (fun x => 2*Real.pi*m*P x) x = 2*Real.pi*(m*V x)) ∧
    (∀ x, iteratedDeriv 2 (fun x => 2*Real.pi*m*P x) x =
      2*Real.pi*deriv (fun x => m*V x) x) := by
  have hd : deriv (fun x => 2*Real.pi*m*P x) = fun x => 2*Real.pi*m*V x := by
    funext x
    rw [deriv_const_mul (2*Real.pi*m) (hP x),hPV]
  refine ⟨fun x => by rw [hd]; ring,?_⟩
  intro x
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,hd]
  rw [deriv_const_mul (2*Real.pi*m) (hV x),deriv_const_mul m (hV x)]
  ring

/-- Summed stationary mass in the manuscript's actual normalization W, without
an auxiliary complex leading array remaining in the conclusion. -/
lemma exactPassageCoeff_summed_weight
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {P V : ℝ → ℝ} {m : ℤ} {δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R d D C₀ C₁ M M₁ C : ℝ}
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(P x+δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hsupp : ∀ a, Function.support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u)
    (hΦ : ContDiff ℝ 3 (fun x => 2*Real.pi*(m:ℝ)*P x))
    (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M) (hM₁ : 0 ≤ M₁) (hC : 0 ≤ C)
    (hδ : ∀ n, |2*Real.pi*(m:ℝ)*δ n| ≤ C)
    (hfirst : ∀ x ∈ Icc (l-2*R) (u+2*R), |deriv (fun x => 2*Real.pi*(m:ℝ)*P x) x| ≤ M₁)
    (hsecond : ∀ x ∈ Icc (l-2*R) (u+2*R), d ≤ iteratedDeriv 2 (fun x => 2*Real.pi*(m:ℝ)*P x) x)
    (hupper : ∀ x ∈ Icc (l-2*R) (u+2*R), iteratedDeriv 2 (fun x => 2*Real.pi*(m:ℝ)*P x) x ≤ D)
    (hM : ∀ x ∈ Icc (l-2*R) (u+2*R), |iteratedDeriv 3 (fun x => 2*Real.pi*(m:ℝ)*P x) x| ≤ M)
    (hAb : ∀ a x, x ∈ Icc (l-2*R) (u+2*R) → ‖A₀ a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc (l-2*R) (u+2*R) → ‖deriv (A₀ a) x‖ ≤ C₁) 
    (hP : Differentiable ℝ P) (hV : Differentiable ℝ V) (hPV : deriv P = V) :

    Tendsto (fun n : ℕ => ∑' j : ℤ, ∫ a : UnitAddCircle,
      |‖exactPassageCoeff m (H n) A j a‖^2-
        (n:ℝ)⁻¹*stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
          (A₀ a) ((j:ℝ)/n-(m:ℝ)*δ n)| ∂AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
  have he := phase_speed_derivatives (m := (m:ℝ)) hP hV hPV
  have hi : Icc (l-R) (u+R) ⊆ Icc (l-2*R) (u+2*R) := by
    apply Icc_subset_Icc <;> linarith
  have hpos (x : ℝ) (hx : x ∈ Icc (l-R) (u+R)) :
      0 < deriv (fun x => (m:ℝ)*V x) x := by
    have hh := hsecond x (hi hx)
    rw [he.2 x] at hh
    have hk : 0 < 2*Real.pi := by positivity
    nlinarith
  have hweight (n : ℕ) (j : ℤ) (a : UnitAddCircle) :
      ‖passageLeading (fun x => 2*Real.pi*(m:ℝ)*P x) A₀ l u R (2*Real.pi)
        (fun n => 2*Real.pi*(m:ℝ)*δ n) n j a‖^2 =
      stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a)
        ((j:ℝ)/n-(m:ℝ)*δ n) := by
    unfold passageLeading passageSlope
    have hs : 2*Real.pi*(j:ℝ)/(n:ℝ)-2*Real.pi*(m:ℝ)*δ n =
        2*Real.pi*((j:ℝ)/n-(m:ℝ)*δ n) := by ring
    rw [hs]
    exact stationaryLeading_norm_sq_weight (hΦ.of_le (by norm_num))
      (continuous_const.mul hV.continuous) (by linarith) he.1 he.2 hpos _ _
  have hh := exactPassageCoeff_summed_mass hH hA hA₀ hAc hsupp hlo huo hlu
    hΦ hR hd hdD hC₀ hC₁ hM₀ hM₁ hC hδ hfirst hsecond hupper hM hAb hA'b
  simp_rw [hweight] at hh
  exact hh

lemma continuous_fourier_summable {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    Summable (fun j : ℤ => ‖fourierCoeff f j‖^2) := by
  let F : C(UnitAddCircle,ℂ) := ⟨f,hf⟩
  have hh := (hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F)).summable
  simpa only [fourierCoeff_toLp, F, ContinuousMap.coe_mk] using hh

/-- The integrated Fourier masses really are summable, so no use of a default
zero value of a divergent tsum is possible in the passage estimates. -/
lemma continuous_family_fourier_summable {f : UnitAddCircle → UnitAddCircle → ℂ}
    (hf : Continuous f.uncurry) :
    Summable (fun j : ℤ => ∫ a : UnitAddCircle, ‖fourierCoeff (f a) j‖^2
      ∂AddCircle.haarAddCircle) := by
  have hfi (a : UnitAddCircle) : Continuous (f a) := hf.comp (continuous_const.prodMk continuous_id)
  have hj (j : ℤ) : Integrable (fun a => ‖fourierCoeff (f a) j‖^2) AddCircle.haarAddCircle :=
    ((continuous_fourierCoeff_param hf j).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hec : Continuous (fun a : UnitAddCircle => ∫ θ : UnitAddCircle, ‖f a θ‖^2
      ∂AddCircle.haarAddCircle) := by
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := AddCircle.haarAddCircle)
        (f := fun a θ => ‖f a θ‖^2) (by exact hf.norm.pow 2) isCompact_univ)
  have hei := hec.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  apply summable_of_sum_le (c := ∫ a : UnitAddCircle,
    (∫ θ : UnitAddCircle, ‖f a θ‖^2 ∂AddCircle.haarAddCircle) ∂AddCircle.haarAddCircle)
  · intro j
    exact integral_nonneg (fun _ => sq_nonneg _)
  · intro S
    rw [← integral_finsetSum _ (fun j _ => hj j)]
    apply integral_mono (integrable_finsetSum S (fun j _ => hj j)) hei
    intro a
    dsimp only
    rw [← continuous_fourier_parseval (hfi a)]
    exact (continuous_fourier_summable (hfi a)).sum_le_tsum S (fun _ _ => sq_nonneg _)

lemma exactPassageCoeff_summable {m : ℤ} {H : UnitAddCircle → UnitAddCircle}
    {A : UnitAddCircle × UnitAddCircle → ℂ} (hH : Continuous H) (hA : Continuous A) :
    Summable (fun j : ℤ => ∫ a : UnitAddCircle, ‖exactPassageCoeff m H A j a‖^2
      ∂AddCircle.haarAddCircle) := by
  exact continuous_family_fourier_summable (continuous_passageFourierInput hH hA)

lemma contDiffAt_invFunOn_of_deriv_ne_zero {J : ℝ → ℝ} {I : Set ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J)
    (hIo : IsOpen I) (hinj : InjOn J I) {x d : ℝ} (hx : x ∈ I)
    (hd : HasDerivAt J d x) (hd0 : d ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (invFunOn J I) (J x) := by
  let e := hJ.contDiffAt.toOpenPartialHomeomorph J (hd.hasFDerivAt_equiv hd0) (by simp)
  have he : (e : ℝ → ℝ) = J := rfl
  have hxs : x ∈ e.source := hJ.contDiffAt.mem_toOpenPartialHomeomorph_source
    (hd.hasFDerivAt_equiv hd0) (by simp)
  have hyt : J x ∈ e.target := by simpa only [he] using e.map_source hxs
  have hix : e.symm (J x) = x := by simpa only [he] using e.left_inv hxs
  have hi : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e.symm (J x) := by
    apply e.contDiffAt_symm_deriv hd0 hyt
    · simpa only [he,hix] using hd
    · simpa only [he,hix] using hJ.contDiffAt (x := x)
  have hnear : ∀ᶠ y in 𝓝 (J x), e.symm y ∈ I := by
    apply hi.continuousAt.eventually
    change I ∈ 𝓝 (e.symm (J x))
    rw [hix]
    exact hIo.mem_nhds hx
  apply hi.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hyt,hnear] with y hy hyI
  have hr : J (e.symm y) = y := by simpa only [he] using e.right_inv hy
  have hp := invFunOn_pos (show y ∈ J '' I from ⟨e.symm y,hyI,hr⟩)
  exact hinj hp.1 hyI (hp.2.trans hr.symm)

lemma isOpen_image_of_deriv_ne_zero {J : ℝ → ℝ} {I : Set ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J)
    (hIo : IsOpen I) (hd : ∀ x ∈ I, deriv J x ≠ 0) : IsOpen (J '' I) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x,hx,rfl⟩
  have hdx := (hJ.differentiable (by simp) x).hasDerivAt
  let e := hJ.contDiffAt.toOpenPartialHomeomorph J (hdx.hasFDerivAt_equiv (hd x hx)) (by simp)
  have he : (e : ℝ → ℝ) = J := rfl
  have hxs : x ∈ e.source := hJ.contDiffAt.mem_toOpenPartialHomeomorph_source
    (hdx.hasFDerivAt_equiv (hd x hx)) (by simp)
  have hyt : J x ∈ e.target := by simpa only [he] using e.map_source hxs
  have hix : e.symm (J x) = x := by simpa only [he] using e.left_inv hxs
  have hnear : ∀ᶠ y in 𝓝 (J x), e.symm y ∈ I := by
    apply (e.continuousAt_symm hyt).eventually
    change I ∈ 𝓝 (e.symm (J x))
    rw [hix]
    exact hIo.mem_nhds hx
  filter_upwards [e.open_target.mem_nhds hyt,hnear] with y hy hyI
  exact ⟨e.symm y,hyI,by simpa only [he] using e.right_inv hy⟩

/-- The branch Jacobian with an arbitrary compact slow parameter space. -/
public def branchFamily {Ω : Type*} (I : Set ℝ) (J : ℝ → ℝ) (F : ℝ × Ω → ℝ)
    (p : ℝ × Ω) : ℝ := by
  classical
  exact if p.1 ∈ J '' I then F (invFunOn J I p.1,p.2)/|deriv J (invFunOn J I p.1)| else 0

lemma support_branchFamily_subset {Ω : Type*} [TopologicalSpace Ω]
    {I : Set ℝ} {J : ℝ → ℝ} {F : ℝ × Ω → ℝ} :
    support (branchFamily I J F) ⊆ (fun p : ℝ × Ω => (J p.1,p.2)) '' tsupport F := by
  rintro ⟨s,a⟩ hh
  have hs : s ∈ J '' I := by
    by_contra hn
    exact hh (by simp [branchFamily,hn])
  have hp := invFunOn_pos hs
  refine ⟨(invFunOn J I s,a),subset_tsupport F ?_,?_⟩
  · intro hz
    exact hh (by simp [branchFamily,hs,hz])
  · simp only [hp.2]

lemma branchFamily_compact {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω]
    {I : Set ℝ} {J : ℝ → ℝ} {F : ℝ × Ω → ℝ}
    (hJ : Continuous J) (hc : HasCompactSupport F) : HasCompactSupport (branchFamily I J F) := by
  apply HasCompactSupport.intro (hc.image (by fun_prop : Continuous (fun p : ℝ × Ω => (J p.1,p.2))))
  intro p hp
  by_contra hn
  exact hp (support_branchFamily_subset hn)

lemma branchFamily_continuous {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω]
    {J : ℝ → ℝ} {I : Set ℝ} {F : ℝ × Ω → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hF : Continuous F) (hc : HasCompactSupport F) (hs : tsupport F ⊆ I ×ˢ univ) :
    Continuous (branchFamily I J F) := by
  classical
  let g := invFunOn J I
  let M := (fun p : ℝ × Ω => (J p.1,p.2)) '' tsupport F
  have hM : IsCompact M := hc.image (by fun_prop)
  have hzero {p : ℝ × Ω} (hp : p ∉ M) : branchFamily I J F p = 0 :=
    notMem_support.mp (fun hn => hp (support_branchFamily_subset hn))
  have hD : Continuous (deriv J) := hJ.continuous_deriv (by simp)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ M
  · rcases hp with ⟨⟨x,a⟩,hx,rfl⟩
    have hxI : x ∈ I := (hs hx).1
    have hy : J x ∈ J '' I := mem_image_of_mem J hxI
    have hgi := (contDiffAt_invFunOn_of_deriv_ne_zero hJ hIo hinj hxI
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hxI)).continuousAt
    have hge : g (J x) = x := by
      exact hinj (invFunOn_pos hy).1 hxI (invFunOn_pos hy).2
    have hgi' : ContinuousAt (fun p : ℝ × Ω => g p.1) (J x,a) :=
      hgi.comp_of_eq continuousAt_fst rfl
    have hin : ContinuousAt (fun p : ℝ × Ω => (g p.1,p.2)) (J x,a) :=
      hgi'.prodMk continuousAt_snd
    have hDen : ContinuousAt (fun p : ℝ × Ω => |deriv J (g p.1)|) (J x,a) :=
      (hD.continuousAt.comp hgi').abs
    have hquot : ContinuousAt (fun p : ℝ × Ω => F (g p.1,p.2) / |deriv J (g p.1)|) (J x,a) := by
      apply (hF.continuousAt.comp hin).div hDen
      simpa only [hge] using abs_ne_zero.mpr (hd x hxI)
    apply hquot.congr_of_eventuallyEq
    have hnear : ∀ᶠ p : ℝ × Ω in 𝓝 (J x,a), p.1 ∈ J '' I :=
      continuous_fst.continuousAt.eventually ((isOpen_image_of_deriv_ne_zero hJ hIo hd).mem_nhds hy)
    filter_upwards [hnear] with p hp
    simp only [branchFamily,if_pos hp,g]
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact hzero hq

lemma branchFamily_congr_branch {Ω : Type*} {C I : Set ℝ} {J : ℝ → ℝ} {F : ℝ × Ω → ℝ}
    (hIC : I ⊆ C) (hinj : InjOn J C) (hs : support F ⊆ I ×ˢ univ) :
    branchFamily C J F = branchFamily I J F := by
  classical
  funext p
  have him : J '' I ⊆ J '' C := image_mono hIC
  by_cases hp : p.1 ∈ J '' C
  · have hc := invFunOn_pos hp
    by_cases hpi : p.1 ∈ J '' I
    · have hi := invFunOn_pos hpi
      have hinv : invFunOn J C p.1 = invFunOn J I p.1 :=
        hinj hc.1 (hIC hi.1) (hc.2.trans hi.2.symm)
      simp [branchFamily,hp,hpi,hinv]
    · have hz : F (invFunOn J C p.1,p.2) = 0 := by
        by_contra hn
        exact hpi ⟨_, (hs hn).1, hc.2⟩
      simp [branchFamily,hp,hpi,hz]
  · have hpi : p.1 ∉ J '' I := fun h => hp (him h)
    simp [branchFamily,hp,hpi]

lemma branchFamily_bound_first {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω]
    {J : ℝ → ℝ} {I : Set ℝ} {F : ℝ × Ω → ℝ}
    (hJ : Continuous J) (hc : HasCompactSupport F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s a, A < |s| → branchFamily I J F (s,a) = 0 := by
  have hC := branchFamily_compact (I := I) hJ hc
  obtain ⟨R,hR⟩ := (hC.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0,le_max_right _ _,?_⟩
  intro s a hs
  by_contra hn
  have hh := hR ⟨(s,a),subset_tsupport _ hn,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hh
  exact (not_lt_of_ge (hh.trans (le_max_left _ _))) hs

lemma stationaryWeight_family_eq (C : Set ℝ) (J : ℝ → ℝ)
    (A : UnitAddCircle → ℝ → ℂ) :
    (fun p : ℝ × UnitAddCircle => stationaryWeight C J (A p.2) p.1) =
      branchFamily C J (fun p : ℝ × UnitAddCircle => ‖A p.2 p.1‖^2) := by
  classical
  funext p
  by_cases hp : p.1 ∈ J '' C <;> simp [stationaryWeight,branchDensity,branchFamily,hp]

/-- Joint compact continuity of the exact density used in stationary phase.
The enlarged stationary branch creates no boundary discontinuity because the
original packet is supported in the strictly smaller closed interval. -/
lemma stationaryWeight_compact_continuous {J : ℝ → ℝ}
    {A : UnitAddCircle → ℝ → ℂ} {l u R : ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J)
    (hA : Continuous A.uncurry) (hs : ∀ a, support (A a) ⊆ Icc l u)
    (hR : 0 < R) (hd : ∀ x ∈ Icc (l-R) (u+R), 0 < deriv J x) :
    Continuous (fun p : ℝ × UnitAddCircle => stationaryWeight (Icc (l-R) (u+R)) J (A p.2) p.1) ∧
    HasCompactSupport (fun p : ℝ × UnitAddCircle => stationaryWeight (Icc (l-R) (u+R)) J (A p.2) p.1) := by
  let F : ℝ × UnitAddCircle → ℝ := fun p => ‖A p.2 p.1‖^2
  have hF : Continuous F := (hA.comp (continuous_snd.prodMk continuous_fst)).norm.pow 2
  have hFs : support F ⊆ Icc l u ×ˢ (univ : Set UnitAddCircle) := by
    intro p hp
    refine ⟨hs p.2 ?_,mem_univ _⟩
    by_contra hn
    have hz : A p.2 p.1 = 0 := notMem_support.mp hn
    exact hp (by simp [F,hz])
  have hFt : tsupport F ⊆ Icc l u ×ˢ (univ : Set UnitAddCircle) :=
    closure_minimal hFs (isClosed_Icc.prod isClosed_univ)
  have hc : HasCompactSupport F :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport F) hFt
  let C := Icc (l-R) (u+R)
  let I := Ioo (l-R) (u+R)
  have hIC : I ⊆ C := Ioo_subset_Icc_self
  have hinj : InjOn J C := (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hJ.continuous.continuousOn (fun x hx => hd x (interior_subset hx))).injOn
  have hsub : Icc l u ⊆ I := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hFtI : tsupport F ⊆ I ×ˢ (univ : Set UnitAddCircle) :=
    fun p hp => ⟨hsub (hFt hp).1,mem_univ _⟩
  have he := branchFamily_congr_branch hIC hinj (subset_trans subset_closure hFtI)
  rw [stationaryWeight_family_eq]
  change Continuous (branchFamily C J F) ∧ HasCompactSupport (branchFamily C J F)
  refine ⟨?_,branchFamily_compact hJ.continuous hc⟩
  rw [he]
  exact branchFamily_continuous hJ isOpen_Ioo (hinj.mono hIC)
    (fun x hx => (hd x (hIC hx)).ne') hF hc hFtI

open scoped NNReal
public def roundingMass (W : ℝ → UnitAddCircle → ℝ) (n : ℕ) (e : ℝ) : ℝ :=
  (n:ℝ)⁻¹ * ∑' j : ℤ, ∫ a : UnitAddCircle,
    |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle

lemma roundingMass_bound {W : ℝ → UnitAddCircle → ℝ} {A C e : ℝ} {L : ℝ≥0} {K n : ℕ}
    (hW : Continuous W.uncurry) (hLip : ∀ a, LipschitzWith L (fun s => W s a))
    (hs : ∀ s a, A < |s| → W s a = 0)
    (he : |e| ≤ C) (hK : A+C ≤ K) (hn : 0 < n) :
    roundingMass W n e ≤ (2*(K:ℝ)+1)*L*|e| := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 ≤ C := (abs_nonneg e).trans he
  let S : Finset ℤ := Finset.Icc (-(K*n:ℤ)) (K*n)
  have hz (j : ℤ) (hj : j ∉ S) (a : UnitAddCircle) :
      |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a| = 0 := by
    have hj' : (K:ℝ)*n < |(j:ℝ)| := by
      have hh : (K*n:ℤ) < |j| := by
        simpa only [S,Finset.mem_Icc,← abs_le,not_le] using hj
      exact_mod_cast hh
    have hjn : (K:ℝ) < |(j:ℝ)/n| := by
      rw [abs_div,abs_of_pos hn']
      exact (lt_div_iff₀ hn').mpr hj'
    have hje : A < |(j:ℝ)/n-e| := by
      have hb := abs_add_le ((j:ℝ)/n-e) e
      rw [sub_add_cancel] at hb
      linarith
    have hja : A < |(j:ℝ)/n| := by linarith
    rw [hs _ _ hje,hs _ _ hja,sub_self,abs_zero]
  have heq : (∑' j : ℤ, ∫ a : UnitAddCircle,
      |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle) =
      ∑ j ∈ S, ∫ a : UnitAddCircle, |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a|
        ∂AddCircle.haarAddCircle := by
    apply tsum_eq_sum
    intro j hj
    simp only [hz j hj,integral_zero]
  have hb (j : ℤ) : (∫ a : UnitAddCircle, |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a|
      ∂AddCircle.haarAddCircle) ≤ (L:ℝ)*|e| := by
    have hc : Continuous (fun a : UnitAddCircle => |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a|) := by
      fun_prop
    calc
      _ ≤ ∫ _ : UnitAddCircle, (L:ℝ)*|e| ∂AddCircle.haarAddCircle :=
        integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) (fun a => by
            simpa only [Real.dist_eq,sub_sub_cancel_left,abs_neg] using
              (hLip a).dist_le_mul ((j:ℝ)/n-e) ((j:ℝ)/n))
      _ = _ := by simp
  have hcard : (S.card:ℝ) = 2*(K:ℝ)*n+1 := by
    have hc : S.card = 2*(K*n)+1 := by
      dsimp only [S]
      rw [Int.card_Icc]
      have hz : (K:ℤ)*n + 1 - -((K:ℤ)*n) = ((2*(K*n)+1:ℕ):ℤ) := by
        push_cast
        ring
      rw [hz, Int.toNat_natCast]
    rw [hc]
    push_cast
    ring
  unfold roundingMass
  rw [heq]
  calc
    _ ≤ (n:ℝ)⁻¹ * (S.card*((L:ℝ)*|e|)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn'.le)
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (fun j _ => hb j)
    _ = (2*(K:ℝ)+(n:ℝ)⁻¹)*L*|e| := by rw [hcard]; field_simp
    _ ≤ _ := by
      have hi : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) L.coe_nonneg) (abs_nonneg e)

/-- The rounding correction is removed at the coefficient mass level, without
translating the actual lattice j/N or its fine phase. -/
lemma tendsto_roundingMass {W : ℝ → UnitAddCircle → ℝ} {A C : ℝ} {L : ℝ≥0} {e : ℕ → ℝ}
    (hW : Continuous W.uncurry) (hLip : ∀ a, LipschitzWith L (fun s => W s a))
    (hs : ∀ s a, A < |s| → W s a = 0)
    (he : ∀ n, |e n| ≤ C) (ht : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => roundingMass W n (e n)) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := exists_nat_ge (A+C)
  apply squeeze_zero' (Eventually.of_forall (fun n => by
    unfold roundingMass
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (tsum_nonneg (fun _ => integral_nonneg (fun _ => abs_nonneg _)))))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact roundingMass_bound hW hLip hs (he n) hK hn
  · simpa only [abs_zero,mul_zero] using (tendsto_const_nhds.mul ht.abs)

lemma roundingMass_uniform_bound {W : ℝ → UnitAddCircle → ℝ} {A C e η : ℝ} {K n : ℕ}
    (hW : Continuous W.uncurry) (hη : 0 ≤ η)
    (hclose : ∀ s a, |W (s-e) a-W s a| ≤ η)
    (hs : ∀ s a, A < |s| → W s a = 0)
    (he : |e| ≤ C) (hK : A+C ≤ K) (hn : 0 < n) :
    roundingMass W n e ≤ (2*(K:ℝ)+1)*η := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 ≤ C := (abs_nonneg e).trans he
  let S : Finset ℤ := Finset.Icc (-(K*n:ℤ)) (K*n)
  have hz (j : ℤ) (hj : j ∉ S) (a : UnitAddCircle) :
      |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a| = 0 := by
    have hj' : (K:ℝ)*n < |(j:ℝ)| := by
      have hh : (K*n:ℤ) < |j| := by
        simpa only [S,Finset.mem_Icc,← abs_le,not_le] using hj
      exact_mod_cast hh
    have hjn : (K:ℝ) < |(j:ℝ)/n| := by
      rw [abs_div,abs_of_pos hn']
      exact (lt_div_iff₀ hn').mpr hj'
    have hje : A < |(j:ℝ)/n-e| := by
      have hb := abs_add_le ((j:ℝ)/n-e) e
      rw [sub_add_cancel] at hb
      linarith
    have hja : A < |(j:ℝ)/n| := by linarith
    rw [hs _ _ hje,hs _ _ hja,sub_self,abs_zero]
  have heq : (∑' j : ℤ, ∫ a : UnitAddCircle,
      |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle) =
      ∑ j ∈ S, ∫ a : UnitAddCircle, |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a|
        ∂AddCircle.haarAddCircle := by
    apply tsum_eq_sum
    intro j hj
    simp only [hz j hj,integral_zero]
  have hb (j : ℤ) : (∫ a : UnitAddCircle, |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a|
      ∂AddCircle.haarAddCircle) ≤ η := by
    have hc : Continuous (fun a : UnitAddCircle => |W ((j:ℝ)/n-e) a-W ((j:ℝ)/n) a|) := by
      fun_prop
    calc
      _ ≤ ∫ _ : UnitAddCircle, η ∂AddCircle.haarAddCircle :=
        integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) (fun a => hclose _ a)
      _ = _ := by simp
  have hcard : (S.card:ℝ) = 2*(K:ℝ)*n+1 := by
    have hc : S.card = 2*(K*n)+1 := by
      dsimp only [S]
      rw [Int.card_Icc]
      have hz : (K:ℤ)*n + 1 - -((K:ℤ)*n) = ((2*(K*n)+1:ℕ):ℤ) := by
        push_cast
        ring
      rw [hz, Int.toNat_natCast]
    rw [hc]
    push_cast
    ring
  unfold roundingMass
  rw [heq]
  calc
    _ ≤ (n:ℝ)⁻¹ * (S.card*(η)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn'.le)
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (fun j _ => hb j)
    _ = (2*(K:ℝ)+(n:ℝ)⁻¹)*η := by rw [hcard]; field_simp
    _ ≤ _ := by
      have hi : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
      exact mul_le_mul_of_nonneg_right (by linarith) hη

/-- Compact continuity is sufficient for removal of rounding; no quantitative
Lipschitz hypothesis has to be added to the old spectral density. -/
lemma tendsto_roundingMass_of_compact {W : ℝ → UnitAddCircle → ℝ} {e : ℕ → ℝ}
    (hW : Continuous W.uncurry) (hc : HasCompactSupport W.uncurry)
    (ht : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => roundingMass W n (e n)) atTop (𝓝 0) := by
  have hUC := hc.uniformContinuous_of_continuous hW
  obtain ⟨R,hR⟩ := (hc.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  let A := max R 0
  have hs (s a) (hs : A < |s|) : W s a = 0 := by
    by_contra hn
    have hh := hR ⟨(s,a),subset_tsupport _ hn,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hh
    exact (not_lt_of_ge (hh.trans (le_max_left _ _))) hs
  obtain ⟨K,hK⟩ := exists_nat_ge (A+1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := 2*(K:ℝ)+1
  have hC : 0 < C := by dsimp [C]; positivity
  let η : ℝ := ε/(2*C)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp hUC η hη
  have he : ∀ᶠ n in atTop, |e n| < min δ 1 := by
    simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp ht (min δ 1) (lt_min hδ zero_lt_one)
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hb := roundingMass_uniform_bound (K := K) hW hη.le
    (fun s a => le_of_lt (hclose (a := (s-e n,a)) (b := (s,a)) (by
      simpa only [Prod.dist_eq,dist_self,Real.dist_eq,sub_sub_cancel_left,abs_neg,max_eq_left (abs_nonneg (e n))] using
        (lt_of_lt_of_le hn (min_le_left _ _))))) hs
    (show |e n| ≤ 1 from le_of_lt (lt_of_lt_of_le hn (min_le_right _ _))) hK hn0
  have hnonneg : 0 ≤ roundingMass W n (e n) := by
    unfold roundingMass
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (tsum_nonneg (fun _ => integral_nonneg (fun _ => abs_nonneg _)))
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hnonneg]
  have heq : (2*(K:ℝ)+1)*η = ε/2 := by dsimp [η,C]; field_simp
  exact (hb.trans_eq heq).trans_lt (by linarith)

lemma compact_lattice_support {W : ℝ → UnitAddCircle → ℝ} (hc : HasCompactSupport W.uncurry)
    {n : ℕ} (hn : 0 < n) (e : ℝ) :
    ∃ S : Finset ℤ, ∀ j ∉ S, ∀ a, W ((j:ℝ)/n-e) a = 0 := by
  obtain ⟨R,hR⟩ := (hc.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨K,hK⟩ := exists_nat_ge (R+|e|)
  refine ⟨Finset.Icc (-(K*n:ℤ)) (K*n),?_⟩
  intro j hj a
  by_contra hz
  have hh := hR ⟨((j:ℝ)/n-e,a),subset_tsupport _ hz,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hh
  have hjn : (K:ℝ) < |(j:ℝ)/n| := by
    have hk : (K*n:ℤ) < |j| := by
      simpa only [Finset.mem_Icc,← abs_le,not_le] using hj
    have hk' : (K:ℝ)*n < |(j:ℝ)| := by exact_mod_cast hk
    rw [abs_div,abs_of_pos (show (0:ℝ) < n by exact_mod_cast hn)]
    exact (lt_div_iff₀ (by exact_mod_cast hn)).mpr hk'
  have ht := abs_add_le ((j:ℝ)/n-e) e
  rw [sub_add_cancel] at ht
  linarith

lemma compact_lattice_summable_integral {W : ℝ → UnitAddCircle → ℝ}
    (hc : HasCompactSupport W.uncurry) {n : ℕ} (hn : 0 < n) (e : ℝ) :
    Summable (fun j : ℤ => ∫ a : UnitAddCircle, |W ((j:ℝ)/n-e) a|
      ∂AddCircle.haarAddCircle) := by
  obtain ⟨S,hS⟩ := compact_lattice_support hc hn e
  apply summable_of_ne_finset_zero (s := S)
  intro j hj
  simp only [hS j hj,abs_zero,integral_zero]

lemma integrated_array_mass_error_summable {c : ℤ → UnitAddCircle → ℂ}
    {W : ℝ → UnitAddCircle → ℝ} (hW : Continuous W.uncurry)
    (hc : HasCompactSupport W.uncurry) (hcc : ∀ j, Continuous (c j))
    (hcs : Summable (fun j : ℤ => ∫ a : UnitAddCircle, ‖c j a‖^2 ∂AddCircle.haarAddCircle))
    {n : ℕ} (hn : 0 < n) (e : ℝ) :
    Summable (fun j : ℤ => ∫ a : UnitAddCircle,
      |‖c j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e) a| ∂AddCircle.haarAddCircle) := by
  have hp (j : ℤ) : Continuous (fun a => W ((j:ℝ)/n-e) a) :=
    hW.comp (continuous_const.prodMk continuous_id)
  have he (j : ℤ) : Integrable (fun a => |‖c j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e) a|)
      AddCircle.haarAddCircle :=
    (((hcc j).norm.pow 2).sub (continuous_const.mul (hp j))).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi (j : ℤ) : Integrable (fun a => ‖c j a‖^2+(n:ℝ)⁻¹*|W ((j:ℝ)/n-e) a|)
      AddCircle.haarAddCircle :=
    (((hcc j).norm.pow 2).add (continuous_const.mul (hp j).abs)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Summable.of_nonneg_of_le (fun j => integral_nonneg (fun a => abs_nonneg _))
    (f := fun j => (∫ a : UnitAddCircle, ‖c j a‖^2 ∂AddCircle.haarAddCircle)+
      (n:ℝ)⁻¹*(∫ a : UnitAddCircle, |W ((j:ℝ)/n-e) a| ∂AddCircle.haarAddCircle))
  · intro j
    rw [← integral_const_mul,← integral_add]
    · exact integral_mono (he j) (hi j) (fun a => by
        calc
          _ ≤ |‖c j a‖^2|+|(n:ℝ)⁻¹*W ((j:ℝ)/n-e) a| := abs_sub _ _
          _ = _ := by rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))])
    · exact ((hcc j).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul (hp j).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact hcs.add ((compact_lattice_summable_integral hc hn e).mul_left _)

/-- Removal of rounding for actual coefficient masses, with all summability
proved from compact support and true squared Fourier mass. -/
lemma remove_array_rounding {c : ℕ → ℤ → UnitAddCircle → ℂ}
    {W : ℝ → UnitAddCircle → ℝ} {e : ℕ → ℝ}
    (hW : Continuous W.uncurry) (hc : HasCompactSupport W.uncurry)
    (hcc : ∀ n j, Continuous (c n j))
    (hcs : ∀ n, Summable (fun j : ℤ => ∫ a : UnitAddCircle, ‖c n j a‖^2 ∂AddCircle.haarAddCircle))
    (he : Tendsto e atTop (𝓝 0))
    (ht : Tendsto (fun n => ∑' j : ℤ, ∫ a : UnitAddCircle,
      |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e n) a| ∂AddCircle.haarAddCircle) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j : ℤ, ∫ a : UnitAddCircle,
      |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle) atTop (𝓝 0) := by
  have hr := tendsto_roundingMass_of_compact hW hc he
  have hbound : ∀ᶠ n in atTop,
      (∑' j : ℤ, ∫ a : UnitAddCircle, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle) ≤
      (∑' j : ℤ, ∫ a : UnitAddCircle, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e n) a| ∂AddCircle.haarAddCircle)+
        roundingMass W n (e n) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hinv : 0 ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hs₀ := integrated_array_mass_error_summable hW hc (hcc n) (hcs n) hn 0
    simp only [sub_zero] at hs₀
    have hs₁ := integrated_array_mass_error_summable hW hc (hcc n) (hcs n) hn (e n)
    have hs₂ : Summable (fun j : ℤ => ∫ a : UnitAddCircle,
        |W ((j:ℝ)/n-e n) a-W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle) := by
      obtain ⟨S,hS⟩ := compact_lattice_support hc hn (e n)
      obtain ⟨T,hT⟩ := compact_lattice_support hc hn 0
      apply summable_of_ne_finset_zero (s := S ∪ T)
      intro j hj
      have hjS : j ∉ S := fun h => hj (Finset.mem_union_left T h)
      have hjT : j ∉ T := fun h => hj (Finset.mem_union_right S h)
      have hz (a) : W ((j:ℝ)/n) a = 0 := by simpa only [sub_zero] using hT j hjT a
      simp only [hS j hjS,hz,sub_self,abs_zero,integral_zero]
    have hi (j : ℤ) :
        (∫ a : UnitAddCircle, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle) ≤
        (∫ a : UnitAddCircle, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e n) a| ∂AddCircle.haarAddCircle)+
          (n:ℝ)⁻¹*(∫ a : UnitAddCircle, |W ((j:ℝ)/n-e n) a-W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle) := by
      have h₀ : Continuous (fun a => W ((j:ℝ)/n) a) := hW.comp (continuous_const.prodMk continuous_id)
      have h₁ : Continuous (fun a => W ((j:ℝ)/n-e n) a) := hW.comp (continuous_const.prodMk continuous_id)
      have hcj := ((hcc n j).norm.pow 2)
      rw [← integral_const_mul,← integral_add]
      · apply integral_mono
        · exact (hcj.sub (continuous_const.mul h₀)).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        · exact ((hcj.sub (continuous_const.mul h₁)).abs.add
            (continuous_const.mul (h₁.sub h₀).abs)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        · intro a
          calc
            _ ≤ |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e n) a|+
                |(n:ℝ)⁻¹*(W ((j:ℝ)/n-e n) a-W ((j:ℝ)/n) a)| := by
              convert abs_add_le (‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n-e n) a)
                ((n:ℝ)⁻¹*(W ((j:ℝ)/n-e n) a-W ((j:ℝ)/n) a)) using 1
              congr 1; ring
            _ = _ := by rw [abs_mul,abs_of_nonneg hinv]
      · exact (hcj.sub (continuous_const.mul h₁)).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact (continuous_const.mul (h₁.sub h₀).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hh := Summable.tsum_le_tsum hi hs₀ (hs₁.add (hs₂.mul_left _))
    rw [hs₁.tsum_add (hs₂.mul_left _),tsum_mul_left] at hh
    exact hh
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => tsum_nonneg (fun j => integral_nonneg (fun a => abs_nonneg _)))) hbound
  simpa only [add_zero] using ht.add hr

lemma exactPassageCoeff_summed_unrounded
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {P V : ℝ → ℝ} {m : ℤ} {δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R d D C₀ C₁ M M₁ C : ℝ}
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(P x+δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hsupp : ∀ a, Function.support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u)
    (hΦ : ContDiff ℝ 3 (fun x => 2*Real.pi*(m:ℝ)*P x))
    (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : 0 ≤ M) (hM₁ : 0 ≤ M₁) (hC : 0 ≤ C)
    (hδ : ∀ n, |2*Real.pi*(m:ℝ)*δ n| ≤ C)
    (hfirst : ∀ x ∈ Icc (l-2*R) (u+2*R), |deriv (fun x => 2*Real.pi*(m:ℝ)*P x) x| ≤ M₁)
    (hsecond : ∀ x ∈ Icc (l-2*R) (u+2*R), d ≤ iteratedDeriv 2 (fun x => 2*Real.pi*(m:ℝ)*P x) x)
    (hupper : ∀ x ∈ Icc (l-2*R) (u+2*R), iteratedDeriv 2 (fun x => 2*Real.pi*(m:ℝ)*P x) x ≤ D)
    (hM : ∀ x ∈ Icc (l-2*R) (u+2*R), |iteratedDeriv 3 (fun x => 2*Real.pi*(m:ℝ)*P x) x| ≤ M)
    (hAb : ∀ a x, x ∈ Icc (l-2*R) (u+2*R) → ‖A₀ a x‖ ≤ C₀)
    (hA'b : ∀ a x, x ∈ Icc (l-2*R) (u+2*R) → ‖deriv (A₀ a) x‖ ≤ C₁) 
    (hP : Differentiable ℝ P) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv P = V)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hδt : Tendsto δ atTop (𝓝 0)) :

    Tendsto (fun n : ℕ => ∑' j : ℤ, ∫ a : UnitAddCircle,
      |‖exactPassageCoeff m (H n) A j a‖^2-
        (n:ℝ)⁻¹*stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
          (A₀ a) ((j:ℝ)/n)| ∂AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
  have hVr := hV.differentiable (by simp)
  have ht := exactPassageCoeff_summed_weight hH hA hA₀ hAc hsupp hlo huo hlu
    hΦ hR hd hdD hC₀ hC₁ hM₀ hM₁ hC hδ hfirst hsecond hupper hM hAb hA'b hP hVr hPV
  let W : ℝ → UnitAddCircle → ℝ := fun s a =>
    stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s
  have he := phase_speed_derivatives (m := (m:ℝ)) hP hVr hPV
  have hi : Icc (l-R) (u+R) ⊆ Icc (l-2*R) (u+2*R) := by
    apply Icc_subset_Icc <;> linarith
  have hp (x : ℝ) (hx : x ∈ Icc (l-R) (u+R)) :
      0 < deriv (fun x => (m:ℝ)*V x) x := by
    have hh := hsecond x (hi hx)
    rw [he.2 x] at hh
    have hk : 0 < 2*Real.pi := by positivity
    nlinarith
  have hW := stationaryWeight_compact_continuous (contDiff_const.mul hV) hAc
    (fun a => (hsupp a).trans Ioc_subset_Icc_self) hR hp
  simpa only [W] using remove_array_rounding (c := fun n j => exactPassageCoeff m (H n) A j)
    (W := W) hW.1 hW.2 (fun n j => continuous_exactPassageCoeff (hHc n) hAcont j)
    (fun n => exactPassageCoeff_summable (hHc n) hAcont)
    (show Tendsto (fun n => (m:ℝ)*δ n) atTop (𝓝 0) from by simpa using hδt.const_mul (m:ℝ)) ht

end ThreeTorus

namespace ThreeTorus

/-- A compact positive second derivative supplies every numerical constant used
by the uniform stationary-phase estimate.  None of those constants are extra
hypotheses of the passage. -/
lemma exactPassageCoeff_summed_positive
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {P V : ℝ → ℝ} {m : ℤ} {δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R : ℝ}
    (hm : 0 < m)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(P x+δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hAd : Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ p.1) p.2))
    (hsupp : ∀ a, Function.support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv P = V)
    (hd : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hδt : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑' j : ℤ, ∫ a : UnitAddCircle,
      |‖exactPassageCoeff m (H n) A j a‖^2-
        (n:ℝ)⁻¹*stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
          (A₀ a) ((j:ℝ)/n)| ∂AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
  let Φ : ℝ → ℝ := fun x => 2*Real.pi*(m:ℝ)*P x
  let K : Set ℝ := Icc (l-2*R) (u+2*R)
  have hK : IsCompact K := isCompact_Icc
  have hKne : K.Nonempty := nonempty_Icc.mpr (by linarith)
  have hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ := contDiff_const.mul hP
  have he := phase_speed_derivatives (m := (m:ℝ)) (hP.differentiable (by simp))
    (hV.differentiable (by simp)) hPV
  have hpos (x : ℝ) (hx : x ∈ K) : 0 < iteratedDeriv 2 Φ x := by
    rw [he.2 x,deriv_const_mul _ (hV.differentiable (by simp) x)]
    exact mul_pos (by positivity) (mul_pos (by exact_mod_cast hm) (hd x hx))
  obtain ⟨x₀,hx₀,hmin⟩ := hK.exists_isMinOn hKne
    (hΦ.continuous_iteratedDeriv 2 (by exact WithTop.coe_le_coe.mpr le_top)).continuousOn
  let d := iteratedDeriv 2 Φ x₀
  have hd0 : 0 < d := hpos x₀ hx₀
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
    (hΦ.continuous_iteratedDeriv 2 (by exact WithTop.coe_le_coe.mpr le_top)).continuousOn
  obtain ⟨M₁,hM₁⟩ := hK.exists_bound_of_continuousOn
    (hΦ.continuous_deriv (by simp)).continuousOn
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (hΦ.continuous_iteratedDeriv 3 (by exact WithTop.coe_le_coe.mpr le_top)).continuousOn
  obtain ⟨C₀,hC₀⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn hAc.continuousOn
  obtain ⟨C₁,hC₁⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn hAd.continuousOn
  have hδb : BddAbove (range (fun n => |2*Real.pi*(m:ℝ)*δ n|)) :=
    ((hδt.const_mul (2*Real.pi*(m:ℝ))).abs).bddAbove_range
  obtain ⟨C,hC⟩ := hδb
  apply exactPassageCoeff_summed_unrounded hH hA hA₀ hAc hsupp hlo huo hlu
    (hΦ.of_le (by exact WithTop.coe_le_coe.mpr le_top)) hR hd0
    (d := d) (D := max 0 D) (C₀ := max 0 C₀) (C₁ := max 0 C₁)
    (M := max 0 M) (M₁ := max 0 M₁) (C := max 0 C)
  · exact (le_abs_self _).trans ((hD x₀ hx₀).trans (le_max_right _ _))
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_max_left _ _
  · intro n
    exact (hC (mem_range_self n)).trans (le_max_right _ _)
  · intro x hx
    exact (hM₁ x hx).trans (le_max_right _ _)
  · intro x hx
    exact hmin hx
  · intro x hx
    exact (le_abs_self _).trans ((hD x hx).trans (le_max_right _ _))
  · intro x hx
    exact (hM x hx).trans (le_max_right _ _)
  · intro a x hx
    exact (hC₀ (a,x) ⟨mem_univ _,hx⟩).trans (le_max_right _ _)
  · intro a x hx
    exact (hC₁ (a,x) ⟨mem_univ _,hx⟩).trans (le_max_right _ _)
  · exact hP.differentiable (by simp)
  · exact hV
  · exact hPV
  · exact hHc
  · exact hAcont
  · exact hδt

end ThreeTorus

namespace ThreeTorus
open Function
open scoped ComplexConjugate

lemma exactPassageCoeff_neg (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (j : ℤ) (a : UnitAddCircle) :
    exactPassageCoeff (-m) H (fun x => conj (A x)) j a =
      conj (exactPassageCoeff m H A (-j) a) := by
  unfold exactPassageCoeff fourierCoeff passageFourierInput
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [smul_eq_mul, neg_neg, map_mul, fourier_neg]

lemma exactPassageCoeff_neg_norm (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (j : ℤ) (a : UnitAddCircle) :
    ‖exactPassageCoeff (-m) H (fun x => conj (A x)) j a‖ =
      ‖exactPassageCoeff m H A (-j) a‖ := by
  rw [exactPassageCoeff_neg,Complex.norm_conj]

lemma summed_mass_reflect (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (W : ℝ → UnitAddCircle → ℝ) (n : ℕ) :
    (∑' j : ℤ, ∫ a : UnitAddCircle,
      |‖exactPassageCoeff (-m) H (fun x => conj (A x)) j a‖^2-
        (n:ℝ)⁻¹*W (-(j:ℝ)/n) a| ∂AddCircle.haarAddCircle) =
    (∑' j : ℤ, ∫ a : UnitAddCircle,
      |‖exactPassageCoeff m H A j a‖^2-
        (n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle) := by
  simp_rw [exactPassageCoeff_neg_norm]
  simpa only [Int.cast_neg] using
    tsum_comp_neg (fun j : ℤ => ∫ a : UnitAddCircle,
      |‖exactPassageCoeff m H A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|
        ∂AddCircle.haarAddCircle)

lemma stationaryWeight_reflect {I : Set ℝ} {J : ℝ → ℝ}
    (hinj : InjOn J I) (A : ℝ → ℂ) (s : ℝ) :
    stationaryWeight I (fun x => -J x) (fun x => conj (A x)) s =
      stationaryWeight I J A (-s) := by
  classical
  have hi : InjOn (fun x => -J x) I := fun x hx y hy he => hinj hx hy (neg_injective he)
  by_cases hs : -s ∈ J '' I
  · obtain ⟨x,hx,hxs⟩ := hs
    have hneg : -J x = s := by linarith
    have hm : s ∈ (fun x => -J x) '' I := ⟨x,hx,hneg⟩
    have h₁ : invFunOn (fun x => -J x) I s = x := by
      rw [← hneg]; exact hi.leftInvOn_invFunOn hx
    have h₂ : invFunOn J I (-s) = x := by
      rw [← hxs]; exact hinj.leftInvOn_invFunOn hx
    simp only [stationaryWeight,branchDensity,indicator_of_mem hm,
      indicator_of_mem (show -s ∈ J '' I from ⟨x,hx,hxs⟩),h₁,h₂,
      Complex.norm_conj]
    change ‖A x‖^2/|deriv (-J) x| = ‖A x‖^2/|deriv J x|
    rw [deriv.neg,abs_neg]
  · have hm : s ∉ (fun x => -J x) '' I := by
      rintro ⟨x,hx,he⟩
      exact hs ⟨x,hx,by linarith⟩
    simp only [stationaryWeight,branchDensity,indicator_of_notMem hm,indicator_of_notMem hs]

/-- The source passage mass theorem at every nonzero angular index. -/
lemma exactPassageCoeff_summed
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {P V : ℝ → ℝ} {m : ℤ} {δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R : ℝ}
    (hm : m ≠ 0)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(P x+δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hAd : Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ p.1) p.2))
    (hsupp : ∀ a, Function.support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv P = V)
    (hd : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hδt : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑' j : ℤ, ∫ a : UnitAddCircle,
      |‖exactPassageCoeff m (H n) A j a‖^2-
        (n:ℝ)⁻¹*stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
          (A₀ a) ((j:ℝ)/n)| ∂AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
  rcases lt_or_gt_of_ne hm with hm | hm
  · have hm' : 0 < -m := neg_pos.mpr hm
    have hconjA₀ (a : UnitAddCircle) : ContDiff ℝ 2 (fun x => conj (A₀ a x)) :=
      Complex.conjCLE.contDiff.comp (hA₀ a)
    have hconjAc : Continuous (fun p : UnitAddCircle × ℝ => conj (A₀ p.1 p.2)) :=
      Complex.continuous_conj.comp hAc
    have hconjAd : Continuous (fun p : UnitAddCircle × ℝ =>
        deriv (fun x => conj (A₀ p.1 x)) p.2) := by
      simpa only [show ∀ z : ℂ, conj z = star z from fun _ => rfl, deriv.star]
        using hAd.star
    have hs := exactPassageCoeff_summed_positive (A := fun x => conj (A x))
      (A₀ := fun a x => conj (A₀ a x)) hm' hH
      (fun a x hx => congrArg (conj : ℂ → ℂ) (hA a x hx))
      hconjA₀ hconjAc hconjAd
      (fun a x hx => hsupp a (by simpa using hx))
      hlo huo hlu hR hP hV hPV hd hHc (Complex.continuous_conj.comp hAcont) hδt
    have hJ : InjOn (fun x => (-m:ℝ)*V x) (Icc (l-R) (u+R)) := by
      apply StrictMonoOn.injOn
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((contDiff_const.mul hV).continuous.continuousOn)
      intro x hx
      rw [deriv_const_mul _ (hV.differentiable (by simp) x)]
      exact mul_pos (by exact_mod_cast hm') (hd x (by
        have hx' := interior_subset hx
        constructor <;> linarith [hx'.1,hx'.2]))
    have href (a : UnitAddCircle) (s : ℝ) :
        stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s =
        stationaryWeight (Icc (l-R) (u+R)) (fun x => (-m:ℝ)*V x)
          (fun x => conj (A₀ a x)) (-s) := by
      simpa only [neg_mul, neg_neg, starRingEnd_self_apply] using
        stationaryWeight_reflect hJ (fun x => conj (A₀ a x)) s
    have he (n : ℕ) :
        (∑' j : ℤ, ∫ a : UnitAddCircle,
          |‖exactPassageCoeff m (H n) A j a‖^2-
            (n:ℝ)⁻¹*stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
              (A₀ a) ((j:ℝ)/n)| ∂AddCircle.haarAddCircle) =
        (∑' j : ℤ, ∫ a : UnitAddCircle,
          |‖exactPassageCoeff (-m) (H n) (fun x => conj (A x)) j a‖^2-
            (n:ℝ)⁻¹*stationaryWeight (Icc (l-R) (u+R)) (fun x => (-m:ℝ)*V x)
              (fun x => conj (A₀ a x)) ((j:ℝ)/n)| ∂AddCircle.haarAddCircle) := by
      simp_rw [href]
      simpa only [neg_neg,starRingEnd_self_apply, Int.cast_neg, neg_div] using
        summed_mass_reflect (-m) (H n) (fun x => conj (A x))
          (fun s a => stationaryWeight (Icc (l-R) (u+R)) (fun x => (-m:ℝ)*V x)
            (fun x => conj (A₀ a x)) s) n
    simpa only [he,Int.cast_neg] using hs
  · exact exactPassageCoeff_summed_positive hm hH hA hA₀ hAc hAd hsupp hlo huo hlu hR
      hP hV hPV hd hHc hAcont hδt

end ThreeTorus

end

end OAI
end


namespace OAI.ThreeTorus
public def _banachTarget : Prop :=
  let X := UnitAddCircle × UnitAddCircle × UnitAddCircle
  let m : MeasureTheory.Measure UnitAddCircle := AddCircle.haarAddCircle
  let μ : MeasureTheory.Measure X := m.prod (m.prod m)
  ∀ a : ℕ → C(X, ℂ), ((∀ i x, star (a i x) = a i x) ∧ (∀ i, ∫ x, a i x ∂μ = 0) ∧ (∀ i x, ‖a i x‖ ≤ 1)) →
    ∃ (T : X ≃ᵐ X) (hT : MeasureTheory.MeasurePreserving T μ μ) (f : MeasureTheory.Lp ℂ 2 μ),
      Orthonormal ℂ (OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.orbit T hT f) ∧
      (Submodule.span ℂ (Set.range (OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.orbit T hT f))).topologicalClosure ≤ OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.L2zero μ ∧
      ∀ i, (ContinuousMap.toLp 2 μ ℂ (a i)) ∈
        (Submodule.span ℂ (Set.range (OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.orbit T hT f))).topologicalClosure
end OAI.ThreeTorus


namespace OAI.ThreeTorus
public def _milestoneProp_1 : Prop := OAI.ThreeTorus.tripleVolume (Set.univ : Set OAI.ThreeTorus.TripleTorus) = 1
end OAI.ThreeTorus

namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2

def H1 : Prop := OAI.ThreeTorus._milestoneProp_1

def H2 : Prop := OAI.ThreeTorus._milestoneProp_1 → OAI.ThreeTorus._banachTarget

theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1.H1 := by
  intro h1 h2; exact h2 h1

end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2
