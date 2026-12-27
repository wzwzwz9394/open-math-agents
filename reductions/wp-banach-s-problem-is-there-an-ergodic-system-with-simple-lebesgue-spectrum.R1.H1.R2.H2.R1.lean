import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2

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


-- === MOD: OAI.Dynamics.ThreeTorus.PassageDensity ===
section

namespace OAI

/-! Unfolded and folded retained densities, branch kernels, residue sampling, and spectral limits. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform Real
open scoped Topology
open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
open MeasureTheory Set
open scoped Topology
namespace ThreeTorus

/-- The usual interval representative of a circle weight, with zero extension. -/
public def circleDensityLift (o : ℝ) (q : UnitAddCircle → ℝ) : ℝ → ℝ :=
  (Ioc o (o+1)).indicator (fun x => q (x : UnitAddCircle))

lemma circle_integral_lift (o : ℝ) (q : UnitAddCircle → ℝ) :
    (∫ x, circleDensityLift o q x) = ∫ a, q a ∂AddCircle.haarAddCircle := by
  rw [circleDensityLift,integral_indicator measurableSet_Ioc]
  have h := AddCircle.integral_preimage 1 o q
  simpa [AddCircle.volume_eq_smul_haarAddCircle] using h

lemma integrable_circleDensityLift {q : UnitAddCircle → ℝ}
    (hq : Integrable q AddCircle.haarAddCircle) (o : ℝ) :
    Integrable (circleDensityLift o q) := by
  have hmp : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      (volume.restrict (Ioc o (o+1))) AddCircle.haarAddCircle := by
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using AddCircle.measurePreserving_mk 1 o
  have hi : IntegrableOn (fun x : ℝ => q (x : UnitAddCircle)) (Ioc o (o+1)) :=
    (hmp.integrable_comp hq.aestronglyMeasurable).2 hq
  exact hi.integrable_indicator measurableSet_Ioc

/-- Lifting a circle density on one period commutes with every measurable
spectral pushforward. This includes the actual jitter, not just polynomial tests. -/
lemma circleDensityLift_pushforward {Y : Type*} [MeasurableSpace Y]
    {q : UnitAddCircle → ℝ} (hq : Integrable q AddCircle.haarAddCircle)
    {T : UnitAddCircle → Y} (hT : Measurable T) (o : ℝ) :
    ((volume : Measure ℝ).withDensityᵥ (circleDensityLift o q)).map
      (fun x : ℝ => T (x : UnitAddCircle)) =
    (AddCircle.haarAddCircle.withDensityᵥ q).map T := by
  have hTm : Measurable (fun x : ℝ => T (x : UnitAddCircle)) := hT.comp AddCircle.measurable_mk'
  ext s hs
  rw [VectorMeasure.map_apply _ hTm hs,VectorMeasure.map_apply _ hT hs,
    withDensityᵥ_apply (integrable_circleDensityLift hq o) (hTm hs),
    withDensityᵥ_apply hq (hT hs)]
  rw [← integral_indicator (hTm hs),← integral_indicator (hT hs)]
  rw [← circle_integral_lift o ((T ⁻¹' s).indicator q)]
  congr 1
  funext x
  by_cases hx : x ∈ Ioc o (o+1) <;> by_cases hxs : T (x : UnitAddCircle) ∈ s <;>
    simp [circleDensityLift,hx,hxs]

lemma circleDensityLift_eq {q : UnitAddCircle → ℝ} {q₀ : ℝ → ℝ} {o : ℝ}
    (he : ∀ x ∈ Ioc o (o+1), q (x : UnitAddCircle) = q₀ x)
    (hs : Function.support q₀ ⊆ Ioc o (o+1)) : circleDensityLift o q = q₀ := by
  funext x
  by_cases hx : x ∈ Ioc o (o+1)
  · simp [circleDensityLift,hx,he x hx]
  · have hzero : q₀ x = 0 := by by_contra hn; exact hx (hs hn)
    simp [circleDensityLift,hx,hzero]

lemma integrable_branchDensity {I : Set ℝ} {J g D q : ℝ → ℝ}
    (hI : MeasurableSet I) (himage : MeasurableSet (J '' I))
    (hJ : ∀ x ∈ I, HasDerivWithinAt J (D x) I x) (hinj : InjOn J I)
    (hg : ∀ x ∈ I, g (J x) = x) (hD : ∀ x ∈ I, D x ≠ 0)
    (hq : IntegrableOn q I) : Integrable (branchDensity I J g D q) := by
  have he : IntegrableOn (branchDensity I J g D q) (J '' I) := by
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hI hJ hinj]
    apply hq.congr (ae_restrict_of_forall_mem hI (fun x hx => ?_))
    rw [smul_eq_mul,branchDensity_on hg hx]
    field_simp [abs_ne_zero.mpr (hD x hx)]
  have hs : (J '' I).indicator (branchDensity I J g D q) = branchDensity I J g D q := by
    funext y
    by_cases hy : y ∈ J '' I
    · exact indicator_of_mem hy _
    · simp [hy,branchDensity]
  simpa only [hs] using he.integrable_indicator himage

/-- Exact pushforward of the old squared coefficient on a branch. The only
inverse assumptions are the ordinary left-inverse identities on that branch. -/
lemma branchDensity_pushforward {I : Set ℝ} {J g D q : ℝ → ℝ}
    (hI : MeasurableSet I) (himage : MeasurableSet (J '' I)) (hJm : Measurable J)
    (hJ : ∀ x ∈ I, HasDerivWithinAt J (D x) I x) (hinj : InjOn J I)
    (hg : ∀ x ∈ I, g (J x) = x) (hD : ∀ x ∈ I, D x ≠ 0)
    (hq : Integrable q) (hqs : Function.support q ⊆ I) :
    ((volume : Measure ℝ).withDensityᵥ q).map J =
      (volume : Measure ℝ).withDensityᵥ (branchDensity I J g D q) := by
  have hK := integrable_branchDensity hI himage hJ hinj hg hD hq.integrableOn
  ext s hs
  rw [VectorMeasure.map_apply _ hJm hs,withDensityᵥ_apply hq (hJm hs),withDensityᵥ_apply hK hs]
  rw [← integral_indicator (hJm hs),← integral_indicator hs]
  have hleft : (∫ x, (J ⁻¹' s).indicator q x) = ∫ x in I, (J ⁻¹' s).indicator q x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hqx : q x = 0 := by
      by_contra hh
      exact hx (hqs hh)
    by_cases hxs : x ∈ J ⁻¹' s <;> simp [hxs,hqx]
  have hright : (∫ y, s.indicator (branchDensity I J g D q) y) =
      ∫ y in J '' I, s.indicator (branchDensity I J g D q) y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_cases hys : y ∈ s <;> simp [hys,branchDensity,hy]
  rw [hleft,hright,integral_image_eq_integral_abs_deriv_smul hI hJ hinj]
  apply setIntegral_congr_fun hI
  intro x hx
  dsimp only
  rw [smul_eq_mul]
  by_cases hxs : J x ∈ s
  · rw [indicator_of_mem (show x ∈ J ⁻¹' s from hxs),indicator_of_mem hxs,branchDensity_on hg hx]
    field_simp [abs_ne_zero.mpr (hD x hx)]
  · rw [indicator_of_notMem (show x ∉ J ⁻¹' s from hxs),indicator_of_notMem hxs,mul_zero]

lemma density_map_congr_support {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    {T₁ T₂ : X → Y} (h₁ : Measurable T₁) (h₂ : Measurable T₂)
    (he : ∀ x, f x ≠ 0 → T₁ x = T₂ x) :
    (μ.withDensityᵥ f).map T₁ = (μ.withDensityᵥ f).map T₂ := by
  classical
  ext s hs
  rw [VectorMeasure.map_apply _ h₁ hs,VectorMeasure.map_apply _ h₂ hs,
    withDensityᵥ_apply hf (h₁ hs),withDensityᵥ_apply hf (h₂ hs),
    ← integral_indicator (h₁ hs),← integral_indicator (h₂ hs)]
  congr 1
  funext x
  change (if T₁ x ∈ s then f x else 0) = (if T₂ x ∈ s then f x else 0)
  by_cases hx : f x = 0
  · simp [hx]
  · rw [he x hx]

/-- The branch-Jacobian formula on the actual circle. The global periodic
jitter need not be injective; only the good arc bearing the weight is used. -/
lemma circle_branch_pushforward {q : UnitAddCircle → ℝ} {q₀ J₀ g D : ℝ → ℝ}
    {J : UnitAddCircle → ℝ} {o : ℝ} {I : Set ℝ}
    (hq : Integrable q AddCircle.haarAddCircle)
    (hq₀ : ∀ x ∈ Ioc o (o+1), q (x : UnitAddCircle) = q₀ x)
    (hq₀s : Function.support q₀ ⊆ Ioc o (o+1)) (hqs : Function.support q₀ ⊆ I)
    (hj : Measurable J) (hj₀ : Measurable J₀)
    (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hI : MeasurableSet I) (himage : MeasurableSet (J₀ '' I))
    (hJ : ∀ x ∈ I, HasDerivWithinAt J₀ (D x) I x) (hinj : InjOn J₀ I)
    (hg : ∀ x ∈ I, g (J₀ x) = x) (hD : ∀ x ∈ I, D x ≠ 0) :
    (AddCircle.haarAddCircle.withDensityᵥ q).map J =
      (volume : Measure ℝ).withDensityᵥ (branchDensity I J₀ g D q₀) := by
  have hlift := circleDensityLift_eq hq₀ hq₀s
  have hi : Integrable q₀ := by rw [← hlift]; exact integrable_circleDensityLift hq o
  rw [← circleDensityLift_pushforward hq hj o,hlift]
  rw [density_map_congr_support (T₁ := fun x : ℝ => J (x : UnitAddCircle)) hi (hj.comp AddCircle.measurable_mk') hj₀
    (fun x hx => hJe x (hqs hx))]
  exact branchDensity_pushforward hI himage hj₀ hJ hinj hg hD hi hqs

/-- Total variation contracts under the actual temporal-frequency pushforward.
The real L¹ normalization has no factor 1/2. -/
lemma l1_pushforward_contraction {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → ℝ} {g : Y → ℝ} {T : X → Y}
    (hf : Integrable f μ) (hg : Integrable g ν) (hT : Measurable T)
    (hmap : (μ.withDensityᵥ f).map T = ν.withDensityᵥ g) :
    (∫ y, |g y| ∂ν) ≤ ∫ x, |f x| ∂μ := by
  have hv := MeasureTheory.VectorMeasure.variation_map_le (μ := μ.withDensityᵥ f) (φ := T)
  rw [hmap,Measure.variation_withDensityᵥ hg,Measure.variation_withDensityᵥ hf] at hv
  have hh := hv univ
  rw [Measure.map_apply hT MeasurableSet.univ] at hh
  simp only [preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
  have he (z : ℝ) : ‖z‖ₑ = ENNReal.ofReal |z| := Real.enorm_eq_ofReal_abs z
  simp_rw [he] at hh
  rw [← ofReal_integral_eq_lintegral_ofReal hg.abs (Filter.Eventually.of_forall (fun _ => abs_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hf.abs (Filter.Eventually.of_forall (fun _ => abs_nonneg _))] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => abs_nonneg _))).mp hh

lemma l1_pushforward_difference {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f₁ f₂ : X → ℝ} {g₁ g₂ : Y → ℝ} {T : X → Y}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (hg₁ : Integrable g₁ ν) (hg₂ : Integrable g₂ ν) (hT : Measurable T)
    (h₁ : (μ.withDensityᵥ f₁).map T = ν.withDensityᵥ g₁)
    (h₂ : (μ.withDensityᵥ f₂).map T = ν.withDensityᵥ g₂) :
    (∫ y, |g₁ y-g₂ y| ∂ν) ≤ ∫ x, |f₁ x-f₂ x| ∂μ := by
  apply l1_pushforward_contraction (hf₁.sub hf₂) (hg₁.sub hg₂) hT
  rw [withDensityᵥ_sub hf₁ hf₂,withDensityᵥ_sub hg₁ hg₂]
  have he := map_sub (MeasureTheory.VectorMeasure.mapGm T) (μ.withDensityᵥ f₁) (μ.withDensityᵥ f₂)
  change (μ.withDensityᵥ f₁-μ.withDensityᵥ f₂).map T =
    (μ.withDensityᵥ f₁).map T-(μ.withDensityᵥ f₂).map T at he
  rw [he,h₁,h₂]

/-- Exact Jacobian cancellation in the unfolded output frequency t=(j+y)/N. -/
lemma temporalFrequency_pushforward {q : ℝ → ℝ} (hq : Integrable q)
    {n : ℝ} (hn : 0 < n) (j : ℝ) :
    ((volume : Measure ℝ).withDensityᵥ (fun y => n⁻¹*q y)).map (fun y => (j+y)/n) =
      (volume : Measure ℝ).withDensityᵥ (fun t => q (n*t-j)) := by
  have hmap : Measurable (fun y : ℝ => (j+y)/n) := by fun_prop
  have hq' : Integrable (fun t => q (n*t-j)) := by
    simpa only [sub_eq_add_neg] using
      (integrable_comp_mul_left_iff (fun x => q (x+ -j)) hn.ne').2 (hq.comp_add_right (-j))
  ext s hs
  rw [VectorMeasure.map_apply _ hmap hs,withDensityᵥ_apply (hq.const_mul n⁻¹) (hmap hs),
    withDensityᵥ_apply hq' hs,integral_const_mul]
  let F : ℝ → ℝ := ((fun y : ℝ => (j+y)/n) ⁻¹' s).indicator q
  have he : (fun t => F (n*t-j)) = s.indicator (fun t => q (n*t-j)) := by
    funext t
    by_cases ht : t ∈ s <;> simp [F,ht,hn.ne']
  rw [← integral_indicator (hmap hs),← integral_indicator hs,← he]
  change n⁻¹*(∫ y, F y) = ∫ t, F (n*t-j)
  rw [Measure.integral_comp_mul_left (fun x => F (x-j)) n,integral_sub_right_eq_self]
  simp only [smul_eq_mul,abs_of_pos (inv_pos.mpr hn)]

/-- Pushforward through a fixed smooth jitter followed by the output affine frequency.
This is the exact (not weak or asymptotic) density appearing in the passage. -/
lemma temporalFrequency_pushforward_comp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {W : X → ℝ} {q : ℝ → ℝ} {J : X → ℝ}
    (hW : Integrable W μ) (hq : Integrable q) (hJ : Measurable J)
    (hpush : (μ.withDensityᵥ W).map J = (volume : Measure ℝ).withDensityᵥ q)
    {n : ℝ} (hn : 0 < n) (j : ℝ) :
    (μ.withDensityᵥ (fun a => n⁻¹*W a)).map (fun a => (j+J a)/n) =
      (volume : Measure ℝ).withDensityᵥ (fun t => q (n*t-j)) := by
  have haf : Measurable (fun y : ℝ => (j+y)/n) := by fun_prop
  have hcomp (v : VectorMeasure X ℝ) :
      v.map (fun a => (j+J a)/n) = (v.map J).map (fun y : ℝ => (j+y)/n) := by
    ext s hs
    have hcompm : Measurable (fun a => (j+J a)/n) := haf.comp hJ
    rw [VectorMeasure.map_apply _ hcompm hs,
      VectorMeasure.map_apply _ haf hs,VectorMeasure.map_apply _ hJ (haf hs)]
    rfl
  rw [hcomp]
  have he : μ.withDensityᵥ (fun a => n⁻¹*W a) = n⁻¹ • μ.withDensityᵥ W := by
    ext s hs
    rw [withDensityᵥ_apply (hW.const_mul _) hs,smul_apply,withDensityᵥ_apply hW hs,
      integral_const_mul,smul_eq_mul]
  have heq : (volume : Measure ℝ).withDensityᵥ (fun y => n⁻¹*q y) =
      n⁻¹ • (volume : Measure ℝ).withDensityᵥ q := by
    ext s hs
    rw [withDensityᵥ_apply (hq.const_mul _) hs,smul_apply,withDensityᵥ_apply hq hs,
      integral_const_mul,smul_eq_mul]
  rw [he,VectorMeasure.map_smul,hpush,← heq]
  exact temporalFrequency_pushforward hq hn j

/-- The manuscript kernel K(s,y), including both signs of s. -/
public def scaledBranchKernel (I : Set ℝ) (J g D q : ℝ → ℝ) (s y : ℝ) : ℝ :=
  |s|⁻¹*branchDensity I J g D q (y/s)

lemma scaledBranchKernel_eq {I : Set ℝ} (J g D q : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (y : ℝ) :
    branchDensity I (fun x => s*J x) (fun y => g (y/s)) (fun x => s*D x) q y =
      scaledBranchKernel I J g D q s y := by
  classical
  have he : y ∈ (fun x => s*J x) '' I ↔ y/s ∈ J '' I := by
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact ⟨x,hx,by rw [← hxy]; field_simp⟩
    · rintro ⟨x,hx,hxy⟩
      exact ⟨x,hx,by change s*J x = y; rw [hxy]; field_simp⟩
  by_cases hy : y/s ∈ J '' I
  · simp only [branchDensity,scaledBranchKernel,indicator_of_mem hy,
      indicator_of_mem (he.mpr hy),abs_mul]
    ring
  · simp only [branchDensity,scaledBranchKernel,indicator_of_notMem hy,
      indicator_of_notMem (fun h => hy (he.mp h)),mul_zero]

lemma integrable_scaledBranchKernel {I : Set ℝ} {J g D q : ℝ → ℝ}
    (hq : Integrable (branchDensity I J g D q)) {s : ℝ} (hs : s ≠ 0) :
    Integrable (scaledBranchKernel I J g D q s) :=
  ((integrable_comp_div_iff _ hs).2 hq).const_mul _

/-- The exact branch kernel in the new temporal coordinate, on the torus.
Only the good arc need be injective, as in the geometric passage. -/
lemma circle_mode_pushforward {q : UnitAddCircle → ℝ} {q₀ J₀ g D : ℝ → ℝ}
    {J : UnitAddCircle → ℝ} {o : ℝ} {I : Set ℝ}
    (hq : Integrable q AddCircle.haarAddCircle)
    (hq₀ : ∀ x ∈ Ioc o (o+1), q (x : UnitAddCircle) = q₀ x)
    (hq₀s : Function.support q₀ ⊆ Ioc o (o+1)) (hqs : Function.support q₀ ⊆ I)
    (hj : Measurable J) (hj₀ : Measurable J₀)
    (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hI : MeasurableSet I) (himage : MeasurableSet (J₀ '' I))
    (hJ : ∀ x ∈ I, HasDerivWithinAt J₀ (D x) I x) (hinj : InjOn J₀ I)
    (hg : ∀ x ∈ I, g (J₀ x) = x) (hD : ∀ x ∈ I, D x ≠ 0)
    {s n : ℝ} (hs : s ≠ 0) (hn : 0 < n) (j : ℝ) :
    (AddCircle.haarAddCircle.withDensityᵥ (fun a => n⁻¹*q a)).map
        (fun a => (j+s*J a)/n) =
      (volume : Measure ℝ).withDensityᵥ
        (fun t => scaledBranchKernel I J₀ g D q₀ s (n*t-j)) := by
  have hqi : Integrable q₀ := by
    rw [← circleDensityLift_eq hq₀ hq₀s]
    exact integrable_circleDensityLift hq o
  have hK := integrable_branchDensity hI himage hJ hinj hg hD hqi.integrableOn
  have hsim : MeasurableSet ((fun x => s*J₀ x) '' I) := by
    have he : (fun x => s*J₀ x) '' I = (fun y : ℝ => s*y) '' (J₀ '' I) := by
      rw [image_image]
    rw [he]
    exact (Homeomorph.mulLeft₀ s hs).measurableEmbedding.measurableSet_image.mpr himage
  have hp := circle_branch_pushforward (g := fun y => g (y/s)) hq hq₀ hq₀s hqs
    (measurable_const.mul hj) (measurable_const.mul hj₀)
    (fun x hx => congrArg (fun y => s*y) (hJe x hx)) hI hsim
    (fun x hx => (hJ x hx).const_mul s)
    (fun x hx y hy he => hinj hx hy (mul_left_cancel₀ hs he))
    (fun x hx => show g (s*J₀ x/s) = x by simpa [hs] using hg x hx)
    (fun x hx => mul_ne_zero hs (hD x hx))
  have he : branchDensity I (fun x => s*J₀ x) (fun y => g (y/s)) (fun x => s*D x) q₀ =
      scaledBranchKernel I J₀ g D q₀ s := funext (scaledBranchKernel_eq _ _ _ _ hs)
  change (AddCircle.haarAddCircle.withDensityᵥ q).map (fun a => s*J a) =
    (volume : Measure ℝ).withDensityᵥ
      (branchDensity I (fun x => s*J₀ x) (fun y => g (y/s)) (fun x => s*D x) q₀) at hp
  rw [he] at hp
  exact temporalFrequency_pushforward_comp hq (integrable_scaledBranchKernel hK hs)
    (measurable_const.mul hj) hp hn j

lemma integral_abs_finset_sum_le {Y ι : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : Finset ι) {f : ι → Y → ℝ} (hf : ∀ i ∈ S, Integrable (f i) ν) :
    (∫ y, |∑ i ∈ S, f i y| ∂ν) ≤ ∑ i ∈ S, ∫ y, |f i y| ∂ν := by
  calc
    _ ≤ ∫ y, ∑ i ∈ S, |f i y| ∂ν := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
      · exact integrable_finsetSum _ (fun i hi => (hf i hi).abs)
      · exact Filter.Eventually.of_forall (fun y => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := integral_finsetSum _ (fun i hi => (hf i hi).abs)

/-- Summed coefficient mass error controls the full density error, not merely
its moments. The maps may vary with the angular index. -/
lemma finite_density_sum_error {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {q w : ι → X → ℝ} {g h : ι → Y → ℝ}
    {T : ι → X → Y} (S : Finset ι)
    (hq : ∀ i ∈ S, Integrable (q i) μ) (hw : ∀ i ∈ S, Integrable (w i) μ)
    (hg : ∀ i ∈ S, Integrable (g i) ν) (hh : ∀ i ∈ S, Integrable (h i) ν)
    (hT : ∀ i ∈ S, Measurable (T i))
    (hqp : ∀ i ∈ S, (μ.withDensityᵥ (q i)).map (T i) = ν.withDensityᵥ (g i))
    (hwp : ∀ i ∈ S, (μ.withDensityᵥ (w i)).map (T i) = ν.withDensityᵥ (h i)) :
    (∫ y, |(∑ i ∈ S, g i y)-(∑ i ∈ S, h i y)| ∂ν) ≤
      ∑ i ∈ S, ∫ x, |q i x-w i x| ∂μ := by
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, ∫ y, |g i y-h i y| ∂ν :=
      integral_abs_finset_sum_le S (fun i hi => (hg i hi).sub (hh i hi))
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      l1_pushforward_difference (hq i hi) (hw i hi) (hg i hi) (hh i hi)
        (hT i hi) (hqp i hi) (hwp i hi))

lemma cutoff_mass_pointwise {q w χ ψ : ℝ} (hq : 0 ≤ q)
    (hχ : 0 ≤ χ ∧ χ ≤ 1) (hχw : w ≠ 0 → χ = 1)
    (hψ : 0 ≤ ψ ∧ ψ ≤ 1) :
    |ψ^2*χ^2*q-ψ^2*w| ≤ |q-w| := by
  have hχ2 : χ^2 ≤ 1 := by nlinarith [hχ.1,hχ.2]
  have hψ2 : ψ^2 ≤ 1 := by nlinarith [hψ.1,hψ.2]
  have hh : |χ^2*q-w| ≤ |q-w| := by
    by_cases hw : w = 0
    · rw [hw,sub_zero,sub_zero,abs_of_nonneg hq,abs_of_nonneg (mul_nonneg (sq_nonneg _) hq)]
      exact mul_le_of_le_one_left hq hχ2
    · simp [hχw hw]
  calc
    _ = ψ^2*|χ^2*q-w| := by rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    _ ≤ |χ^2*q-w| := mul_le_of_le_one_left (abs_nonneg _) hψ2
    _ ≤ _ := hh

/-- The actual retained cutoffs cost no additional error in the stationary mass
estimate. The coefficient array may have both positive and negative indices. -/
lemma retained_density_sum_error {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {c : ℤ → X → ℂ} {w χ : ℤ → X → ℝ}
    {ψ : X → ℝ} {g h : ℤ → Y → ℝ} {T : ℤ → X → Y} (S : Finset ℤ)
    (hq : ∀ i ∈ S, Integrable (fun x => ψ x^2*χ i x^2*‖c i x‖^2) μ)
    (hw : ∀ i ∈ S, Integrable (fun x => ψ x^2*w i x) μ)
    (hE : ∀ i, Integrable (fun x => |‖c i x‖^2-w i x|) μ)
    (hEs : Summable (fun i => ∫ x, |‖c i x‖^2-w i x| ∂μ))
    (hχ : ∀ i x, 0 ≤ χ i x ∧ χ i x ≤ 1) (hχw : ∀ i x, w i x ≠ 0 → χ i x = 1)
    (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hg : ∀ i ∈ S, Integrable (g i) ν) (hh : ∀ i ∈ S, Integrable (h i) ν)
    (hT : ∀ i ∈ S, Measurable (T i))
    (hqp : ∀ i ∈ S, (μ.withDensityᵥ (fun x => ψ x^2*χ i x^2*‖c i x‖^2)).map (T i) =
      ν.withDensityᵥ (g i))
    (hwp : ∀ i ∈ S, (μ.withDensityᵥ (fun x => ψ x^2*w i x)).map (T i) =
      ν.withDensityᵥ (h i)) :
    (∫ y, |(∑ i ∈ S, g i y)-(∑ i ∈ S, h i y)| ∂ν) ≤
      ∑' i : ℤ, ∫ x, |‖c i x‖^2-w i x| ∂μ := by
  calc
    _ ≤ ∑ i ∈ S, ∫ x, |ψ x^2*χ i x^2*‖c i x‖^2-ψ x^2*w i x| ∂μ :=
      finite_density_sum_error S hq hw hg hh hT hqp hwp
    _ ≤ ∑ i ∈ S, ∫ x, |‖c i x‖^2-w i x| ∂μ := by
      apply Finset.sum_le_sum
      intro i _hi
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) (hE i)
      exact Filter.Eventually.of_forall (fun x =>
        cutoff_mass_pointwise (sq_nonneg _) (hχ i x) (hχw i x) (hψ x))
    _ ≤ _ := Summable.sum_le_tsum S (fun _ _ => integral_nonneg (fun _ => abs_nonneg _)) hEs

/-- The actual unfolded spectral density of a retained angular mode, of mass q da.
The argument q₀ is its zero-extended representative in the jitter good arc. -/
public def unfoldedModeDensity (I : Set ℝ) (J g D q₀ : ℝ → ℝ) (n j t : ℝ) : ℝ :=
  scaledBranchKernel I J g D (fun a => n*q₀ a) (j/n) (n*t-j)

lemma integrable_unfoldedModeDensity {I : Set ℝ} {J g D q₀ : ℝ → ℝ}
    (hI : MeasurableSet I) (himage : MeasurableSet (J '' I))
    (hJ : ∀ x ∈ I, HasDerivWithinAt J (D x) I x) (hinj : InjOn J I)
    (hg : ∀ x ∈ I, g (J x) = x) (hD : ∀ x ∈ I, D x ≠ 0)
    (hq : Integrable q₀) {n j : ℝ} (hn : 0 < n) (hj : j ≠ 0) :
    Integrable (unfoldedModeDensity I J g D q₀ n j) := by
  have hi := integrable_scaledBranchKernel
    (integrable_branchDensity hI himage hJ hinj hg hD (hq.const_mul n).integrableOn)
    (div_ne_zero hj hn.ne')
  change Integrable (fun t => scaledBranchKernel I J g D (fun a => n*q₀ a) (j/n) (n*t-j))
  simpa only [sub_eq_add_neg] using
    (integrable_comp_mul_left_iff (fun x =>
      scaledBranchKernel I J g D (fun a => n*q₀ a) (j/n) (x+ -j)) hn.ne').2
      (hi.comp_add_right (-j))

/-- Exact density of an actual circle mode before any stationary approximation. -/
lemma unfoldedModeDensity_pushforward {q : UnitAddCircle → ℝ} {q₀ J₀ g D : ℝ → ℝ}
    {J : UnitAddCircle → ℝ} {o : ℝ} {I : Set ℝ}
    (hq : Integrable q AddCircle.haarAddCircle)
    (hq₀ : ∀ x ∈ Ioc o (o+1), q (x : UnitAddCircle) = q₀ x)
    (hq₀s : Function.support q₀ ⊆ Ioc o (o+1)) (hqs : Function.support q₀ ⊆ I)
    (hj : Measurable J) (hj₀ : Measurable J₀)
    (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hI : MeasurableSet I) (himage : MeasurableSet (J₀ '' I))
    (hJ : ∀ x ∈ I, HasDerivWithinAt J₀ (D x) I x) (hinj : InjOn J₀ I)
    (hg : ∀ x ∈ I, g (J₀ x) = x) (hD : ∀ x ∈ I, D x ≠ 0)
    {n j : ℝ} (hn : 0 < n) (hjn : j ≠ 0) :
    (AddCircle.haarAddCircle.withDensityᵥ q).map
        (fun a => (j+(j/n)*J a)/n) =
      (volume : Measure ℝ).withDensityᵥ (unfoldedModeDensity I J₀ g D q₀ n j) := by
  have hsupp (L : Set ℝ) (hh : Function.support q₀ ⊆ L) :
      Function.support (fun a => n*q₀ a) ⊆ L := by
    intro x hx
    apply hh
    intro hz
    exact hx (by simp only [hz,mul_zero])
  have hp := circle_mode_pushforward (q := fun a => n*q a) (q₀ := fun a => n*q₀ a)
    (s := j/n) (hq.const_mul n) (fun x hx => congrArg (fun y => n*y) (hq₀ x hx))
    (hsupp _ hq₀s) (hsupp _ hqs) hj hj₀ hJe hI himage hJ hinj hg hD
    (div_ne_zero hjn hn.ne') hn j
  change _ = (volume : Measure ℝ).withDensityᵥ
    (fun t => scaledBranchKernel I J₀ g D (fun a => n*q₀ a) (j/n) (n*t-j))
  simpa only [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul] using hp

/-- Finite actual retained mode density versus finite leading sampled mass.
Every density here is explicit; none of the pushforward identities is assumed. -/
lemma finite_unfolded_density_error {I : Set ℝ} {J₀ g D : ℝ → ℝ}
    {J : UnitAddCircle → ℝ} {o n : ℝ} (hn : 0 < n)
    (S : Finset ℤ) (hS : ∀ j ∈ S, j ≠ 0)
    {q w : ℤ → UnitAddCircle → ℝ} {q₀ w₀ : ℤ → ℝ → ℝ}
    (hq : ∀ j ∈ S, Integrable (q j) AddCircle.haarAddCircle)
    (hw : ∀ j ∈ S, Integrable (w j) AddCircle.haarAddCircle)
    (hq₀ : ∀ j ∈ S, ∀ x ∈ Ioc o (o+1), q j (x : UnitAddCircle) = q₀ j x)
    (hw₀ : ∀ j ∈ S, ∀ x ∈ Ioc o (o+1), w j (x : UnitAddCircle) = w₀ j x)
    (hqs : ∀ j ∈ S, Function.support (q₀ j) ⊆ Ioc o (o+1) ∩ I)
    (hws : ∀ j ∈ S, Function.support (w₀ j) ⊆ Ioc o (o+1) ∩ I)
    (hj : Measurable J) (hj₀ : Measurable J₀)
    (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hI : MeasurableSet I) (himage : MeasurableSet (J₀ '' I))
    (hJ : ∀ x ∈ I, HasDerivWithinAt J₀ (D x) I x) (hinj : InjOn J₀ I)
    (hg : ∀ x ∈ I, g (J₀ x) = x) (hD : ∀ x ∈ I, D x ≠ 0) :
    (∫ t, |(∑ j ∈ S, unfoldedModeDensity I J₀ g D (q₀ j) n j t)-
      (∑ j ∈ S, unfoldedModeDensity I J₀ g D (w₀ j) n j t)|) ≤
       ∑ j ∈ S, ∫ a, |q j a-w j a| ∂AddCircle.haarAddCircle := by
  have hqI (j : ℤ) (hjs : j ∈ S) : Integrable (q₀ j) := by
    rw [← circleDensityLift_eq (hq₀ j hjs) ((hqs j hjs).trans inter_subset_left)]
    exact integrable_circleDensityLift (hq j hjs) o
  have hwI (j : ℤ) (hjs : j ∈ S) : Integrable (w₀ j) := by
    rw [← circleDensityLift_eq (hw₀ j hjs) ((hws j hjs).trans inter_subset_left)]
    exact integrable_circleDensityLift (hw j hjs) o
  have hjn (j : ℤ) (hjs : j ∈ S) : (j:ℝ) ≠ 0 := by exact_mod_cast hS j hjs
  apply finite_density_sum_error (g := fun j : ℤ => unfoldedModeDensity I J₀ g D (q₀ j) n j)
    (h := fun j : ℤ => unfoldedModeDensity I J₀ g D (w₀ j) n j) S hq hw
    (fun j hj => integrable_unfoldedModeDensity hI himage hJ hinj hg hD (hqI j hj) hn (hjn j hj))
    (fun j hj => integrable_unfoldedModeDensity hI himage hJ hinj hg hD (hwI j hj) hn (hjn j hj))
    (T := fun j a => ((j:ℝ)+((j:ℝ)/n)*J a)/n)
  · intro j _hj
    fun_prop
  · intro j hjs
    exact unfoldedModeDensity_pushforward (hq j hjs) (hq₀ j hjs)
      ((hqs j hjs).trans inter_subset_left) ((hqs j hjs).trans inter_subset_right)
      hj hj₀ hJe hI himage hJ hinj hg hD hn (hjn j hjs)
  · intro j hjs
    exact unfoldedModeDensity_pushforward (hw j hjs) (hw₀ j hjs)
      ((hws j hjs).trans inter_subset_left) ((hws j hjs).trans inter_subset_right)
      hj hj₀ hJe hI himage hJ hinj hg hD hn (hjn j hjs)

end ThreeTorus

noncomputable section
open Set Function Filter
open scoped Topology NNReal
namespace ThreeTorus

/-- Parametrized old-frequency Jacobian density, extended by zero off its branch. -/
public def branchKernel (I : Set ℝ) (J : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact if p.1 ∈ J '' I then F (invFunOn J I p.1,p.2) / |deriv J (invFunOn J I p.1)| else 0

lemma support_branchKernel_subset {J : ℝ → ℝ} {I : Set ℝ} {F : ℝ × ℝ → ℝ} :
    support (branchKernel I J F) ⊆ (fun p : ℝ × ℝ => (J p.1,p.2)) '' tsupport F := by
  rintro ⟨s,a⟩ hh
  have hs : s ∈ J '' I := by
    by_contra hn
    exact hh (by simp [branchKernel,hn])
  have hp := invFunOn_pos hs
  refine ⟨(invFunOn J I s,a),subset_tsupport F ?_,?_⟩
  · intro hz
    exact hh (by simp [branchKernel,hs,hz])
  · simp only [hp.2]

lemma branchKernel_compact {J : ℝ → ℝ} {I : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hJ : Continuous J) (hc : HasCompactSupport F) : HasCompactSupport (branchKernel I J F) := by
  apply HasCompactSupport.intro (hc.image (by fun_prop : Continuous (fun p : ℝ × ℝ => (J p.1,p.2))))
  intro p hp
  by_contra hn
  exact hp (support_branchKernel_subset hn)

lemma branchKernel_smooth {J : ℝ → ℝ} {I : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ I ×ˢ univ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (branchKernel I J F) := by
  classical
  let g := invFunOn J I
  let M := (fun p : ℝ × ℝ => (J p.1,p.2)) '' tsupport F
  have hM : IsCompact M := hc.image (by fun_prop)
  have hzero {p : ℝ × ℝ} (hp : p ∉ M) : branchKernel I J F p = 0 :=
    notMem_support.mp (fun hn => hp (support_branchKernel_subset hn))
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv J) := by
    exact hJ.deriv' 
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ M
  · rcases hp with ⟨⟨x,a⟩,hx,rfl⟩
    have hxI : x ∈ I := (hs hx).1
    have hy : J x ∈ J '' I := mem_image_of_mem J hxI
    have hgi := contDiffAt_invFunOn_of_deriv_ne_zero hJ hIo hinj hxI
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hxI)
    have hge : g (J x) = x := by
      exact hinj (invFunOn_pos hy).1 hxI (invFunOn_pos hy).2
    have hin : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × ℝ => (g p.1,p.2)) (J x,a) :=
      (hgi.comp (J x,a) contDiffAt_fst).prodMk contDiffAt_snd
    have hDen : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × ℝ => |deriv J (g p.1)|) (J x,a) := by
      have hh : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : ℝ × ℝ => deriv J (g p.1)) (J x,a) :=
        hD.contDiffAt.comp (J x,a) (hgi.comp (J x,a) contDiffAt_fst)
      exact (contDiffAt_abs (by simpa only [hge] using hd x hxI)).comp (J x,a) hh
    have hquot : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × ℝ => F (g p.1,p.2) / |deriv J (g p.1)|) (J x,a) := by
      apply (hF.contDiffAt.comp _ hin).div hDen
      simpa only [hge] using abs_ne_zero.mpr (hd x hxI)
    apply hquot.congr_of_eventuallyEq
    have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (J x,a), p.1 ∈ J '' I :=
      continuous_fst.continuousAt.eventually ((isOpen_image_of_deriv_ne_zero hJ hIo hd).mem_nhds hy)
    filter_upwards [hnear] with p hp
    simp only [branchKernel,if_pos hp,g]
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact hzero hq

lemma branchKernel_bounds {J : ℝ → ℝ} {I : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hJ : Continuous J) (hc : HasCompactSupport F) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
      (∀ s a, A < |s| → branchKernel I J F (s,a) = 0) ∧
      (∀ s a, D < |a| → branchKernel I J F (s,a) = 0) := by
  have hC := branchKernel_compact (I := I) hJ hc
  obtain ⟨R,hR⟩ := hC.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R 0,max R 0,le_max_right _ _,le_max_right _ _,?_,?_⟩
  · intro s a hs
    by_contra hn
    have hh := hR (subset_tsupport _ hn)
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] at hh
    have hab : |s| ≤ R := by simpa only [Real.norm_eq_abs] using (le_max_left ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hab.trans (le_max_left _ _))) hs
  · intro s a hs
    by_contra hn
    have hh := hR (subset_tsupport _ hn)
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] at hh
    have hab : |a| ≤ R := by simpa only [Real.norm_eq_abs] using (le_max_right ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hab.trans (le_max_left _ _))) hs

/-- The exact Jacobian kernel for the affine-on-the-good-arc neutral jitter. -/
public def affineKernel (F : ℝ × ℝ → ℝ) (L β s y : ℝ) : ℝ :=
  (|s| * L)⁻¹ * F (s,(y/s-β)/L)

lemma affineKernel_eq_zero_s {F : ℝ × ℝ → ℝ} {L β A s y : ℝ}
    (hF : ∀ s a, A < |s| → F (s,a) = 0) (hs : A < |s|) :
    affineKernel F L β s y = 0 := by simp [affineKernel,hF _ _ hs]

lemma affineKernel_eq_zero_y {F : ℝ × ℝ → ℝ} {L β A D s y : ℝ}
    (hL : 0 < L) (_hA : 0 ≤ A) (hD : 0 ≤ D)
    (hFs : ∀ s a, A < |s| → F (s,a) = 0)
    (hFa : ∀ s a, D < |a| → F (s,a) = 0)
    (hy : A*(L*D+|β|) < |y|) : affineKernel F L β s y = 0 := by
  by_cases hs : s = 0
  · simp [affineKernel,hs]
  by_cases hsA : A < |s|
  · exact affineKernel_eq_zero_s hFs hsA
  have hsA' : |s| ≤ A := le_of_not_gt hsA
  have hh : D < |(y/s-β)/L| := by
    by_contra hn
    have hn' := le_of_not_gt hn
    rw [abs_div,abs_of_pos hL,div_le_iff₀ hL] at hn'
    have hb := abs_add_le (y/s-β) β
    rw [sub_add_cancel] at hb
    have hx : |y/s| ≤ L*D+|β| := by linarith
    rw [abs_div,div_le_iff₀ (abs_pos.mpr hs)] at hx
    have hright : (L*D+|β|)*|s| ≤ (L*D+|β|)*A :=
      mul_le_mul_of_nonneg_left hsA' (by positivity)
    nlinarith
  simp [affineKernel,hFa _ _ hh]

lemma affineKernel_hasCompactSupport {F : ℝ × ℝ → ℝ} {L β A D : ℝ}
    (hL : 0 < L) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hFs : ∀ s a, A < |s| → F (s,a) = 0)
    (hFa : ∀ s a, D < |a| → F (s,a) = 0) :
    HasCompactSupport (Function.uncurry (affineKernel F L β)) := by
  apply HasCompactSupport.intro
    ((isCompact_Icc (a := -A) (b := A)).prod
      (isCompact_Icc (a := -(A*(L*D+|β|))) (b := A*(L*D+|β|))))
  rintro ⟨s,y⟩ hp
  simp only [mem_prod,mem_Icc,← abs_le,not_and_or,not_le] at hp
  rcases hp with hs | hy
  · exact affineKernel_eq_zero_s hFs hs
  · exact affineKernel_eq_zero_y hL hA hD hFs hFa hy

lemma affineKernel_smooth {F : ℝ × ℝ → ℝ} {L β ε : ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hε : 0 < ε)
    (hz : ∀ s a, |s| < ε → F (s,a) = 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (affineKernel F L β)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s,y⟩
  by_cases hs : s = 0
  · have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,y), |p.1| < ε := by
      have hc : Continuous (fun p : ℝ × ℝ => |p.1|) := by fun_prop
      apply hc.continuousAt.eventually (gt_mem_nhds ?_)
      simpa [hs] using hε
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with p hp
    simp [Function.uncurry,affineKernel,hz _ _ hp]
  · have ha : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × ℝ => |p.1|) (s,y) := by
      exact (contDiffAt_abs hs).comp (s,y) contDiffAt_fst
    have hin : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × ℝ => (p.1,(p.2/p.1-β)/L)) (s,y) := by
      exact contDiffAt_fst.prodMk (((contDiffAt_snd.div contDiffAt_fst hs).sub contDiffAt_const).div_const L)
    by_cases hL : L = 0
    · have he : Function.uncurry (affineKernel F L β) = fun _ => (0:ℝ) := by
        funext p; simp [Function.uncurry,affineKernel,hL]
      rw [he]
      exact contDiffAt_const
    · exact ((ha.mul contDiffAt_const).inv (mul_ne_zero (abs_ne_zero.mpr hs) hL)).mul
        (hF.contDiffAt.comp (s,y) hin)

/-- A compact smooth kernel has a single global Lipschitz bound. -/
lemma compact_smooth_lipschitz {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hc : HasCompactSupport F) : ∃ C : ℝ≥0, LipschitzWith C F := by
  obtain ⟨C,hC⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hF.continuous_fderiv (by simp))
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by simp))
  intro p
  exact (hC p).trans (le_max_left _ _)

lemma compact_smooth_kernel_lipschitz {K : ℝ → ℝ → ℝ}
    (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry K))
    (hc : HasCompactSupport (Function.uncurry K)) :
    ∃ C : ℝ≥0, ∀ y, LipschitzWith C (fun s => K s y) := by
  obtain ⟨C,hC⟩ := compact_smooth_lipschitz hK hc
  refine ⟨C, fun y => ?_⟩
  have hp : LipschitzWith 1 (fun s : ℝ => (s,y)) := by
    simpa using (LipschitzWith.id.prodMk (LipschitzWith.const y))
  simpa only [mul_one, Function.comp_def, Function.uncurry] using hC.comp hp

end ThreeTorus
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace ThreeTorus

private def samplingWindow (x : ℝ) (M : ℕ) : Finset ℤ :=
  Finset.Icc (⌊x⌋-(M:ℤ)-1) (⌊x⌋+(M:ℤ)+1)

private lemma mem_samplingWindow {x : ℝ} {M : ℕ} {j : ℤ}
    (hj : |x-j| ≤ M) : j ∈ samplingWindow x M := by
  have hf := Int.floor_le x
  have hf' := Int.lt_floor_add_one x
  have ha := abs_le.mp hj
  simp only [samplingWindow, Finset.mem_Icc]
  constructor
  · have : (⌊x⌋:ℝ)-(M:ℝ)-1 ≤ j := by linarith
    exact_mod_cast this
  · have : (j:ℝ) ≤ (⌊x⌋:ℝ)+(M:ℝ)+1 := by linarith
    exact_mod_cast this

private lemma samplingWindow_card (x : ℝ) (M : ℕ) :
    (samplingWindow x M).card = 2*M+3 := by
  rw [samplingWindow, Int.card_Icc]
  have he : ⌊x⌋+(M:ℤ)+1+1-(⌊x⌋-(M:ℤ)-1) = ((2*M+3:ℕ):ℤ) := by push_cast; ring
  rw [he, Int.toNat_natCast]

/-- Before freezing the slow coordinate, the exact rescaled kernel density. -/
public def sampledKernel (K : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℤ, K (j/(n:ℝ)) ((n:ℝ)*t-j)

/-- The fine density has the same fast argument and the slow argument frozen at t. -/
public def fineKernel (K : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℤ, K t ((n:ℝ)*t-j)

lemma sampledKernel_error {K : ℝ → ℝ → ℝ} {C : ℝ≥0} {M n : ℕ}
    (hK : ∀ y, LipschitzWith C (fun s => K s y))
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0)
    (hn : 0 < n) (t : ℝ) :
    |sampledKernel K n t-fineKernel K n t| ≤ (2*(M:ℝ)+3)*C*M/n := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let S := samplingWindow ((n:ℝ)*t) M
  have hc (j : ℤ) (hj : j ∉ S) : (M:ℝ) < |(n:ℝ)*t-j| := by
    by_contra hh
    exact hj (mem_samplingWindow (not_lt.mp hh))
  have hs : sampledKernel K n t = ∑ j ∈ S, K (j/(n:ℝ)) ((n:ℝ)*t-j) := by
    exact tsum_eq_sum (fun j hj => hKy _ _ (hc j hj))
  have hf : fineKernel K n t = ∑ j ∈ S, K t ((n:ℝ)*t-j) := by
    exact tsum_eq_sum (fun j hj => hKy _ _ (hc j hj))
  rw [hs,hf,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ S, |K (j/(n:ℝ)) ((n:ℝ)*t-j)-K t ((n:ℝ)*t-j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ S, (C:ℝ)*M/n := by
      apply Finset.sum_le_sum
      intro j _hj
      by_cases hj : |(n:ℝ)*t-j| ≤ M
      · have hdist : |(j:ℝ)/(n:ℝ)-t| ≤ (M:ℝ)/n := by
          rw [show (j:ℝ)/(n:ℝ)-t = -((n:ℝ)*t-j)/(n:ℝ) by field_simp; ring,
            abs_div, abs_neg, abs_of_pos hn']
          exact div_le_div_of_nonneg_right hj hn'.le
        calc
          _ ≤ (C:ℝ)*|(j:ℝ)/(n:ℝ)-t| := by
            simpa only [Real.dist_eq] using (hK ((n:ℝ)*t-j)).dist_le_mul (j/(n:ℝ)) t
          _ ≤ (C:ℝ)*((M:ℝ)/n) := mul_le_mul_of_nonneg_left hdist C.coe_nonneg
          _ = _ := by ring
      · rw [hKy _ _ (lt_of_not_ge hj), hKy _ _ (lt_of_not_ge hj), sub_self, abs_zero]
        positivity
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, samplingWindow_card]; push_cast; ring

lemma fineKernel_eq_zero {K : ℝ → ℝ → ℝ} {A : ℝ}
    (hKs : ∀ s y, A < |s| → K s y = 0) {t : ℝ} (ht : A < |t|) (n : ℕ) :
    fineKernel K n t = 0 := by
  unfold fineKernel
  simp only [hKs _ _ ht, tsum_zero]

lemma sampledKernel_eq_zero {K : ℝ → ℝ → ℝ} {A : ℝ} {M n : ℕ}
    (hKs : ∀ s y, A < |s| → K s y = 0)
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0)
    (hn : 0 < n) {t : ℝ} (ht : A+M < |t|) : sampledKernel K n t = 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold sampledKernel
  suffices he : ∀ j : ℤ, K (j/(n:ℝ)) ((n:ℝ)*t-j) = 0 by simp only [he, tsum_zero]
  intro j
  by_cases hs : A < |(j:ℝ)/(n:ℝ)|
  · exact hKs _ _ hs
  apply hKy
  by_contra hh
  have hj : |(n:ℝ)*t-j| ≤ M := not_lt.mp hh
  have ht' : |t| ≤ |(j:ℝ)/(n:ℝ)|+|(n:ℝ)*t-j|/(n:ℝ) := by
    calc
      _ = |(j:ℝ)/(n:ℝ)+((n:ℝ)*t-j)/(n:ℝ)| := by congr 1; field_simp; ring
      _ ≤ _ := by simpa only [abs_div,abs_of_pos hn'] using abs_add_le ((j:ℝ)/(n:ℝ)) (((n:ℝ)*t-j)/(n:ℝ))
  have hdiv : |(n:ℝ)*t-j|/(n:ℝ) ≤ (M:ℝ) := by
    apply (div_le_iff₀ hn').mpr
    exact hj.trans (by nlinarith)
  linarith [not_lt.mp hs]

/-- Strong L¹ replacement of the slow variable, rather than weak convergence. -/
lemma sampledKernel_integral_error {K : ℝ → ℝ → ℝ} {C : ℝ≥0} {A : ℝ} {M n : ℕ}
    (hA : 0 ≤ A) (hK : ∀ y, LipschitzWith C (fun s => K s y))
    (hKs : ∀ s y, A < |s| → K s y = 0)
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0)
    (hn : 0 < n)
    (hi : Integrable (fun t => |sampledKernel K n t-fineKernel K n t|)) :
    (∫ t, |sampledKernel K n t-fineKernel K n t|) ≤
      (2*(A+M))*((2*(M:ℝ)+3)*C*M/n) := by
  let B := A+M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : Function.support (fun t => |sampledKernel K n t-fineKernel K n t|) ⊆ Icc (-B) B := by
    intro t ht
    by_contra hh
    have hab : B < |t| := lt_of_not_ge (by simpa only [abs_le,mem_Icc,not_and_or] using hh)
    have htA : A < |t| := lt_of_le_of_lt (by dsimp [B]; exact le_add_of_nonneg_right (Nat.cast_nonneg M)) hab
    exact ht (by dsimp only; rw [sampledKernel_eq_zero hKs hKy hn hab, fineKernel_eq_zero hKs htA, sub_self,abs_zero])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-B) B)
    (f := fun t => |sampledKernel K n t-fineKernel K n t|) (fun x hx => by
      by_contra he
      exact hx (hs he))]
  calc
    _ ≤ ∫ _ in Icc (-B) B, (2*(M:ℝ)+3)*C*M/n :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
        (fun t _ => sampledKernel_error hK hKy hn t)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -B ≤ B)]
      simp only [smul_eq_mul]
      dsimp [B]
      ring

lemma continuous_sampledKernel {K : ℝ → ℝ → ℝ} {A : ℝ} {n : ℕ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hKs : ∀ s y, A < |s| → K s y = 0) (hn : 0 < n) :
    Continuous (sampledKernel K n) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨B, hB⟩ := exists_nat_gt ((n:ℝ)*A)
  let S := samplingWindow 0 B
  have he (t : ℝ) : sampledKernel K n t = ∑ j ∈ S, K (j/(n:ℝ)) ((n:ℝ)*t-j) := by
    apply tsum_eq_sum
    intro j hj
    apply hKs
    by_contra hh
    have hj' : |(j:ℝ)| < B := by
      have : |(j:ℝ)|/(n:ℝ) ≤ A := by simpa only [abs_div, abs_of_pos hn'] using not_lt.mp hh
      have := (div_le_iff₀ hn').mp this
      nlinarith
    exact hj (mem_samplingWindow (by simpa only [zero_sub,abs_neg] using hj'.le))
  rw [show sampledKernel K n = fun t => ∑ j ∈ S, K (j/(n:ℝ)) ((n:ℝ)*t-j) from funext he]
  apply continuous_finsetSum
  intro j _
  exact hK.comp (show Continuous (fun t : ℝ => ((j:ℝ)/(n:ℝ), (n:ℝ)*t-j)) by fun_prop)

lemma continuous_fineKernel {K : ℝ → ℝ → ℝ} {A : ℝ} {M n : ℕ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hKs : ∀ s y, A < |s| → K s y = 0)
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0) : Continuous (fineKernel K n) := by
  classical
  obtain ⟨B,hB⟩ := exists_nat_gt ((n:ℝ)*A+M)
  let S := samplingWindow 0 B
  have he (t : ℝ) : fineKernel K n t = ∑ j ∈ S, K t ((n:ℝ)*t-j) := by
    apply tsum_eq_sum
    intro j hj
    by_cases hs : A < |t|
    · exact hKs _ _ hs
    apply hKy
    by_contra hh
    have hj' : |(j:ℝ)| < B := by
      have hab : |(j:ℝ)| ≤ (n:ℝ)*|t|+|(n:ℝ)*t-j| := by
        calc
          _ = |(n:ℝ)*t-((n:ℝ)*t-j)| := by ring_nf
          _ ≤ |(n:ℝ)*t|+|(n:ℝ)*t-j| := abs_sub _ _
          _ = _ := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have := mul_le_mul_of_nonneg_left (not_lt.mp hs) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      linarith [not_lt.mp hh]
    exact hj (mem_samplingWindow (by simpa only [zero_sub,abs_neg] using hj'.le))
  rw [show fineKernel K n = fun t => ∑ j ∈ S, K t ((n:ℝ)*t-j) from funext he]
  apply continuous_finsetSum
  intro j _
  exact hK.comp (show Continuous (fun t : ℝ => (t, (n:ℝ)*t-j)) by fun_prop)

lemma integrable_sampledKernel_error {K : ℝ → ℝ → ℝ} {A : ℝ} {M n : ℕ}
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hKs : ∀ s y, A < |s| → K s y = 0)
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0) (hn : 0 < n) :
    Integrable (fun t => |sampledKernel K n t-fineKernel K n t|) := by
  apply ((continuous_sampledKernel hK hKs hn).sub (continuous_fineKernel hK hKs hKy)).abs.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Icc (-(A+M)) (A+M)) isCompact_Icc
  intro t ht
  have hab : A+M < |t| := lt_of_not_ge (by simpa only [abs_le, mem_Icc,not_and_or] using ht)
  have htA : A < |t| := lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg M)) hab
  change |sampledKernel K n t-fineKernel K n t| = 0
  rw [sampledKernel_eq_zero hKs hKy hn hab, fineKernel_eq_zero hKs htA,sub_self,abs_zero]

lemma tendsto_sampledKernel_error {K : ℝ → ℝ → ℝ} {C : ℝ≥0} {A : ℝ} {M : ℕ}
    (hA : 0 ≤ A) (hK : ∀ y, LipschitzWith C (fun s => K s y))
    (hCont : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hKs : ∀ s y, A < |s| → K s y = 0)
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0) :
    Tendsto (fun n : ℕ => ∫ t, |sampledKernel K n t-fineKernel K n t|) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _)))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact sampledKernel_integral_error hA hK hKs hKy hn (integrable_sampledKernel_error hCont hKs hKy hn)
  · simpa only [mul_zero] using (tendsto_const_nhds.mul
      (tendsto_const_div_atTop_nhds_zero_nat ((2*(M:ℝ)+3)*C*M)))

end ThreeTorus

namespace ThreeTorus

/-- Exact progression j=h+kP; no divisibility restriction on the passage integer. -/
public def sampledResidueKernel (K : ℝ → ℝ → ℝ) (P : ℕ) (h : ℤ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℤ, K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P)

public def fineResidueKernel (K : ℝ → ℝ → ℝ) (P : ℕ) (h : ℤ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℤ, K t ((n:ℝ)*t-h-k*P)

lemma residue_window_mem {P M n : ℕ} {h k : ℤ} {t : ℝ}
    (hP : 0 < P) (hy : |(n:ℝ)*t-h-k*P| ≤ M) :
    k ∈ samplingWindow (((n:ℝ)*t-h)/P) M := by
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  apply mem_samplingWindow
  rw [show ((n:ℝ)*t-h)/P-k = ((n:ℝ)*t-h-k*P)/P by field_simp,
    abs_div,abs_of_pos hP']
  apply (div_le_iff₀ hP').mpr
  exact hy.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) M])

lemma sampledResidueKernel_error {K : ℝ → ℝ → ℝ} {C : ℝ≥0} {P M n : ℕ} {h : ℤ}
    (hK : ∀ y, LipschitzWith C (fun s => K s y))
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0)
    (hP : 0 < P) (hn : 0 < n) (t : ℝ) :
    |sampledResidueKernel K P h n t-fineResidueKernel K P h n t| ≤
      (2*(M:ℝ)+3)*C*M/n := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let S := samplingWindow (((n:ℝ)*t-h)/P) M
  have hc (k : ℤ) (hk : k ∉ S) : (M:ℝ) < |(n:ℝ)*t-h-k*P| := by
    by_contra hh
    exact hk (residue_window_mem hP (not_lt.mp hh))
  have hs : sampledResidueKernel K P h n t =
      ∑ k ∈ S, K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) :=
    tsum_eq_sum (fun k hk => hKy _ _ (hc k hk))
  have hf : fineResidueKernel K P h n t =
      ∑ k ∈ S, K t ((n:ℝ)*t-h-k*P) :=
    tsum_eq_sum (fun k hk => hKy _ _ (hc k hk))
  rw [hs,hf,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ S, |K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P)-
      K t ((n:ℝ)*t-h-k*P)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ S, (C:ℝ)*M/n := by
      apply Finset.sum_le_sum
      intro k _hk
      by_cases hk : |(n:ℝ)*t-h-k*P| ≤ M
      · have hd : |((h:ℝ)+(k:ℝ)*P)/(n:ℝ)-t| ≤ (M:ℝ)/n := by
          rw [show ((h:ℝ)+(k:ℝ)*P)/(n:ℝ)-t = -((n:ℝ)*t-h-k*P)/n by field_simp; ring,
            abs_div,abs_neg,abs_of_pos hn']
          exact div_le_div_of_nonneg_right hk hn'.le
        calc
          _ ≤ (C:ℝ)*|((h:ℝ)+(k:ℝ)*P)/n-t| := by
            simpa only [Real.dist_eq] using (hK ((n:ℝ)*t-h-k*P)).dist_le_mul (((h:ℝ)+(k:ℝ)*P)/n) t
          _ ≤ (C:ℝ)*((M:ℝ)/n) := mul_le_mul_of_nonneg_left hd C.coe_nonneg
          _ = _ := by ring
      · rw [hKy _ _ (lt_of_not_ge hk),hKy _ _ (lt_of_not_ge hk),sub_self,abs_zero]
        positivity
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,samplingWindow_card]; push_cast; ring

lemma fineResidueKernel_eq_zero {K : ℝ → ℝ → ℝ} {A t : ℝ}
    (hKs : ∀ s y, A < |s| → K s y = 0) (ht : A < |t|) (P n : ℕ) (h : ℤ) :
    fineResidueKernel K P h n t = 0 := by
  unfold fineResidueKernel
  simp only [hKs _ _ ht,tsum_zero]

lemma sampledResidueKernel_eq_zero {K : ℝ → ℝ → ℝ} {A t : ℝ} {M n : ℕ}
    (hKs : ∀ s y, A < |s| → K s y = 0)
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0)
    (hn : 0 < n) (ht : A+M < |t|) (P : ℕ) (h : ℤ) :
    sampledResidueKernel K P h n t = 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold sampledResidueKernel
  suffices he : ∀ k : ℤ, K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) = 0 by
    simp only [he,tsum_zero]
  intro k
  by_cases hs : A < |((h:ℝ)+(k:ℝ)*P)/(n:ℝ)|
  · exact hKs _ _ hs
  apply hKy
  by_contra hh
  have hk : |(n:ℝ)*t-h-k*P| ≤ M := not_lt.mp hh
  have ht' : |t| ≤ |((h:ℝ)+(k:ℝ)*P)/(n:ℝ)|+|(n:ℝ)*t-h-k*P|/(n:ℝ) := by
    calc
      _ = |((h:ℝ)+(k:ℝ)*P)/(n:ℝ)+((n:ℝ)*t-h-k*P)/(n:ℝ)| := by congr 1; field_simp; ring
      _ ≤ _ := by simpa only [abs_div,abs_of_pos hn'] using
        abs_add_le (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) (((n:ℝ)*t-h-k*P)/(n:ℝ))
  have hdiv : |(n:ℝ)*t-h-k*P|/(n:ℝ) ≤ (M:ℝ) := by
    apply (div_le_iff₀ hn').mpr
    exact hk.trans (by nlinarith)
  linarith [not_lt.mp hs]

end ThreeTorus

namespace ThreeTorus

private lemma residue_abs_bound {P : ℕ} (hP : 0 < P) (h k : ℤ) :
    |(k:ℝ)| ≤ |(h:ℝ)+k*P|+|(h:ℝ)| := by
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  calc
    _ ≤ |(k:ℝ)| * P := by nlinarith [abs_nonneg (k:ℝ)]
    _ = |(h:ℝ)+k*P-h| := by rw [show (h:ℝ)+k*P-h = k*P by ring,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ P from Nat.cast_nonneg P)]
    _ ≤ _ := abs_sub _ _

lemma continuous_sampledResidueKernel {K : ℝ → ℝ → ℝ} {A : ℝ} {n P : ℕ} (h : ℤ)
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hKs : ∀ s y, A < |s| → K s y = 0) (hn : 0 < n) (hP : 0 < P) :
    Continuous (sampledResidueKernel K P h n) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨B,hB⟩ := exists_nat_gt ((n:ℝ)*A+|(h:ℝ)|)
  let S := samplingWindow 0 B
  have he (t : ℝ) : sampledResidueKernel K P h n t =
      ∑ k ∈ S, K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) := by
    apply tsum_eq_sum
    intro k hk
    apply hKs
    by_contra hh
    have ha : |(h:ℝ)+k*P| ≤ (n:ℝ)*A := by
      have hh' : |(h:ℝ)+k*P|/(n:ℝ) ≤ A := by simpa only [abs_div,abs_of_pos hn'] using not_lt.mp hh
      have := (div_le_iff₀ hn').mp hh'
      nlinarith
    have hk' : |(k:ℝ)| < B := lt_of_le_of_lt (residue_abs_bound hP h k) (by linarith)
    exact hk (mem_samplingWindow (by simpa only [zero_sub,abs_neg] using hk'.le))
  rw [show sampledResidueKernel K P h n = fun t =>
      ∑ k ∈ S, K (((h:ℝ)+(k:ℝ)*P)/(n:ℝ)) ((n:ℝ)*t-h-k*P) from funext he]
  apply continuous_finsetSum
  intro k _
  exact hK.comp (show Continuous (fun t : ℝ => (((h:ℝ)+(k:ℝ)*P)/(n:ℝ), (n:ℝ)*t-h-k*P)) by fun_prop)

lemma continuous_fineResidueKernel {K : ℝ → ℝ → ℝ} {A : ℝ} {M n P : ℕ} (h : ℤ)
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hKs : ∀ s y, A < |s| → K s y = 0)
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0) (hP : 0 < P) :
    Continuous (fineResidueKernel K P h n) := by
  classical
  obtain ⟨B,hB⟩ := exists_nat_gt ((n:ℝ)*A+M+|(h:ℝ)|)
  let S := samplingWindow 0 B
  have he (t : ℝ) : fineResidueKernel K P h n t =
      ∑ k ∈ S, K t ((n:ℝ)*t-h-k*P) := by
    apply tsum_eq_sum
    intro k hk
    by_cases hs : A < |t|
    · exact hKs _ _ hs
    apply hKy
    by_contra hh
    have ha : |(h:ℝ)+k*P| ≤ (n:ℝ)*A+M := by
      calc
        _ = |(n:ℝ)*t-((n:ℝ)*t-h-k*P)| := by congr 1; ring
        _ ≤ |(n:ℝ)*t|+|(n:ℝ)*t-h-k*P| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
          exact add_le_add (mul_le_mul_of_nonneg_left (not_lt.mp hs) (Nat.cast_nonneg n)) (not_lt.mp hh)
    have hk' : |(k:ℝ)| < B := lt_of_le_of_lt (residue_abs_bound hP h k) (by linarith)
    exact hk (mem_samplingWindow (by simpa only [zero_sub,abs_neg] using hk'.le))
  rw [show fineResidueKernel K P h n = fun t => ∑ k ∈ S, K t ((n:ℝ)*t-h-k*P) from funext he]
  apply continuous_finsetSum
  intro k _
  exact hK.comp (show Continuous (fun t : ℝ => (t, (n:ℝ)*t-h-k*P)) by fun_prop)

lemma integrable_sampledResidueKernel_error {K : ℝ → ℝ → ℝ} {A : ℝ} {M n P : ℕ} (h : ℤ)
    (hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hKs : ∀ s y, A < |s| → K s y = 0)
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0) (hn : 0 < n) (hP : 0 < P) :
    Integrable (fun t => |sampledResidueKernel K P h n t-fineResidueKernel K P h n t|) := by
  apply ((continuous_sampledResidueKernel h hK hKs hn hP).sub
    (continuous_fineResidueKernel h hK hKs hKy hP)).abs.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Icc (-(A+M)) (A+M)) isCompact_Icc
  intro t ht
  have hab : A+M < |t| := lt_of_not_ge (by simpa only [abs_le,mem_Icc,not_and_or] using ht)
  have htA : A < |t| := lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg M)) hab
  change |sampledResidueKernel K P h n t-fineResidueKernel K P h n t| = 0
  rw [sampledResidueKernel_eq_zero hKs hKy hn hab, fineResidueKernel_eq_zero hKs htA,sub_self,abs_zero]

lemma sampledResidueKernel_integral_error {K : ℝ → ℝ → ℝ} {C : ℝ≥0} {A : ℝ} {M n P : ℕ} (h : ℤ)
    (hA : 0 ≤ A) (hK : ∀ y, LipschitzWith C (fun s => K s y))
    (hCont : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hKs : ∀ s y, A < |s| → K s y = 0)
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0)
    (hn : 0 < n) (hP : 0 < P) :
    (∫ t, |sampledResidueKernel K P h n t-fineResidueKernel K P h n t|) ≤
      (2*(A+M))*((2*(M:ℝ)+3)*C*M/n) := by
  let B := A+M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hi := integrable_sampledResidueKernel_error h hCont hKs hKy hn hP
  have hs : Function.support (fun t => |sampledResidueKernel K P h n t-fineResidueKernel K P h n t|) ⊆ Icc (-B) B := by
    intro t ht
    by_contra hh
    have hab : B < |t| := lt_of_not_ge (by simpa only [abs_le,mem_Icc,not_and_or] using hh)
    have htA : A < |t| := lt_of_le_of_lt (by dsimp [B]; exact le_add_of_nonneg_right (Nat.cast_nonneg M)) hab
    exact ht (by dsimp only; rw [sampledResidueKernel_eq_zero hKs hKy hn hab,
      fineResidueKernel_eq_zero hKs htA,sub_self,abs_zero])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-B) B)
    (f := fun t => |sampledResidueKernel K P h n t-fineResidueKernel K P h n t|) (fun x hx => by
      by_contra he
      exact hx (hs he))]
  calc
    _ ≤ ∫ _ in Icc (-B) B, (2*(M:ℝ)+3)*C*M/n :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
        (fun t _ => sampledResidueKernel_error hK hKy hP hn t)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -B ≤ B)]
      simp only [smul_eq_mul]
      dsimp [B]
      ring

lemma tendsto_sampledResidueKernel_error {K : ℝ → ℝ → ℝ} {C : ℝ≥0} {A : ℝ} {M P : ℕ} (h : ℤ)
    (hA : 0 ≤ A) (hK : ∀ y, LipschitzWith C (fun s => K s y))
    (hCont : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hKs : ∀ s y, A < |s| → K s y = 0)
    (hKy : ∀ s y, (M:ℝ) < |y| → K s y = 0) (hP : 0 < P) :
    Tendsto (fun n : ℕ => ∫ t, |sampledResidueKernel K P h n t-fineResidueKernel K P h n t|) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _)))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact sampledResidueKernel_integral_error h hA hK hCont hKs hKy hn hP
  · simpa only [mul_zero] using (tendsto_const_nhds.mul
      (tendsto_const_div_atTop_nhds_zero_nat ((2*(M:ℝ)+3)*C*M)))

end ThreeTorus

namespace ThreeTorus

/-- Fine-density freezing for the actual neutral affine jitter kernel. All
regularity hypotheses are derived from the smooth compact old coefficient. -/
lemma affineKernel_fine_density {F : ℝ × ℝ → ℝ} {L β A D ε : ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hL : 0 < L) (hA : 0 ≤ A) (hD : 0 ≤ D) (hε : 0 < ε)
    (hz : ∀ s a, |s| < ε → F (s,a) = 0)
    (hFs : ∀ s a, A < |s| → F (s,a) = 0)
    (hFa : ∀ s a, D < |a| → F (s,a) = 0)
    {P : ℕ} (hP : 0 < P) (h : ℤ) :
    Tendsto (fun n : ℕ => ∫ t,
      |sampledResidueKernel (affineKernel F L β) P h n t -
        fineResidueKernel (affineKernel F L β) P h n t|) atTop (𝓝 0) := by
  have hSm := affineKernel_smooth (L := L) (β := β) hF hε hz
  have hCp := affineKernel_hasCompactSupport (β := β) hL hA hD hFs hFa
  obtain ⟨C,hC⟩ := compact_smooth_kernel_lipschitz hSm hCp
  obtain ⟨M,hM⟩ := exists_nat_ge (A*(L*D+|β|))
  apply tendsto_sampledResidueKernel_error h hA hC hSm.continuous
    (fun s y hs => affineKernel_eq_zero_s hFs hs) (M := M) _ hP
  intro s y hy
  exact affineKernel_eq_zero_y hL hA hD hFs hFa (lt_of_le_of_lt hM hy)

/-- The transmitting kernel when the old coefficient modulus is independent
of the spare coordinate and its jitter law has density rho. -/
public def signalKernel (W ρ : ℝ → ℝ) (s y : ℝ) : ℝ := W s / |s| * ρ (y/s)

lemma signalKernel_as_affine (W ρ : ℝ → ℝ) :
    signalKernel W ρ = affineKernel (fun p => W p.1*ρ p.2) 1 0 := by
  funext s y
  simp only [signalKernel,affineKernel,mul_one,sub_zero,div_one]
  ring

lemma signalKernel_fine_density {W ρ : ℝ → ℝ} {A D ε : ℝ}
    (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hε : 0 < ε)
    (hz : ∀ s, |s| < ε → W s = 0)
    (hWs : ∀ s, A < |s| → W s = 0)
    (hρs : ∀ a, D < |a| → ρ a = 0)
    {P : ℕ} (hP : 0 < P) (h : ℤ) :
    Tendsto (fun n : ℕ => ∫ t,
      |sampledResidueKernel (signalKernel W ρ) P h n t -
        fineResidueKernel (signalKernel W ρ) P h n t|) atTop (𝓝 0) := by
  rw [signalKernel_as_affine]
  exact affineKernel_fine_density
    ((hW.comp contDiff_fst).mul (hρ.comp contDiff_snd)) (by norm_num) hA hD hε
    (fun s a hs => by change W s*ρ a = 0; rw [hz s hs,zero_mul])
    (fun s a hs => by change W s*ρ a = 0; rw [hWs s hs,zero_mul])
    (fun s a ha => by change W s*ρ a = 0; rw [hρs a ha,mul_zero]) hP h

/-- General smooth jitter kernel. The source's old-frequency variable is the
second coordinate of F; the first is the new slow-coordinate good arc. -/
public def passageBranchKernel (I : Set ℝ) (J : ℝ → ℝ) (F : ℝ × ℝ → ℝ) : ℝ → ℝ → ℝ :=
  affineKernel (fun p => branchKernel I J F (p.2,p.1)) 1 0

lemma passageBranchKernel_formula (I : Set ℝ) (J : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (s y : ℝ) :
    passageBranchKernel I J F s y = |s|⁻¹*branchKernel I J F (y/s,s) := by
  simp [passageBranchKernel,affineKernel]

/-- Fine temporal sampling on any smooth monotone good arc, both signs,
all residue classes and all positive passage integers; no divisibility pin. -/
lemma passageBranchKernel_fine_density {J : ℝ → ℝ} {I : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ I ×ˢ univ) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ a s, |s| < ε → F (a,s) = 0) {P : ℕ} (hP : 0 < P) (h : ℤ) :
    Tendsto (fun n : ℕ => ∫ t,
      |sampledResidueKernel (passageBranchKernel I J F) P h n t-
        fineResidueKernel (passageBranchKernel I J F) P h n t|) atTop (𝓝 0) := by
  have hSm := branchKernel_smooth hJ hIo hinj hd hF hc hs
  obtain ⟨D,A,hD,hA,hx,ha⟩ := branchKernel_bounds (I := I) hJ.continuous hc
  apply affineKernel_fine_density (hSm.comp (contDiff_snd.prodMk contDiff_fst)) (by norm_num) hA hD hε _
    (fun s a hs => ha a s hs) (fun s a hs => hx a s hs) hP h
  intro s a hs
  change branchKernel I J F (a,s) = 0
  simp [branchKernel,hz _ _ hs]

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Function Filter
open scoped Topology

/-- The exact sampled leading density is the good-arc Jacobian kernel.
This identifies the coefficient-level approximation with the fine-density
calculation; it is an equality, not a new spectral hypothesis. -/
lemma unfoldedModeDensity_stationary (I : Set ℝ) (J : ℝ → ℝ)
    (F : ℝ × ℝ → ℝ) {n : ℝ} (hn : n ≠ 0) (j t : ℝ) :
    unfoldedModeDensity I J (invFunOn J I) (deriv J)
      (fun a => n⁻¹*F (a,j/n)) n j t =
      passageBranchKernel I J F (j/n) (n*t-j) := by
  classical
  rw [passageBranchKernel_formula]
  unfold unfoldedModeDensity scaledBranchKernel branchDensity branchKernel
  by_cases hy : (n*t-j)/(j/n) ∈ J '' I
  · simp only [hy, if_pos, indicator_of_mem, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · simp [hy]

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Function Filter
open scoped Topology

lemma finite_unfolded_index_error {ι : Type*} {I : Set ℝ} {J₀ g D : ℝ → ℝ}
    {J : UnitAddCircle → ℝ} {o n : ℝ} (hn : 0 < n)
    (S : Finset ι) (index : ι → ℤ) (hS : ∀ i ∈ S, index i ≠ 0)
    {q w : ι → UnitAddCircle → ℝ} {q₀ w₀ : ι → ℝ → ℝ}
    (hq : ∀ i ∈ S, Integrable (q i) AddCircle.haarAddCircle)
    (hw : ∀ i ∈ S, Integrable (w i) AddCircle.haarAddCircle)
    (hq₀ : ∀ i ∈ S, ∀ x ∈ Ioc o (o+1), q i (x : UnitAddCircle) = q₀ i x)
    (hw₀ : ∀ i ∈ S, ∀ x ∈ Ioc o (o+1), w i (x : UnitAddCircle) = w₀ i x)
    (hqs : ∀ i ∈ S, Function.support (q₀ i) ⊆ Ioc o (o+1) ∩ I)
    (hws : ∀ i ∈ S, Function.support (w₀ i) ⊆ Ioc o (o+1) ∩ I)
    (hj : Measurable J) (hj₀ : Measurable J₀)
    (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hI : MeasurableSet I) (himage : MeasurableSet (J₀ '' I))
    (hJ : ∀ x ∈ I, HasDerivWithinAt J₀ (D x) I x) (hinj : InjOn J₀ I)
    (hg : ∀ x ∈ I, g (J₀ x) = x) (hD : ∀ x ∈ I, D x ≠ 0) :
    (∫ t, |(∑ i ∈ S, unfoldedModeDensity I J₀ g D (q₀ i) n (index i) t)-
      (∑ i ∈ S, unfoldedModeDensity I J₀ g D (w₀ i) n (index i) t)|) ≤
       ∑ i ∈ S, ∫ a, |q i a-w i a| ∂AddCircle.haarAddCircle := by
  have hqI (i : ι) (his : i ∈ S) : Integrable (q₀ i) := by
    rw [← circleDensityLift_eq (hq₀ i his) ((hqs i his).trans inter_subset_left)]
    exact integrable_circleDensityLift (hq i his) o
  have hwI (i : ι) (his : i ∈ S) : Integrable (w₀ i) := by
    rw [← circleDensityLift_eq (hw₀ i his) ((hws i his).trans inter_subset_left)]
    exact integrable_circleDensityLift (hw i his) o
  have hjn (i : ι) (his : i ∈ S) : (index i:ℝ) ≠ 0 := by exact_mod_cast hS i his
  apply finite_density_sum_error
    (g := fun i => unfoldedModeDensity I J₀ g D (q₀ i) n (index i))
    (h := fun i => unfoldedModeDensity I J₀ g D (w₀ i) n (index i)) S hq hw
    (fun i hi => integrable_unfoldedModeDensity hI himage hJ hinj hg hD (hqI i hi) hn (hjn i hi))
    (fun i hi => integrable_unfoldedModeDensity hI himage hJ hinj hg hD (hwI i hi) hn (hjn i hi))
    (T := fun i a => ((index i:ℝ)+((index i:ℝ)/n)*J a)/n)
  · intro i _hi
    fun_prop
  · intro i his
    exact unfoldedModeDensity_pushforward (hq i his) (hq₀ i his)
      ((hqs i his).trans inter_subset_left) ((hqs i his).trans inter_subset_right)
      hj hj₀ hJe hI himage hJ hinj hg hD hn (hjn i his)
  · intro i his
    exact unfoldedModeDensity_pushforward (hw i his) (hw₀ i his)
      ((hws i his).trans inter_subset_left) ((hws i his).trans inter_subset_right)
      hj hj₀ hJe hI himage hJ hinj hg hD hn (hjn i his)

lemma leading_unfolded_residue_eq_sampled
    (I : Set ℝ) (J : ℝ → ℝ) (F : ℝ × ℝ → ℝ)
    {n : ℕ} (hn : 0 < n) (P : ℕ) (h : ℤ) (S : Finset ℤ)
    (hS : ∀ k ∉ S, ∀ a, F (a,((h+k*(P:ℤ):ℤ):ℝ)/n) = 0) (t : ℝ) :
    (∑ k ∈ S, unfoldedModeDensity I J (invFunOn J I) (deriv J)
      (fun a => (n:ℝ)⁻¹*F (a,((h+k*(P:ℤ):ℤ):ℝ)/n)) n ((h+k*(P:ℤ):ℤ):ℝ) t) =
      sampledResidueKernel (passageBranchKernel I J F) P h n t := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [unfoldedModeDensity_stationary I J F hn']
  unfold sampledResidueKernel
  have he (k : ℤ) : (n:ℝ)*t-((h+k*(P:ℤ):ℤ):ℝ) = (n:ℝ)*t-h-k*P := by push_cast; ring
  simp_rw [he,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  symm
  apply tsum_eq_sum
  intro k hk
  rw [passageBranchKernel_formula]
  have hz (a : ℝ) : F (a,((h:ℝ)+k*P)/n) = 0 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using hS k hk a
  simp [branchKernel,hz]

lemma integral_abs_triangle {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} (hfg : Integrable (fun x => |f x-g x|) μ)
    (hgh : Integrable (fun x => |g x-h x|) μ) :
    (∫ x, |f x-h x| ∂μ) ≤ (∫ x, |f x-g x| ∂μ)+(∫ x, |g x-h x| ∂μ) := by
  calc
    _ ≤ ∫ x, |f x-g x|+|g x-h x| ∂μ := integral_mono_of_nonneg
      (Eventually.of_forall (fun _ => abs_nonneg _)) (hfg.add hgh)
      (Eventually.of_forall (fun x => by
        calc
          |f x-h x| = |(f x-g x)+(g x-h x)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _))
    _ = _ := integral_add hfg hgh

lemma passageBranchKernel_integrable_error {J : ℝ → ℝ} {I : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ I ×ˢ univ) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ a s, |s| < ε → F (a,s) = 0) {P n : ℕ} (hP : 0 < P)
    (hn : 0 < n) (h : ℤ) :
    Integrable (fun t =>
      |sampledResidueKernel (passageBranchKernel I J F) P h n t-
        fineResidueKernel (passageBranchKernel I J F) P h n t|) := by
  have hSm := branchKernel_smooth hJ hIo hinj hd hF hc hs
  obtain ⟨D,A,hD,hA,hx,ha⟩ := branchKernel_bounds (I := I) hJ.continuous hc
  have hsmooth := affineKernel_smooth (L := (1:ℝ)) (β := (0:ℝ))
    (hSm.comp (contDiff_snd.prodMk contDiff_fst)) hε (show
      ∀ s a, |s| < ε → branchKernel I J F (a,s) = 0 from fun s a hh => by
        simp [branchKernel,hz _ _ hh])
  obtain ⟨M,hM⟩ := exists_nat_ge (A*((1:ℝ)*D+|(0:ℝ)|))
  apply integrable_sampledResidueKernel_error h hsmooth.continuous
    (fun s y hh => affineKernel_eq_zero_s (fun s a hh => ha a s hh) hh)
    (M := M) _ hn hP
  intro s y hy
  exact affineKernel_eq_zero_y (by norm_num) hA hD
    (fun s a hh => ha a s hh) (fun s a hh => hx a s hh) (lt_of_le_of_lt hM hy)

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Function Filter
open scoped Topology

lemma sum_residue_le_tsum {E : ℤ → ℝ} (hE : Summable E) (hE0 : ∀ j, 0 ≤ E j)
    {P : ℕ} (hP : 0 < P) (h : ℤ) (S : Finset ℤ) :
    (∑ k ∈ S, E (h+k*(P:ℤ))) ≤ ∑' j : ℤ, E j := by
  have hinj : Injective (fun k : ℤ => h+k*(P:ℤ)) := by
    intro k l he
    exact mul_right_cancel₀ (show (P:ℤ) ≠ 0 by exact_mod_cast hP.ne')
      (add_left_cancel he)
  rw [← Finset.sum_image (fun k _ l _ he => hinj he)]
  exact Summable.sum_le_tsum _ (fun j _ => hE0 j) hE

/-- Full finite retained residue density estimate, at the actual spectral
pushforwards. The right-hand side consists only of coefficient mass error and
the already proved explicit slow-variable freezing error. -/
lemma unfolded_residue_density_error
    {I : Set ℝ} {J₀ : ℝ → ℝ} {J : UnitAddCircle → ℝ} {o : ℝ}
    {F : ℝ × ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀) (hIo : IsOpen I)
    (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ I ×ˢ univ) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ a s, |s| < ε → F (a,s) = 0)
    (hj : Measurable J) (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    {n P : ℕ} (hn : 0 < n) (hP : 0 < P) (h : ℤ) (S : Finset ℤ)
    (hSN : ∀ k ∈ S, h+k*(P:ℤ) ≠ 0)
    (hST : ∀ k ∉ S, ∀ a, F (a,((h+k*(P:ℤ):ℤ):ℝ)/n) = 0)
    {q w : ℤ → UnitAddCircle → ℝ} {q₀ : ℤ → ℝ → ℝ}
    (hq : ∀ k ∈ S, Integrable (q (h+k*(P:ℤ))) AddCircle.haarAddCircle)
    (hw : ∀ k ∈ S, Integrable (w (h+k*(P:ℤ))) AddCircle.haarAddCircle)
    (hq₀ : ∀ k ∈ S, ∀ x ∈ Ioc o (o+1), q (h+k*(P:ℤ)) (x : UnitAddCircle) = q₀ (h+k*(P:ℤ)) x)
    (hw₀ : ∀ k ∈ S, ∀ x ∈ Ioc o (o+1), w (h+k*(P:ℤ)) (x : UnitAddCircle) =
      (n:ℝ)⁻¹*F (x,((h+k*(P:ℤ):ℤ):ℝ)/n))
    (hqs : ∀ k ∈ S, support (q₀ (h+k*(P:ℤ))) ⊆ Ioc o (o+1) ∩ I)
    (hws : ∀ k ∈ S, support (fun a => (n:ℝ)⁻¹*F (a,((h+k*(P:ℤ):ℤ):ℝ)/n)) ⊆ Ioc o (o+1) ∩ I)
    {E : ℤ → ℝ} (hE : Summable E) (hE0 : ∀ j, 0 ≤ E j)
    (hEB : ∀ k ∈ S, (∫ a, |q (h+k*(P:ℤ)) a-w (h+k*(P:ℤ)) a|
      ∂AddCircle.haarAddCircle) ≤ E (h+k*(P:ℤ))) :
    (∫ t, |(∑ k ∈ S, unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
        (q₀ (h+k*(P:ℤ))) n ((h+k*(P:ℤ):ℤ):ℝ) t)-
      fineResidueKernel (passageBranchKernel I J₀ F) P h n t|) ≤
    (∑' j : ℤ, E j) +
      ∫ t, |sampledResidueKernel (passageBranchKernel I J₀ F) P h n t-
        fineResidueKernel (passageBranchKernel I J₀ F) P h n t| := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hJs (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt J₀ (deriv J₀ x) I x :=
    ((hJ.differentiable (by simp)) x).hasDerivAt.hasDerivWithinAt
  have hg (x : ℝ) (hx : x ∈ I) : invFunOn J₀ I (J₀ x) = x := hinj.leftInvOn_invFunOn hx
  have him : MeasurableSet (J₀ '' I) := (isOpen_image_of_deriv_ne_zero hJ hIo hd).measurableSet
  let index : ℤ → ℤ := fun k => h+k*(P:ℤ)
  let w₀ : ℤ → ℝ → ℝ := fun j a => (n:ℝ)⁻¹*F (a,(j:ℝ)/n)
  have hLead (t : ℝ) := leading_unfolded_residue_eq_sampled I J₀ F hn P h S hST t
  have he : (∫ t, |(∑ k ∈ S, unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
        (q₀ (index k)) n (index k) t)-
      sampledResidueKernel (passageBranchKernel I J₀ F) P h n t|) ≤
      ∑ k ∈ S, ∫ a, |q (index k) a-w (index k) a| ∂AddCircle.haarAddCircle := by
    simp_rw [← hLead]
    exact finite_unfolded_index_error hn' S index hSN hq hw hq₀ hw₀ hqs hws
      hj hJ.continuous.measurable hJe hIo.measurableSet him hJs hinj hg hd
  have hqI (k : ℤ) (hk : k ∈ S) : Integrable (q₀ (index k)) := by
    rw [← circleDensityLift_eq (hq₀ k hk) ((hqs k hk).trans inter_subset_left)]
    exact integrable_circleDensityLift (hq k hk) o
  have hwI (k : ℤ) (hk : k ∈ S) : Integrable (w₀ (index k)) := by
    dsimp only [w₀, index]
    rw [← circleDensityLift_eq (hw₀ k hk) ((hws k hk).trans inter_subset_left)]
    exact integrable_circleDensityLift (hw k hk) o
  have hfg : Integrable (fun t => |(∑ k ∈ S,
      unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀) (q₀ (index k)) n (index k) t)-
      sampledResidueKernel (passageBranchKernel I J₀ F) P h n t|) := by
    simp_rw [← hLead]
    apply Integrable.abs
    apply Integrable.sub
    · apply integrable_finsetSum
      intro k hk
      exact integrable_unfoldedModeDensity hIo.measurableSet him hJs hinj hg hd (hqI k hk) hn'
        (by exact_mod_cast hSN k hk)
    · apply integrable_finsetSum
      intro k hk
      exact integrable_unfoldedModeDensity hIo.measurableSet him hJs hinj hg hd (hwI k hk) hn'
        (by exact_mod_cast hSN k hk)
  have hsamp := passageBranchKernel_integrable_error hJ hIo hinj hd hF hc hs hε hz hP hn h
  apply (integral_abs_triangle hfg hsamp).trans
  apply add_le_add _ le_rfl
  apply he.trans
  calc
    _ ≤ ∑ k ∈ S, E (index k) := Finset.sum_le_sum hEB
    _ ≤ _ := sum_residue_le_tsum hE hE0 hP h S

end ThreeTorus

namespace ThreeTorus
open Function Set MeasureTheory Filter
open scoped Topology

lemma stationaryWeight_family_of_branch {Ω : Type*} {C I : Set ℝ}
    {J : ℝ → ℝ} {A : Ω → ℝ → ℂ}
    (hIC : I ⊆ C) (hi : InjOn J C) (hs : ∀ a, support (A a) ⊆ I) :
    (fun p : ℝ × Ω => stationaryWeight C J (A p.2) p.1) =
      branchFamily I J (fun p : ℝ × Ω => ‖A p.2 p.1‖^2) := by
  have he (C : Set ℝ) :
      (fun p : ℝ × Ω => stationaryWeight C J (A p.2) p.1) =
      branchFamily C J (fun p : ℝ × Ω => ‖A p.2 p.1‖^2) := by
    funext p
    simp only [stationaryWeight,branchDensity,branchFamily]
    split_ifs with h <;> simp [h]
  rw [he]
  apply branchFamily_congr_branch hIC hi
  intro p hp
  refine ⟨hs p.2 ?_,mem_univ _⟩
  intro hz
  apply hp
  simp [hz]

lemma stationaryWeight_signed_compact_continuous {J : ℝ → ℝ}
    {A : UnitAddCircle → ℝ → ℂ} {l u R : ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J)
    (hA : Continuous A.uncurry) (hs : ∀ a, support (A a) ⊆ Icc l u)
    (hR : 0 < R) (hi : InjOn J (Icc (l-R) (u+R)))
    (hd : ∀ x ∈ Ioo (l-R) (u+R), deriv J x ≠ 0) :
    Continuous (fun p : ℝ × UnitAddCircle => stationaryWeight (Icc (l-R) (u+R)) J (A p.2) p.1) ∧
    HasCompactSupport (fun p : ℝ × UnitAddCircle => stationaryWeight (Icc (l-R) (u+R)) J (A p.2) p.1) := by
  let F : ℝ × UnitAddCircle → ℝ := fun p => ‖A p.2 p.1‖^2
  have hF : Continuous F := (hA.comp (continuous_snd.prodMk continuous_fst)).norm.pow 2
  have hFs : support F ⊆ Icc l u ×ˢ (univ : Set UnitAddCircle) := by
    intro p hp
    refine ⟨hs p.2 ?_,mem_univ _⟩
    intro hz
    exact hp (by simp [F,show A p.2 p.1 = 0 from hz])
  have hFt : tsupport F ⊆ Icc l u ×ˢ (univ : Set UnitAddCircle) :=
    closure_minimal hFs (isClosed_Icc.prod isClosed_univ)
  have hc : HasCompactSupport F :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport F) hFt
  have hsub : Icc l u ⊆ Ioo (l-R) (u+R) := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [stationaryWeight_family_of_branch Ioo_subset_Icc_self hi (fun a => (hs a).trans hsub)]
  exact ⟨branchFamily_continuous hJ isOpen_Ioo (hi.mono Ioo_subset_Icc_self) hd hF hc
    (fun p hp => ⟨hsub (hFt hp).1,mem_univ _⟩),branchFamily_compact hJ.continuous hc⟩

/-- Smoothness of the actual old-frequency Jacobian, with a compactly
supported real lift of the old amplitude (including the new good-arc cutoff).
Both positive and negative angular indices are allowed by the injective branch. -/
lemma stationaryWeight_smooth_lift {C I : Set ℝ} {J : ℝ → ℝ} {B : ℝ × ℝ → ℂ}
    (hIC : I ⊆ C) (hi : InjOn J C)
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) (hc : HasCompactSupport B)
    (hs : tsupport B ⊆ I ×ˢ univ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => stationaryWeight C J (fun x => B (x,p.2)) p.1) ∧
    HasCompactSupport (fun p : ℝ × ℝ => stationaryWeight C J (fun x => B (x,p.2)) p.1) := by
  let F : ℝ × ℝ → ℝ := fun p => ‖B p‖^2
  have hFt : tsupport F ⊆ tsupport B := by
    apply closure_mono
    intro p hp hz
    exact hp (by simp [F,show B p = 0 from hz])
  have hFc : HasCompactSupport F := hc.of_isClosed_subset (isClosed_tsupport F) hFt
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := hB.norm_sq (𝕜 := ℂ)
  have hA (a : ℝ) : support (fun x => B (x,a)) ⊆ I := by
    intro x hx
    exact (hs (subset_tsupport B hx)).1
  have he := stationaryWeight_family_of_branch (A := fun a x => B (x,a)) hIC hi hA
  rw [he]
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (branchKernel I J F) ∧
    HasCompactSupport (branchKernel I J F)
  exact ⟨branchKernel_smooth hJ hIo (hi.mono hIC) hd hF hFc (hFt.trans hs),
    branchKernel_compact hJ.continuous hFc⟩

end ThreeTorus

namespace ThreeTorus
open Function Set MeasureTheory Filter
open scoped Topology

/-- A finite retained residue index set exists for every positive passage
integer. Its zero mode is excluded by the cutoff support, not by a limit. -/
lemma exists_retained_residue_indices {χ : ℝ → UnitAddCircle → ℝ}
    (hc : HasCompactSupport χ.uncurry) (hz : ∀ a, χ 0 a = 0)
    {n P : ℕ} (hn : 0 < n) (hP : 0 < P) (h : ℤ) :
    ∃ S : Finset ℤ, (∀ k ∈ S, h+k*(P:ℤ) ≠ 0) ∧
      ∀ k ∉ S, ∀ a, χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a = 0 := by
  classical
  obtain ⟨T,hT⟩ := compact_lattice_support hc hn 0
  have hinj : Injective (fun k : ℤ => h+k*(P:ℤ)) := by
    intro k l he
    exact mul_right_cancel₀ (show (P:ℤ) ≠ 0 by exact_mod_cast hP.ne') (add_left_cancel he)
  have hf := T.finite_toSet.preimage hinj.injOn
  refine ⟨hf.toFinset.filter (fun k => h+k*(P:ℤ) ≠ 0),?_,?_⟩
  · intro k hk
    exact (Finset.mem_filter.mp hk).2
  · intro k hk a
    by_cases hj : h+k*(P:ℤ) = 0
    · simp [hj,hz]
    · have hk' : h+k*(P:ℤ) ∉ T := by
        intro hkT
        exact hk (Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hkT,hj⟩)
      simpa using hT (h+k*(P:ℤ)) hk' a

/-- The exact circle weights of one retained passage mode. -/
public noncomputable def retainedCircleWeight (ψ : UnitAddCircle → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (c : ℕ → ℤ → UnitAddCircle → ℂ) (n : ℕ) (j : ℤ) (a : UnitAddCircle) : ℝ :=
  ψ a^2*χ ((j:ℝ)/n) a^2*‖c n j a‖^2

lemma retainedCircleWeight_integrable {ψ : UnitAddCircle → ℝ}
    {χ : ℝ → UnitAddCircle → ℝ} {c : ℕ → ℤ → UnitAddCircle → ℂ}
    (hψ : Continuous ψ) (hχ : Continuous χ.uncurry) (hc : ∀ n j, Continuous (c n j))
    (n : ℕ) (j : ℤ) :
    Integrable (retainedCircleWeight ψ χ c n j) AddCircle.haarAddCircle := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact ((hψ.pow 2).mul ((hχ.comp (continuous_const.prodMk continuous_id)).pow 2)).mul
    ((hc n j).norm.pow 2)

lemma retainedCircleWeight_error {ψ : UnitAddCircle → ℝ}
    {χ W : ℝ → UnitAddCircle → ℝ} {c : ℕ → ℤ → UnitAddCircle → ℂ}
    (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, W s a ≠ 0 → χ s a = 1)
    (hW : Continuous W.uncurry) (hc : ∀ n j, Continuous (c n j))
    (n : ℕ) (j : ℤ) :
    (∫ a, |retainedCircleWeight ψ χ c n j a-ψ a^2*((n:ℝ)⁻¹*W ((j:ℝ)/n) a)|
      ∂AddCircle.haarAddCircle) ≤
    ∫ a, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle := by
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => abs_nonneg _))
  · exact ((((hc n j).norm.pow 2).sub (continuous_const.mul
      (hW.comp (continuous_const.prodMk continuous_id)))).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · filter_upwards [] with a
    exact cutoff_mass_pointwise (sq_nonneg _) (hχ _ a)
      (fun hh => hχW _ a (fun hw => hh (by rw [hw,mul_zero]))) (hψ a)

end ThreeTorus

namespace ThreeTorus
open Function Set MeasureTheory Filter
open scoped Topology

/-- Full L1 unfolded fine-density convergence for actual retained mode weights.
The only asymptotic input is the summed Fourier coefficient mass theorem;
all pushforward identities, integrability, cutoffs and residue freezing are
proved here, for both signs and without any divisibility constraint on n. -/
lemma retained_unfolded_residue_error
    {I : Set ℝ} {J₀ : ℝ → ℝ} {J : UnitAddCircle → ℝ} {o : ℝ}
    {F : ℝ × ℝ → ℝ} {W χ : ℝ → UnitAddCircle → ℝ}
    {ψ : UnitAddCircle → ℝ} {c : ℕ → ℤ → UnitAddCircle → ℂ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀) (hIo : IsOpen I)
    (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hcF : HasCompactSupport F)
    (hsF : tsupport F ⊆ (Ioc o (o+1) ∩ I) ×ˢ univ)
    {ε : ℝ} (hε : 0 < ε) (hz : ∀ a s, |s| < ε → F (a,s) = 0)
    (hj : Measurable J) (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hW : Continuous W.uncurry) (hcW : HasCompactSupport W.uncurry)
    (hcc : ∀ n j, Continuous (c n j))
    (hcs : ∀ n, Summable (fun j => ∫ a, ‖c n j a‖^2 ∂AddCircle.haarAddCircle))
    (hψc : Continuous ψ) (hχc : Continuous χ.uncurry)
    (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, W s a ≠ 0 → χ s a = 1)
    (hψS : ∀ x ∈ Ioc o (o+1), ψ (x : UnitAddCircle) ≠ 0 → x ∈ I)
    (hFlift : ∀ x ∈ Ioc o (o+1), ∀ s,
      F (x,s) = ψ (x : UnitAddCircle)^2*W s (x : UnitAddCircle))
    {n P : ℕ} (hn : 0 < n) (hP : 0 < P) (h : ℤ) (S : Finset ℤ)
    (hSN : ∀ k ∈ S, h+k*(P:ℤ) ≠ 0)
    (hST : ∀ k ∉ S, ∀ a, χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a = 0) :
    (∫ t, |(∑ k ∈ S,
      unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
        (circleDensityLift o (retainedCircleWeight ψ χ c n (h+k*(P:ℤ))))
        n ((h+k*(P:ℤ):ℤ):ℝ) t)-
      fineResidueKernel (passageBranchKernel I J₀ F) P h n t|) ≤
    (∑' j : ℤ, ∫ a, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle) +
      ∫ t, |sampledResidueKernel (passageBranchKernel I J₀ F) P h n t-
        fineResidueKernel (passageBranchKernel I J₀ F) P h n t| := by
  have hsFI : tsupport F ⊆ I ×ˢ univ := fun p hp => ⟨(hsF hp).1.2,mem_univ _⟩
  let q : ℤ → UnitAddCircle → ℝ := retainedCircleWeight ψ χ c n
  let w : ℤ → UnitAddCircle → ℝ := fun j a => ψ a^2*((n:ℝ)⁻¹*W ((j:ℝ)/n) a)
  let E : ℤ → ℝ := fun j => ∫ a, |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|
    ∂AddCircle.haarAddCircle
  have hEi : Summable E := by
    simpa [E] using integrated_array_mass_error_summable hW hcW (hcc n) (hcs n) hn 0
  have hq (j : ℤ) : Integrable (q j) AddCircle.haarAddCircle :=
    retainedCircleWeight_integrable hψc hχc hcc n j
  have hw (j : ℤ) : Integrable (w j) AddCircle.haarAddCircle :=
    ((hψc.pow 2).mul (continuous_const.mul
      (hW.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hq₀ (j : ℤ) (x : ℝ) (hx : x ∈ Ioc o (o+1)) :
      q j (x : UnitAddCircle) = circleDensityLift o (q j) x := by
    simp only [circleDensityLift,indicator_of_mem hx]
  have hw₀ (j : ℤ) (x : ℝ) (hx : x ∈ Ioc o (o+1)) :
      w j (x : UnitAddCircle) = (n:ℝ)⁻¹*F (x,(j:ℝ)/n) := by
    rw [hFlift x hx]; dsimp [w]; ring
  have hqs (j : ℤ) : support (circleDensityLift o (q j)) ⊆ Ioc o (o+1) ∩ I := by
    intro x hx
    have hxI : x ∈ Ioc o (o+1) := by
      by_contra hh
      exact hx (by simp [circleDensityLift,hh])
    refine ⟨hxI,hψS x hxI ?_⟩
    intro hz
    exact hx (by simp [circleDensityLift,hxI,q,retainedCircleWeight,hz])
  have hws (j : ℤ) : support (fun a => (n:ℝ)⁻¹*F (a,(j:ℝ)/n)) ⊆ Ioc o (o+1) ∩ I := by
    intro a ha
    have hf : F (a,(j:ℝ)/n) ≠ 0 := fun hh => ha (by simp [hh])
    exact (hsF (subset_tsupport F hf)).1
  have hSTF (k : ℤ) (hk : k ∉ S) (a : ℝ) :
      F (a,((h+k*(P:ℤ):ℤ):ℝ)/n) = 0 := by
    by_contra hh
    have ha := (hsF (subset_tsupport F hh)).1.1
    rw [hFlift a ha] at hh
    have hw' : W (((h+k*(P:ℤ):ℤ):ℝ)/n) (a : UnitAddCircle) ≠ 0 :=
      fun hw' => hh (by rw [hw',mul_zero])
    have h1 := hχW _ _ hw'
    rw [hST k hk] at h1
    norm_num at h1
  exact unfolded_residue_density_error (o := o) (n := n) (q := q) (w := w)
    (q₀ := fun j => circleDensityLift o (q j)) (E := E)
    hJ hIo hinj hd hF hcF hsFI hε hz hj hJe hn hP h S
    (hSN) hSTF (fun k _ => hq _) (fun k _ => hw _) (fun k _ => hq₀ _)
    (fun k _ => hw₀ _) (fun k _ => hqs _) (fun k _ => hws _)
    hEi (fun j => integral_nonneg (fun a => abs_nonneg _))
    (fun k _ => retainedCircleWeight_error hψ hχ hχW hW hcc n _)

lemma retained_unfolded_residue_tendsto
    {I : Set ℝ} {J₀ : ℝ → ℝ} {J : UnitAddCircle → ℝ} {o : ℝ}
    {F : ℝ × ℝ → ℝ} {W χ : ℝ → UnitAddCircle → ℝ}
    {ψ : UnitAddCircle → ℝ} {c : ℕ → ℤ → UnitAddCircle → ℂ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀) (hIo : IsOpen I)
    (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hcF : HasCompactSupport F)
    (hsF : tsupport F ⊆ (Ioc o (o+1) ∩ I) ×ˢ univ)
    {ε : ℝ} (hε : 0 < ε) (hz : ∀ a s, |s| < ε → F (a,s) = 0)
    (hj : Measurable J) (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hW : Continuous W.uncurry) (hcW : HasCompactSupport W.uncurry)
    (hcc : ∀ n j, Continuous (c n j))
    (hcs : ∀ n, Summable (fun j => ∫ a, ‖c n j a‖^2 ∂AddCircle.haarAddCircle))
    (hmass : Tendsto (fun n : ℕ => ∑' j : ℤ, ∫ a,
      |‖c n j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a| ∂AddCircle.haarAddCircle) atTop (𝓝 0))
    (hψc : Continuous ψ) (hχc : Continuous χ.uncurry)
    (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, W s a ≠ 0 → χ s a = 1)
    (hψS : ∀ x ∈ Ioc o (o+1), ψ (x : UnitAddCircle) ≠ 0 → x ∈ I)
    (hFlift : ∀ x ∈ Ioc o (o+1), ∀ s,
      F (x,s) = ψ (x : UnitAddCircle)^2*W s (x : UnitAddCircle))
    {P : ℕ} (hP : 0 < P) (h : ℤ) (S : ℕ → Finset ℤ)
    (hSN : ∀ n, 0 < n → ∀ k ∈ S n, h+k*(P:ℤ) ≠ 0)
    (hST : ∀ n, 0 < n → ∀ k ∉ S n, ∀ a,
      χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a = 0) :
    Tendsto (fun n : ℕ => ∫ t, |(∑ k ∈ S n,
      unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
        (circleDensityLift o (retainedCircleWeight ψ χ c n (h+k*(P:ℤ))))
        n ((h+k*(P:ℤ):ℤ):ℝ) t)-
      fineResidueKernel (passageBranchKernel I J₀ F) P h n t|) atTop (𝓝 0) := by
  have hsFI : tsupport F ⊆ I ×ˢ univ := fun p hp => ⟨(hsF hp).1.2,mem_univ _⟩
  have hfreeze := passageBranchKernel_fine_density hJ hIo hinj hd hF hcF hsFI hε hz hP h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_add] using hmass.add hfreeze)
  · exact Eventually.of_forall (fun n => integral_nonneg (fun t => abs_nonneg _))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact retained_unfolded_residue_error hJ hIo hinj hd hF hcF hsF hε hz hj hJe hW hcW
    hcc hcs hψc hχc hψ hχ hχW hψS hFlift hn hP h (S n) (hSN n hn) (hST n hn)

end ThreeTorus

namespace ThreeTorus
open Function Set MeasureTheory Filter
open scoped Topology

lemma scaled_speed_good_branch {V : ℝ → ℝ} {m : ℤ} {l u R : ℝ}
    (hm : m ≠ 0) (hR : 0 < R)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hd : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x) :
    InjOn (fun x => (m:ℝ)*V x) (Icc (l-R) (u+R)) ∧
      ∀ x ∈ Ioo (l-R) (u+R), deriv (fun x => (m:ℝ)*V x) x ≠ 0 := by
  have hsub : Icc (l-R) (u+R) ⊆ Icc (l-2*R) (u+2*R) := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hi : InjOn V (Icc (l-R) (u+R)) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) hV.continuous.continuousOn
      (fun x hx => hd x (hsub (interior_subset hx)))).injOn
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  refine ⟨?_,?_⟩
  · intro x hx y hy he
    exact hi hx hy (mul_left_cancel₀ hm' he)
  · intro x hx
    rw [deriv_const_mul _ (hV.differentiable (by simp) x)]
    exact mul_ne_zero hm' (hd x (hsub (Ioo_subset_Icc_self hx))).ne'

/-- The fine temporal density assertion of the Passage Lemma for one actual
old packet. There are no asymptotic or numerical stationary-phase estimates
among the hypotheses: the exact signed Fourier mass theorem supplies them.
The smooth real lift F is the cutoff old-frequency Jacobian, with its precise
identity stated below. -/
lemma exact_retained_unfolded_residue_tendsto
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {Pr V : ℝ → ℝ} {m : ℤ} {δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R : ℝ}
    (hm : m ≠ 0)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(Pr x+δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hAd : Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ p.1) p.2))
    (hsupp : ∀ a, support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Pr)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv Pr = V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hδt : Tendsto δ atTop (𝓝 0))
    {I : Set ℝ} {J₀ : ℝ → ℝ} {J : UnitAddCircle → ℝ} {o' : ℝ}
    {F : ℝ × ℝ → ℝ} {χ : ℝ → UnitAddCircle → ℝ} {ψ : UnitAddCircle → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀) (hIo : IsOpen I)
    (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hcF : HasCompactSupport F)
    (hsF : tsupport F ⊆ (Ioc o' (o'+1) ∩ I) ×ˢ univ)
    {ε : ℝ} (hε : 0 < ε) (hz : ∀ a s, |s| < ε → F (a,s) = 0)
    (hj : Measurable J) (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hψc : Continuous ψ) (hχc : Continuous χ.uncurry)
    (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s ≠ 0 → χ s a = 1)
    (hψS : ∀ x ∈ Ioc o' (o'+1), ψ (x : UnitAddCircle) ≠ 0 → x ∈ I)
    (hFlift : ∀ x ∈ Ioc o' (o'+1), ∀ s,
      F (x,s) = ψ (x : UnitAddCircle)^2*
        stationaryWeight (Icc (l-R) (u+R)) (fun u => (m:ℝ)*V u) (A₀ (x : UnitAddCircle)) s)
    {Q : ℕ} (hQ : 0 < Q) (h : ℤ) (S : ℕ → Finset ℤ)
    (hSN : ∀ n, 0 < n → ∀ k ∈ S n, h+k*(Q:ℤ) ≠ 0)
    (hST : ∀ n, 0 < n → ∀ k ∉ S n, ∀ a,
      χ (((h+k*(Q:ℤ):ℤ):ℝ)/n) a = 0) :
    Tendsto (fun n : ℕ => ∫ t, |(∑ k ∈ S n,
      unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
        (circleDensityLift o' (retainedCircleWeight ψ χ
          (fun n j => exactPassageCoeff m (H n) A j) n (h+k*(Q:ℤ))))
        n ((h+k*(Q:ℤ):ℤ):ℝ) t)-
      fineResidueKernel (passageBranchKernel I J₀ F) Q h n t|) atTop (𝓝 0) := by
  have hbranch := scaled_speed_good_branch hm hR hV hdV
  have hW := stationaryWeight_signed_compact_continuous (contDiff_const.mul hV) hAc
    (fun a => (hsupp a).trans Ioc_subset_Icc_self) hR hbranch.1 hbranch.2
  have hmass := exactPassageCoeff_summed hm hH hA hA₀ hAc hAd hsupp hlo huo hlu hR
    hPr hV hPV hdV hHc hAcont hδt
  exact retained_unfolded_residue_tendsto
    (W := fun s a => stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s)
    (c := fun n j => exactPassageCoeff m (H n) A j)
    hJ hIo hinj hd hF hcF hsF hε hz hj hJe hW.1 hW.2
    (fun n j => continuous_exactPassageCoeff (hHc n) hAcont j)
    (fun n => exactPassageCoeff_summable (hHc n) hAcont) hmass hψc hχc hψ hχ hχW hψS hFlift
    hQ h S hSN hST

end ThreeTorus

namespace ThreeTorus
open Function Set MeasureTheory Filter
open scoped Topology

lemma stationaryWeight_mul (C : Set ℝ) (J : ℝ → ℝ) (A : ℝ → ℂ) (c : ℂ) (s : ℝ) :
    stationaryWeight C J (fun x => c*A x) s = ‖c‖^2*stationaryWeight C J A s := by
  classical
  unfold stationaryWeight branchDensity
  simp only [Set.indicator_apply]
  split_ifs <;> simp [mul_pow,mul_div_assoc]

/-- The actual cutoff old-frequency Jacobian in real coordinates. The first
coordinate is the new slow coordinate; the second is the old frequency. -/
public noncomputable def stationaryCutoffLift (C : Set ℝ) (J : ℝ → ℝ)
    (A : ℝ × ℝ → ℂ) (ψ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ψ p.1^2*stationaryWeight C J (fun x => A (x,p.1)) p.2

lemma stationaryCutoffLift_eq {C : Set ℝ} {J : ℝ → ℝ}
    {A : ℝ × ℝ → ℂ} {ψ : ℝ → ℝ} :
    stationaryCutoffLift C J A ψ = fun p : ℝ × ℝ =>
      stationaryWeight C J (fun x => (ψ p.1 : ℂ)*A (x,p.1)) p.2 := by
  funext p
  rw [stationaryWeight_mul]
  simp [stationaryCutoffLift,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma cutoff_amplitude_regular {K : Set ℝ} {A : ℝ × ℝ → ℂ} {ψ : ℝ → ℝ}
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hKA : ∀ p, A p ≠ 0 → p.1 ∈ K) (hK : IsCompact K)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => (ψ p.2 : ℂ)*A p) ∧
      HasCompactSupport (fun p : ℝ × ℝ => (ψ p.2 : ℂ)*A p) ∧
      tsupport (fun p : ℝ × ℝ => (ψ p.2 : ℂ)*A p) ⊆ K ×ˢ tsupport ψ := by
  let B : ℝ × ℝ → ℂ := fun p => (ψ p.2 : ℂ)*A p
  have hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B :=
    (Complex.ofRealCLM.contDiff.comp (hψ.comp contDiff_snd)).mul hA
  have hsB : tsupport B ⊆ K ×ˢ tsupport ψ := by
    apply closure_minimal _ (hK.isClosed.prod (isClosed_tsupport ψ))
    intro p hp
    have ha : A p ≠ 0 := fun hz => hp (by simp [B,hz])
    have hψn : ψ p.2 ≠ 0 := fun hz => hp (by simp [B,hz])
    exact ⟨hKA p ha,subset_tsupport ψ hψn⟩
  have hcB : HasCompactSupport B :=
    (hK.prod hcψ).of_isClosed_subset (isClosed_tsupport B) hsB
  exact ⟨hB,hcB,hsB⟩

lemma stationaryCutoffLift_regular {C I K : Set ℝ} {J : ℝ → ℝ}
    {A : ℝ × ℝ → ℂ} {ψ : ℝ → ℝ}
    (hIC : I ⊆ C) (hi : InjOn J C)
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hKA : ∀ p, A p ≠ 0 → p.1 ∈ K) (hK : IsCompact K) (hKI : K ⊆ I)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (stationaryCutoffLift C J A ψ) ∧
      HasCompactSupport (stationaryCutoffLift C J A ψ) := by
  let B : ℝ × ℝ → ℂ := fun p => (ψ p.2 : ℂ)*A p
  obtain ⟨hB,hcB,hsB⟩ := cutoff_amplitude_regular hA hKA hK hψ hcψ
  have hsBI : tsupport B ⊆ I ×ˢ univ := fun p hp => ⟨hKI (hsB hp).1,mem_univ _⟩
  have h := stationaryWeight_smooth_lift (C := C) (I := I) (J := J) (B := B)
    hIC hi hJ hIo hd hB hcB hsBI
  let G : ℝ × ℝ → ℝ := fun p => stationaryWeight C J (fun x => B (x,p.2)) p.1
  have hswap : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G ∘ Prod.swap) := h.1.comp hswap
  have hc : HasCompactSupport (G ∘ Prod.swap) :=
    h.2.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
  have he : stationaryCutoffLift C J A ψ = G ∘ Prod.swap := stationaryCutoffLift_eq
  rw [he]
  exact ⟨hs,hc⟩

lemma stationaryWeight_support_subset {C K : Set ℝ} {J : ℝ → ℝ} {A : ℝ → ℂ}
    (hA : support A ⊆ K) : support (stationaryWeight C J A) ⊆ J '' K := by
  classical
  intro s hs
  have hsC : s ∈ J '' C := by
    by_contra hn
    exact hs (by simp [stationaryWeight,branchDensity,hn])
  have hp := invFunOn_pos hsC
  refine ⟨invFunOn J C s,hA ?_,hp.2⟩
  intro hz
  exact hs (by simp [stationaryWeight,branchDensity,hsC,show A (invFunOn J C s) = 0 from hz])

lemma stationaryCutoffLift_support {C K : Set ℝ} {J : ℝ → ℝ}
    {A : ℝ × ℝ → ℂ} {ψ : ℝ → ℝ}
    (hJ : Continuous J) (hK : IsCompact K) (hKA : ∀ p, A p ≠ 0 → p.1 ∈ K) :
    tsupport (stationaryCutoffLift C J A ψ) ⊆ tsupport ψ ×ˢ (J '' K) := by
  apply closure_minimal _ ((isClosed_tsupport ψ).prod (hK.image hJ).isClosed)
  intro p hp
  have hψn : ψ p.1 ≠ 0 := fun hz => hp (by simp [stationaryCutoffLift,hz])
  have hWn : stationaryWeight C J (fun x => A (x,p.1)) p.2 ≠ 0 :=
    fun hz => hp (by simp [stationaryCutoffLift,hz])
  exact ⟨subset_tsupport ψ hψn,
    stationaryWeight_support_subset (fun x hx => hKA (x,p.1) hx) hWn⟩

lemma stationaryCutoffLift_zero_near_zero {C K : Set ℝ} {J : ℝ → ℝ}
    {A : ℝ × ℝ → ℂ} {ψ : ℝ → ℝ}
    (hJ : Continuous J) (hK : IsCompact K) (hKA : ∀ p, A p ≠ 0 → p.1 ∈ K)
    (h0 : 0 ∉ J '' K) :
    ∃ ε > 0, ∀ a s, |s| < ε → stationaryCutoffLift C J A ψ (a,s) = 0 := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ((hK.image hJ).isClosed.isOpen_compl.mem_nhds h0)
  refine ⟨ε,hε,?_⟩
  intro a s hs
  by_contra hh
  have hh' := stationaryCutoffLift_support hJ hK hKA (subset_tsupport _ hh)
  exact hball (by simpa [Metric.mem_ball,Real.dist_eq] using hs) hh'.2

end ThreeTorus

namespace ThreeTorus
open Function Set MeasureTheory Filter
open scoped Topology

lemma exists_retained_residue_sequence {χ : ℝ → UnitAddCircle → ℝ}
    (hc : HasCompactSupport χ.uncurry) (hz : ∀ a, χ 0 a = 0)
    {P : ℕ} (hP : 0 < P) (h : ℤ) :
    ∃ S : ℕ → Finset ℤ,
      (∀ n, 0 < n → ∀ k ∈ S n, h+k*(P:ℤ) ≠ 0) ∧
      ∀ n, 0 < n → ∀ k ∉ S n, ∀ a, χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a = 0 := by
  classical
  have hs (n : ℕ) : ∃ S : Finset ℤ,
      (0 < n → ∀ k ∈ S, h+k*(P:ℤ) ≠ 0) ∧
      (0 < n → ∀ k ∉ S, ∀ a, χ (((h+k*(P:ℤ):ℤ):ℝ)/n) a = 0) := by
    by_cases hn : 0 < n
    · obtain ⟨S,hS,hT⟩ := exists_retained_residue_indices hc hz hn hP h
      exact ⟨S,fun _ => hS,fun _ => hT⟩
    · exact ⟨∅,fun hh => (hn hh).elim,fun hh => (hn hh).elim⟩
  choose S hN hT using hs
  exact ⟨S,hN,hT⟩

/-- The cutoff old-frequency Jacobian used in the Passage Lemma has all
required regularity, including the frequency gap. These conclusions are
derived from the actual smooth amplitude and compact cutoffs. -/
lemma exact_cutoff_weight_regular
    {V : ℝ → ℝ} {m : ℤ} {l u R : ℝ} {A₀ : UnitAddCircle → ℝ → ℂ} {ψ₀ : ℝ → ℝ}
    (hm : m ≠ 0) (hR : 0 < R)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (hAr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ a, support (A₀ a) ⊆ Icc l u)
    (hψ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀) (hcψ₀ : HasCompactSupport ψ₀)
    (h0 : 0 ∉ (fun x => (m:ℝ)*V x) '' Icc l u) :
    let F := stationaryCutoffLift (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1) ψ₀
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ HasCompactSupport F ∧
      ∃ ε > 0, ∀ a s, |s| < ε → F (a,s) = 0 := by
  dsimp only
  have hb := scaled_speed_good_branch hm hR hV hdV
  have hKI : Icc l u ⊆ Ioo (l-R) (u+R) := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hKA : ∀ p : ℝ × ℝ, A₀ (p.2 : UnitAddCircle) p.1 ≠ 0 → p.1 ∈ Icc l u :=
    fun p hp => hsupp _ hp
  have h := stationaryCutoffLift_regular Ioo_subset_Icc_self hb.1 (contDiff_const.mul hV)
    isOpen_Ioo hb.2 hAr hKA isCompact_Icc hKI hψ₀ hcψ₀
  exact ⟨h.1,h.2,stationaryCutoffLift_zero_near_zero
    (continuous_const.mul hV.continuous) isCompact_Icc hKA h0⟩

/-- Source Passage Lemma, exact unfolded spectral conclusion for any residue
of one signed packet. The Fourier coefficients, cutoff weight and fine kernel
are all the displayed source objects. Smooth compact lift, finite retention
and frequency-gap obligations are produced here, not postulated as analytic
estimates. Geometry and physical Fourier transport are separate proved lemmas. -/
lemma exact_passage_unfolded_spectral_limit
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {Pr V : ℝ → ℝ} {m : ℤ} {δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R : ℝ}
    (hm : m ≠ 0)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(Pr x+δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hAd : Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ p.1) p.2))
    (hAr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ a, support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Pr)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv Pr = V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (h0 : 0 ∉ (fun x => (m:ℝ)*V x) '' Icc l u)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hδt : Tendsto δ atTop (𝓝 0))
    {I : Set ℝ} {J₀ : ℝ → ℝ} {J : UnitAddCircle → ℝ} {o' : ℝ}
    {χ : ℝ → UnitAddCircle → ℝ} {ψ : UnitAddCircle → ℝ} {ψ₀ : ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀) (hIo : IsOpen I)
    (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    (hj : Measurable J) (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hψ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀) (hcψ₀ : HasCompactSupport ψ₀)
    (hsψ₀ : tsupport ψ₀ ⊆ Ioc o' (o'+1) ∩ I)
    (heψ : ∀ x ∈ Ioc o' (o'+1), ψ₀ x = ψ (x : UnitAddCircle))
    (hψc : Continuous ψ) (hχc : Continuous χ.uncurry) (hcχ : HasCompactSupport χ.uncurry)
    (hzχ : ∀ a, χ 0 a = 0)
    (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s ≠ 0 → χ s a = 1)
    {Q : ℕ} (hQ : 0 < Q) (h : ℤ) :
    let F := stationaryCutoffLift (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1) ψ₀
    ∃ S : ℕ → Finset ℤ,
      (∀ n, 0 < n → ∀ k ∈ S n, h+k*(Q:ℤ) ≠ 0) ∧
      (∀ n, 0 < n → ∀ k ∉ S n, ∀ a, χ (((h+k*(Q:ℤ):ℤ):ℝ)/n) a = 0) ∧
      Tendsto (fun n : ℕ => ∫ t, |(∑ k ∈ S n,
        unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
          (circleDensityLift o' (retainedCircleWeight ψ χ
            (fun n j => exactPassageCoeff m (H n) A j) n (h+k*(Q:ℤ))))
          n ((h+k*(Q:ℤ):ℤ):ℝ) t)-
        fineResidueKernel (passageBranchKernel I J₀ F) Q h n t|) atTop (𝓝 0) := by
  let B : ℝ × ℝ → ℂ := fun p => A₀ (p.2 : UnitAddCircle) p.1
  let F := stationaryCutoffLift (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) B ψ₀
  change ∃ S, _
  obtain ⟨hF,hcF,ε,hε,hz⟩ := exact_cutoff_weight_regular hm hR hV hdV hAr
    (fun a => (hsupp a).trans Ioc_subset_Icc_self) hψ₀ hcψ₀ h0
  have hKA : ∀ p : ℝ × ℝ, B p ≠ 0 → p.1 ∈ Icc l u :=
    fun p hp => Ioc_subset_Icc_self (hsupp _ hp)
  have hsF : tsupport F ⊆ (Ioc o' (o'+1) ∩ I) ×ˢ univ := by
    intro p hp
    exact ⟨hsψ₀ (stationaryCutoffLift_support (continuous_const.mul hV.continuous)
      isCompact_Icc hKA hp).1,mem_univ _⟩
  have hψS : ∀ x ∈ Ioc o' (o'+1), ψ (x : UnitAddCircle) ≠ 0 → x ∈ I := by
    intro x hx hn
    exact (hsψ₀ (subset_tsupport ψ₀ (by simpa only [mem_support, heψ x hx] using hn))).2
  have hFlift : ∀ x ∈ Ioc o' (o'+1), ∀ s,
      F (x,s) = ψ (x : UnitAddCircle)^2*
        stationaryWeight (Icc (l-R) (u+R)) (fun u => (m:ℝ)*V u) (A₀ (x : UnitAddCircle)) s := by
    intro x hx s
    simp only [F,stationaryCutoffLift,heψ x hx,B]
  obtain ⟨S,hSN,hST⟩ := exists_retained_residue_sequence hcχ hzχ hQ h
  refine ⟨S,hSN,hST,?_⟩
  exact exact_retained_unfolded_residue_tendsto hm hH hA hA₀ hAc hAd hsupp hlo huo hlu hR
    hPr hV hPV hdV hHc hAcont hδt hJ hIo hinj hd hF hcF hsF hε hz hj hJe
    hψc hχc hψ hχ hχW hψS hFlift hQ h S hSN hST

end ThreeTorus

noncomputable section
open MeasureTheory Set Function
open scoped Topology ENNReal
namespace ThreeTorus

/-- The actual period-one lattice sum used to fold an unfolded temporal density. -/
public def periodizedReal (q : ℝ → ℝ) (x : ℝ) : ℝ := ∑' k : ℤ, q (x+k)

public def foldCircleDensity (q : ℝ → ℝ) : UnitAddCircle → ℝ :=
  AddCircle.liftIoc 1 0 (periodizedReal q)

lemma measurable_periodizedReal {q : ℝ → ℝ} (hq : Measurable q) :
    Measurable (periodizedReal q) := by
  exact Measurable.tsum (fun k => hq.comp (measurable_id.add_const (k:ℝ)))

lemma measurable_foldCircleDensity {q : ℝ → ℝ} (hq : Measurable q) :
    Measurable (foldCircleDensity q) := by
  exact ((measurable_periodizedReal hq).comp measurable_subtype_coe).comp
    (AddCircle.measurableEquivIoc 1 0).measurable

lemma foldCircleDensity_coe {q : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioc 0 1) :
    foldCircleDensity q (x : UnitAddCircle) = periodizedReal q x := by
  exact AddCircle.liftIoc_coe_apply (by simpa using hx)

private def intUnitEquiv : ℤ ≃ AddSubgroup.zmultiples (1:ℝ) :=
  Equiv.ofInjective (fun n : ℤ => n • (1:ℝ)) (zsmul_left_strictMono (by norm_num : 0 < (1:ℝ))).injective

lemma integral_real_eq_lattice (q : ℝ → ℝ) (hq : Integrable q) :
    (∫ x, q x) = ∑' k : ℤ, ∫ x in Ioc (0:ℝ) 1, q (x+k) := by
  have h := (isAddFundamentalDomain_Ioc (by norm_num : (0:ℝ)<1) 0).integral_eq_tsum'' q hq
  rw [← intUnitEquiv.tsum_eq] at h
  have he (k : ℤ) (x : ℝ) : intUnitEquiv k +ᵥ x = x+(k:ℝ) := by
    change (k • (1:ℝ))+x = x+(k:ℝ)
    simp [add_comm]
  simpa only [he,zero_add] using h

lemma lintegral_real_eq_lattice (q : ℝ → ℝ≥0∞) :
    (∫⁻ x, q x) = ∑' k : ℤ, ∫⁻ x in Ioc (0:ℝ) 1, q (x+k) := by
  have h := (isAddFundamentalDomain_Ioc (by norm_num : (0:ℝ)<1) 0).lintegral_eq_tsum'' q
  rw [← intUnitEquiv.tsum_eq] at h
  have he (k : ℤ) (x : ℝ) : intUnitEquiv k +ᵥ x = x+(k:ℝ) := by
    change (k • (1:ℝ))+x = x+(k:ℝ)
    simp [add_comm]
  simpa only [he,zero_add] using h

lemma integrableOn_periodizedReal {q : ℝ → ℝ} (hm : Measurable q) (hq : Integrable q) :
    IntegrableOn (periodizedReal q) (Ioc 0 1) := by
  refine ⟨(measurable_periodizedReal hm).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ x in Ioc (0:ℝ) 1, ‖periodizedReal q x‖ₑ) ≤
        ∫⁻ x in Ioc (0:ℝ) 1, ∑' k : ℤ, ‖q (x+k)‖ₑ :=
      lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)
    _ = ∑' k : ℤ, ∫⁻ x in Ioc (0:ℝ) 1, ‖q (x+k)‖ₑ :=
      lintegral_tsum (fun k => (hm.comp (measurable_id.add_const (k:ℝ))).enorm.aemeasurable)
    _ = ∫⁻ x, ‖q x‖ₑ := (lintegral_real_eq_lattice (fun x => ‖q x‖ₑ)).symm
    _ < ∞ := hq.hasFiniteIntegral

lemma integral_periodizedReal {q : ℝ → ℝ} (hm : Measurable q) (hq : Integrable q) :
    (∫ x in Ioc (0:ℝ) 1, periodizedReal q x) = ∫ x, q x := by
  change (∫ x in Ioc (0:ℝ) 1, ∑' k : ℤ, q (x+k)) = ∫ x, q x
  rw [integral_tsum]
  · exact (integral_real_eq_lattice q hq).symm
  · exact fun k => (hm.comp (measurable_id.add_const (k:ℝ))).aestronglyMeasurable
  · rw [← lintegral_real_eq_lattice (fun x => ‖q x‖ₑ)]
    exact hq.hasFiniteIntegral.ne

lemma integrable_foldCircleDensity {q : ℝ → ℝ} (hm : Measurable q) (hq : Integrable q) :
    Integrable (foldCircleDensity q) AddCircle.haarAddCircle := by
  have hp : MeasurePreserving (fun x : ℝ => (x:UnitAddCircle))
      (volume.restrict (Ioc (0:ℝ) 1)) AddCircle.haarAddCircle := by
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using AddCircle.measurePreserving_mk 1 0
  apply (hp.integrable_comp (measurable_foldCircleDensity hm).aestronglyMeasurable).1
  exact (integrableOn_periodizedReal hm hq).congr
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => (foldCircleDensity_coe hx).symm))

lemma integral_foldCircleDensity {q : ℝ → ℝ} (hm : Measurable q) (hq : Integrable q) :
    (∫ a, foldCircleDensity q a ∂AddCircle.haarAddCircle) = ∫ x, q x := by
  have he := AddCircle.integral_preimage 1 0 (foldCircleDensity q)
  simp only [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,
    one_smul] at he
  rw [← he]
  exact (setIntegral_congr_fun measurableSet_Ioc (fun x hx => foldCircleDensity_coe hx)).trans
    (integral_periodizedReal hm hq)

lemma quotient_add_int (x : ℝ) (k : ℤ) : ((x+k : ℝ):UnitAddCircle) = (x:UnitAddCircle) := by
  have h : ((k:ℝ):UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨k,by simp⟩
  rw [AddCircle.coe_add,h,add_zero]

lemma foldCircleDensity_indicator (q : ℝ → ℝ) (s : Set UnitAddCircle) :
    foldCircleDensity (((fun x : ℝ => (x:UnitAddCircle)) ⁻¹' s).indicator q) =
      s.indicator (foldCircleDensity q) := by
  classical
  funext a
  let x : ℝ := (AddCircle.equivIoc 1 0 a).1
  have hx : x ∈ Ioc (0:ℝ) 1 := by simpa using (AddCircle.equivIoc 1 0 a).2
  have ha : (x:UnitAddCircle) = a := (AddCircle.equivIoc 1 0).symm_apply_apply a
  rw [← ha]
  by_cases hs : (x:UnitAddCircle) ∈ s
  · simp only [indicator_of_mem hs,foldCircleDensity_coe hx,periodizedReal]
    apply tsum_congr
    intro k
    exact indicator_of_mem (by simpa only [mem_preimage,quotient_add_int] using hs) q
  · simp only [indicator_of_notMem hs,foldCircleDensity_coe hx,periodizedReal]
    have hz (k : ℤ) : (((fun x : ℝ => (x:UnitAddCircle)) ⁻¹' s).indicator q) (x+k) = 0 :=
      indicator_of_notMem (by simpa only [mem_preimage,quotient_add_int] using hs) q
    simp only [hz,tsum_zero]

/-- Folding is exactly pushforward under the quotient, not a replacement kernel. -/
lemma foldCircleDensity_pushforward {q : ℝ → ℝ} (hm : Measurable q) (hq : Integrable q) :
    ((volume : Measure ℝ).withDensityᵥ q).map (fun x : ℝ => (x:UnitAddCircle)) =
      AddCircle.haarAddCircle.withDensityᵥ (foldCircleDensity q) := by
  ext s hs
  rw [VectorMeasure.map_apply _ AddCircle.measurable_mk' hs,
    withDensityᵥ_apply hq (AddCircle.measurable_mk' hs),
    withDensityᵥ_apply (integrable_foldCircleDensity hm hq) hs,
    ← integral_indicator (AddCircle.measurable_mk' hs),← integral_indicator hs]
  rw [← foldCircleDensity_indicator]
  exact (integral_foldCircleDensity (hm.indicator (AddCircle.measurable_mk' hs))
    (hq.indicator (AddCircle.measurable_mk' hs))).symm

lemma foldCircleDensity_l1_difference {q r : ℝ → ℝ}
    (hqm : Measurable q) (hqi : Integrable q) (hrm : Measurable r) (hri : Integrable r) :
    (∫ a, |foldCircleDensity q a-foldCircleDensity r a| ∂AddCircle.haarAddCircle) ≤
      ∫ x, |q x-r x| := by
  exact l1_pushforward_difference hqi hri (integrable_foldCircleDensity hqm hqi)
    (integrable_foldCircleDensity hrm hri) AddCircle.measurable_mk'
    (foldCircleDensity_pushforward hqm hqi) (foldCircleDensity_pushforward hrm hri)

lemma foldCircleDensity_l1_tendsto {ι : Type*} {l : Filter ι} {q r : ι → ℝ → ℝ}
    (hqm : ∀ᶠ n in l, Measurable (q n)) (hqi : ∀ᶠ n in l, Integrable (q n))
    (hrm : ∀ᶠ n in l, Measurable (r n)) (hri : ∀ᶠ n in l, Integrable (r n))
    (ht : Filter.Tendsto (fun n => ∫ x, |q n x-r n x|) l (𝓝 0)) :
    Filter.Tendsto (fun n => ∫ a, |foldCircleDensity (q n) a-foldCircleDensity (r n) a|
      ∂AddCircle.haarAddCircle) l (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))) ?_ ht
  filter_upwards [hqm,hqi,hrm,hri] with n hqm hqi hrm hri
  exact foldCircleDensity_l1_difference hqm hqi hrm hri

lemma periodizedReal_add_int (q : ℝ → ℝ) (x : ℝ) (j : ℤ) :
    periodizedReal q (x+j) = periodizedReal q x := by
  have h := (Equiv.addLeft j).tsum_eq (fun k : ℤ => q (x+k))
  change (∑' k : ℤ, q (x+(j:ℝ)+(k:ℝ))) = ∑' k : ℤ, q (x+(k:ℝ))
  rw [← h]
  apply tsum_congr
  intro k
  congr 1
  change x+(j:ℝ)+(k:ℝ) = x+((j+k:ℤ):ℝ)
  simp only [Int.cast_add,add_assoc]

/-- The displayed lattice formula holds for every real representative. -/
lemma foldCircleDensity_coe_all (q : ℝ → ℝ) (x : ℝ) :
    foldCircleDensity q (x:UnitAddCircle) = ∑' k : ℤ, q (x+k) := by
  let y : ℝ := (AddCircle.equivIoc 1 0 (x:UnitAddCircle)).1
  have hy : y ∈ Ioc (0:ℝ) 1 := by simpa using (AddCircle.equivIoc 1 0 (x:UnitAddCircle)).2
  have hxy : (y:UnitAddCircle) = (x:UnitAddCircle) :=
    (AddCircle.equivIoc 1 0).symm_apply_apply (x:UnitAddCircle)
  have hz : ((y-x:ℝ):UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,hxy,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 hz
  have he : y = x+(k:ℝ) := by simpa only [zsmul_eq_mul,mul_one] using eq_add_of_sub_eq' hk.symm
  rw [← hxy,foldCircleDensity_coe hy,he,periodizedReal_add_int]
  rfl

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Function Filter
open scoped Topology

lemma measurable_branchDensity_smooth {I : Set ℝ} {J q : ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0) (hq : Measurable q) :
    Measurable (branchDensity I J (invFunOn J I) (deriv J) q) := by
  classical
  let S := J '' I
  let g := S.piecewise (invFunOn J I) (fun _ => 0)
  have hS : IsOpen S := isOpen_image_of_deriv_ne_zero hJ hIo hd
  have hgi : ContinuousOn (invFunOn J I) S := by
    rintro y ⟨x,hx,rfl⟩
    exact (contDiffAt_invFunOn_of_deriv_ne_zero hJ hIo hinj hx
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hx)).continuousAt.continuousWithinAt
  have hg : Measurable g := hgi.measurable_piecewise continuous_const.continuousOn hS.measurableSet
  have he : branchDensity I J (invFunOn J I) (deriv J) q =
      S.indicator (fun y => q (g y)/|deriv J (g y)|) := by
    funext y
    by_cases hy : y ∈ S
    · change S.indicator (fun y => q (invFunOn J I y)/|deriv J (invFunOn J I y)|) y = _
      simp [g,hy]
    · change S.indicator (fun y => q (invFunOn J I y)/|deriv J (invFunOn J I y)|) y = _
      simp only [indicator_of_notMem hy]
  rw [he]
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv J) := hJ.deriv'
  exact ((hq.comp hg).div ((hD.continuous.measurable.comp hg).abs)).indicator hS.measurableSet

lemma measurable_circleDensityLift {q : UnitAddCircle → ℝ} (hq : Measurable q) (o : ℝ) :
    Measurable (circleDensityLift o q) :=
  (hq.comp AddCircle.measurable_mk').indicator measurableSet_Ioc

lemma measurable_unfoldedModeDensity {I : Set ℝ} {J q : ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0) (hq : Measurable q) (n j : ℝ) :
    Measurable (unfoldedModeDensity I J (invFunOn J I) (deriv J) q n j) := by
  have hm := measurable_branchDensity_smooth hJ hIo hinj hd (hq.const_mul n)
  unfold unfoldedModeDensity scaledBranchKernel
  exact (hm.comp ((measurable_const.mul measurable_id).sub_const j |>.div_const (j/n))).const_mul |j/n|⁻¹

lemma passageBranchKernel_regular {J : ℝ → ℝ} {I : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ I ×ˢ univ) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ a s, |s| < ε → F (a,s) = 0) :
    Continuous (passageBranchKernel I J F).uncurry ∧
      ∃ A > 0, ∃ M : ℕ,
        (∀ s y, A < |s| → passageBranchKernel I J F s y = 0) ∧
        ∀ s y, (M:ℝ) < |y| → passageBranchKernel I J F s y = 0 := by
  have hSm := branchKernel_smooth hJ hIo hinj hd hF hc hs
  obtain ⟨D,A,hD,hA,hx,ha⟩ := branchKernel_bounds (I := I) hJ.continuous hc
  have hsmooth := affineKernel_smooth (L := (1:ℝ)) (β := (0:ℝ))
    (hSm.comp (contDiff_snd.prodMk contDiff_fst)) hε (show
      ∀ s a, |s| < ε → branchKernel I J F (a,s) = 0 from fun s a hh => by
        simp [branchKernel,hz _ _ hh])
  obtain ⟨M,hM⟩ := exists_nat_ge (A*((1:ℝ)*D+|(0:ℝ)|))
  refine ⟨hsmooth.continuous,max A 1,lt_max_of_lt_right zero_lt_one,M,?_,?_⟩
  · intro s y hh
    exact affineKernel_eq_zero_s (fun s a hh => ha a s hh) (lt_of_le_of_lt (le_max_left _ _) hh)
  · intro s y hy
    exact affineKernel_eq_zero_y (by norm_num) hA hD
      (fun s a hh => ha a s hh) (fun s a hh => hx a s hh) (lt_of_le_of_lt hM hy)

lemma fineResidueKernel_regular {K : ℝ → ℝ → ℝ} {A : ℝ} {M n P : ℕ}
    (hK : Continuous K.uncurry) (_hA : 0 < A)
    (hs : ∀ s y, A < |s| → K s y = 0)
    (hy : ∀ s y, (M:ℝ) < |y| → K s y = 0)
    ( _hn : 0 < n) (hP : 0 < P) (h : ℤ) :
    Continuous (fineResidueKernel K P h n) ∧ Integrable (fineResidueKernel K P h n) := by
  have hc := continuous_fineResidueKernel (n := n) h hK hs hy hP
  refine ⟨hc,hc.integrable_of_hasCompactSupport ?_⟩
  apply HasCompactSupport.intro (isCompact_Icc (a := -A) (b := A))
  intro t ht
  apply fineResidueKernel_eq_zero hs
  by_contra hh
  exact ht ⟨(abs_le.mp (le_of_not_gt hh)).1,(abs_le.mp (le_of_not_gt hh)).2⟩

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Function Filter
open scoped Topology

lemma retained_unfolded_regular {J : ℝ → ℝ} {I : Set ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    {ψ : UnitAddCircle → ℝ} {χ : ℝ → UnitAddCircle → ℝ}
    {c : ℕ → ℤ → UnitAddCircle → ℂ}
    (hψ : Continuous ψ) (hχ : Continuous χ.uncurry) (hc : ∀ n j, Continuous (c n j))
    (o : ℝ) {n : ℕ} (hn : 0 < n) {j : ℤ} (hj : j ≠ 0) :
    Measurable (unfoldedModeDensity I J (invFunOn J I) (deriv J)
      (circleDensityLift o (retainedCircleWeight ψ χ c n j)) n j) ∧
    Integrable (unfoldedModeDensity I J (invFunOn J I) (deriv J)
      (circleDensityLift o (retainedCircleWeight ψ χ c n j)) n j) := by
  have hq : Continuous (retainedCircleWeight ψ χ c n j) :=
    ((hψ.pow 2).mul ((hχ.comp (continuous_const.prodMk continuous_id)).pow 2)).mul
      ((hc n j).norm.pow 2)
  exact ⟨measurable_unfoldedModeDensity hJ hIo hinj hd
      (measurable_circleDensityLift hq.measurable o) n j,
    integrable_unfoldedModeDensity hIo.measurableSet
      (isOpen_image_of_deriv_ne_zero hJ hIo hd).measurableSet
      (fun x _ => (hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt) hinj
      (fun _ hx => hinj.leftInvOn_invFunOn hx) hd
      (integrable_circleDensityLift (retainedCircleWeight_integrable hψ hχ hc n j) o)
      (by exact_mod_cast hn) (by exact_mod_cast hj)⟩

/-- Exact contraction of the retained unfolded residue limit to the temporal
circle. In particular the quotient's offsets are not discarded. -/
lemma retained_circle_of_unfolded_limit
    {J : ℝ → ℝ} {I : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hcF : HasCompactSupport F)
    (hsF : tsupport F ⊆ I ×ˢ univ) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ a s, |s| < ε → F (a,s) = 0)
    {ψ : UnitAddCircle → ℝ} {χ : ℝ → UnitAddCircle → ℝ}
    {c : ℕ → ℤ → UnitAddCircle → ℂ}
    (hψ : Continuous ψ) (hχ : Continuous χ.uncurry) (hc : ∀ n j, Continuous (c n j))
    (o : ℝ) {P : ℕ} (hP : 0 < P) (h : ℤ) (S : ℕ → Finset ℤ)
    (hSN : ∀ n, 0 < n → ∀ k ∈ S n, h+k*(P:ℤ) ≠ 0)
    (ht : Tendsto (fun n : ℕ => ∫ t, |(∑ k ∈ S n,
      unfoldedModeDensity I J (invFunOn J I) (deriv J)
        (circleDensityLift o (retainedCircleWeight ψ χ c n (h+k*(P:ℤ))))
        n ((h+k*(P:ℤ):ℤ):ℝ) t)-
      fineResidueKernel (passageBranchKernel I J F) P h n t|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ a, |foldCircleDensity (fun t => ∑ k ∈ S n,
      unfoldedModeDensity I J (invFunOn J I) (deriv J)
        (circleDensityLift o (retainedCircleWeight ψ χ c n (h+k*(P:ℤ))))
        n ((h+k*(P:ℤ):ℤ):ℝ) t) a-
      foldCircleDensity (fineResidueKernel (passageBranchKernel I J F) P h n) a|
      ∂AddCircle.haarAddCircle) atTop (𝓝 0) := by
  obtain ⟨hK,A,hA,M,hsK,hyK⟩ := passageBranchKernel_regular hJ hIo hinj hd hF hcF hsF hε hz
  have hreg (n : ℕ) (hn : 0 < n) := fineResidueKernel_regular hK hA hsK hyK hn hP h
  apply foldCircleDensity_l1_tendsto (ht := ht)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (S n).measurable_fun_sum (fun k hk =>
      (retained_unfolded_regular hJ hIo hinj hd hψ hχ hc o hn (hSN n hn k hk)).1)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact integrable_finsetSum _ (fun k hk =>
      (retained_unfolded_regular hJ hIo hinj hd hψ hχ hc o hn (hSN n hn k hk)).2)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (hreg n hn).1.measurable
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (hreg n hn).2

lemma vectorMeasure_map_comp {X Y Z E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [AddCommMonoid E] [TopologicalSpace E]
    (ν : VectorMeasure X E) {f : X → Y} {g : Y → Z} (hf : Measurable f) (hg : Measurable g) :
    (ν.map f).map g = ν.map (g ∘ f) := by
  ext s hs
  rw [VectorMeasure.map_apply _ hg hs,VectorMeasure.map_apply _ hf (hg hs),
    VectorMeasure.map_apply _ (hg.comp hf) hs]
  rfl

/-- The folded expression is the density of the actual mode spectral map
j(1+J/n)/n modulo one. Thus the circle limit is a spectral-density statement. -/
lemma foldedModeDensity_pushforward {q : UnitAddCircle → ℝ} {q₀ J₀ : ℝ → ℝ}
    {J : UnitAddCircle → ℝ} {o : ℝ} {I : Set ℝ}
    (hq : Integrable q AddCircle.haarAddCircle) (hqm : Measurable q₀)
    (hq₀ : ∀ x ∈ Ioc o (o+1), q (x : UnitAddCircle) = q₀ x)
    (hq₀s : support q₀ ⊆ Ioc o (o+1)) (hqs : support q₀ ⊆ I)
    (hj : Measurable J) (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀)
    (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hIo : IsOpen I) (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    {n j : ℝ} (hn : 0 < n) (hjn : j ≠ 0) :
    (AddCircle.haarAddCircle.withDensityᵥ q).map
        (fun a => (((j+(j/n)*J a)/n : ℝ) : UnitAddCircle)) =
      AddCircle.haarAddCircle.withDensityᵥ
        (foldCircleDensity (unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀) q₀ n j)) := by
  have hqi : Integrable q₀ := by
    rw [← circleDensityLift_eq hq₀ hq₀s]
    exact integrable_circleDensityLift hq o
  have hD : ∀ x ∈ I, HasDerivWithinAt J₀ (deriv J₀ x) I x :=
    fun x _ => (hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hp := unfoldedModeDensity_pushforward hq hq₀ hq₀s hqs hj hJ.continuous.measurable hJe
    hIo.measurableSet (isOpen_image_of_deriv_ne_zero hJ hIo hd).measurableSet hD hinj
    (fun _ hx => hinj.leftInvOn_invFunOn hx) hd hn hjn
  have h := congrArg (fun ν : VectorMeasure ℝ ℝ => ν.map (fun t : ℝ => (t:UnitAddCircle))) hp
  have hf : Measurable (fun a => (j+(j/n)*J a)/n) :=
    (measurable_const.add (hj.const_mul _)).div_const n
  have hg : Measurable (fun t : ℝ => (t:UnitAddCircle)) := AddCircle.measurable_mk'
  rw [vectorMeasure_map_comp _ hf hg] at h
  rw [foldCircleDensity_pushforward
    (measurable_unfoldedModeDensity hJ hIo hinj hd hqm n j)
    (integrable_unfoldedModeDensity hIo.measurableSet
      (isOpen_image_of_deriv_ne_zero hJ hIo hd).measurableSet hD hinj
      (fun _ hx => hinj.leftInvOn_invFunOn hx) hd hqi hn hjn)] at h
  exact h

end ThreeTorus

namespace ThreeTorus
open Function Set MeasureTheory Filter
open scoped Topology
/-- Source Passage Lemma, exact unfolded spectral conclusion for any residue
of one signed packet. The Fourier coefficients, cutoff weight and fine kernel
are all the displayed source objects. Smooth compact lift, finite retention
and frequency-gap obligations are produced here, not postulated as analytic
estimates. Geometry and physical Fourier transport are separate proved lemmas. -/
lemma exact_passage_circle_spectral_limit
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {Pr V : ℝ → ℝ} {m : ℤ} {δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R : ℝ}
    (hm : m ≠ 0)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(Pr x+δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hAd : Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ p.1) p.2))
    (hAr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ a, support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Pr)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv Pr = V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (h0 : 0 ∉ (fun x => (m:ℝ)*V x) '' Icc l u)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hδt : Tendsto δ atTop (𝓝 0))
    {I : Set ℝ} {J₀ : ℝ → ℝ} {J : UnitAddCircle → ℝ} {o' : ℝ}
    {χ : ℝ → UnitAddCircle → ℝ} {ψ : UnitAddCircle → ℝ} {ψ₀ : ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀) (hIo : IsOpen I)
    (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    (hj : Measurable J) (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hψ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀) (hcψ₀ : HasCompactSupport ψ₀)
    (hsψ₀ : tsupport ψ₀ ⊆ Ioc o' (o'+1) ∩ I)
    (heψ : ∀ x ∈ Ioc o' (o'+1), ψ₀ x = ψ (x : UnitAddCircle))
    (hψc : Continuous ψ) (hχc : Continuous χ.uncurry) (hcχ : HasCompactSupport χ.uncurry)
    (hzχ : ∀ a, χ 0 a = 0)
    (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s ≠ 0 → χ s a = 1)
    {Q : ℕ} (hQ : 0 < Q) (h : ℤ) :
    let F := stationaryCutoffLift (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1) ψ₀
    ∃ S : ℕ → Finset ℤ,
      (∀ n, 0 < n → ∀ k ∈ S n, h+k*(Q:ℤ) ≠ 0) ∧
      (∀ n, 0 < n → ∀ k ∉ S n, ∀ a, χ (((h+k*(Q:ℤ):ℤ):ℝ)/n) a = 0) ∧
      Tendsto (fun n : ℕ => ∫ a, |foldCircleDensity (fun t => ∑ k ∈ S n,
        unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
          (circleDensityLift o' (retainedCircleWeight ψ χ
            (fun n j => exactPassageCoeff m (H n) A j) n (h+k*(Q:ℤ))))
          n ((h+k*(Q:ℤ):ℤ):ℝ) t) a-
        foldCircleDensity (fineResidueKernel (passageBranchKernel I J₀ F) Q h n) a|
        ∂AddCircle.haarAddCircle) atTop (𝓝 0) := by
  let B : ℝ × ℝ → ℂ := fun p => A₀ (p.2 : UnitAddCircle) p.1
  let F := stationaryCutoffLift (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) B ψ₀
  change ∃ S, _
  obtain ⟨hF,hcF,ε,hε,hz⟩ := exact_cutoff_weight_regular hm hR hV hdV hAr
    (fun a => (hsupp a).trans Ioc_subset_Icc_self) hψ₀ hcψ₀ h0
  have hKA : ∀ p : ℝ × ℝ, B p ≠ 0 → p.1 ∈ Icc l u :=
    fun p hp => Ioc_subset_Icc_self (hsupp _ hp)
  have hsF : tsupport F ⊆ I ×ˢ univ := by
    intro p hp
    exact ⟨(hsψ₀ (stationaryCutoffLift_support (continuous_const.mul hV.continuous)
      isCompact_Icc hKA hp).1).2,mem_univ _⟩
  obtain ⟨S,hSN,hST,ht⟩ := exact_passage_unfolded_spectral_limit hm hH hA hA₀ hAc hAd hAr
    hsupp hlo huo hlu hR hPr hV hPV hdV h0 hHc hAcont hδt hJ hIo hinj hd hj hJe hψ₀ hcψ₀
    hsψ₀ heψ hψc hχc hcχ hzχ hψ hχ hχW hQ h
  refine ⟨S,hSN,hST,?_⟩
  exact retained_circle_of_unfolded_limit hJ hIo hinj hd hF hcF hsF hε hz hψc hχc
    (fun n j => continuous_exactPassageCoeff (hHc n) hAcont j) o' hQ h S hSN ht

end ThreeTorus

end

end

end

end

end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.Transmission ===
section

namespace OAI

/-! Law averaging and weighted errors, folded packet transmission, and concrete signal-circle comparison. -/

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
open MeasureTheory Set Filter Function

namespace ThreeTorus
open MeasureTheory Set Filter Function Topology
open scoped Topology BigOperators FourierTransform

/-- Compactly supported realized laws have a locally finite scaled lattice sum,
jointly in the nonzero scale and the unfolded circle coordinate. -/
lemma continuousAt_scaled_periodization_compact {q : ℝ → ℝ} (hq : Continuous q)
    (hc : HasCompactSupport q) {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    ContinuousAt (fun v : ℝ × ℝ => periodizedReal (scaledDensity q v.1) v.2) p := by
  classical
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  let R' := max 1 R
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N,hN⟩ := exists_nat_gt ((|p.1|+1)*R'+|p.2|+1)
  let S : Finset ℤ := Finset.Icc (-(N:ℤ)) N
  have hn : ∀ᶠ v : ℝ × ℝ in 𝓝 p,
      |v.1| < |p.1|+1 ∧ |v.2| < |p.2|+1 ∧ v.1 ≠ 0 := by
    filter_upwards [((continuous_abs.comp continuous_fst).tendsto p).eventually
      (eventually_lt_nhds (by linarith : |p.1| < |p.1|+1)),
      ((continuous_abs.comp continuous_snd).tendsto p).eventually
      (eventually_lt_nhds (by linarith : |p.2| < |p.2|+1)),
      continuous_fst.continuousAt.eventually_ne hp] with v hv hx hs
    exact ⟨hv,hx,hs⟩
  have he : ∀ᶠ v : ℝ × ℝ in 𝓝 p,
      periodizedReal (scaledDensity q v.1) v.2 = ∑ k ∈ S, scaledDensity q v.1 (v.2+k) := by
    filter_upwards [hn] with v hv
    apply tsum_eq_sum
    intro k hk
    by_cases hqk : q ((v.2+k)/v.1) = 0
    · simp [scaledDensity,hqk]
    have hqr : |(v.2+k)/v.1| ≤ R' := by
      exact (hR _ (subset_tsupport q hqk)).trans (le_max_right _ _)
    have hxk : |v.2+(k:ℝ)| ≤ |v.1| * R' := by
      rw [abs_div] at hqr
      exact (div_le_iff₀ (abs_pos.mpr hv.2.2)).mp hqr |>.trans_eq (mul_comm _ _)
    have hh : |(k:ℝ)| < (N:ℝ) := calc
      |(k:ℝ)| = |(v.2+k)-v.2| := by congr 1; ring
      _ ≤ |v.2+(k:ℝ)|+|v.2| := abs_sub _ _
      _ < (|p.1|+1)*R'+|p.2|+1 := by nlinarith [hxk,hv.1,hv.2.1]
      _ < (N:ℝ) := hN
    have hkm : k ∈ S := by
      apply Finset.mem_Icc.mpr
      have := abs_le.mp hh.le
      exact_mod_cast this
    exact False.elim (hk hkm)
  have hfin : ContinuousAt (fun v : ℝ × ℝ => ∑ k ∈ S, scaledDensity q v.1 (v.2+k)) p := by
    apply tendsto_finsetSum
    intro k _
    exact (continuousAt_fst.abs.inv₀ (abs_ne_zero.mpr hp)).mul
      (hq.continuousAt.comp (((continuousAt_snd.add_const (k:ℝ)).div continuousAt_fst hp)))
  exact hfin.congr_of_eventuallyEq he

/-- Compact bandwidth gives local joint continuity of the ideal law's folded density. -/
lemma continuousAt_scaled_periodization_bandlimited {q : ℝ → ℝ} (hq : Continuous q)
    (hqi : Integrable q) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |q y| ≤ C/(1+y^2))
    {D : ℝ} (hF : ∀ v, D < |v| → 𝓕 (fun y => (q y : ℂ)) v = 0)
    {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    ContinuousAt (fun v : ℝ × ℝ => periodizedReal (scaledDensity q v.1) v.2) p := by
  let ε := |p.1|/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (D/ε)
  have hN' : D < (N:ℝ)*ε := (div_lt_iff₀ hε).mp hN
  let S := Finset.Icc (-(N:ℤ)) N
  let F : ℝ → ℂ := 𝓕 (fun y => (q y : ℂ))
  have hFc : Continuous F := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hqi.ofReal
  have hn : ∀ᶠ v : ℝ × ℝ in 𝓝 p, ε ≤ |v.1| := by
    have hε' : ε < |p.1| := by dsimp [ε]; linarith [abs_pos.mpr hp]
    exact (((continuous_abs.comp continuous_fst).tendsto p).eventually
      (eventually_gt_nhds hε')).mono (fun _ h => h.le)
  have hfin : Continuous (fun v : ℝ × ℝ =>
      (∑ k ∈ S, F ((k:ℝ)*v.1)*fourier k (v.2:UnitAddCircle)).re) := by
    apply Complex.continuous_re.comp
    apply continuous_finsetSum
    intro k _
    exact (hFc.comp (continuous_const.mul continuous_fst)).mul
      ((fourier k).continuous.comp ((AddCircle.continuous_mk' 1).comp continuous_snd))
  apply hfin.continuousAt.congr_of_eventuallyEq
  filter_upwards [hn] with v hv
  have he := periodization_scaled_finite hq hC hb hε hF hN' hv v.2
  rw [← Complex.ofReal_tsum] at he
  exact congrArg Complex.re he

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Filter Function Topology
open scoped Topology BigOperators FourierTransform

lemma continuous_weighted_fold_difference {w q r : ℝ → ℝ}
    (hw : Continuous w) (hw0 : 0 ∉ tsupport w)
    (hq : Continuous q) (hqc : HasCompactSupport q)
    (hr : Continuous r) (hri : Integrable r) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y, |r y| ≤ C/(1+y^2)) {D : ℝ}
    (hF : ∀ v, D < |v| → 𝓕 (fun y => (r y : ℂ)) v = 0) :
    Continuous (fun p : ℝ × UnitAddCircle => w p.1 *
      |foldCircleDensity (scaledDensity q p.1) p.2-
        foldCircleDensity (scaledDensity r p.1) p.2|) := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_lift_prod_right
  simp_rw [foldCircleDensity_coe_all]
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 = 0
  · have hz : w =ᶠ[𝓝 p.1] 0 := by
      rw [hp]
      exact notMem_tsupport_iff_eventuallyEq.mp hw0
    apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hz] with v hv
    simp only [Pi.zero_apply] at hv
    simp only [hv,zero_mul]
  · exact (hw.continuousAt.comp continuousAt_fst).mul
      ((continuousAt_scaled_periodization_compact hq hqc hp).sub
        (continuousAt_scaled_periodization_bandlimited hr hri hC hb hF hp)).abs

/-- Scaling and folding are contractions for the total variation distance of
real densities, including subprobability densities and negative scales. -/
lemma scaled_fold_l1_difference {q r : ℝ → ℝ} (hqm : Measurable q) (hqi : Integrable q)
    (hrm : Measurable r) (hri : Integrable r) {s : ℝ} (hs : s ≠ 0) :
    (∫ y, |foldCircleDensity (scaledDensity q s) y-foldCircleDensity (scaledDensity r s) y|
      ∂AddCircle.haarAddCircle) ≤ ∫ x, |q x-r x| := by
  have hqm' : Measurable (scaledDensity q s) :=
    measurable_const.mul (hqm.comp (measurable_id.div_const s))
  have hrm' : Measurable (scaledDensity r s) :=
    measurable_const.mul (hrm.comp (measurable_id.div_const s))
  have he : (fun x => |scaledDensity q s x-scaledDensity r s x|) =
      scaledDensity (fun x => |q x-r x|) s := by
    ext x
    simp only [scaledDensity,← mul_sub,abs_mul,abs_inv,abs_abs]
  exact (foldCircleDensity_l1_difference hqm' (integrable_scaledDensity hqi hs)
    hrm' (integrable_scaledDensity hri hs)).trans_eq (by rw [he,integral_scaledDensity hs])

/-- Exact fast law comparison, with the missing mass of the
realized subprobability included. All arbitrary offsets are allowed. -/
theorem weighted_fold_law_average {w q r : ℝ → ℝ}
    (hw : Continuous w) (hwc : HasCompactSupport w) (hw0 : 0 ∉ tsupport w)
    (hwn : ∀ s, 0 ≤ w s)
    (hq : Continuous q) (hqc : HasCompactSupport q)
    (hr : Continuous r) (hri : Integrable r) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y, |r y| ≤ C/(1+y^2)) {D : ℝ}
    (hF : ∀ v, D < |v| → 𝓕 (fun y => (r y : ℂ)) v = 0)
    (β : ℕ → UnitAddCircle) :
    Tendsto (fun n : ℕ => ∫ s, w s *
      |foldCircleDensity (scaledDensity q s) ((((n:ℝ)*s:ℝ):UnitAddCircle)+β n)-
        foldCircleDensity (scaledDensity r s) ((((n:ℝ)*s:ℝ):UnitAddCircle)+β n)|) atTop
      (𝓝 (∫ s, w s * ∫ y,
        |foldCircleDensity (scaledDensity q s) y-foldCircleDensity (scaledDensity r s) y|
          ∂AddCircle.haarAddCircle)) ∧
    (∫ s, w s * ∫ y,
      |foldCircleDensity (scaledDensity q s) y-foldCircleDensity (scaledDensity r s) y|
        ∂AddCircle.haarAddCircle) ≤ (∫ s, w s) * ∫ x, |q x-r x| := by
  constructor
  · have hH := continuous_weighted_fold_difference hw hw0 hq hqc hr hri hC hb hF
    obtain ⟨R,hR0,hR⟩ := hwc.isBounded.exists_pos_norm_le
    obtain ⟨M,hM⟩ := exists_nat_gt R
    have hM0 : 0 < M := by exact_mod_cast hR0.trans hM
    have hs : ∀ s y, (M:ℝ) ≤ |s| →
        w s * |foldCircleDensity (scaledDensity q s) y-foldCircleDensity (scaledDensity r s) y| = 0 := by
      intro s y hs
      have hz : w s = 0 := by
        by_contra hn
        have hh := hR s (subset_tsupport w hn)
        simp only [Real.norm_eq_abs] at hh
        linarith
      rw [hz,zero_mul]
    simpa only [integral_const_mul] using fast_average_real_compact_real hH hM0 hs β
  · have hwi : Integrable w := hw.integrable_of_hasCompactSupport hwc
    rw [← integral_mul_const]
    apply integral_mono_of_nonneg
      (Eventually.of_forall (fun s => mul_nonneg (hwn s) (integral_nonneg (fun _ => abs_nonneg _))))
      (hwi.mul_const _)
    filter_upwards [] with s
    by_cases hs : s = 0
    · subst s
      have hwz : w 0 = 0 := image_eq_zero_of_notMem_tsupport hw0
      simp only [hwz,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (scaled_fold_l1_difference hq.measurable
        (hq.integrable_of_hasCompactSupport hqc) hr.measurable hri hs) (hwn s)

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Filter Function Topology
open scoped Topology BigOperators FourierTransform

lemma continuous_weighted_fold_of_local {w q : ℝ → ℝ}
    (hw : Continuous w) (hw0 : 0 ∉ tsupport w)
    (hq : ∀ p : ℝ × ℝ, p.1 ≠ 0 →
      ContinuousAt (fun v : ℝ × ℝ => periodizedReal (scaledDensity q v.1) v.2) p) :
    Continuous (fun p : ℝ × UnitAddCircle => w p.1 * foldCircleDensity (scaledDensity q p.1) p.2) := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_lift_prod_right
  simp_rw [foldCircleDensity_coe_all]
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 = 0
  · have hz : w =ᶠ[𝓝 p.1] 0 := by
      rw [hp]
      exact notMem_tsupport_iff_eventuallyEq.mp hw0
    apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hz] with v hv
    simp only [Pi.zero_apply] at hv
    simp only [hv,zero_mul]
  · exact (hw.continuousAt.comp continuousAt_fst).mul (hq p hp)

lemma continuous_weighted_fold_compact {w q : ℝ → ℝ}
    (hw : Continuous w) (hw0 : 0 ∉ tsupport w) (hq : Continuous q) (hqc : HasCompactSupport q) :
    Continuous (fun p : ℝ × UnitAddCircle => w p.1 * foldCircleDensity (scaledDensity q p.1) p.2) :=
  continuous_weighted_fold_of_local hw hw0 (fun _ hp => continuousAt_scaled_periodization_compact hq hqc hp)

lemma continuous_weighted_fold_bandlimited {w q : ℝ → ℝ}
    (hw : Continuous w) (hw0 : 0 ∉ tsupport w) (hq : Continuous q) (hqi : Integrable q)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |q y| ≤ C/(1+y^2)) {D : ℝ}
    (hF : ∀ v, D < |v| → 𝓕 (fun y => (q y : ℂ)) v = 0) :
    Continuous (fun p : ℝ × UnitAddCircle => w p.1 * foldCircleDensity (scaledDensity q p.1) p.2) :=
  continuous_weighted_fold_of_local hw hw0
    (fun _ hp => continuousAt_scaled_periodization_bandlimited hq hqi hC hb hF hp)

lemma continuous_fast_circle (n : ℕ) (β : UnitAddCircle) :
    Continuous (fun s : ℝ => (((n:ℝ)*s:ℝ):UnitAddCircle)+β) :=
  ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)).add_const β

lemma continuous_weighted_fast_compact {w q : ℝ → ℝ}
    (hw : Continuous w) (hw0 : 0 ∉ tsupport w) (hq : Continuous q) (hqc : HasCompactSupport q)
    (n : ℕ) (β : UnitAddCircle) :
    Continuous (fun s : ℝ => w s *foldCircleDensity (scaledDensity q s)
      ((((n:ℝ)*s:ℝ):UnitAddCircle)+β)) :=
  (continuous_weighted_fold_compact hw hw0 hq hqc).comp
    (continuous_id.prodMk (continuous_fast_circle n β))

lemma foldCircleDensity_mul_circle (w : ℝ → ℝ) (g : UnitAddCircle → ℝ) (z : UnitAddCircle) :
    foldCircleDensity (fun s => w s*g (s:UnitAddCircle)) z = foldCircleDensity w z*g z := by
  induction z using Quotient.inductionOn with | h x =>
    simp only [foldCircleDensity_coe_all,quotient_add_int,tsum_mul_right]

lemma fast_circle_coe (n : ℕ) (s : ℝ) :
    (((n:ℝ)*s:ℝ):UnitAddCircle) = (n:ℤ) • (s:UnitAddCircle) := by
  simpa only [zsmul_eq_mul,Int.cast_natCast] using
    (AddCircle.coe_zsmul (p := (1:ℝ)) (n := (n:ℤ)) (x := s))

lemma foldCircleDensity_mul_fast (w : ℝ → ℝ) (g : UnitAddCircle → ℝ)
    (n : ℕ) (β z : UnitAddCircle) :
    foldCircleDensity (fun s => w s*g ((((n:ℝ)*s:ℝ):UnitAddCircle)+β)) z =
      foldCircleDensity w z*g ((n:ℤ) • z+β) := by
  simp_rw [fast_circle_coe]
  exact foldCircleDensity_mul_circle w (fun z => g ((n:ℤ) • z+β)) z

/-- Quantitative transfer from an ideal folded law to a realized compact law.
The phase may have any prescribed offset at every passage integer. -/
theorem realized_fold_signal_estimate {w q r : ℝ → ℝ}
    (hw : Continuous w) (hwc : HasCompactSupport w) (hw0 : 0 ∉ tsupport w)
    (hwn : ∀ s, 0 ≤ w s)
    (hq : Continuous q) (hqc : HasCompactSupport q)
    (hr : Continuous r) (hri : Integrable r) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y, |r y| ≤ C/(1+y^2)) {D : ℝ}
    (hF : ∀ v, D < |v| → 𝓕 (fun y => (r y : ℂ)) v = 0)
    {g : UnitAddCircle → ℝ} (hg : Continuous g) {ε : ℝ}
    (hideal : ∀ s ∈ support w, ∀ y, |foldCircleDensity (scaledDensity r s) y-g y| ≤ ε)
    (β : ℕ → UnitAddCircle) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (∫ z,
      |foldCircleDensity (fun s => w s*foldCircleDensity (scaledDensity q s)
        ((((n:ℝ)*s:ℝ):UnitAddCircle)+β n)) z-
        foldCircleDensity w z*g ((n:ℤ) • z+β n)| ∂AddCircle.haarAddCircle) <
      (∫ s, w s)*(∫ x, |q x-r x|) + (∫ s, w s)*ε + η := by
  have hav := weighted_fold_law_average hw hwc hw0 hwn hq hqc hr hri hC hb hF β
  have hlim : (∫ s, w s * ∫ y,
      |foldCircleDensity (scaledDensity q s) y-foldCircleDensity (scaledDensity r s) y|
        ∂AddCircle.haarAddCircle) < (∫ s, w s)*(∫ x, |q x-r x|)+η :=
    lt_of_le_of_lt hav.2 (lt_add_of_pos_right _ hη)
  filter_upwards [hav.1.eventually (eventually_lt_nhds hlim)] with n hn
  let y : ℝ → UnitAddCircle := fun s => (((n:ℝ)*s:ℝ):UnitAddCircle)+β n
  have hy : Continuous y := continuous_fast_circle n (β n)
  let R : ℝ → ℝ := fun s => w s*foldCircleDensity (scaledDensity q s) (y s)
  let G : ℝ → ℝ := fun s => w s*g (y s)
  let E : ℝ → ℝ := fun s => w s*
    |foldCircleDensity (scaledDensity q s) (y s)-foldCircleDensity (scaledDensity r s) (y s)|
  have hRc : Continuous R := continuous_weighted_fast_compact hw hw0 hq hqc n (β n)
  have hRi : Integrable R := hRc.integrable_of_hasCompactSupport hwc.mul_right
  have hGc : Continuous G := hw.mul (hg.comp hy)
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport hwc.mul_right
  have hEc : Continuous E :=
    (continuous_weighted_fold_difference hw hw0 hq hqc hr hri hC hb hF).comp
      (continuous_id.prodMk hy)
  have hEi : Integrable E := hEc.integrable_of_hasCompactSupport hwc.mul_right
  have hwi : Integrable w := hw.integrable_of_hasCompactSupport hwc
  have hpt (s : ℝ) : |R s-G s| ≤ E s+w s*ε := by
    dsimp only [R,G,E]
    rw [← mul_sub,abs_mul,abs_of_nonneg (hwn s)]
    by_cases hs : w s = 0
    · simp [hs]
    · calc
        _ ≤ w s*(|foldCircleDensity (scaledDensity q s) (y s)-foldCircleDensity (scaledDensity r s) (y s)|+
          |foldCircleDensity (scaledDensity r s) (y s)-g (y s)|) :=
          mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hwn s)
        _ ≤ _ := by nlinarith [hideal s hs (y s),hwn s]
  have hbound : (∫ s, |R s-G s|) ≤ (∫ s, E s)+(∫ s, w s)*ε := by
    calc
      _ ≤ ∫ s, E s+w s*ε := integral_mono (hRi.sub hGi).abs (hEi.add (hwi.mul_const ε)) hpt
      _ = _ := by rw [integral_add hEi (hwi.mul_const ε),integral_mul_const]
  have hfold := foldCircleDensity_l1_difference hRc.measurable hRi hGc.measurable hGi
  have heG : ∀ z, foldCircleDensity G z = foldCircleDensity w z*g ((n:ℤ) • z+β n) :=
    foldCircleDensity_mul_fast w g n (β n)
  simp_rw [heG] at hfold
  exact hfold.trans hbound |>.trans_lt (by dsimp only [E,y]; linarith)

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Filter Function
open scoped Topology BigOperators FourierTransform

lemma lawJitter_injOn {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : Continuous ρ) (hi : Integrable ρ) (hp : ∀ y, 0 < ρ y)
    (hm : ∫ y, ρ y = 1) (hδ : 0 < δ) : InjOn (lawJitter ρ c) (Ioo δ (1-δ)) := by
  intro a ha b hb he
  rw [lawJitter_eq_quantile c hδ ⟨ha.1.le,ha.2.le⟩,
    lawJitter_eq_quantile c hδ ⟨hb.1.le,hb.2.le⟩] at he
  have he' := congrArg (cumulative ρ) he
  rwa [cumulative_quantile hρ hi hp hm ⟨by linarith [ha.1],by linarith [ha.2]⟩,
    cumulative_quantile hρ hi hp hm ⟨by linarith [hb.1],by linarith [hb.2]⟩] at he'

/-- The inverse-branch Jacobian is exactly the realized quantile density,
not merely some density representing the same measure. -/
lemma lawJitter_branchKernel {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) (hδ : 0 < δ)
    (w : ℝ → ℝ) (y s : ℝ) :
    branchKernel (Ioo δ (1-δ)) (lawJitter ρ c) (fun p : ℝ × ℝ => w p.2*c.ψ p.1^2) (y,s) =
      w s*lawDensity ρ c y := by
  classical
  by_cases hy : y ∈ lawJitter ρ c '' Ioo δ (1-δ)
  · let a := invFunOn (lawJitter ρ c) (Ioo δ (1-δ)) y
    have ha : a ∈ Ioo δ (1-δ) := (invFunOn_pos hy).1
    have hay : lawJitter ρ c a = y := (invFunOn_pos hy).2
    have hqay : quantile ρ a = y :=
      (lawJitter_eq_quantile c hδ ⟨ha.1.le,ha.2.le⟩).symm.trans hay
    have hca : cumulative ρ y = a := by
      rw [← hqay]
      exact cumulative_quantile hρ.continuous hi hp hm ⟨by linarith [ha.1],by linarith [ha.2]⟩
    have hd : deriv (lawJitter ρ c) a = (ρ y)⁻¹ := by
      simpa only [hqay] using (lawJitter_deriv_pos c hρ hi hp hm hδ ha).1.deriv
    simp only [branchKernel,hy,if_pos]
    change w s*c.ψ a^2/|deriv (lawJitter ρ c) a| = w s*lawDensity ρ c y
    rw [hd,abs_of_pos (inv_pos.mpr (hp y)),div_inv_eq_mul,lawDensity,hca]
    ring
  · have hz : c.ψ (cumulative ρ y) = 0 := by
      by_contra hn
      have ha := c.ψ_support (subset_tsupport c.ψ hn)
      apply hy
      refine ⟨cumulative ρ y,ha,?_⟩
      rw [lawJitter_eq_quantile c hδ ⟨ha.1.le,ha.2.le⟩]
      exact quantile_cumulative hρ.continuous hi hp y
    simp [branchKernel,hy,lawDensity,hz]

lemma lawJitter_passageKernel {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) (hδ : 0 < δ)
    (w : ℝ → ℝ) (s y : ℝ) :
    passageBranchKernel (Ioo δ (1-δ)) (lawJitter ρ c)
      (fun p : ℝ × ℝ => w p.2*c.ψ p.1^2) s y =
      w s*scaledDensity (lawDensity ρ c) s y := by
  rw [passageBranchKernel_formula,lawJitter_branchKernel c hρ hi hp hm hδ]
  simp only [scaledDensity]
  ring

lemma lawJitter_fineKernel {ρ : ℝ → ℝ} {δ : ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) (hδ : 0 < δ)
    (w : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    fineResidueKernel (passageBranchKernel (Ioo δ (1-δ)) (lawJitter ρ c)
      (fun p : ℝ × ℝ => w p.2*c.ψ p.1^2)) 1 0 n s =
      w s*foldCircleDensity (scaledDensity (lawDensity ρ c) s) (((n:ℝ)*s:ℝ):UnitAddCircle) := by
  simp only [fineResidueKernel,lawJitter_passageKernel c hρ hi hp hm hδ,
    Int.cast_zero,sub_zero,Nat.cast_one,mul_one,tsum_mul_left,foldCircleDensity_coe_all]
  congr 1
  have he := (Equiv.neg ℤ).tsum_eq (fun k : ℤ => scaledDensity (lawDensity ρ c) s ((n:ℝ)*s+k))
  simpa only [Equiv.neg_apply,Int.cast_neg,sub_eq_add_neg] using he

lemma stationaryWeight_modulus_independent {A : UnitAddCircle → ℝ → ℂ}
    (hA : ∀ a x, ‖A a x‖ = ‖A 0 x‖) (C : Set ℝ) (V : ℝ → ℝ) (a : UnitAddCircle) :
    stationaryWeight C V (A a) = stationaryWeight C V (A 0) := by
  unfold stationaryWeight
  congr 1
  funext x
  rw [hA a x]

lemma stationaryCutoffLift_modulus_independent {A : UnitAddCircle → ℝ → ℂ}
    (hA : ∀ a x, ‖A a x‖ = ‖A 0 x‖) (C : Set ℝ) (V ψ : ℝ → ℝ) :
    stationaryCutoffLift C V (fun p : ℝ × ℝ => A (p.2:UnitAddCircle) p.1) ψ =
      fun p : ℝ × ℝ => stationaryWeight C V (A 0) p.2*ψ p.1^2 := by
  funext p
  simp only [stationaryCutoffLift,stationaryWeight_modulus_independent hA]
  ring

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Filter Function
open scoped Topology BigOperators FourierTransform

lemma stationaryWeight_nonneg (C : Set ℝ) (V : ℝ → ℝ) (A : ℝ → ℂ) (s : ℝ) :
    0 ≤ stationaryWeight C V A s := by
  classical
  unfold stationaryWeight branchDensity
  simp only [Set.indicator_apply]
  split_ifs <;> positivity

lemma stationaryWeight_tsupport_subset {C K : Set ℝ} {V : ℝ → ℝ} {A : ℝ → ℂ}
    (hV : Continuous V) (hK : IsCompact K) (hA : support A ⊆ K) :
    tsupport (stationaryWeight C V A) ⊆ V '' K :=
  closure_minimal (stationaryWeight_support_subset hA) (hK.image hV).isClosed

lemma stationaryWeight_slice_regular {V : ℝ → ℝ} {m : ℤ}
    {l u R : ℝ} {A : UnitAddCircle → ℝ → ℂ}
    (hm : m ≠ 0) (hR : 0 < R)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (hA : Continuous A.uncurry) (hs : ∀ a, support (A a) ⊆ Icc l u)
    (h0 : 0 ∉ (fun x => (m:ℝ)*V x) '' Icc l u) :
    let w := stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A 0)
    Continuous w ∧ HasCompactSupport w ∧ 0 ∉ tsupport w := by
  have hb := scaled_speed_good_branch hm hR hV hdV
  have hc := stationaryWeight_signed_compact_continuous (contDiff_const.mul hV) hA hs hR hb.1 hb.2
  have hv : Continuous (fun x => (m:ℝ)*V x) := continuous_const.mul hV.continuous
  have ht := stationaryWeight_tsupport_subset (C := Icc (l-R) (u+R)) hv isCompact_Icc (hs 0)
  refine ⟨hc.1.comp (continuous_id.prodMk continuous_const),?_,fun hz => h0 (ht hz)⟩
  exact (isCompact_Icc.image hv).of_isClosed_subset (isClosed_tsupport _) ht

/-- Fully realized smooth quantile law: the exact branch kernel has the desired
signal, with both its missing mass and total variation error explicitly included. -/
theorem quantile_fine_signal_estimate {w ρ : ℝ → ℝ}
    (hw : Continuous w) (hwc : HasCompactSupport w) (hw0 : 0 ∉ tsupport w)
    (hwn : ∀ s, 0 ≤ w s)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |ρ y| ≤ C/(1+y^2)) {D : ℝ}
    (hF : ∀ v, D < |v| → 𝓕 (fun y => (ρ y : ℂ)) v = 0)
    {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8)
    {g : UnitAddCircle → ℝ} (hg : Continuous g) {ε : ℝ}
    (hideal : ∀ s ∈ support w, ∀ y, |foldCircleDensity (scaledDensity ρ s) y-g y| ≤ ε)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (∫ z,
      |foldCircleDensity (fineResidueKernel (passageBranchKernel (Ioo δ (1-δ)) (lawJitter ρ c)
        (fun p : ℝ × ℝ => w p.2*c.ψ p.1^2)) 1 0 n) z-
        foldCircleDensity w z*g ((n:ℤ) • z)| ∂AddCircle.haarAddCircle) <
      (∫ s, w s)*(4*δ+ε) + η := by
  have hq := (lawDensity_smooth c hρ hi).continuous
  have hqc := lawDensity_compact c hρ hi hp hm hδ hδ'
  have ht := realized_fold_signal_estimate hw hwc hw0 hwn hq hqc hρ.continuous hi hC hb hF
    hg hideal (fun _ => 0) hη
  have he : (∫ y, |lawDensity ρ c y-ρ y|) ≤ 4*δ := by
    simpa only [abs_sub_comm] using (lawDensity_error c hρ hi hp hm hδ hδ').2
  have hn : 0 ≤ ∫ s, w s := integral_nonneg hwn
  filter_upwards [ht] with n ht
  simp only [add_zero] at ht
  have heq : fineResidueKernel (passageBranchKernel (Ioo δ (1-δ)) (lawJitter ρ c)
      (fun p : ℝ × ℝ => w p.2*c.ψ p.1^2)) 1 0 n =
      fun s => w s*foldCircleDensity (scaledDensity (lawDensity ρ c) s) (((n:ℝ)*s:ℝ):UnitAddCircle) :=
    funext (lawJitter_fineKernel c hρ hi hp hm hδ w n)
  rw [heq]
  apply ht.trans_le
  nlinarith [mul_le_mul_of_nonneg_left he hn]

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Filter Function
open scoped Topology BigOperators FourierTransform

public def quantileCircleJitter {δ : ℝ} (ρ : ℝ → ℝ) (c : LawCutoffs δ) : UnitAddCircle → ℝ :=
  (periodize_periodic (fun a => c.ξ a*quantile ρ a)).lift

lemma quantileCircleJitter_coe {δ : ℝ} (ρ : ℝ → ℝ) (c : LawCutoffs δ) (a : ℝ) :
    quantileCircleJitter ρ c (a:UnitAddCircle) = lawJitter ρ c a := rfl

lemma continuous_quantileCircleJitter {δ : ℝ} {ρ : ℝ → ℝ} (c : LawCutoffs δ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hm : ∫ y, ρ y = 1) : Continuous (quantileCircleJitter ρ c) := by
  apply Continuous.quotient_lift
  exact (lawJitter_smooth c hρ hi hp hm).continuous

/-- The finite retained spectral density of one actual signed Fourier packet. -/
public def exactRetainedPacketDensity (I : Set ℝ) (J₀ : ℝ → ℝ) (ψ : UnitAddCircle → ℝ)
    (χ : ℝ → UnitAddCircle → ℝ) (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (S : Finset ℤ) (n : ℕ) : UnitAddCircle → ℝ :=
  foldCircleDensity (fun t => ∑ j ∈ S,
    unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
      (circleDensityLift 0 (retainedCircleWeight ψ χ
        (fun n j => exactPassageCoeff m (H n) A j) n j)) n j t)

lemma exactRetainedPacketDensity_integrable
    {I : Set ℝ} {J₀ : ℝ → ℝ} {ψ : UnitAddCircle → ℝ}
    {χ : ℝ → UnitAddCircle → ℝ} {m : ℤ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {A : UnitAddCircle × UnitAddCircle → ℂ} {S : Finset ℤ} {n : ℕ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀) (hIo : IsOpen I)
    (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    (hψ : Continuous ψ) (hχ : Continuous χ.uncurry)
    (hH : ∀ n, Continuous (H n)) (hA : Continuous A)
    (hn : 0 < n) (hS : ∀ j ∈ S, j ≠ 0) :
    Integrable (exactRetainedPacketDensity I J₀ ψ χ m H A S n) AddCircle.haarAddCircle := by
  have hreg (j : ℤ) (hj : j ∈ S) := retained_unfolded_regular hJ hIo hinj hd hψ hχ
    (fun n j => continuous_exactPassageCoeff (m := m) (hH n) hA j) 0 hn (hS j hj)
  exact integrable_foldCircleDensity
    (Finset.measurable_sum _ (fun j hj => (hreg j hj).1))
    (integrable_finsetSum _ (fun j hj => (hreg j hj).2))

lemma integral_abs_sub_triangle {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, |f x-h x| ∂μ) ≤ (∫ x, |f x-g x| ∂μ)+(∫ x, |g x-h x| ∂μ) := by
  calc
    _ ≤ ∫ x, |f x-g x|+|g x-h x| ∂μ :=
      integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
        (fun x => abs_sub_le _ _ _)
    _ = _ := integral_add (hf.sub hg).abs (hg.sub hh).abs

/-- Source transmission analytic assembly, for the actual retained signed
coefficients and actual smooth quantile jitter. The law's lost mass is counted.
The model bound has to be established for the ideal law; no passage limit is
assumed. Every sufficiently large integer works. -/
theorem exact_quantile_circle_spectral_estimate
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {Pr V : ℝ → ℝ} {m : ℤ} {Δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R : ℝ}
    (hm : m ≠ 0)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(Pr x+Δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hAd : Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ p.1) p.2))
    (hAr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ a, support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Pr)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv Pr = V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (h0 : 0 ∉ (fun x => (m:ℝ)*V x) '' Icc l u)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hΔt : Tendsto Δ atTop (𝓝 0))
    (hmod : ∀ a x, ‖A₀ a x‖ = ‖A₀ 0 x‖)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hρm : ∫ y, ρ y = 1)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |ρ y| ≤ C/(1+y^2)) {D : ℝ}
    (hF : ∀ v, D < |v| → 𝓕 (fun y => (ρ y : ℂ)) v = 0)
    {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8)
    {χ : ℝ → UnitAddCircle → ℝ}
    (hχc : Continuous χ.uncurry) (hcχ : HasCompactSupport χ.uncurry) (hzχ : ∀ a, χ 0 a = 0)
    (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s ≠ 0 → χ s a = 1)
    {g : UnitAddCircle → ℝ} (hg : Continuous g) {ε : ℝ}
    (hideal : ∀ s ∈ support (stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ 0)),
      ∀ y, |foldCircleDensity (scaledDensity ρ s) y-g y| ≤ ε)
    {η : ℝ} (hη : 0 < η) :
    let w := stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ 0)
    ∃ S : ℕ → Finset ℤ,
      (∀ n, 0 < n → ∀ j ∈ S n, j ≠ 0) ∧
      (∀ n, 0 < n → ∀ j ∉ S n, ∀ a, χ ((j:ℝ)/n) a = 0) ∧
      ∀ᶠ n : ℕ in atTop, (∫ z,
        |exactRetainedPacketDensity (Ioo δ (1-δ)) (lawJitter ρ c) (neutralCircleCutoff c)
          χ m H A (S n) n z - foldCircleDensity w z*g ((n:ℤ) • z)| ∂AddCircle.haarAddCircle) <
        (∫ s, w s)*(4*δ+ε)+η := by
  dsimp only
  let w := stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ 0)
  have hw := stationaryWeight_slice_regular hm hR hV hdV hAc
    (fun a => (hsupp a).trans Ioc_subset_Icc_self) h0
  have hJs := lawJitter_smooth c hρ hi hp hρm
  have hJinj := lawJitter_injOn c hρ.continuous hi hp hρm hδ
  have hJd : ∀ x ∈ Ioo δ (1-δ), deriv (lawJitter ρ c) x ≠ 0 := by
    intro x hx
    obtain ⟨hh,hp⟩ := lawJitter_deriv_pos c hρ hi hp hρm hδ hx
    rw [hh.deriv]
    exact hp.ne'
  have hψs : tsupport c.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) := by
    intro x hx
    have hh := c.ψ_support hx
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
  have heψ : ∀ x ∈ Ioc (0:ℝ) (0+1), c.ψ x = neutralCircleCutoff c (x:UnitAddCircle) := by
    intro x hx
    exact (lawPsi_eq c hδ ⟨hx.1.le,by simpa using hx.2⟩).symm
  obtain ⟨S,hSN,hST,ht⟩ := exact_passage_circle_spectral_limit hm hH hA hA₀ hAc hAd hAr
    hsupp hlo huo hlu hR hPr hV hPV hdV h0 hHc hAcont hΔt hJs isOpen_Ioo hJinj hJd
    (continuous_quantileCircleJitter c hρ hi hp hρm).measurable
    (fun x _ => quantileCircleJitter_coe ρ c x) c.ψ_smooth c.ψ_compact hψs heψ
    (continuous_neutralCircleCutoff c) hχc hcχ hzχ (neutralCircleCutoff_bounds c hδ) hχ hχW
    (by norm_num : 0 < (1:ℕ)) 0
  simp only [Nat.cast_one,mul_one,zero_add] at hSN hST ht
  refine ⟨S,hSN,hST,?_⟩
  have hweight := stationaryCutoffLift_modulus_independent hmod (Icc (l-R) (u+R))
    (fun x => (m:ℝ)*V x) c.ψ
  rw [hweight] at ht
  let K : ℕ → UnitAddCircle → ℝ := fun n => foldCircleDensity (fineResidueKernel
    (passageBranchKernel (Ioo δ (1-δ)) (lawJitter ρ c) (fun p : ℝ × ℝ => w p.2*c.ψ p.1^2)) 1 0 n)
  have ht' : Tendsto (fun n => ∫ z,
      |exactRetainedPacketDensity (Ioo δ (1-δ)) (lawJitter ρ c) (neutralCircleCutoff c)
        χ m H A (S n) n z-K n z| ∂AddCircle.haarAddCircle) atTop (𝓝 0) := ht
  have h2 := quantile_fine_signal_estimate hw.1 hw.2.1 hw.2.2
    (stationaryWeight_nonneg _ _ _) hρ hi hp hρm hC hb hF c hδ hδ' hg hideal (half_pos hη)
  filter_upwards [ht'.eventually (eventually_lt_nhds (half_pos hη)),h2,eventually_gt_atTop (0:ℕ)]
    with n hn hn2 hnpos
  have hDi := exactRetainedPacketDensity_integrable (m := m) hJs isOpen_Ioo hJinj hJd
    (continuous_neutralCircleCutoff c) hχc hHc hAcont hnpos (hSN n hnpos)
  have hqc := (lawDensity_smooth c hρ hi).continuous
  have hqcomp := lawDensity_compact c hρ hi hp hρm hδ hδ'
  have hK : K n = foldCircleDensity (fun s => w s*foldCircleDensity (scaledDensity (lawDensity ρ c) s)
      (((n:ℝ)*s:ℝ):UnitAddCircle)) := by
    dsimp only [K]
    congr 1
    exact funext (lawJitter_fineKernel c hρ hi hp hρm hδ w n)
  have hRcont : Continuous (fun s => w s*foldCircleDensity (scaledDensity (lawDensity ρ c) s)
      (((n:ℝ)*s:ℝ):UnitAddCircle)) := by
    simpa only [add_zero] using continuous_weighted_fast_compact hw.1 hw.2.2 hqc hqcomp n 0
  have hKi : Integrable (K n) AddCircle.haarAddCircle := by
    rw [hK]
    exact integrable_foldCircleDensity hRcont.measurable
      (hRcont.integrable_of_hasCompactSupport hw.2.1.mul_right)
  have hGcont : Continuous (fun s : ℝ => w s*g (((n:ℝ)*s:ℝ):UnitAddCircle)) :=
    hw.1.mul (hg.comp ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)))
  have hG : (fun z => foldCircleDensity w z*g ((n:ℤ) • z)) =
      foldCircleDensity (fun s => w s*g (((n:ℝ)*s:ℝ):UnitAddCircle)) := by
    funext z
    simpa only [add_zero] using (foldCircleDensity_mul_fast w g n 0 z).symm
  have hGi : Integrable (fun z => foldCircleDensity w z*g ((n:ℤ) • z)) AddCircle.haarAddCircle := by
    rw [hG]
    exact integrable_foldCircleDensity hGcont.measurable
      (hGcont.integrable_of_hasCompactSupport hw.2.1.mul_right)
  have hh := integral_abs_sub_triangle hDi hKi hGi
  exact hh.trans_lt (by change _ < _ at hn2; linarith)

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Filter Function
open scoped Topology BigOperators FourierTransform

/-- The exact three-mode index signal, in the source's positive-moment convention. -/
public noncomputable def signalCircleModel (P : ℕ) (γ B : ℝ) (d : ℝ → ℂ) (m : ℤ) (z : UnitAddCircle) : ℝ := by
  classical
  exact 1+2*((if IsUnit (m : ZMod P) then (γ:ℂ)*d ((m:ℝ)/B) else 0)*fourier (-1) z).re

lemma continuous_signalCircleModel (P : ℕ) (γ B : ℝ) (d : ℝ → ℂ) (m : ℤ) :
    Continuous (signalCircleModel P γ B d m) := by
  unfold signalCircleModel
  fun_prop

lemma signalCircleModel_uniform_on_weight {α B b D : ℝ}
    (hα : 0 < α) (hαb : α < b) (hαD : α ≤ D) (hB : 0 < B) (hb : 0 < b)
    {L : ℕ} (hL : D/b < L) (γ : ℝ) {d : ℝ → ℂ}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) (hcomp : HasCompactSupport d)
    (hr : ∀ v, d (-v) = starRingEnd ℂ (d v)) (h0 : d 0 = 0)
    (hs : Function.support d ⊆ Icc (-D) D) (m : ℤ) (hm : b ≤ |(m:ℝ)/B|)
    (hbound : ∀ h R, signalBaseline α R/(2*signalPrimeProduct L) ≤
        signalJoint α γ d (signalPrimeProduct L) h R ∧
      signalJoint α γ d (signalPrimeProduct L) h R ≤
        3*signalBaseline α R/(2*signalPrimeProduct L))
    {φ : ℝ → ℝ} {K C : Set ℝ} {A : ℝ → ℂ}
    (hA : support A ⊆ K) {V₀ : ℝ} (hV : ∀ x ∈ K, |φ x| ≤ V₀) :
    ∀ ε > 0, ∀ᶠ c : ℝ in atTop,
      ∀ s ∈ support (stationaryWeight C (fun x => (m:ℝ)*(c+φ x)) A), ∀ y,
      |foldCircleDensity (scaledDensity (signalJitter α γ d (signalPrimeProduct L) B c) s) y-
        signalCircleModel (signalPrimeProduct L) γ B d m y| ≤ ε := by
  classical
  intro ε hε
  filter_upwards [signalJitter_periodic_approximation hα hαb hαD hB hb hL γ hd hcomp hr
    h0 hs m hm hbound V₀ ε hε] with c hc
  intro s hs y
  obtain ⟨x,hx,rfl⟩ := stationaryWeight_support_subset hA hs
  induction y using Quotient.inductionOn with | h y =>
    have ht := hc (φ x) (hV x hx) y
    rw [← Complex.ofReal_tsum] at ht
    let a : ℂ := (if IsUnit (m : ZMod (signalPrimeProduct L)) then
      (γ:ℂ)*d ((m:ℝ)/B) else 0)*fourier (-1) (y:UnitAddCircle)
    have he : (1 : ℂ)+2*(a.re : ℂ) =
        (signalCircleModel (signalPrimeProduct L) γ B d m (y:UnitAddCircle) : ℂ) := by
      norm_num [signalCircleModel, a]
    change dist _ ((1 : ℂ)+2*(a.re : ℂ)) < ε at ht
    rw [he,Complex.isometry_ofReal.dist_eq,Real.dist_eq] at ht
    simpa only [foldCircleDensity_coe_all,periodizedReal] using ht.le

/-- All the analytic prerequisites of the actual signal law, including mass one,
are consequences of the explicit positive joint law. -/
lemma signalJitter_law_regular {α B c D γ : ℝ}
    (hα : 0 < α) (hB : 0 < B) (hc : 0 < c) (hαD : α ≤ D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hcomp : HasCompactSupport d) (hr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (h0 : d 0 = 0) (hs : Function.support d ⊆ Icc (-D) D) (P : ℕ) [NeZero P]
    (hbound : ∀ h R, signalBaseline α R/(2*P) ≤ signalJoint α γ d P h R ∧
      signalJoint α γ d P h R ≤ 3*signalBaseline α R/(2*P)) :
    let ρ := signalJitter α γ d P B c
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧ Integrable ρ ∧
      (∀ y, 0 < ρ y) ∧ (∫ y, ρ y = 1) ∧
      ∃ C > 0, (∀ y, |ρ y| ≤ C/(1+y^2)) ∧
        ∀ v, c*B*D < |v| → 𝓕 (fun y => (ρ y : ℂ)) v = 0 := by
  dsimp only
  obtain ⟨a,C,_ha,hC,hCb⟩ := signalJitter_quadratic_tails hα hB hc P hbound
  refine ⟨signalJitter_smooth hα γ hd hcomp P B c,
    signalJitter_integrable hα hB hc γ hd hcomp P,
    signalJitter_pos hα hB hc P hbound,?_,C,hC,?_,?_⟩
  · exact integral_signalJitter hα hB hc γ hd hcomp hr h0 P
  · intro y
    rw [abs_of_pos (signalJitter_pos hα hB hc P hbound y)]
    exact (hCb y).2
  · intro v hv
    have ht := signalJitter_fourierInv_support hα hB hc hαD γ hd hcomp hr hs P
      (v := -v) (by simpa only [abs_neg] using hv)
    simpa only [Real.fourierInv_eq_fourier_neg,neg_neg] using ht

end ThreeTorus

end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.NeutralSupport ===
section

namespace OAI

/-! Neutral lattice sampling, retained support, and stationary image separation. -/

section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ThreeTorus

lemma cell_sample_error {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a : ℝ) :
    |f a - ∫ x in a..a+1, f x| ≤ ∫ x in a..a+1, |deriv f x| := by
  have hc : Continuous (fun x => |deriv f x|) := (hf.continuous_deriv (by norm_num)).abs
  have hbound (x : ℝ) (hx : x ∈ Icc a (a+1)) :
      |f a-f x| ≤ ∫ t in a..a+1, |deriv f t| := by
    have hFTC := intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hf.differentiable (by norm_num) t)
      ((hf.continuous_deriv (by norm_num)).intervalIntegrable (a := a) (b := x))
    calc
      _ = |∫ t in a..x, deriv f t| := by rw [hFTC, abs_sub_comm]
      _ ≤ ∫ t in a..x, |deriv f t| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm hx.1 (f := deriv f)
      _ ≤ ∫ t in a..a+1, |deriv f t| := by
        exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) (hc.intervalIntegrable _ _)
  calc
    _ = |∫ x in a..a+1, (f a-f x)| := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.continuous.intervalIntegrable _ _)]
      simp
    _ ≤ ∫ x in a..a+1, |f a-f x| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (by linarith : a ≤ a+1)
        (f := fun x => f a-f x)
    _ ≤ ∫ _ in a..a+1, (∫ t in a..a+1, |deriv f t|) :=
      intervalIntegral.integral_mono_on (by linarith) ((continuous_const.sub hf.continuous).abs.intervalIntegrable _ _)
        intervalIntegrable_const hbound
    _ = _ := by simp

/-- Arbitrary-offset unit lattice estimate, before scaling to the neutral refresh mesh. -/
lemma lattice_sample_error {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hi : Integrable f) (hdi : Integrable (fun x => |deriv f x|)) (a : ℝ) :
    Summable (fun j : ℤ => f (a+j)) ∧
      |(∑' j : ℤ, f (a+j)) - ∫ x, f x| ≤ ∫ x, |deriv f x| := by
  let c (j : ℤ) := ∫ x in (a+j)..(a+j+1), f x
  let b (j : ℤ) := ∫ x in (a+j)..(a+j+1), |deriv f x|
  let e (j : ℤ) := f (a+j)-c j
  have hc : HasSum c (∫ x, f x) := hi.hasSum_intervalIntegral a
  have hb : HasSum b (∫ x, |deriv f x|) := hdi.hasSum_intervalIntegral a
  have heB (j : ℤ) : ‖e j‖ ≤ b j := by
    exact cell_sample_error hf (a+j)
  have he : Summable e := hb.summable.of_norm_bounded heB
  have hid (j : ℤ) : e j+c j = f (a+j) := by dsimp [e,c]; ring
  have hsum : HasSum (fun j : ℤ => f (a+j)) ((∑' j, e j)+(∫ x, f x)) :=
    (he.hasSum.add hc).congr_fun (fun j => (hid j).symm)
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, add_sub_cancel_right]
  calc
    _ ≤ ∑' j, ‖e j‖ := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm he.norm
    _ ≤ ∑' j, b j := he.norm.tsum_le_tsum heB hb.summable
    _ = _ := hb.tsum_eq

/-- The mesh version of the arbitrary-offset Riemann estimate in neutral refresh. -/
lemma mesh_sample_error {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hi : Integrable f) (hdi : Integrable (fun x => |deriv f x|))
    {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Summable (fun j : ℤ => f (a+h*j)) ∧
      |h*(∑' j : ℤ, f (a+h*j)) - ∫ x, f x| ≤ h*∫ x, |deriv f x| := by
  let g : ℝ → ℝ := fun x => f (h*x)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.mul contDiff_id)
  have hgi : Integrable g := hi.comp_mul_left' hh.ne'
  have hd (x : ℝ) : deriv g x = deriv f (h*x)*h := by
    simpa only [g, Function.comp_def, mul_one] using (((hf.differentiable (by norm_num) (h*x)).hasDerivAt).comp x
      ((hasDerivAt_id x).const_mul h)).deriv
  have hdgi : Integrable (fun x => |deriv g x|) := by
    simp_rw [hd, abs_mul, abs_of_pos hh]
    exact (hdi.comp_mul_left' hh.ne').mul_const h
  have hid (j : ℤ) : g (a/h+j) = f (a+h*j) := by
    dsimp [g]; congr 1; field_simp
  obtain ⟨hs,hb⟩ := lattice_sample_error hg hgi hdgi (a/h)
  simp_rw [hid] at hs hb
  refine ⟨hs, ?_⟩
  have hgint : (∫ x, g x) = h⁻¹*(∫ x, f x) := by
    exact (Measure.integral_comp_mul_left f h).trans (by rw [abs_of_pos (inv_pos.mpr hh)]; rfl)
  have hdint : (∫ x, |deriv g x|) = ∫ x, |deriv f x| := by
    simp_rw [hd, abs_mul, abs_of_pos hh]
    rw [integral_mul_const, Measure.integral_comp_mul_left (fun x => |deriv f x|) h]
    rw [abs_of_pos (inv_pos.mpr hh)]
    simp only [smul_eq_mul]
    field_simp
  rw [hgint, hdint] at hb
  calc
    _ = |h*((∑' j : ℤ, f (a+h*j)) - h⁻¹*(∫ x, f x))| := by
      congr 1
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
    _ = h*|(∑' j : ℤ, f (a+h*j)) - h⁻¹*(∫ x, f x)| := by
      rw [abs_mul, abs_of_pos hh]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hh.le

/-- Exact normalization for a residue class of the neutral refresh lattice. -/
lemma neutral_residue_riemann_error {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hi : Integrable f) (hdi : Integrable (fun x => |deriv f x|))
    {P s L : ℝ} (hP : 0 < P) (hs : 0 < s) (hL : 0 < L) (a : ℝ) :
    |(s*L)⁻¹*(∑' j : ℤ, f (a+P/(s*L)*j)) - P⁻¹*(∫ x, f x)|
      ≤ (s*L)⁻¹*(∫ x, |deriv f x|) := by
  have hh : 0 < P/(s*L) := by positivity
  have hb := (mesh_sample_error hf hi hdi hh a).2
  calc
    _ = |P⁻¹*((P/(s*L))*(∑' j : ℤ, f (a+P/(s*L)*j)) - ∫ x, f x)| := by
      congr 1
      field_simp
    _ = P⁻¹*|(P/(s*L))*(∑' j : ℤ, f (a+P/(s*L)*j)) - ∫ x, f x| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hP)]
    _ ≤ P⁻¹*((P/(s*L))*(∫ x, |deriv f x|)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Function Filter
open scoped Topology NNReal

/-- Mesh reversal uses the actual integer negation bijection; negative old
angular indices have the same arbitrary-offset Riemann estimate. -/
lemma signed_mesh_sample_error {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hi : Integrable f) (hdi : Integrable (fun x => |deriv f x|))
    {h : ℝ} (hh : h ≠ 0) (a : ℝ) :
    Summable (fun j : ℤ => f (a+h*j)) ∧
      |(|h| *(∑' j : ℤ, f (a+h*j))) - ∫ x, f x| ≤ |h| *∫ x, |deriv f x| := by
  rcases lt_or_gt_of_ne hh with hh | hh
  · obtain ⟨hs,hb⟩ := mesh_sample_error hf hi hdi (h := -h) (by linarith) a
    have he (j : ℤ) : f (a+h*j) = f (a+(-h)*(-j:ℤ)) := by
      push_cast; congr 1; ring
    have ht : (∑' j : ℤ, f (a+h*j)) = ∑' j : ℤ, f (a+(-h)*j) := by
      simp_rw [he]
      exact (Equiv.neg ℤ).tsum_eq (fun j : ℤ => f (a+(-h)*j))
    refine ⟨?_,?_⟩
    · simpa only [Function.comp_def, he] using hs.comp_injective (neg_injective : Injective (Neg.neg : ℤ → ℤ))
    · rw [abs_of_neg hh,ht]
      exact hb
  · simpa only [abs_of_pos hh] using mesh_sample_error hf hi hdi hh a

/-- Exact signed normalization, with arbitrary offset and arbitrary positive
integer residue spacing. This is source (neutral-riemann-error). -/
lemma signed_neutral_residue_error {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hi : Integrable f) (hdi : Integrable (fun x => |deriv f x|))
    {P s L : ℝ} (hP : 0 < P) (hs : s ≠ 0) (hL : 0 < L) (y β : ℝ) :
    Summable (fun j : ℤ => (|s| *L)⁻¹*f (((y+j*P)/s-β)/L)) ∧
      |(∑' j : ℤ, (|s| *L)⁻¹*f (((y+j*P)/s-β)/L))-
          P⁻¹*(∫ a, f a)| ≤ (|s| *L)⁻¹*(∫ a, |deriv f a|) := by
  have hh : P/(s*L) ≠ 0 := div_ne_zero hP.ne' (mul_ne_zero hs hL.ne')
  obtain ⟨hsum,hb⟩ := signed_mesh_sample_error hf hi hdi hh ((y/s-β)/L)
  have hi' (j : ℤ) : (y/s-β)/L+(P/(s*L))*j = ((y+j*P)/s-β)/L := by ring
  simp_rw [hi'] at hsum hb
  have hab : |P/(s*L)| = P/(|s| *L) := by rw [abs_div,abs_mul,abs_of_pos hP,abs_of_pos hL]
  rw [hab] at hb
  refine ⟨hsum.mul_left _,?_⟩
  rw [tsum_mul_left]
  calc
    _ = |P⁻¹*((P/(|s| *L))*(∑' j : ℤ, f (((y+j*P)/s-β)/L)) - ∫ a, f a)| := by
      generalize (∑' j : ℤ, f (((y+j*P)/s-β)/L)) = S
      congr 1; field_simp
    _ = P⁻¹*|(P/(|s| *L))*(∑' j : ℤ, f (((y+j*P)/s-β)/L)) - ∫ a, f a| := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hP)]
    _ ≤ P⁻¹*((P/(|s| *L))*(∫ a, |deriv f a|)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

lemma fine_affine_neutral_error {F : ℝ × ℝ → ℝ} {P n : ℕ} {h : ℤ} {L s : ℝ}
    (hP : 0 < P) (hs : s ≠ 0) (hL : 0 < L) (β : ℝ)
    (hF : ContDiff ℝ 1 (fun a => F (s,a)))
    (hi : Integrable (fun a => F (s,a)))
    (hd : Integrable (fun a => |deriv (fun a => F (s,a)) a|)) :
    |fineResidueKernel (affineKernel F L β) P h n s-
      (P:ℝ)⁻¹*(∫ a, F (s,a))| ≤
      (|s| *L)⁻¹*(∫ a, |deriv (fun a => F (s,a)) a|) := by
  have hh := (signed_neutral_residue_error (P := (P:ℝ)) hF hi hd (by exact_mod_cast hP) hs hL
    ((n:ℝ)*s-h) β).2
  have he : fineResidueKernel (affineKernel F L β) P h n s =
      ∑' j : ℤ, (|s| *L)⁻¹*F (s,((((n:ℝ)*s-h)+j*P)/s-β)/L) := by
    unfold fineResidueKernel affineKernel
    have ht := (Equiv.neg ℤ).tsum_eq
      (fun j : ℤ => (|s| *L)⁻¹*F (s,((((n:ℝ)*s-h)+j*P)/s-β)/L))
    convert ht using 1
    apply tsum_congr
    intro j
    simp only [Equiv.neg_apply,Int.cast_neg]
    congr 3; ring
  rw [he]
  exact hh

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Function Filter
open scoped Topology NNReal

lemma compact_slice_tsupport {F : ℝ × ℝ → ℝ} {D : ℝ}
    (hFa : ∀ s a, D < |a| → F (s,a) = 0) (s : ℝ) :
    tsupport (fun a => F (s,a)) ⊆ Icc (-D) D := by
  apply closure_minimal _ isClosed_Icc
  intro a ha
  by_contra hn
  exact ha (hFa s a (lt_of_not_ge (by simpa only [mem_Icc,← abs_le] using hn)))

lemma compact_slice_support {F : ℝ × ℝ → ℝ} {D : ℝ}
    (hFa : ∀ s a, D < |a| → F (s,a) = 0) (s : ℝ) :
    HasCompactSupport (fun a => F (s,a)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (compact_slice_tsupport hFa s)

lemma compact_slice_derivative_bound {F : ℝ × ℝ → ℝ} {D : ℝ} {C : ℝ≥0}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hFa : ∀ s a, D < |a| → F (s,a) = 0) (hD : 0 ≤ D)
    (hC : LipschitzWith C F) (s : ℝ) :
    Integrable (fun a => F (s,a)) ∧
    Integrable (fun a => |deriv (fun a => F (s,a)) a|) ∧
    (∫ a, |deriv (fun a => F (s,a)) a|) ≤ 2*D*C := by
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a => F (s,a)) :=
    hF.comp ((contDiff_const (c := s)).prodMk contDiff_id)
  have hc := compact_slice_support hFa s
  have hfd : Continuous (deriv (fun a => F (s,a))) := hf.continuous_deriv (by simp)
  have hdi : Integrable (fun a => |deriv (fun a => F (s,a)) a|) :=
    hfd.abs.integrable_of_hasCompactSupport (hc.deriv.comp_left (abs_zero))
  have hl : LipschitzWith C (fun a => F (s,a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hC.dist_le_mul (s,a) (s,b)
  refine ⟨hf.continuous.integrable_of_hasCompactSupport hc,hdi,?_⟩
  have hzero (a : ℝ) (ha : a ∉ Icc (-D) D) : deriv (fun a => F (s,a)) a = 0 := by
    by_contra hn
    exact ha (compact_slice_tsupport hFa s (support_deriv_subset hn))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-D) D)
    (f := fun a => |deriv (fun a => F (s,a)) a|) (fun a ha => by rw [hzero a ha,abs_zero])]
  calc
    _ ≤ ∫ _ in Icc (-D) D, (C:ℝ) :=
      setIntegral_mono_on hdi.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
        (fun a _ => by simpa only [← Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := a) hl)
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : -D ≤ D)]
      simp only [smul_eq_mul]
      ring

lemma compact_slice_integral_continuous {F : ℝ × ℝ → ℝ} {D : ℝ}
    (hF : Continuous F) (hFa : ∀ s a, D < |a| → F (s,a) = 0) :
    Continuous (fun s => ∫ a, F (s,a)) := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k := Icc (-D) D) isCompact_Icc
  · exact hF.continuousOn
  · intro s a _ ha
    exact hFa s a (lt_of_not_ge (by simpa only [mem_Icc,← abs_le] using ha))

lemma fine_affine_neutral_uniform {F : ℝ × ℝ → ℝ} {P n : ℕ} {h : ℤ}
    {D ε L : ℝ} {C : ℝ≥0}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hFa : ∀ s a, D < |a| → F (s,a) = 0) (hD : 0 ≤ D)
    (hC : LipschitzWith C F) (hε : 0 < ε)
    (hz : ∀ s a, |s| < ε → F (s,a) = 0)
    (hP : 0 < P) (hL : 0 < L) (β s : ℝ) :
    |fineResidueKernel (affineKernel F L β) P h n s-
      (P:ℝ)⁻¹*(∫ a, F (s,a))| ≤ (ε*L)⁻¹*(2*D*C) := by
  by_cases hs : |s| < ε
  · have he : (∫ a, F (s,a)) = 0 := by simp [hz s _ hs]
    have hk : fineResidueKernel (affineKernel F L β) P h n s = 0 := by
      unfold fineResidueKernel affineKernel
      simp [hz s _ hs]
    rw [hk,he,mul_zero,sub_self,abs_zero]
    positivity
  · have hsε : ε ≤ |s| := le_of_not_gt hs
    have hs0 : s ≠ 0 := by intro hh; simp [hh] at hsε; linarith
    obtain ⟨hi,hd,hb⟩ := compact_slice_derivative_bound hF hFa hD hC s
    calc
      _ ≤ (|s| *L)⁻¹*(∫ a, |deriv (fun a => F (s,a)) a|) :=
        fine_affine_neutral_error hP hs0 hL β
          ((hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) hi hd
      _ ≤ (|s| *L)⁻¹*(2*D*C) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hsε hL.le)) (by positivity)

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Function Filter
open scoped Topology NNReal

lemma fine_affine_neutral_l1_error {F : ℝ × ℝ → ℝ} {P n : ℕ} {h : ℤ}
    {A D ε L : ℝ} {C : ℝ≥0}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hFs : ∀ s a, A < |s| → F (s,a) = 0) (hA : 0 ≤ A)
    (hFa : ∀ s a, D < |a| → F (s,a) = 0) (hD : 0 ≤ D)
    (hC : LipschitzWith C F) (hε : 0 < ε)
    (hz : ∀ s a, |s| < ε → F (s,a) = 0)
    (hn : 0 < n) (hP : 0 < P) (hL : 0 < L) (β : ℝ) :
    (∫ s, |fineResidueKernel (affineKernel F L β) P h n s-
      (P:ℝ)⁻¹*(∫ a, F (s,a))|) ≤ (2*A)*((ε*L)⁻¹*(2*D*C)) := by
  obtain ⟨M,hM⟩ := exists_nat_ge (A*(L*D+|β|))
  have hk := fineResidueKernel_regular (h := h) (n := n)
    (affineKernel_smooth (L := L) (β := β) hF hε hz).continuous
    (show 0 < max A 1 from lt_max_of_lt_right zero_lt_one)
    (fun s y hh => affineKernel_eq_zero_s hFs (lt_of_le_of_lt (le_max_left _ _) hh))
    (fun s y hh => affineKernel_eq_zero_y hL hA hD hFs hFa (lt_of_le_of_lt hM hh)) hn hP
  have hZ := compact_slice_integral_continuous hF.continuous hFa
  have hcZ : HasCompactSupport (fun s => ∫ a, F (s,a)) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -A) (b := A))
    intro s hs
    have hab : A < |s| := lt_of_not_ge (by simpa only [mem_Icc,← abs_le] using hs)
    simp [hFs s _ hab]
  have hi := (hk.2.sub ((hZ.integrable_of_hasCompactSupport hcZ).const_mul (P:ℝ)⁻¹)).abs
  have hzero (s : ℝ) (hs : s ∉ Icc (-A) A) :
      |fineResidueKernel (affineKernel F L β) P h n s-(P:ℝ)⁻¹*(∫ a, F (s,a))| = 0 := by
    have hab : A < |s| := lt_of_not_ge (by simpa only [mem_Icc,← abs_le] using hs)
    rw [fineResidueKernel_eq_zero (fun s y hh => affineKernel_eq_zero_s hFs hh) hab]
    simp [hFs s _ hab]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-A) A) hzero]
  calc
    _ ≤ ∫ _ in Icc (-A) A, (ε*L)⁻¹*(2*D*C) :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
        (fun s _ => fine_affine_neutral_uniform hF hFa hD hC hε hz hP hL β s)
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : -A ≤ A)]
      simp only [smul_eq_mul]
      ring

lemma compact_rect_bounds {F : ℝ × ℝ → ℝ} (hc : HasCompactSupport F) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
      (∀ s a, A < |s| → F (s,a) = 0) ∧ (∀ s a, D < |a| → F (s,a) = 0) := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R 0,max R 0,le_max_right _ _,le_max_right _ _,?_,?_⟩
  · intro s a hs
    by_contra hn
    have hh := hR (subset_tsupport _ hn)
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] at hh
    have hh' : |s| ≤ R := by simpa only [Real.norm_eq_abs] using (le_max_left ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hh'.trans (le_max_left _ _))) hs
  · intro s a hs
    by_contra hn
    have hh := hR (subset_tsupport _ hn)
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] at hh
    have hh' : |a| ≤ R := by simpa only [Real.norm_eq_abs] using (le_max_right ‖s‖ ‖a‖).trans hh
    exact (not_lt_of_ge (hh'.trans (le_max_left _ _))) hs

/-- Uniform residue equalization for actual compact smooth stationary weight.
One slope is chosen before the passage integer, with all lattice phases,
all residues, and both signs controlled. -/
lemma neutral_fine_l1_bound {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hcF : HasCompactSupport F)
    {ε : ℝ} (hε : 0 < ε) (hz : ∀ s a, |s| < ε → F (s,a) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P n : ℕ}, 0 < P → 0 < n → ∀ h : ℤ, ∀ L : ℝ, 0 < L → ∀ β : ℝ,
      (∫ s, |fineResidueKernel (affineKernel F L β) P h n s-
        (P:ℝ)⁻¹*(∫ a, F (s,a))|) ≤ C/L := by
  obtain ⟨A,D,hA,hD,hFs,hFa⟩ := compact_rect_bounds hcF
  obtain ⟨C,hC⟩ := compact_smooth_lipschitz hF hcF
  refine ⟨(2*A)*(2*D*C)/ε,by positivity,?_⟩
  intro P n hP hn h L hL β
  have hb := fine_affine_neutral_l1_error (h := h) hF hFs hA hFa hD hC hε hz hn hP hL β
  convert hb using 1; ring

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Function Filter
open scoped Topology NNReal

lemma deriv_affine_on {I : Set ℝ} {J : ℝ → ℝ} {L β : ℝ}
    (hIo : IsOpen I) (he : ∀ a ∈ I, J a = L*a+β) {a : ℝ} (ha : a ∈ I) :
    deriv J a = L := by
  have hev : J =ᶠ[𝓝 a] (fun x => L*x+β) := by
    filter_upwards [hIo.mem_nhds ha] with x hx using he x hx
  rw [hev.deriv_eq]
  simp

/-- The branch is the actual inverse of the affine jitter on the good arc.
Off that image both sides vanish because the old stationary weight is cut off. -/
lemma branchKernel_affine_on {I : Set ℝ} {J : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {L β : ℝ}
    (hIo : IsOpen I) (hL : 0 < L) (he : ∀ a ∈ I, J a = L*a+β)
    (hs : tsupport F ⊆ I ×ˢ univ) (y s : ℝ) :
    branchKernel I J F (y,s) = L⁻¹*F ((y-β)/L,s) := by
  classical
  have hinj : InjOn J I := by
    intro a ha b hb hab
    rw [he a ha,he b hb] at hab
    nlinarith
  by_cases hy : y ∈ J '' I
  · obtain ⟨a,ha,rfl⟩ := hy
    have hg := hinj.leftInvOn_invFunOn ha
    have ht : (J a-β)/L = a := by rw [he a ha]; field_simp; ring
    rw [branchKernel,if_pos (mem_image_of_mem J ha),hg,deriv_affine_on hIo he ha,
      abs_of_pos hL,ht]
    ring
  · have ha : (y-β)/L ∉ I := by
      intro hh
      apply hy
      refine ⟨(y-β)/L,hh,?_⟩
      rw [he _ hh]
      field_simp
      ring
    have hz : F ((y-β)/L,s) = 0 := by
      by_contra hn
      exact ha (hs (subset_tsupport _ hn)).1
    rw [branchKernel,if_neg hy,hz,mul_zero]

lemma passageBranchKernel_affine_on {I : Set ℝ} {J : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {L β : ℝ}
    (hIo : IsOpen I) (hL : 0 < L) (he : ∀ a ∈ I, J a = L*a+β)
    (hs : tsupport F ⊆ I ×ˢ univ) :
    passageBranchKernel I J F = affineKernel (F ∘ Prod.swap) L β := by
  funext s y
  rw [passageBranchKernel_formula,branchKernel_affine_on hIo hL he hs]
  simp only [affineKernel,Function.comp_apply,Prod.swap_prod_mk,mul_inv_rev]
  ring

lemma compact_slice_integral_regular {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) (hcF : HasCompactSupport F) :
    Continuous (fun s => ∫ a, F (s,a)) ∧ Integrable (fun s => ∫ a, F (s,a)) := by
  obtain ⟨A,D,_,_,hFs,hFa⟩ := compact_rect_bounds hcF
  have hZ := compact_slice_integral_continuous hF hFa
  refine ⟨hZ,hZ.integrable_of_hasCompactSupport ?_⟩
  apply HasCompactSupport.intro (isCompact_Icc (a := -A) (b := A))
  intro s hs
  have hab : A < |s| := lt_of_not_ge (by simpa only [mem_Icc,← abs_le] using hs)
  simp [hFs s _ hab]

lemma affine_fine_regular {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hcF : HasCompactSupport F)
    {ε : ℝ} (hε : 0 < ε) (hz : ∀ s a, |s| < ε → F (s,a) = 0)
    {P n : ℕ} (hP : 0 < P) (hn : 0 < n) (h : ℤ) {L : ℝ} (hL : 0 < L) (β : ℝ) :
    Continuous (fineResidueKernel (affineKernel F L β) P h n) ∧
      Integrable (fineResidueKernel (affineKernel F L β) P h n) := by
  obtain ⟨A,D,hA,hD,hFs,hFa⟩ := compact_rect_bounds hcF
  obtain ⟨M,hM⟩ := exists_nat_ge (A*(L*D+|β|))
  apply fineResidueKernel_regular
    (affineKernel_smooth (L := L) (β := β) hF hε hz).continuous
    (show 0 < max A 1 from lt_max_of_lt_right zero_lt_one)
    (fun s y hh => affineKernel_eq_zero_s hFs (lt_of_le_of_lt (le_max_left _ _) hh))
    (fun s y hh => affineKernel_eq_zero_y hL hA hD hFs hFa (lt_of_le_of_lt hM hh)) hn hP

/-- The neutral equalization estimate on the actual temporal circle, uniformly
in the large preparation integer, residues, offsets and affine good-arc jitter.
The constant is fixed using only the old cut-off stationary weight. -/
lemma neutral_branch_circle_l1_bound {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hcF : HasCompactSupport F)
    {ε : ℝ} (hε : 0 < ε) (hz : ∀ a s, |s| < ε → F (a,s) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ} {J : ℝ → ℝ} {P n : ℕ},
      IsOpen I → tsupport F ⊆ I ×ˢ univ → 0 < P → 0 < n →
      ∀ h : ℤ, ∀ L : ℝ, 0 < L → ∀ β : ℝ, (∀ a ∈ I, J a = L*a+β) →
      (∫ z, |foldCircleDensity (fineResidueKernel (passageBranchKernel I J F) P h n) z-
        foldCircleDensity (fun s => (P:ℝ)⁻¹*(∫ a, F (a,s))) z| ∂AddCircle.haarAddCircle) ≤ C/L := by
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F ∘ Prod.swap) :=
    hF.comp (contDiff_snd.prodMk contDiff_fst)
  have hc : HasCompactSupport (F ∘ Prod.swap) := hcF.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
  have hzf : ∀ s a, |s| < ε → (F ∘ Prod.swap) (s,a) = 0 := fun s a hs => hz a s hs
  obtain ⟨C,hC,hb⟩ := neutral_fine_l1_bound hf hc hε hzf
  refine ⟨C,hC,?_⟩
  intro I J P n hIo hsF hP hn h L hL β he
  rw [passageBranchKernel_affine_on hIo hL he hsF]
  have hq := affine_fine_regular hf hc hε hzf hP hn h hL β
  have hr := compact_slice_integral_regular hf.continuous hc
  calc
    _ ≤ ∫ s, |fineResidueKernel (affineKernel (F ∘ Prod.swap) L β) P h n s-
        (P:ℝ)⁻¹*(∫ a, F (a,s))| :=
      foldCircleDensity_l1_difference hq.1.measurable hq.2
        (measurable_const.mul hr.1.measurable) (hr.2.const_mul _)
    _ ≤ _ := hb hP hn h L hL β

end ThreeTorus

namespace ThreeTorus
open MeasureTheory Set Function Filter
open scoped Topology NNReal

/-- The broad slope is chosen after the cutoff weight and before the periodic jitter is fixed;
the final passage integer is only subject to a lower bound. The displayed
reference density is exactly the old cutoff stationary marginal, folded to
the temporal circle and divided by the residue modulus. -/
lemma exact_neutral_circle_spectral_estimate
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {Pr V : ℝ → ℝ} {m : ℤ} {δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R : ℝ}
    (hm : m ≠ 0)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(Pr x+δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hAd : Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ p.1) p.2))
    (hAr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ a, support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Pr)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv Pr = V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (h0 : 0 ∉ (fun x => (m:ℝ)*V x) '' Icc l u)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hδt : Tendsto δ atTop (𝓝 0))
    {I : Set ℝ} {o' : ℝ}
    {χ : ℝ → UnitAddCircle → ℝ} {ψ : UnitAddCircle → ℝ} {ψ₀ : ℝ → ℝ}
    (hIo : IsOpen I)
    (hψ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀) (hcψ₀ : HasCompactSupport ψ₀)
    (hsψ₀ : tsupport ψ₀ ⊆ Ioc o' (o'+1) ∩ I)
    (heψ : ∀ x ∈ Ioc o' (o'+1), ψ₀ x = ψ (x : UnitAddCircle))
    (hψc : Continuous ψ) (hχc : Continuous χ.uncurry) (hcχ : HasCompactSupport χ.uncurry)
    (hzχ : ∀ a, χ 0 a = 0)
    (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s ≠ 0 → χ s a = 1)
    {Q : ℕ} (hQ : 0 < Q) (h : ℤ) :
    let F := stationaryCutoffLift (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1) ψ₀
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ β : ℝ,
      ∀ (J₀ : ℝ → ℝ) (J : UnitAddCircle → ℝ),
      (∀ a ∈ I, J₀ a = L*a+β) →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀ → Measurable J →
      (∀ x ∈ I, J (x : UnitAddCircle) = J₀ x) →
      ∃ S : ℕ → Finset ℤ,
        (∀ n, 0 < n → ∀ k ∈ S n, h+k*(Q:ℤ) ≠ 0) ∧
        (∀ n, 0 < n → ∀ k ∉ S n, ∀ a, χ (((h+k*(Q:ℤ):ℤ):ℝ)/n) a = 0) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
          (∫ a, |foldCircleDensity (fun t => ∑ k ∈ S n,
            unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
              (circleDensityLift o' (retainedCircleWeight ψ χ
                (fun n j => exactPassageCoeff m (H n) A j) n (h+k*(Q:ℤ))))
              n ((h+k*(Q:ℤ):ℤ):ℝ) t) a-
            foldCircleDensity (fun s => (Q:ℝ)⁻¹*(∫ a, F (a,s))) a|
            ∂AddCircle.haarAddCircle) < C/L+η := by
  let B : ℝ × ℝ → ℂ := fun p => A₀ (p.2 : UnitAddCircle) p.1
  let F := stationaryCutoffLift (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) B ψ₀
  change ∃ C, _
  obtain ⟨hF,hcF,ε,hε,hz⟩ := exact_cutoff_weight_regular hm hR hV hdV hAr
    (fun a => (hsupp a).trans Ioc_subset_Icc_self) hψ₀ hcψ₀ h0
  have hKA : ∀ p : ℝ × ℝ, B p ≠ 0 → p.1 ∈ Icc l u :=
    fun p hp => Ioc_subset_Icc_self (hsupp _ hp)
  have hsF : tsupport F ⊆ I ×ˢ univ := by
    intro p hp
    exact ⟨(hsψ₀ (stationaryCutoffLift_support (continuous_const.mul hV.continuous)
      isCompact_Icc hKA hp).1).2,mem_univ _⟩
  obtain ⟨C,hC,hBound⟩ := neutral_branch_circle_l1_bound hF hcF hε hz
  refine ⟨C,hC,?_⟩
  intro L hL β J₀ J he hJ hj hJe
  have hinj : InjOn J₀ I := by
    intro a ha b hb hab
    rw [he a ha,he b hb] at hab
    nlinarith
  have hd : ∀ x ∈ I, deriv J₀ x ≠ 0 := fun x hx => by
    rw [deriv_affine_on hIo he hx]
    exact hL.ne'
  obtain ⟨S,hSN,hST,ht⟩ := exact_passage_circle_spectral_limit hm hH hA hA₀ hAc hAd hAr
    hsupp hlo huo hlu hR hPr hV hPV hdV h0 hHc hAcont hδt hJ hIo hinj hd hj hJe
    hψ₀ hcψ₀ hsψ₀ heψ hψc hχc hcχ hzχ hψ hχ hχW hQ h
  refine ⟨S,hSN,hST,?_⟩
  intro η hη
  have hηt := ht.eventually (gt_mem_nhds hη)
  have hu (n : ℕ) (hn : 0 < n) :
      Integrable (foldCircleDensity (fun t => ∑ k ∈ S n,
        unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
          (circleDensityLift o' (retainedCircleWeight ψ χ
            (fun n j => exactPassageCoeff m (H n) A j) n (h+k*(Q:ℤ))))
          n ((h+k*(Q:ℤ):ℤ):ℝ) t)) AddCircle.haarAddCircle := by
    apply integrable_foldCircleDensity
    · exact (S n).measurable_fun_sum (fun k hk => (retained_unfolded_regular hJ hIo hinj hd
        hψc hχc (fun n j => continuous_exactPassageCoeff (hHc n) hAcont j)
        o' hn (hSN n hn k hk)).1)
    · exact integrable_finsetSum _ (fun k hk => (retained_unfolded_regular hJ hIo hinj hd
        hψc hχc (fun n j => continuous_exactPassageCoeff (hHc n) hAcont j)
        o' hn (hSN n hn k hk)).2)
  obtain ⟨hK,AK,hAK,MK,hsK,hyK⟩ := passageBranchKernel_regular hJ hIo hinj hd hF hcF hsF hε hz
  have hv (n : ℕ) (hn : 0 < n) := fineResidueKernel_regular (h := h) hK hAK hsK hyK hn hQ
  have hw := compact_slice_integral_regular ((hF.comp (contDiff_snd.prodMk contDiff_fst)).continuous)
    (hcF.comp_homeomorph (Homeomorph.prodComm ℝ ℝ))
  have hwi : Integrable (foldCircleDensity (fun s => (Q:ℝ)⁻¹*(∫ a, F (a,s))))
      AddCircle.haarAddCircle :=
    integrable_foldCircleDensity (measurable_const.mul hw.1.measurable) (hw.2.const_mul _)
  filter_upwards [hηt,eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hbn := hBound hIo hsF hQ hn0 h L hL β he
  exact (integral_abs_sub_triangle (hu n hn0)
    (integrable_foldCircleDensity (hv n hn0).1.measurable (hv n hn0).2) hwi).trans_lt
    (by linarith)

end ThreeTorus
end
end

section

/-! The two exact support separations in the passage and stage construction.
No spectral or asymptotic separation is substituted for actual disjoint sets. -/
noncomputable section
open Set Function
open scoped Topology
namespace ThreeTorus

/-- One integral shift separates the speed ranges for all distinct integer
angular indices in a finite list. It also keeps every range away from zero. -/
theorem exists_integral_speed_separation {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [CompactSpace X] (m : ι → ℤ) (φ : X → ℝ)
    (hm : ∀ i, m i ≠ 0) (hφ : Continuous φ) :
    ∃ c : ℕ, 0 < c ∧
      (∀ i x, (m i : ℝ) * ((c:ℝ) + φ x) ≠ 0) ∧
      (∀ i j x y, (m i : ℝ) * ((c:ℝ) + φ x) =
        (m j : ℝ) * ((c:ℝ) + φ y) → m i = m j) := by
  obtain ⟨R,hR⟩ := (isCompact_range hφ).isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := (Set.finite_range (fun i => (m i : ℝ))).isCompact.isBounded.exists_norm_le
  let B := max R 0
  let M := max D 0
  have hB : 0 ≤ B := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  have hφB x : |φ x| ≤ B := (hR _ (mem_range_self x)).trans (le_max_left _ _)
  have hmM i : |(m i : ℝ)| ≤ M := (hD _ (mem_range_self i)).trans (le_max_left _ _)
  obtain ⟨c,hc⟩ := exists_nat_gt (2*M*B+B+1)
  have hMB : 0 ≤ M*B := mul_nonneg hM hB
  have hcB : B < (c:ℝ) := by nlinarith
  have hcp : (0:ℝ) < c := hB.trans_lt hcB
  refine ⟨c,by exact_mod_cast hcp,?_,?_⟩
  · intro i x
    apply mul_ne_zero (by exact_mod_cast hm i)
    have ht := (abs_le.mp (hφB x)).1
    linarith
  · intro i j x y he
    by_contra hij
    have hd : 1 ≤ |((m i-m j : ℤ):ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
    have he' : ((m i:ℝ)-(m j:ℝ))*(c:ℝ) = (m j:ℝ)*φ y-(m i:ℝ)*φ x := by
      nlinarith [he]
    have hh : |(m j:ℝ)*φ y-(m i:ℝ)*φ x| ≤ 2*M*B := calc
      _ ≤ |(m j:ℝ)*φ y|+|(m i:ℝ)*φ x| := abs_sub _ _
      _ = |(m j:ℝ)| *|φ y|+|(m i:ℝ)| *|φ x| := by rw [abs_mul,abs_mul]
      _ ≤ M*B+M*B := add_le_add
        (mul_le_mul (hmM j) (hφB y) (abs_nonneg _) hM)
        (mul_le_mul (hmM i) (hφB x) (abs_nonneg _) hM)
      _ = 2*M*B := by ring
    rw [← he',abs_mul,abs_of_pos hcp] at hh
    simp only [Int.cast_sub] at hd
    nlinarith

/-- A stationary image of an amplitude support. The pair records frequency
and the unchanged slow coordinate. -/
public def stationaryImage (m : ℤ) (V : ℝ → ℝ) (K : Set (ℝ × UnitAddCircle)) :
    Set (ℝ × UnitAddCircle) :=
  (fun p : ℝ × UnitAddCircle => ((m:ℝ)*V p.1,p.2)) '' K

lemma stationaryImage_compact {m : ℤ} {V : ℝ → ℝ} {K : Set (ℝ × UnitAddCircle)}
    (hV : Continuous V) (hK : IsCompact K) : IsCompact (stationaryImage m V K) :=
  hK.image ((continuous_const.mul (hV.comp continuous_fst)).prodMk continuous_snd)

/-- For equal angular indices, branch injectivity preserves the exact gaps
between disjoint coefficient supports. -/
lemma stationaryImage_disjoint_same {m : ℤ} (hm : m ≠ 0) {V : ℝ → ℝ} {I : Set ℝ}
    (hV : InjOn V I) {K L : Set (ℝ × UnitAddCircle)}
    (hK : K ⊆ I ×ˢ univ) (hL : L ⊆ I ×ˢ univ) (hd : Disjoint K L) :
    Disjoint (stationaryImage m V K) (stationaryImage m V L) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  have heV : V q.1 = V p.1 := mul_left_cancel₀ (by exact_mod_cast hm) he1
  have hep : q = p := Prod.ext (hV (hL hq).1 (hK hp).1 heV) he2
  exact Set.disjoint_left.mp hd hp (hep ▸ hq)

/-- Different angular indices are separated by their frequency ranges. -/
lemma stationaryImage_disjoint_distinct {m n : ℤ} {V : ℝ → ℝ}
    {K L : Set (ℝ × UnitAddCircle)}
    (hsep : ∀ p ∈ K, ∀ q ∈ L, (m:ℝ)*V p.1 ≠ (n:ℝ)*V q.1) :
    Disjoint (stationaryImage m V K) (stationaryImage n V L) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  exact hsep p hp q hq (congrArg Prod.fst he).symm

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.RetainedPackets ===
section

namespace OAI

/-! Literal retained passage vectors, spectral identities, regularity, old marginals, and quantitative cutoff losses. -/

section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ThreeTorus

lemma integral_passageChart {H : UnitAddCircle → UnitAddCircle} (hH : Measurable H)
    (f : TripleTorus → ℝ) :
    (∫ x, f (passageChart H x) ∂tripleVolume) = ∫ x, f x ∂tripleVolume := by
  let e : TripleTorus ≃ᵐ TripleTorus :=
    { toEquiv := passageChart H
      measurable_toFun := (measurePreserving_passageChart hH).measurable
      measurable_invFun := passageChart_inverse_measurable hH }
  exact (measurePreserving_passageChart hH).integral_comp e.measurableEmbedding f

/-- A complete quantitative form of the physical transport estimate (2.9).
The sole right-hand quantity is the actual summed Fourier-mass error. -/
lemma physical_retainedPassage_error_le {m : ℤ} {H : UnitAddCircle → UnitAddCircle}
    {A : UnitAddCircle × UnitAddCircle → ℂ} (hH : Continuous H) (hA : Continuous A)
    (S : Finset ℤ) (χ W : ℤ → UnitAddCircle → ℝ) (hχc : ∀ j, Continuous (χ j))
    (ψ : UnitAddCircle → ℝ) (hψc : Continuous ψ) (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1)
    (hχ : ∀ j a, 0 ≤ χ j a ∧ χ j a ≤ 1)
    (hW : ∀ j a, W j a ≠ 0 → j ∈ S ∧ χ j a = 1)
    (hE : ∀ j, Integrable (fun a => |‖exactPassageCoeff m H A j a‖^2-W j a|)
      AddCircle.haarAddCircle)
    (hp : ∀ᵐ a ∂AddCircle.haarAddCircle,
      Summable (fun j => |‖exactPassageCoeff m H A j a‖^2-W j a|))
    (hs : Summable (fun j => ∫ a, |‖exactPassageCoeff m H A j a‖^2-W j a|
      ∂AddCircle.haarAddCircle)) :
    (∫ x : TripleTorus,
      ‖(ψ x.2.2:ℂ)*packet m A x-retainedPassage m H A S χ ψ (passageChart H x)‖^2
        ∂tripleVolume) ≤
      ∑' j : ℤ, ∫ a, |‖exactPassageCoeff m H A j a‖^2-W j a| ∂AddCircle.haarAddCircle := by
  have he := integral_passageChart hH.measurable (fun x : TripleTorus =>
    ‖(ψ x.2.1:ℂ)*packet m A ((passageChart H).symm x)-retainedPassage m H A S χ ψ x‖^2)
  simp only [Equiv.symm_apply_apply] at he
  change (∫ x : TripleTorus,
      ‖(ψ x.2.2:ℂ)*packet m A x-retainedPassage m H A S χ ψ (passageChart H x)‖^2
        ∂tripleVolume) = _ at he
  rw [he,integrated_retainedPassage_error hH hA S χ hχc ψ hψc]
  let E : UnitAddCircle → UnitAddCircle → ℝ := fun a θ =>
    ‖passageFourierInput m H A a θ-
      ∑ j ∈ S, (χ j a:ℂ)*exactPassageCoeff m H A j a*fourier j θ‖^2
  have hEc : Continuous E.uncurry := by
    apply Continuous.pow
    apply Continuous.norm
    apply (continuous_passageFourierInput hH hA).sub
    apply continuous_finsetSum
    intro j _hj
    exact (((Complex.continuous_ofReal.comp (hχc j)).comp continuous_fst).mul
      ((continuous_exactPassageCoeff hH hA j).comp continuous_fst)).mul
      ((fourier j).continuous.comp continuous_snd)
  have hIc : Continuous (fun a => ∫ θ, E a θ ∂AddCircle.haarAddCircle) := by
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := AddCircle.haarAddCircle) hEc isCompact_univ
  have hIi : Integrable (fun a => ∫ θ, E a θ ∂AddCircle.haarAddCircle) AddCircle.haarAddCircle :=
    hIc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ a, ∫ θ, E a θ ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun a => mul_nonneg (sq_nonneg _)
          (integral_nonneg (fun _ => sq_nonneg _)))
      · exact hIi
      · filter_upwards [] with a
        exact mul_le_of_le_one_left (integral_nonneg (fun _ => sq_nonneg _))
          (by nlinarith [(hψ a).1,(hψ a).2])
    _ ≤ _ := integrated_Fourier_cutoff_le_mass_error
      (fun a => (continuous_passageFourierInput hH hA).comp (continuous_const.prodMk continuous_id)) S χ W hχ hW hE hp hs

lemma pointwise_array_mass_error_summable {c : ℤ → UnitAddCircle → ℂ}
    {W : ℝ → UnitAddCircle → ℝ} (hc : HasCompactSupport W.uncurry)
    (hcs : ∀ a, Summable (fun j => ‖c j a‖^2)) {n : ℕ} (hn : 0 < n) (a : UnitAddCircle) :
    Summable (fun j : ℤ => |‖c j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|) := by
  obtain ⟨S,hS⟩ := compact_lattice_support hc hn 0
  have hw : Summable (fun j : ℤ => |(n:ℝ)⁻¹*W ((j:ℝ)/n) a|) := by
    apply summable_of_ne_finset_zero (s := S)
    intro j hj
    have hz : W ((j:ℝ)/n) a = 0 := by simpa using hS j hj a
    simp [hz]
  refine Summable.of_nonneg_of_le (f := fun j => ‖c j a‖^2+|(n:ℝ)⁻¹*W ((j:ℝ)/n) a|)
    (fun _ => abs_nonneg _) (fun j => ?_) ((hcs a).add hw)
  have hh := abs_sub_le (‖c j a‖^2) 0 ((n:ℝ)⁻¹*W ((j:ℝ)/n) a)
  have he : |‖c j a‖^2| = ‖c j a‖^2 := abs_of_nonneg (sq_nonneg _)
  simpa only [sub_zero,zero_sub,abs_neg,he] using hh

/-- The actual physical packet cutoff error tends to zero once the unrounded
stationary mass theorem is applied. All summability hypotheses are derived. -/
lemma physical_retainedPassage_tendsto
    {m : ℤ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {A : UnitAddCircle × UnitAddCircle → ℂ} {W : ℝ → UnitAddCircle → ℝ}
    (hH : ∀ n, Continuous (H n)) (hA : Continuous A)
    (hWc : Continuous W.uncurry) (hWk : HasCompactSupport W.uncurry)
    (S : ℕ → Finset ℤ) (χ : ℕ → ℤ → UnitAddCircle → ℝ)
    (hχc : ∀ n j, Continuous (χ n j)) (hχ : ∀ n j a, 0 ≤ χ n j a ∧ χ n j a ≤ 1)
    (ψ : UnitAddCircle → ℝ) (hψc : Continuous ψ) (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1)
    (hW : ∀ (n : ℕ), 0 < n → ∀ (j : ℤ) (a : UnitAddCircle), W ((j:ℝ)/n) a ≠ 0 → j ∈ S n ∧ χ n j a = 1)
    (ht : Tendsto (fun n : ℕ => ∑' j : ℤ, ∫ a : UnitAddCircle,
      |‖exactPassageCoeff m (H n) A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|
        ∂AddCircle.haarAddCircle) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : TripleTorus,
      ‖(ψ x.2.2:ℂ)*packet m A x-
        retainedPassage m (H n) A (S n) (χ n) ψ (passageChart (H n) x)‖^2
        ∂tripleVolume) atTop (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _))) _ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hEc (j : ℤ) : Continuous (fun a =>
      |‖exactPassageCoeff m (H n) A j a‖^2-(n:ℝ)⁻¹*W ((j:ℝ)/n) a|) := by
    exact (((continuous_exactPassageCoeff (hH n) hA j).norm.pow 2).sub
      (continuous_const.mul (hWc.comp (continuous_const.prodMk continuous_id)))).abs
  apply physical_retainedPassage_error_le (hH n) hA (S n) (χ n)
    (fun j a => (n:ℝ)⁻¹*W ((j:ℝ)/n) a) (hχc n) ψ hψc hψ (hχ n)
  · intro j a ha
    exact hW n hn j a (fun hz => ha (by simp [hz]))
  · intro j
    exact (hEc j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · apply Filter.Eventually.of_forall
    intro a
    exact pointwise_array_mass_error_summable hWk
      (fun a => continuous_fourier_summable
        ((continuous_passageFourierInput (hH n) hA).comp (continuous_const.prodMk continuous_id))) hn a
  · simpa only [sub_zero] using integrated_array_mass_error_summable hWc hWk
      (continuous_exactPassageCoeff (hH n) hA) (exactPassageCoeff_summable (hH n) hA) hn 0

/-- Physical transport for the actual signed packet. The summed stationary
mass error is proved, not an input to this statement. -/
lemma exact_physical_retainedPassage_tendsto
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
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hδt : Tendsto δ atTop (𝓝 0))
    {χ : ℝ → UnitAddCircle → ℝ} (hχc : Continuous χ.uncurry)
    (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (ψ : UnitAddCircle → ℝ) (hψc : Continuous ψ) (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1)
    (hχW : ∀ s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
      (A₀ a) s ≠ 0 → χ s a = 1)
    (S : ℕ → Finset ℤ)
    (hS : ∀ n, 0 < n → ∀ j ∉ S n, ∀ a, χ ((j:ℝ)/n) a = 0) :
    Tendsto (fun n => ∫ x : TripleTorus,
      ‖(ψ x.2.2:ℂ)*packet m A x-
        retainedPassage m (H n) A (S n) (fun j => χ ((j:ℝ)/n)) ψ
          (passageChart (H n) x)‖^2 ∂tripleVolume) atTop (𝓝 0) := by
  have hbranch := scaled_speed_good_branch hm hR hV hd
  have hW := stationaryWeight_signed_compact_continuous (contDiff_const.mul hV) hAc
    (fun a => (hsupp a).trans Ioc_subset_Icc_self) hR hbranch.1 hbranch.2
  apply physical_retainedPassage_tendsto
    (W := fun s a => stationaryWeight (Icc (l-R) (u+R))
      (fun x => (m:ℝ)*V x) (A₀ a) s) hHc hAcont hW.1 hW.2 S
    (fun n j => χ ((j:ℝ)/n))
    (fun _ _ => hχc.comp (continuous_const.prodMk continuous_id))
    (fun _ _ _ => hχ _ _) ψ hψc hψ
  · intro n hn j a hw
    have he := hχW ((j:ℝ)/n) a hw
    refine ⟨?_,he⟩
    by_contra hj
    have hz := hS n hn j hj a
    linarith
  · exact exactPassageCoeff_summed hm hH hA hA₀ hAc hAd hsupp hlo huo hlu hR
      hP hV hPV hd hHc hAcont hδt

end ThreeTorus

noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology
namespace ThreeTorus

lemma stationaryWeight_cylinder_support {C : Set ℝ} {V : ℝ → ℝ} {m : ℤ}
    {A : UnitAddCircle → ℝ → ℂ} :
    support (fun p : ℝ × UnitAddCircle => stationaryWeight C (fun x => (m:ℝ)*V x) (A p.2) p.1) ⊆
      stationaryImage m V (tsupport (fun p : ℝ × UnitAddCircle => A p.2 p.1)) := by
  intro p hp
  have hs : p.1 ∈ (fun x => (m:ℝ)*V x) '' C := by
    by_contra hn
    exact hp (by simp [stationaryWeight,branchDensity,hn])
  have hu := invFunOn_pos hs
  have hA : A p.2 (invFunOn (fun x => (m:ℝ)*V x) C p.1) ≠ 0 := by
    intro hz
    exact hp (by simp [stationaryWeight,branchDensity,hs,hz])
  refine ⟨(invFunOn (fun x => (m:ℝ)*V x) C p.1,p.2),?_,Prod.ext hu.2 rfl⟩
  exact subset_tsupport _ hA

lemma lifted_amplitude_compactSupport {A : UnitAddCircle → ℝ → ℂ} {l u : ℝ}
    (hA : ∀ a, support (A a) ⊆ Icc l u) :
    HasCompactSupport (fun p : ℝ × UnitAddCircle => A p.2 p.1) ∧
      tsupport (fun p : ℝ × UnitAddCircle => A p.2 p.1) ⊆ Icc l u ×ˢ univ := by
  have hs : tsupport (fun p : ℝ × UnitAddCircle => A p.2 p.1) ⊆ Icc l u ×ˢ univ := by
    apply closure_minimal _ (isClosed_Icc.prod isClosed_univ)
    intro p hp
    exact ⟨hA p.2 hp,mem_univ _⟩
  exact ⟨(isCompact_Icc.prod isCompact_univ).of_isClosed_subset isClosed_closure hs,hs⟩

/-- The output amplitudes from different colors are exactly disjoint at each
shared angular index; asymptotic orthogonality is not used here. -/
lemma retained_amplitude_disjoint {χ ξ : ℝ × UnitAddCircle → ℝ}
    (hd : Disjoint (tsupport χ) (tsupport ξ)) (s : ℝ)
    (F G : UnitAddCircle × UnitAddCircle → ℂ) :
    Disjoint (tsupport (fun p : UnitAddCircle × UnitAddCircle => (χ (s,p.1):ℂ)*F p))
      (tsupport (fun p : UnitAddCircle × UnitAddCircle => (ξ (s,p.1):ℂ)*G p)) := by
  have hs (η : ℝ × UnitAddCircle → ℝ) (B : UnitAddCircle × UnitAddCircle → ℂ) :
      tsupport (fun p : UnitAddCircle × UnitAddCircle => (η (s,p.1):ℂ)*B p) ⊆
        (fun p : UnitAddCircle × UnitAddCircle => (s,p.1)) ⁻¹' tsupport η := by
    apply closure_minimal _ ((isClosed_tsupport η).preimage (continuous_const.prodMk continuous_fst))
    intro p hp
    exact subset_tsupport η (fun hz => hp (by simp [hz]))
  exact (hd.preimage _).mono (hs χ F) (hs ξ G)

lemma norm_spare_character (m : ℤ) (C : UnitAddCircle → ℂ) (a b : UnitAddCircle) :
    ‖C a * fourier m b‖ = ‖C a‖ := by
  rw [norm_mul,show ‖fourier m b‖ = 1 from Circle.norm_coe _,mul_one]

/-- The source's finite stationary-image support selection, including the
zero-frequency exclusion and exact disjointness of the cutoffs. -/
lemma colored_stationary_cutoffs {ι : Type*} [Finite ι]
    (m : ι → ℤ) (V : ℝ → ℝ) (I : Set ℝ)
    (K U : ι → Set (ℝ × UnitAddCircle))
    (hm : ∀ i, m i ≠ 0) (hV : Continuous V) (hi : InjOn V I)
    (hK : ∀ i, IsCompact (K i)) (hKI : ∀ i, K i ⊆ I ×ˢ univ)
    (hzero : ∀ x ∈ I, V x ≠ 0)
    (hsep : ∀ i j, ∀ x ∈ I, ∀ y ∈ I, (m i:ℝ)*V x = (m j:ℝ)*V y → m i = m j)
    (hdisj : ∀ i j, i ≠ j → m i = m j → Disjoint (K i) (K j))
    (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, stationaryImage (m i) V (K i) ⊆ U i) :
    ∃ χ : ι → ℝ × UnitAddCircle → ℝ,
      (∀ i, CylinderSmooth (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ U i ∧
        (∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧ (∀ a, χ i (0,a) = 0) ∧
        ∀ p ∈ stationaryImage (m i) V (K i), χ i =ᶠ[𝓝 p] 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) := by
  let E i := stationaryImage (m i) V (K i)
  let O i := U i ∩ {p : ℝ × UnitAddCircle | p.1 ≠ 0}
  have hO i : IsOpen (O i) := (hU i).inter (isOpen_ne_fun continuous_fst continuous_const)
  have hEO i : E i ⊆ O i := by
    intro p hp
    refine ⟨hKU i hp,?_⟩
    obtain ⟨q,hq,rfl⟩ := hp
    exact mul_ne_zero (by exact_mod_cast hm i) (hzero _ (hKI i hq).1)
  have hEd : Pairwise (Disjoint on E) := by
    intro i j hij
    by_cases he : m i = m j
    · change Disjoint (stationaryImage (m i) V (K i)) (stationaryImage (m j) V (K j))
      rw [he]
      exact stationaryImage_disjoint_same (hm j) hi (hKI i) (hKI j) (hdisj i j hij he)
    · apply stationaryImage_disjoint_distinct
      intro p hp q hq hh
      exact he (hsep i j p.1 (hKI i hp).1 q.1 (hKI j hq).1 hh)
  obtain ⟨χ,hχ,hχd⟩ := finite_disjoint_cylinder_cutoffs E O
    (fun i => stationaryImage_compact hV (hK i)) hO hEO hEd
  refine ⟨χ,fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1.trans inter_subset_left,
    (hχ i).2.2.2.1,?_,(hχ i).2.2.2.2⟩,hχd⟩
  intro a
  by_contra ha
  exact ((hχ i).2.2.1 (subset_tsupport (χ i) ha)).2 rfl

lemma simultaneous_retained_indices {ι : Type*} (χ : ι → ℝ × UnitAddCircle → ℝ)
    (hc : ∀ i, HasCompactSupport (χ i)) (hz : ∀ i a, χ i (0,a) = 0) :
    ∃ S : ℕ → ι → Finset ℤ, (∀ n i, (0:ℤ) ∉ S n i) ∧
      ∀ n, 0 < n → ∀ i j, j ∉ S n i → ∀ a, χ i ((j:ℝ)/n,a) = 0 := by
  classical
  have hex (n : ℕ) (i : ι) : ∃ S : Finset ℤ, (0:ℤ) ∉ S ∧
      (0 < n → ∀ j ∉ S, ∀ a, χ i ((j:ℝ)/n,a) = 0) := by
    by_cases hn : 0 < n
    · obtain ⟨S,hS,hS'⟩ := cylinder_cutoff_finite_indices (hc i) (hz i) n hn
      exact ⟨S,hS,fun _ => hS'⟩
    · exact ⟨∅,Finset.notMem_empty _,fun h => (hn h).elim⟩
  choose S hS hS' using hex
  exact ⟨S,hS,fun n hn i => hS' n i hn⟩

/-- Simultaneous physical transport with constructed, disjoint cylinder cutoffs.
The limit is a consequence of the signed stationary-phase theorem for the
actual Fourier coefficients, not an assumption on an auxiliary array. -/
theorem colored_physical_passage {ι : Type*} [Finite ι]
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    {A₀ : ι → UnitAddCircle → ℝ → ℂ}
    {P V : ℝ → ℝ} {m : ι → ℤ} {δ : ℕ → ℝ}
    {H : ℕ → UnitAddCircle → UnitAddCircle} {o l u R : ℝ}
    (hm : ∀ i, m i ≠ 0)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(P x+δ n*x) : UnitAddCircle))
    (hA : ∀ i a x, x ∈ Ioc o (o+1) → A i ((x : UnitAddCircle),a) = A₀ i a x)
    (hA₀ : ∀ i a, ContDiff ℝ 2 (A₀ i a)) (hAc : ∀ i, Continuous (A₀ i).uncurry)
    (hAd : ∀ i, Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ i p.1) p.2))
    (hsupp : ∀ i a, Function.support (A₀ i a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv P = V)
    (hd : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (hHc : ∀ n, Continuous (H n)) (hAcont : ∀ i, Continuous (A i)) (hδt : Tendsto δ atTop (𝓝 0))
    (hzero : ∀ x ∈ Icc l u, V x ≠ 0)
    (hsep : ∀ i j, ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
      (m i:ℝ)*V x = (m j:ℝ)*V y → m i = m j)
    (hdisj : ∀ i j, i ≠ j → m i = m j →
      Disjoint (tsupport (fun p : ℝ × UnitAddCircle => A₀ i p.2 p.1))
        (tsupport (fun p : ℝ × UnitAddCircle => A₀ j p.2 p.1)))
    (U : ι → Set (ℝ × UnitAddCircle)) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, stationaryImage (m i) V
      (tsupport (fun p : ℝ × UnitAddCircle => A₀ i p.2 p.1)) ⊆ U i)
    (ψ : UnitAddCircle → ℝ) (hψc : Continuous ψ) (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) :
    ∃ (χ : ι → ℝ × UnitAddCircle → ℝ) (S : ℕ → ι → Finset ℤ),
      (∀ i, CylinderSmooth (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ U i ∧
        (∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1)) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ n i, (0:ℤ) ∉ S n i) ∧
      (∀ n, 0 < n → ∀ i j, j ∉ S n i → ∀ a, χ i ((j:ℝ)/n,a) = 0) ∧
      ∀ i, Tendsto (fun n => ∫ x : TripleTorus,
        ‖(ψ x.2.2:ℂ)*packet (m i) (A i) x-
          retainedPassage (m i) (H n) (A i) (S n i)
            (fun j a => χ i ((j:ℝ)/n,a)) ψ (passageChart (H n) x)‖^2
              ∂tripleVolume) atTop (𝓝 0) := by
  let K i := tsupport (fun p : ℝ × UnitAddCircle => A₀ i p.2 p.1)
  have hK i := lifted_amplitude_compactSupport
    (fun a => (hsupp i a).trans Ioc_subset_Icc_self)
  have hi : InjOn V (Icc l u) := by
    apply (strictMonoOn_of_deriv_pos (convex_Icc _ _) hV.continuous.continuousOn _).injOn
    intro x hx
    have hx' := interior_subset hx
    exact hd x ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
  obtain ⟨χ,hχ,hχd⟩ := colored_stationary_cutoffs m V (Icc l u) K U hm hV.continuous hi
    (fun i => (hK i).1) (fun i => (hK i).2) hzero hsep hdisj hU hKU
  obtain ⟨S,hS,hS'⟩ := simultaneous_retained_indices χ (fun i => (hχ i).2.1)
    (fun i => (hχ i).2.2.2.2.1)
  refine ⟨χ,S,fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,(hχ i).2.2.2.1⟩,
    hχd,hS,hS',?_⟩
  intro i
  exact exact_physical_retainedPassage_tendsto (χ := fun s a => χ i (s,a)) (hm i) hH (hA i) (hA₀ i) (hAc i)
    (hAd i) (hsupp i) hlo huo hlu hR hP hV hPV hd hHc (hAcont i) hδt
    (hχ i).1.continuous (fun s a => (hχ i).2.2.2.1 (s,a)) ψ hψc hψ
    (fun s a hw => ((hχ i).2.2.2.2.2 (s,a)
      (stationaryWeight_cylinder_support hw)).self_of_nhds)
    (fun n => S n i) (fun n hn j hj a => hS' n hn i j hj a)

end ThreeTorus

noncomputable section
open Set Function Filter
open scoped Topology
namespace ThreeTorus

/-- The second support separation in the manuscript uses cutoffs in frequency
alone, as opposed to the first passage's frequency/slow-coordinate cutoffs. -/
theorem finite_disjoint_frequency_cutoffs {ι : Type*} [Finite ι]
    (K U : ι → Set ℝ) (hK : ∀ i, IsCompact (K i)) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ U i) (hdisj : Pairwise (Disjoint on K)) :
    ∃ χ : ι → ℝ → ℝ,
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        tsupport (χ i) ⊆ U i ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        ∀ s ∈ K i, χ i =ᶠ[𝓝 s] 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) := by
  have hd : Pairwise (fun i j => Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j))) :=
    fun i j hij => disjoint_nhdsSet_nhdsSet (hK i).isClosed (hK j).isClosed (hdisj hij)
  obtain ⟨O,hO,hOd⟩ := hd.exists_mem_filter_of_disjoint
  have hv i : K i ⊆ interior (O i) ∩ U i :=
    subset_inter (subset_interior_iff_mem_nhdsSet.mpr (hO i)) (hKU i)
  choose χ hχ using fun i => compact_smooth_cutoff (hK i)
    (isOpen_interior.inter (hU i)) (hv i)
  refine ⟨χ,fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1.trans inter_subset_right,
    (hχ i).2.2.2⟩,?_⟩
  intro i j hij
  exact (hOd hij).mono ((hχ i).2.2.1.trans (inter_subset_left.trans interior_subset))
    ((hχ j).2.2.1.trans (inter_subset_left.trans interior_subset))

lemma compactSupport_frequency_cylinder {χ : ℝ → ℝ} (hc : HasCompactSupport χ) :
    HasCompactSupport (fun p : ℝ × UnitAddCircle => χ p.1) := by
  apply (hc.prod isCompact_univ).of_isClosed_subset isClosed_closure
  apply closure_minimal _ ((isClosed_tsupport χ).prod isClosed_univ)
  intro p hp
  exact ⟨subset_tsupport χ hp,mem_univ _⟩

/-- Sampling disjoint frequency supports gives exactly disjoint finite index
sets. There is no asymptotic assertion in this exact separation conclusion. -/
theorem disjoint_frequency_indices {ι : Type*}
    (χ : ι → ℝ → ℝ) (hc : ∀ i, HasCompactSupport (χ i)) (hz : ∀ i, χ i 0 = 0)
    (hd : Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j)))) :
    ∃ S : ℕ → ι → Finset ℤ,
      (∀ n i, (0:ℤ) ∉ S n i) ∧
      (∀ n, Pairwise (fun i j => Disjoint (S n i) (S n j))) ∧
      ∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0 := by
  classical
  have hex (n : ℕ) (i : ι) : ∃ S : Finset ℤ,
      (∀ j ∈ S, χ i ((j:ℝ)/n) ≠ 0) ∧
      (0 < n → ∀ (j : ℤ), χ i ((j:ℝ)/n) ≠ 0 → j ∈ S) := by
    by_cases hn : 0 < n
    · obtain ⟨S,_hS,hS'⟩ := cylinder_cutoff_finite_indices
        (compactSupport_frequency_cylinder (hc i)) (fun _ => hz i) n hn
      refine ⟨S.filter (fun j => χ i ((j:ℝ)/n) ≠ 0),?_,?_⟩
      · intro j hj
        exact (Finset.mem_filter.mp hj).2
      · intro _ j hj
        apply Finset.mem_filter.mpr
        exact ⟨by by_contra hh; exact hj (hS' j hh 0),hj⟩
    · exact ⟨∅,by simp,fun hh => (hn hh).elim⟩
  choose S hS hS' using hex
  refine ⟨S,?_,?_,?_⟩
  · intro n i hi
    exact hS n i 0 hi (by simp [hz])
  · intro n i j hij
    rw [Finset.disjoint_left]
    intro k hi hj
    exact Set.disjoint_left.mp (hd hij) (subset_tsupport (χ i) (hS n i k hi))
      (subset_tsupport (χ j) (hS n j k hj))
  · intro n hn i j
    exact ⟨hS n i j,hS' n i hn j⟩

/-- Compact slow-coordinate supports at equal old index stay disjoint under
strictly monotone stationary maps. Distinct indices use the separated ranges. -/
lemma frequency_images_disjoint {ι : Type*} (m : ι → ℤ) (V : ℝ → ℝ)
    (I : Set ℝ) (K : ι → Set ℝ) (hm : ∀ i, m i ≠ 0) (hi : InjOn V I)
    (hKI : ∀ i, K i ⊆ I)
    (hsep : ∀ i j, ∀ x ∈ I, ∀ y ∈ I, (m i:ℝ)*V x = (m j:ℝ)*V y → m i = m j)
    (hdisj : ∀ i j, i ≠ j → m i = m j → Disjoint (K i) (K j)) :
    Pairwise (fun i j => Disjoint ((fun x => (m i:ℝ)*V x) '' K i)
      ((fun x => (m j:ℝ)*V x) '' K j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨x,hx,hxz⟩ := hz
  obtain ⟨y,hy,hyz⟩ := hz'
  have he : (m i:ℝ)*V x = (m j:ℝ)*V y := hxz.trans hyz.symm
  have he' : m i = m j := hsep i j x (hKI i hx) y (hKI j hy) he
  rw [he'] at he
  have hm' : (m j:ℝ) ≠ 0 := by exact_mod_cast hm j
  have hxy := hi (hKI i hx) (hKI j hy) (mul_left_cancel₀ hm' he)
  exact Set.disjoint_left.mp (hdisj i j hij he') hx (hxy ▸ hy)

/-- Full exact producer for the second passage's cutoff and index geometry. -/
theorem second_separation_cutoffs {ι : Type*} [Finite ι]
    (m : ι → ℤ) (V : ℝ → ℝ) (I : Set ℝ) (K U : ι → Set ℝ)
    (hm : ∀ i, m i ≠ 0) (hV : Continuous V) (hi : InjOn V I)
    (hK : ∀ i, IsCompact (K i)) (hKI : ∀ i, K i ⊆ I)
    (hzero : ∀ x ∈ I, V x ≠ 0)
    (hsep : ∀ i j, ∀ x ∈ I, ∀ y ∈ I, (m i:ℝ)*V x = (m j:ℝ)*V y → m i = m j)
    (hdisj : ∀ i j, i ≠ j → m i = m j → Disjoint (K i) (K j))
    (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, (fun x => (m i:ℝ)*V x) '' K i ⊆ U i) :
    ∃ (χ : ι → ℝ → ℝ) (S : ℕ → ι → Finset ℤ),
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        tsupport (χ i) ⊆ U i ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        ∀ s ∈ (fun x => (m i:ℝ)*V x) '' K i, χ i =ᶠ[𝓝 s] 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ n i, (0:ℤ) ∉ S n i) ∧
      (∀ n, Pairwise (fun i j => Disjoint (S n i) (S n j))) ∧
      ∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0 := by
  let E i := (fun x => (m i:ℝ)*V x) '' K i
  have hE i : IsCompact (E i) := (hK i).image (continuous_const.mul hV)
  let O i := U i ∩ {x : ℝ | x ≠ 0}
  have hO i : IsOpen (O i) := (hU i).inter isOpen_compl_singleton
  have hEO i : E i ⊆ O i := by
    intro z hz
    refine ⟨hKU i hz,?_⟩
    obtain ⟨x,hx,rfl⟩ := hz
    exact mul_ne_zero (by exact_mod_cast hm i) (hzero _ (hKI i hx))
  obtain ⟨χ,hχ,hχd⟩ := finite_disjoint_frequency_cutoffs E O hE hO hEO
    (frequency_images_disjoint m V I K hm hi hKI hsep hdisj)
  have hz i : χ i 0 = 0 := by
    by_contra h
    exact ((hχ i).2.2.1 (subset_tsupport (χ i) h)).2 rfl
  obtain ⟨S,hS,hSd,hS'⟩ := disjoint_frequency_indices χ (fun i => (hχ i).2.1) hz hχd
  exact ⟨χ,S,fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1.trans inter_subset_left,
    (hχ i).2.2.2⟩,hχd,hS,hSd,hS'⟩

end ThreeTorus

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace ThreeTorus
namespace CompactParameter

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

end CompactParameter

/-- Smoothness of a Fourier coefficient in an arbitrary finite-dimensional
parameter, obtained from a compact interval integral of the literal lift. -/
lemma smooth_fourierCoeff_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → UnitAddCircle → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : E × ℝ => f p.1 (p.2 : UnitAddCircle))) (j : ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => fourierCoeff (f x) j) := by
  have hchar : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : E × ℝ => (fourier (-j) (p.2 : UnitAddCircle) : ℂ)) := by
    simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
  have h := CompactParameter.smooth_compact_integral (hchar.mul hf) 0 1
  have he (x : E) : fourierCoeff (f x) j =
      ∫ t in (0:ℝ)..1, (fourier (-j) (t : UnitAddCircle) : ℂ) * f x t := by
    simpa only [one_div_one,one_smul,zero_add,smul_eq_mul] using
      fourierCoeff_eq_intervalIntegral (f x) j 0
  simpa only [he] using h

lemma smooth_fourier_lift (m : ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => (fourier m (x : UnitAddCircle) : ℂ)) := by
  simp only [fourier_coe_apply,Complex.ofReal_one,div_one]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- Smoothness of the exact old-amplitude coefficients; no stationary-phase
approximation replaces these coefficients. -/
lemma smooth_exactPassageCoeff {m : ℤ} {H : UnitAddCircle → UnitAddCircle}
    {Hl : ℝ → ℝ} {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hHl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Hl)
    (hH : ∀ t : ℝ, H (t : UnitAddCircle) = (Hl t : UnitAddCircle))
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A (p.1,p.2))) (j : ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a : ℝ => exactPassageCoeff m H A j a) := by
  apply smooth_fourierCoeff_param
  change ContDiff ℝ _ (fun p : ℝ × ℝ => A (p.2,p.1)*fourier m (H p.2))
  simp_rw [hH]
  exact (hA.comp (contDiff_snd.prodMk contDiff_fst)).mul ((smooth_fourier_lift m).comp (hHl.comp contDiff_snd))

/-- The new amplitudes retained by the passage lie in the same smooth packet
public class needed for its next use. -/
lemma smooth_retained_amplitude {m j : ℤ} {H : UnitAddCircle → UnitAddCircle}
    {Hl : ℝ → ℝ} {A : UnitAddCircle × UnitAddCircle → ℂ}
    {χ : ℝ × UnitAddCircle → ℝ} {ψ : UnitAddCircle → ℝ} (s : ℝ)
    (hHl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Hl)
    (hH : ∀ t : ℝ, H (t : UnitAddCircle) = (Hl t : UnitAddCircle))
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A (p.1,p.2)))
    (hχ : CylinderSmooth χ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : ℝ => ψ a)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ =>
      (χ (s,p.1):ℂ)*(ψ p.1:ℂ)*exactPassageCoeff m H A j p.1*fourier m (p.2:UnitAddCircle)) := by
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => χ (s,(p.1:UnitAddCircle))) :=
    hχ.comp (contDiff_const.prodMk contDiff_fst)
  exact (((Complex.ofRealCLM.contDiff.comp hc).mul (Complex.ofRealCLM.contDiff.comp (hψ.comp contDiff_fst))).mul
    ((smooth_exactPassageCoeff hHl hH hA j).comp contDiff_fst)).mul
      ((smooth_fourier_lift m).comp contDiff_snd)

end ThreeTorus

noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology ENNReal
namespace ThreeTorus

/-- A nonnegative integrable density identity proved with signed vector
measures is the identical ordinary measure identity. -/
lemma positive_density_map_of_vectorMeasure
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {q : X → ℝ} {p : Y → ℝ}
    (hf : Measurable f) (hq : Integrable q μ) (hp : Integrable p ν)
    (hq0 : ∀ x, 0 ≤ q x) (hp0 : ∀ y, 0 ≤ p y)
    (he : (μ.withDensityᵥ q).map f = ν.withDensityᵥ p) :
    (μ.withDensity (fun x => ENNReal.ofReal (q x))).map f =
      ν.withDensity (fun y => ENNReal.ofReal (p y)) := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs]
  rw [← ofReal_integral_eq_lintegral_ofReal hq.integrableOn (Eventually.of_forall hq0),
    ← ofReal_integral_eq_lintegral_ofReal hp.integrableOn (Eventually.of_forall hp0)]
  congr 1
  have h := congrArg (fun v : VectorMeasure Y ℝ => v s) he
  simpa only [VectorMeasure.map_apply _ hf hs,withDensityᵥ_apply hq (hf hs),
    withDensityᵥ_apply hp hs] using h

lemma branchDensity_nonneg {I : Set ℝ} {J g D q : ℝ → ℝ}
    (hq : ∀ t, 0 ≤ q t) (y : ℝ) : 0 ≤ branchDensity I J g D q y := by
  classical
  simp only [branchDensity,Set.indicator_apply]
  split_ifs
  · exact div_nonneg (hq _) (abs_nonneg _)
  · rfl

lemma unfoldedModeDensity_nonneg {I : Set ℝ} {J g D q : ℝ → ℝ}
    (hq : ∀ t, 0 ≤ q t) {n : ℝ} (hn : 0 ≤ n) (j t : ℝ) :
    0 ≤ unfoldedModeDensity I J g D q n j t := by
  unfold unfoldedModeDensity scaledBranchKernel
  exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
    (branchDensity_nonneg (fun a => mul_nonneg hn (hq a)) _)

lemma foldCircleDensity_nonneg {q : ℝ → ℝ} (hq : ∀ t, 0 ≤ q t) (z : UnitAddCircle) :
    0 ≤ foldCircleDensity q z := by
  unfold foldCircleDensity periodizedReal
  exact tsum_nonneg (fun k => hq _)

/-- The literal new amplitude at a retained angular mode. -/
public def retainedAmplitude (ψ : UnitAddCircle → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (n : ℕ) (j : ℤ)
    (p : UnitAddCircle × UnitAddCircle) : ℂ :=
  (ψ p.1:ℂ)*(χ ((j:ℝ)/n) p.1:ℂ)*exactPassageCoeff m (H n) A j p.1*fourier m p.2

lemma retainedPassage_eq_sum_packets (ψ : UnitAddCircle → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (S : Finset ℤ) (n : ℕ) (x : TripleTorus) :
    retainedPassage m (H n) A S (fun j => χ ((j:ℝ)/n)) ψ x =
      ∑ j ∈ S, packet j (retainedAmplitude ψ χ m H A n j) x := rfl

lemma retainedAmplitude_norm_sq (ψ : UnitAddCircle → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (n : ℕ) (j : ℤ)
    (p : UnitAddCircle × UnitAddCircle) :
    ‖retainedAmplitude ψ χ m H A n j p‖^2 =
      retainedCircleWeight ψ χ (fun n j => exactPassageCoeff m (H n) A j) n j p.1 := by
  simp only [retainedAmplitude,norm_mul,show ‖fourier m p.2‖ = 1 from Circle.norm_coe _,
    mul_one,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,retainedCircleWeight]

lemma retainedAmplitude_modulus (ψ : UnitAddCircle → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (n : ℕ) (j : ℤ) (a b : UnitAddCircle) :
    ‖retainedAmplitude ψ χ m H A n j (a,b)‖ =
      ‖retainedAmplitude ψ χ m H A n j (a,0)‖ := by
  simp only [retainedAmplitude,norm_mul,show ‖fourier m b‖ = 1 from Circle.norm_coe _,
    show ‖fourier m (0:UnitAddCircle)‖ = 1 from Circle.norm_coe _]

-- The same elementary identity used in the supplied whitening proof.
lemma map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {ζ : X → Y} {w : Y → ℝ≥0∞}
    (hζ : Measurable ζ) (hw : Measurable w) :
    (μ.withDensity (w ∘ ζ)).map ζ = (μ.map ζ).withDensity w := by
  ext s hs
  rw [Measure.map_apply hζ hs, withDensity_apply _ (hζ hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hζ hs), ← lintegral_indicator hs,
    lintegral_map (hw.indicator hs) hζ]
  apply lintegral_congr
  intro x
  rfl

/-- If a coefficient's modulus is independent of its spare coordinate, its
literal packet spectral measure is the single-coordinate weighted image. -/
lemma packetSpectralMeasure_of_modulus
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ) {j : ℤ}
    {B : UnitAddCircle × UnitAddCircle → ℂ} {q : UnitAddCircle → ℝ}
    (hq : Measurable q) (hB : ∀ p, ‖B p‖^2 = q p.1) :
    packetSpectralMeasure φ j B =
      (AddCircle.haarAddCircle.withDensity (fun a => ENNReal.ofReal (q a))).map
        (fun a => j • φ a) := by
  unfold packetSpectralMeasure
  have he : (fun p : UnitAddCircle × UnitAddCircle => ENNReal.ofReal (‖B p‖^2)) =
      (fun a => ENNReal.ofReal (q a)) ∘ Prod.fst := funext (fun p => congrArg _ (hB p))
  rw [he]
  change Measure.map ((fun a => j • φ a) ∘ Prod.fst) _ = _
  rw [← Measure.map_map (show Measurable (fun a => j • φ a) from hφ.const_smul j) measurable_fst,
    map_withDensity_comp slowVolume measurable_fst hq.ennreal_ofReal]
  simp only [slowVolume,Measure.map_fst_prod,measure_univ,one_smul]

lemma retainedCircleWeight_nonneg (ψ : UnitAddCircle → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (c : ℕ → ℤ → UnitAddCircle → ℂ) (n : ℕ) (j : ℤ) (a : UnitAddCircle) :
    0 ≤ retainedCircleWeight ψ χ c n j a := by unfold retainedCircleWeight; positivity

lemma circleDensityLift_nonneg {q : UnitAddCircle → ℝ} (hq : ∀ a, 0 ≤ q a)
    (o x : ℝ) : 0 ≤ circleDensityLift o q x := by
  classical
  simp only [circleDensityLift,Set.indicator_apply]
  split_ifs
  · exact hq _
  · rfl

/-- The folded branch is the ordinary (positive) spectral density, not just
an identity of signed integrals. -/
lemma positive_foldedModeDensity_pushforward {q : UnitAddCircle → ℝ} {q₀ J₀ : ℝ → ℝ}
    {J : UnitAddCircle → ℝ} {o : ℝ} {I : Set ℝ}
    (hq : Integrable q AddCircle.haarAddCircle) (hqm : Measurable q₀)
    (hq0 : ∀ a, 0 ≤ q a) (hq00 : ∀ x, 0 ≤ q₀ x)
    (hq₀ : ∀ x ∈ Ioc o (o+1), q (x : UnitAddCircle) = q₀ x)
    (hq₀s : support q₀ ⊆ Ioc o (o+1)) (hqs : support q₀ ⊆ I)
    (hj : Measurable J) (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀)
    (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hIo : IsOpen I) (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    {n j : ℝ} (hn : 0 < n) (hjn : j ≠ 0) :
    (AddCircle.haarAddCircle.withDensity (fun a => ENNReal.ofReal (q a))).map
        (fun a => (((j+(j/n)*J a)/n : ℝ) : UnitAddCircle)) =
      AddCircle.haarAddCircle.withDensity
        (fun z => ENNReal.ofReal
          (foldCircleDensity (unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀) q₀ n j) z)) := by
  have hqi : Integrable q₀ := by
    rw [← circleDensityLift_eq hq₀ hq₀s]
    exact integrable_circleDensityLift hq o
  have hD : ∀ x ∈ I, HasDerivWithinAt J₀ (deriv J₀ x) I x :=
    fun x _ => (hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hmi := measurable_unfoldedModeDensity hJ hIo hinj hd hqm n j
  have hii := integrable_unfoldedModeDensity hIo.measurableSet
    (isOpen_image_of_deriv_ne_zero hJ hIo hd).measurableSet hD hinj
    (fun _ hx => hinj.leftInvOn_invFunOn hx) hd hqi hn hjn
  exact positive_density_map_of_vectorMeasure
    (AddCircle.measurable_mk'.comp ((measurable_const.add (hj.const_mul _)).div_const n))
    hq (integrable_foldCircleDensity hmi hii) hq0
    (foldCircleDensity_nonneg (unfoldedModeDensity_nonneg hq00 hn.le j))
    (foldedModeDensity_pushforward hq hqm hq₀ hq₀s hqs hj hJ hJe hIo hinj hd hn hjn)

lemma passage_speed_mode (J : UnitAddCircle → ℝ) (n : ℝ) (j : ℤ) (a : UnitAddCircle) :
    j • (((1+J a/n)/n : ℝ) : UnitAddCircle) =
      ((((j:ℝ)+((j:ℝ)/n)*J a)/n : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_zsmul]
  congr 1
  simp only [zsmul_eq_mul]
  ring

/-- Any coefficient with the actual retained modulus has the displayed
nonnegative folded density under the actual new twist. -/
lemma packetSpectralMeasure_new_speed {q : UnitAddCircle → ℝ} {q₀ J₀ : ℝ → ℝ}
    {J : UnitAddCircle → ℝ} {o : ℝ} {I : Set ℝ}
    {B : UnitAddCircle × UnitAddCircle → ℂ}
    (hq : Integrable q AddCircle.haarAddCircle) (hqmeas : Measurable q) (hqm : Measurable q₀)
    (hB : ∀ p, ‖B p‖^2 = q p.1) (hq00 : ∀ x, 0 ≤ q₀ x)
    (hq₀ : ∀ x ∈ Ioc o (o+1), q (x : UnitAddCircle) = q₀ x)
    (hq₀s : support q₀ ⊆ Ioc o (o+1)) (hqs : support q₀ ⊆ I)
    (hj : Measurable J) (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀)
    (hJe : ∀ x ∈ I, J (x : UnitAddCircle) = J₀ x)
    (hIo : IsOpen I) (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    {n : ℝ} {j : ℤ} (hn : 0 < n) (hjn : j ≠ 0) :
    packetSpectralMeasure (fun a => (((1+J a/n)/n:ℝ):UnitAddCircle)) j B =
      AddCircle.haarAddCircle.withDensity
        (fun z => ENNReal.ofReal
          (foldCircleDensity (unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀) q₀ n j) z)) := by
  have hσ : Measurable (fun a => (((1+J a/n)/n:ℝ):UnitAddCircle)) :=
    AddCircle.measurable_mk'.comp ((measurable_const.add (hj.div_const n)).div_const n)
  rw [packetSpectralMeasure_of_modulus hσ hqmeas hB]
  simp_rw [passage_speed_mode]
  exact positive_foldedModeDensity_pushforward hq hqm
    (fun a => (hB (a,0)) ▸ sq_nonneg _) hq00 hq₀ hq₀s hqs hj hJ hJe hIo hinj hd hn
    (by exact_mod_cast hjn)

/-- Density identity for the literal retained coefficient used by the passage.
The only support hypothesis is that the cutoff lies on the chosen good branch. -/
lemma retainedAmplitude_spectralDensity
    {ψ : UnitAddCircle → ℝ} {χ : ℝ → UnitAddCircle → ℝ}
    {m : ℤ} {H : ℕ → UnitAddCircle → UnitAddCircle} {A : UnitAddCircle × UnitAddCircle → ℂ}
    {J : UnitAddCircle → ℝ} {J₀ : ℝ → ℝ} {o : ℝ} {I : Set ℝ}
    (hψ : Continuous ψ) (hχ : Continuous χ.uncurry)
    (hH : ∀ n, Continuous (H n)) (hA : Continuous A)
    (hψs : ∀ x ∈ Ioc o (o+1), ψ (x:UnitAddCircle) ≠ 0 → x ∈ I)
    (hj : Measurable J) (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀)
    (hJe : ∀ x ∈ I, J (x:UnitAddCircle) = J₀ x)
    (hIo : IsOpen I) (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    {n : ℕ} {j : ℤ} (hn : 0 < n) (hjn : j ≠ 0) :
    packetSpectralMeasure (fun a => (((1+J a/n)/n:ℝ):UnitAddCircle)) j
      (retainedAmplitude ψ χ m H A n j) =
      AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal
        (foldCircleDensity (unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
          (circleDensityLift o (retainedCircleWeight ψ χ
            (fun n j => exactPassageCoeff m (H n) A j) n j)) n j) z)) := by
  let C n j := exactPassageCoeff m (H n) A j
  let q := retainedCircleWeight ψ χ C n j
  have hC n j : Continuous (C n j) := continuous_exactPassageCoeff (hH n) hA j
  have hq : Continuous q :=
    ((hψ.pow 2).mul ((hχ.comp (continuous_const.prodMk continuous_id)).pow 2)).mul
      ((hC n j).norm.pow 2)
  have hqs : support (circleDensityLift o q) ⊆ Ioc o (o+1) ∩ I := by
    intro x hx
    have hxI : x ∈ Ioc o (o+1) := by
      by_contra hh
      exact hx (by simp [circleDensityLift,hh])
    refine ⟨hxI,hψs x hxI ?_⟩
    intro hz
    exact hx (by simp [circleDensityLift,hxI,q,retainedCircleWeight,hz])
  exact packetSpectralMeasure_new_speed
    (retainedCircleWeight_integrable hψ hχ hC n j) hq.measurable
    (measurable_circleDensityLift hq.measurable o)
    (retainedAmplitude_norm_sq ψ χ m H A n j)
    (circleDensityLift_nonneg (retainedCircleWeight_nonneg ψ χ C n j) o)
    (fun _ hx => by simp only [circleDensityLift,indicator_of_mem hx]; rfl)
    (hqs.trans inter_subset_left) (hqs.trans inter_subset_right)
    hj hJ hJe hIo hinj hd (by exact_mod_cast hn) hjn

lemma packet_twisted_pair_zero {A B : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : Continuous A) (hB : Continuous B)
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Continuous φ) {m k : ℤ}
    (hdisj : m = k → Disjoint (support A) (support B)) (n : ℤ) :
    (∫ x : TripleTorus, starRingEnd ℂ (packet m A x)*packet k B (twistIter φ n x)
      ∂tripleVolume) = 0 := by
  let B' : UnitAddCircle × UnitAddCircle → ℂ := fun p => fourier n (k • φ p.1)*B p
  have hb' : Continuous B' :=
    ((fourier n).continuous.comp ((hφ.comp continuous_fst).const_smul k)).mul hB
  have he (x : TripleTorus) : packet k B (twistIter φ n x) = packet k B' x := by
    rw [packet_twistIter]
    dsimp [packet,B']
    ring
  simp_rw [he]
  rw [integral_packet_pair hA hb']
  split_ifs with hmk
  · apply integral_eq_zero_of_ae
    filter_upwards [] with p
    by_cases ha : A p = 0
    · simp [ha]
    · have hb : B p = 0 := by
        by_contra hh
        exact Set.disjoint_left.mp (hdisj hmk) ha hh
      simp [B',hb]
  · rfl

/-- The spectral measure of a smooth disjoint packet list is the sum of the
literal packet pushforwards, demonstrated by every bilateral Fourier moment. -/
lemma disjoint_packet_list_correlation {ι : Type*} [Fintype ι]
    (m : ι → ℤ) (A : ι → UnitAddCircle × UnitAddCircle → ℂ)
    (hA : ∀ i, Continuous (A i)) {φ : UnitAddCircle → UnitAddCircle} (hφ : Continuous φ)
    (hd : ∀ i j, i ≠ j → m i = m j → Disjoint (support (A i)) (support (A j)))
    (n : ℤ) :
    (∫ x : TripleTorus, starRingEnd ℂ (∑ i, packet (m i) (A i) x)*
        (∑ i, packet (m i) (A i) (twistIter φ n x)) ∂tripleVolume) =
      ∑ i, ∫ z, fourier n z ∂packetSpectralMeasure φ (m i) (A i) := by
  classical
  have ht : Continuous (twistIter φ n) :=
    (continuous_fst.add ((hφ.comp (continuous_fst.comp continuous_snd)).const_smul n)).prodMk
      continuous_snd
  have hc (i j : ι) : Continuous (fun x : TripleTorus =>
      starRingEnd ℂ (packet (m i) (A i) x)*packet (m j) (A j) (twistIter φ n x)) :=
    (Complex.continuous_conj.comp (continuous_packet (hA i))).mul
      ((continuous_packet (hA j)).comp ht)
  have hi (i j : ι) : Integrable (fun x : TripleTorus =>
      starRingEnd ℂ (packet (m i) (A i) x)*packet (m j) (A j) (twistIter φ n x)) tripleVolume :=
    (hc i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.sum_eq_single i]
  · exact (packet_spectral_moment hφ (hA i) (m i) n).symm
  · intro j _ hji
    exact packet_twisted_pair_zero (hA i) (hA j) hφ (hd i j hji.symm) n
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end ThreeTorus
end
end
end
end
end
end

section

/-! Exact spectral identity for the literal retained packet vector. This closes
 the interface between the previously proved coefficient-density estimates and
 the actual Koopman correlations, without an abstract density hypothesis. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

lemma foldCircleDensity_add_ae {q r : ℝ → ℝ} (hq : Measurable q) (hr : Measurable r)
    (hqi : Integrable q) (hri : Integrable r) :
    foldCircleDensity (fun x => q x+r x) =ᵐ[AddCircle.haarAddCircle]
      fun z => foldCircleDensity q z+foldCircleDensity r z := by
  apply (integrable_foldCircleDensity (hq.add hr) (hqi.add hri)).ae_eq_of_withDensityᵥ_eq
    ((integrable_foldCircleDensity hq hqi).add (integrable_foldCircleDensity hr hri))
  rw [← foldCircleDensity_pushforward (hq.add hr) (hqi.add hri),
    withDensityᵥ_add hqi hri,
    withDensityᵥ_add (integrable_foldCircleDensity hq hqi) (integrable_foldCircleDensity hr hri)]
  have he := map_add (VectorMeasure.mapGm (fun x : ℝ => (x:UnitAddCircle)))
    (volume.withDensityᵥ q) (volume.withDensityᵥ r)
  change (volume.withDensityᵥ q+volume.withDensityᵥ r).map _ =
    (volume.withDensityᵥ q).map _+(volume.withDensityᵥ r).map _ at he
  rw [he,foldCircleDensity_pushforward hq hqi,foldCircleDensity_pushforward hr hri]

lemma foldCircleDensity_finsetSum_ae {ι : Type*} (S : Finset ι) (q : ι → ℝ → ℝ)
    (hq : ∀ i ∈ S, Measurable (q i)) (hqi : ∀ i ∈ S, Integrable (q i)) :
    foldCircleDensity (fun x => ∑ i ∈ S, q i x) =ᵐ[AddCircle.haarAddCircle]
      fun z => ∑ i ∈ S, foldCircleDensity (q i) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [] with z
    simp [foldCircleDensity,periodizedReal,AddCircle.liftIoc,Set.domRestrict]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hh := foldCircleDensity_add_ae (hq i (Finset.mem_insert_self i S))
      (Finset.measurable_sum S (fun j hj => hq j (Finset.mem_insert_of_mem hj)))
      (hqi i (Finset.mem_insert_self i S))
      (integrable_finsetSum S (fun j hj => hqi j (Finset.mem_insert_of_mem hj)))
    have ht := ih (fun j hj => hq j (Finset.mem_insert_of_mem hj))
      (fun j hj => hqi j (Finset.mem_insert_of_mem hj))
    filter_upwards [hh,ht] with z hz ht
    rw [hz,ht]

lemma moment_withDensity_real {p : UnitAddCircle → ℝ} (hp : Measurable p)
    (hp0 : ∀ z, 0 ≤ p z) (v : UnitAddCircle → ℂ) :
    (∫ z, v z ∂AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (p z))) =
      ∫ z, (p z:ℂ)*v z ∂AddCircle.haarAddCircle := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (by filter_upwards [] with z; finiteness)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [ENNReal.toReal_ofReal (hp0 z),Complex.real_smul]

lemma continuous_retainedAmplitude
    {ψ : UnitAddCircle → ℝ} {χ : ℝ → UnitAddCircle → ℝ}
    {m : ℤ} {H : ℕ → UnitAddCircle → UnitAddCircle} {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hψ : Continuous ψ) (hχ : Continuous χ.uncurry)
    (hH : ∀ n, Continuous (H n)) (hA : Continuous A) (n : ℕ) (j : ℤ) :
    Continuous (retainedAmplitude ψ χ m H A n j) := by
  unfold retainedAmplitude
  exact ((((Complex.continuous_ofReal.comp hψ).comp continuous_fst).mul
    (Complex.continuous_ofReal.comp (hχ.comp (continuous_const.prodMk continuous_fst)))).mul
    ((continuous_exactPassageCoeff (hH n) hA j).comp continuous_fst)).mul
      ((fourier m).continuous.comp continuous_snd)

/-- All bilateral Koopman moments of the actual finite retained vector are
exactly those of its explicit nonnegative folded coefficient density. -/
theorem retainedPassage_spectral_moment
    {ψ : UnitAddCircle → ℝ} {χ : ℝ → UnitAddCircle → ℝ}
    {m : ℤ} {H : ℕ → UnitAddCircle → UnitAddCircle} {A : UnitAddCircle × UnitAddCircle → ℂ}
    {J : UnitAddCircle → ℝ} {J₀ : ℝ → ℝ} {I : Set ℝ}
    (hψ : Continuous ψ) (hχ : Continuous χ.uncurry)
    (hH : ∀ n, Continuous (H n)) (hA : Continuous A)
    (hψs : ∀ x ∈ Ioc (0:ℝ) 1, ψ (x:UnitAddCircle) ≠ 0 → x ∈ I)
    (hj : Continuous J) (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀)
    (hJe : ∀ x ∈ I, J (x:UnitAddCircle) = J₀ x)
    (hIo : IsOpen I) (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    {n : ℕ} {S : Finset ℤ} (hn : 0 < n) (hS : ∀ j ∈ S, j ≠ 0) (k : ℤ) :
    let φ := fun a => (((1+J a/n)/n:ℝ):UnitAddCircle)
    let f := retainedPassage m (H n) A S (fun j => χ ((j:ℝ)/n)) ψ
    (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter φ k x) ∂tripleVolume) =
      ∫ z, (exactRetainedPacketDensity I J₀ ψ χ m H A S n z:ℂ)*fourier k z
        ∂AddCircle.haarAddCircle := by
  classical
  dsimp only
  let φ := fun a => (((1+J a/n)/n:ℝ):UnitAddCircle)
  let B := retainedAmplitude ψ χ m H A n
  let q := fun j : ℤ => unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
    (circleDensityLift 0 (retainedCircleWeight ψ χ
      (fun n j => exactPassageCoeff m (H n) A j) n j)) n j
  have hφ : Continuous φ :=
    (AddCircle.continuous_mk' 1).comp ((continuous_const.add (hj.div_const n)).div_const n)
  have hB j : Continuous (B j) := continuous_retainedAmplitude hψ hχ hH hA n j
  have hreg j (hjS : j ∈ S) := retained_unfolded_regular hJ hIo hinj hd hψ hχ
    (fun n j => continuous_exactPassageCoeff (m := m) (hH n) hA j) 0 hn (hS j hjS)
  have hqm j (hjS : j ∈ S) : Measurable (q j) := (hreg j hjS).1
  have hqi j (hjS : j ∈ S) : Integrable (q j) := (hreg j hjS).2
  have hq0 j : ∀ t, 0 ≤ q j t :=
    unfoldedModeDensity_nonneg (circleDensityLift_nonneg
      (retainedCircleWeight_nonneg ψ χ _ n j) 0) (Nat.cast_nonneg n) j
  have hds j (hjS : j ∈ S) : packetSpectralMeasure φ j (B j) =
      AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (foldCircleDensity (q j) z)) :=
    retainedAmplitude_spectralDensity hψ hχ hH hA (by simpa using hψs) hj.measurable
      hJ hJe hIo hinj hd hn (hS j hjS)
  have hfold := foldCircleDensity_finsetSum_ae S q hqm hqi
  have hint j (hjS : j ∈ S) : Integrable
      (fun z => (foldCircleDensity (q j) z:ℂ)*fourier k z) AddCircle.haarAddCircle :=
    (integrable_foldCircleDensity (hqm j hjS) (hqi j hjS)).ofReal.mul_bdd
      (fourier k).continuous.aestronglyMeasurable
      (ae_of_all _ (fun z => le_of_eq (Circle.norm_coe _)))
  have hc := disjoint_packet_list_correlation (fun j : S => (j:ℤ))
    (fun j : S => B j) (fun j => hB j) hφ
    (fun i j hij he => (hij (Subtype.ext he)).elim) k
  have hsum (x : TripleTorus) : (∑ j : S, packet (j:ℤ) (B j) x) =
      ∑ j ∈ S, packet j (B j) x := Finset.sum_coe_sort S (fun j => packet j (B j) x)
  simp_rw [hsum] at hc
  rw [Finset.sum_coe_sort S (fun j => ∫ z, fourier k z ∂packetSpectralMeasure φ j (B j))] at hc
  simp only [retainedPassage_eq_sum_packets]
  change (∫ x : TripleTorus, starRingEnd ℂ (∑ j ∈ S, packet j (B j) x)*
      (∑ j ∈ S, packet j (B j) (twistIter φ k x)) ∂tripleVolume) = _
  rw [hc]
  calc
    _ = ∑ j ∈ S, ∫ z, (foldCircleDensity (q j) z:ℂ)*fourier k z
        ∂AddCircle.haarAddCircle := by
      apply Finset.sum_congr rfl
      intro j hjS
      rw [hds j hjS]
      exact moment_withDensity_real (measurable_foldCircleDensity (hqm j hjS))
        (foldCircleDensity_nonneg (hq0 j)) (fourier k)
    _ = ∫ z, (∑ j ∈ S, (foldCircleDensity (q j) z:ℂ))*fourier k z
        ∂AddCircle.haarAddCircle := by
      simp_rw [Finset.sum_mul]
      exact (integral_finsetSum _ hint).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hfold] with z hz
      change (∑ j ∈ S, (foldCircleDensity (q j) z:ℂ))*fourier k z =
        (foldCircleDensity (fun t => ∑ j ∈ S, q j t) z:ℂ)*fourier k z
      rw [hz,Complex.ofReal_sum]

end ThreeTorus
end
end

section

/-! Smoothness at the edge of the good arc is essential: the actual retained
spectral densities must be valid smooth inputs to the next stage. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

lemma support_branchDensity_subset {J q : ℝ → ℝ} {I : Set ℝ} :
    support (branchDensity I J (invFunOn J I) (deriv J) q) ⊆ J '' tsupport q := by
  intro y hy
  have hyI : y ∈ J '' I := by
    by_contra hh
    exact hy (by simp [branchDensity,hh])
  have hx := invFunOn_pos hyI
  refine ⟨invFunOn J I y,subset_tsupport q ?_,hx.2⟩
  intro hq
  exact hy (by simp [branchDensity,hyI,hq])

lemma branchDensity_compact {J q : ℝ → ℝ} {I : Set ℝ}
    (hJ : Continuous J) (hq : HasCompactSupport q) :
    HasCompactSupport (branchDensity I J (invFunOn J I) (deriv J) q) := by
  apply HasCompactSupport.intro (hq.image hJ)
  intro y hy
  exact notMem_support.mp (fun hh => hy (support_branchDensity_subset hh))

lemma branchDensity_smooth {J q : ℝ → ℝ} {I : Set ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) (hc : HasCompactSupport q)
    (hs : tsupport q ⊆ I) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (branchDensity I J (invFunOn J I) (deriv J) q) := by
  classical
  let g := invFunOn J I
  have hM : IsCompact (J '' tsupport q) := hc.image hJ.continuous
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv J) := hJ.deriv'
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ J '' tsupport q
  · obtain ⟨x,hx,rfl⟩ := hy
    have hxI := hs hx
    have hyI : J x ∈ J '' I := mem_image_of_mem J hxI
    have hg := contDiffAt_invFunOn_of_deriv_ne_zero hJ hIo hinj hxI
      ((hJ.differentiable (by simp) x).hasDerivAt) (hd x hxI)
    have hge : g (J x) = x := hinj (invFunOn_pos hyI).1 hxI (invFunOn_pos hyI).2
    have hden : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => |deriv J (g y)|) (J x) :=
      (contDiffAt_abs (by simpa only [hge] using hd x hxI)).comp (J x)
        (hD.contDiffAt.comp (J x) hg)
    have hquot := (hq.contDiffAt.comp (J x) hg).div hden
      (by simpa only [hge] using abs_ne_zero.mpr (hd x hxI))
    apply hquot.congr_of_eventuallyEq
    filter_upwards [(isOpen_image_of_deriv_ne_zero hJ hIo hd).mem_nhds hyI] with z hz
    simp only [branchDensity,indicator_of_mem hz,g]
    rfl
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact notMem_support.mp (fun hh => hz (support_branchDensity_subset hh))

lemma unfoldedModeDensity_smooth {J q : ℝ → ℝ} {I : Set ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) (hc : HasCompactSupport q)
    (hs : tsupport q ⊆ I) (n j : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (unfoldedModeDensity I J (invFunOn J I) (deriv J) q n j) := by
  have hmul : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => n*q x) := contDiff_const.mul hq
  have hcs : HasCompactSupport (fun x => n*q x) := hc.mul_left
  have hs' : tsupport (fun x => n*q x) ⊆ I := tsupport_mul_subset_right.trans hs
  have hh := branchDensity_smooth hJ hIo hinj hd hmul hcs hs' 
  unfold unfoldedModeDensity scaledBranchKernel
  exact contDiff_const.mul (hh.comp ((contDiff_const.mul contDiff_id).sub contDiff_const |>.div_const _))

lemma unfoldedModeDensity_compact {J q : ℝ → ℝ} {I : Set ℝ}
    (hJ : Continuous J) (hc : HasCompactSupport q) {n j : ℝ} (hn : n ≠ 0) (hj : j ≠ 0) :
    HasCompactSupport (unfoldedModeDensity I J (invFunOn J I) (deriv J) q n j) := by
  have hh := branchDensity_compact (I := I) hJ (hc.mul_left (f := fun _ => n))
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ n hn).trans (Homeomorph.addRight (-j))
  let e' : ℝ ≃ₜ ℝ := e.trans (Homeomorph.mulRight₀ (n/j) (div_ne_zero hn hj))
  have he (t : ℝ) : e' t = (n*t-j)/(j/n) := by
    dsimp [e',e]
    field_simp
    ring
  have hc' := hh.comp_homeomorph e'
  have heq : unfoldedModeDensity I J (invFunOn J I) (deriv J) q n j =
      fun t => |j/n|⁻¹ * branchDensity I J (invFunOn J I) (deriv J) (fun x => n*q x) (e' t) := by
    funext t
    rw [he]
    rfl
  rw [heq]
  exact hc'.mul_left

lemma periodizedReal_eq_periodize {q : ℝ → ℝ} (hc : HasCompactSupport q) :
    periodizedReal q = periodize q := by
  funext x
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt (R+|x|+1)
  have hs : support (fun k : ℤ => q (x+k)) ⊆ (Finset.Icc (-(N:ℤ)) N : Set ℤ) := by
    intro k hk
    have hr := hR (x+k) (subset_tsupport q hk)
    have hh : |(k:ℝ)| < N := by
      have ha := abs_sub_le (x+(k:ℝ)) 0 x
      simp only [sub_zero,zero_sub,abs_neg,add_sub_cancel_left,Real.norm_eq_abs] at hr ha
      linarith
    have hab := abs_lt.mp hh
    simp only [Finset.mem_coe,Finset.mem_Icc]
    constructor
    · exact_mod_cast (by linarith : -(N:ℝ) ≤ (k:ℝ))
    · exact_mod_cast (by linarith : (k:ℝ) ≤ (N:ℝ))
  exact tsum_eq_finsum ((Finset.finite_toSet _).subset hs)

lemma foldCircleDensity_smooth_lift {q : ℝ → ℝ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) (hc : HasCompactSupport q) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => foldCircleDensity q (x:UnitAddCircle)) := by
  have he : (fun x : ℝ => foldCircleDensity q (x:UnitAddCircle)) = periodize q := by
    funext x
    rw [foldCircleDensity_coe_all]
    exact congrFun (periodizedReal_eq_periodize hc) x
  rw [he]
  exact contDiff_periodize hq hc

/-- The literal real lift of a retained coefficient weight. The smooth cutoff
is taken before the final passage integer, as in the source. -/
public def realRetainedWeight (ψ₀ : ℝ → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (n : ℕ) (j : ℤ) (x : ℝ) : ℝ :=
  ψ₀ x^2*χ ((j:ℝ)/n) x^2*‖exactPassageCoeff m (H n) A j x‖^2

lemma realRetainedWeight_support (ψ₀ : ℝ → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (n : ℕ) (j : ℤ) :
    tsupport (realRetainedWeight ψ₀ χ m H A n j) ⊆ tsupport ψ₀ := by
  apply closure_mono
  intro x hx hz
  exact hx (by simp [realRetainedWeight,hz])

lemma realRetainedWeight_compact {ψ₀ : ℝ → ℝ} (hc : HasCompactSupport ψ₀)
    (χ : ℝ → UnitAddCircle → ℝ) (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (n : ℕ) (j : ℤ) :
    HasCompactSupport (realRetainedWeight ψ₀ χ m H A n j) :=
  hc.of_isClosed_subset isClosed_closure (realRetainedWeight_support ψ₀ χ m H A n j)

lemma realRetainedWeight_smooth {ψ₀ : ℝ → ℝ} {χ : ℝ → UnitAddCircle → ℝ}
    {m : ℤ} {H : ℕ → UnitAddCircle → UnitAddCircle} {Hl : ℕ → ℝ → ℝ}
    {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀)
    (hχ : CylinderSmooth χ.uncurry)
    (hHl : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n))
    (hH : ∀ n (t : ℝ), H n (t:UnitAddCircle) = (Hl n t:UnitAddCircle))
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A (p.1,p.2)))
    (n : ℕ) (j : ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (realRetainedWeight ψ₀ χ m H A n j) := by
  have hχ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => χ ((j:ℝ)/n) x) := hχ.comp (contDiff_const.prodMk contDiff_id)
  exact ((hψ.pow 2).mul (hχ'.pow 2)).mul
    ((smooth_exactPassageCoeff (hHl n) (hH n) hA j).norm_sq (𝕜 := ℂ))

lemma retainedWeight_lift_eq {ψ : UnitAddCircle → ℝ} {ψ₀ : ℝ → ℝ}
    (χ : ℝ → UnitAddCircle → ℝ) (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (n : ℕ) (j : ℤ)
    (he : ∀ x ∈ Ioc (0:ℝ) (0+1), ψ (x:UnitAddCircle) = ψ₀ x)
    (hs : tsupport ψ₀ ⊆ Ioc (0:ℝ) (0+1)) :
    circleDensityLift 0 (retainedCircleWeight ψ χ
      (fun n j => exactPassageCoeff m (H n) A j) n j) =
      realRetainedWeight ψ₀ χ m H A n j := by
  apply circleDensityLift_eq
  · intro x hx
    simp only [retainedCircleWeight,realRetainedWeight,he x hx]
  · exact (subset_tsupport _).trans ((realRetainedWeight_support ψ₀ χ m H A n j).trans hs)

/-- Actual retained densities are smooth at all branch edges, including their
zero set. This supplies the next passage's regularity; it is not an assumption
that the density is already smooth. -/
theorem exactRetainedPacketDensity_smooth_lift
    {I : Set ℝ} {J : ℝ → ℝ} {ψ : UnitAddCircle → ℝ} {ψ₀ : ℝ → ℝ}
    {χ : ℝ → UnitAddCircle → ℝ} {m : ℤ}
    {H : ℕ → UnitAddCircle → UnitAddCircle} {Hl : ℕ → ℝ → ℝ}
    {A : UnitAddCircle × UnitAddCircle → ℂ} {S : Finset ℤ} {n : ℕ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀) (hc : HasCompactSupport ψ₀)
    (he : ∀ x ∈ Ioc (0:ℝ) (0+1), ψ (x:UnitAddCircle) = ψ₀ x)
    (hs : tsupport ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχ : CylinderSmooth χ.uncurry)
    (hHl : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n))
    (hH : ∀ n (t : ℝ), H n (t:UnitAddCircle) = (Hl n t:UnitAddCircle))
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A (p.1,p.2)))
    (hn : 0 < n) (hS : ∀ j ∈ S, j ≠ 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => exactRetainedPacketDensity I J ψ χ m H A S n x) := by
  unfold exactRetainedPacketDensity
  simp_rw [retainedWeight_lift_eq χ m H A n _ he (hs.trans inter_subset_left)]
  apply foldCircleDensity_smooth_lift
  · apply ContDiff.sum
    intro j hj
    exact unfoldedModeDensity_smooth hJ hIo hinj hd
      (realRetainedWeight_smooth hψ hχ hHl hH hA n j)
      (realRetainedWeight_compact hc χ m H A n j)
      ((realRetainedWeight_support ψ₀ χ m H A n j).trans (hs.trans inter_subset_right)) n j
  · have hh (j : ℤ) (hj : j ∈ S) : HasCompactSupport
        (unfoldedModeDensity I J (invFunOn J I) (deriv J)
          (realRetainedWeight ψ₀ χ m H A n j) n j) :=
      unfoldedModeDensity_compact hJ.continuous
        (realRetainedWeight_compact hc χ m H A n j)
        (by exact_mod_cast hn.ne') (by exact_mod_cast hS j hj)
    exact (congrArg HasCompactSupport (funext fun time => Finset.sum_apply time _ _)).mp (HasCompactSupport.finset_sum hh)

lemma continuous_of_continuous_lift {Y : Type*} [TopologicalSpace Y]
    {f : UnitAddCircle → Y} (hf : Continuous (fun x : ℝ => f (x:UnitAddCircle))) :
    Continuous f :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr hf

end ThreeTorus
end
end

section

/-! Identification of the reference stationary marginal with the actual old
packet spectrum. In particular integer carrier speeds do not change it. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

lemma positive_circle_branch_fold
    {q : UnitAddCircle → ℝ} {q₀ J₀ : ℝ → ℝ}
    {J : UnitAddCircle → ℝ} {o : ℝ} {I : Set ℝ}
    (hq : Integrable q AddCircle.haarAddCircle) (hqm : Measurable q₀)
    (hq0 : ∀ a, 0 ≤ q a) (hq00 : ∀ x, 0 ≤ q₀ x)
    (hq₀ : ∀ x ∈ Ioc o (o+1), q (x:UnitAddCircle) = q₀ x)
    (hq₀s : support q₀ ⊆ Ioc o (o+1)) (hqs : support q₀ ⊆ I)
    (hj : Measurable J) (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀)
    (hJe : ∀ x ∈ I, J (x:UnitAddCircle) = J₀ x)
    (hIo : IsOpen I) (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0) :
    (AddCircle.haarAddCircle.withDensity (fun a => ENNReal.ofReal (q a))).map
        (fun a => (J a:UnitAddCircle)) =
      AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal
        (foldCircleDensity (branchDensity I J₀ (invFunOn J₀ I) (deriv J₀) q₀) z)) := by
  let w := branchDensity I J₀ (invFunOn J₀ I) (deriv J₀) q₀
  have hqi : Integrable q₀ := by
    rw [← circleDensityLift_eq hq₀ hq₀s]
    exact integrable_circleDensityLift hq o
  have hD : ∀ x ∈ I, HasDerivWithinAt J₀ (deriv J₀ x) I x :=
    fun x _ => (hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hIm := (isOpen_image_of_deriv_ne_zero hJ hIo hd).measurableSet
  have hwi : Integrable w := integrable_branchDensity hIo.measurableSet hIm hD hinj
    (fun _ hx => hinj.leftInvOn_invFunOn hx) hd hqi.integrableOn
  have hwm : Measurable w := measurable_branchDensity_smooth hJ hIo hinj hd hqm
  have hmap := circle_branch_pushforward hq hq₀ hq₀s hqs hj hJ.continuous.measurable hJe
    hIo.measurableSet hIm hD hinj (fun _ hx => hinj.leftInvOn_invFunOn hx) hd
  apply positive_density_map_of_vectorMeasure (AddCircle.measurable_mk'.comp hj) hq
    (integrable_foldCircleDensity hwm hwi) hq0
    (foldCircleDensity_nonneg (branchDensity_nonneg hq00))
  rw [← foldCircleDensity_pushforward hwm hwi,← hmap]
  exact (vectorMeasure_map_comp _ hj AddCircle.measurable_mk').symm

lemma stationaryWeight_change_branch {A : ℝ → ℂ} {J : ℝ → ℝ} {C I : Set ℝ}
    (hIC : I ⊆ C) (hi : InjOn J C) (hs : support A ⊆ I) :
    stationaryWeight C J A = stationaryWeight I J A := by
  have h := stationaryWeight_family_of_branch (Ω := Unit) hIC hi (fun _ => hs)
  funext s
  have hh := congrFun h (s,())
  exact hh

/-- The density of a literal old angular packet, not an abstract probability
model. The integer speed carrier vanishes on the temporal circle. -/
theorem oldPacket_spectralDensity_of_modulus
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : ℝ → ℂ}
    {v : UnitAddCircle → ℝ} {V : ℝ → ℝ} {m c : ℤ} {o : ℝ} {C I : Set ℝ}
    (hA : Continuous A) (hA₀ : Continuous A₀)
    (hmod : ∀ u a, ‖A (u,a)‖ = ‖A (u,0)‖)
    (hAe : ∀ x ∈ Ioc o (o+1), A ((x:UnitAddCircle),0) = A₀ x)
    (has : support A₀ ⊆ Ioc o (o+1)) (hAs : support A₀ ⊆ I)
    (hv : Measurable v) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hVe : ∀ x ∈ I, v (x:UnitAddCircle) = V x)
    (hIo : IsOpen I) (hIC : I ⊆ C) (hinj : InjOn (fun x => (m:ℝ)*V x) C)
    (hd : ∀ x ∈ I, deriv (fun x => (m:ℝ)*V x) x ≠ 0) :
    packetSpectralMeasure (fun a => ((v a-c:ℝ):UnitAddCircle)) m A =
      AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal
        (foldCircleDensity (stationaryWeight C (fun x => (m:ℝ)*V x) A₀) z)) := by
  have hqc : Continuous (fun u : UnitAddCircle => ‖A (u,0)‖^2) :=
    ((hA.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
  have hps := packetSpectralMeasure_of_modulus
    (φ := fun a => (((v a-(c:ℝ)) : ℝ):UnitAddCircle)) (j := m) (B := A)
    (q := fun u => ‖A (u,0)‖^2)
    (AddCircle.measurable_mk'.comp (hv.sub measurable_const)) hqc.measurable
    (fun p => by rw [hmod])
  rw [hps]
  have hmode (a : UnitAddCircle) : m • ((v a-c:ℝ):UnitAddCircle) = ((m:ℝ)*v a:UnitAddCircle) := by
    rw [← AddCircle.coe_zsmul]
    simp only [zsmul_eq_mul]
    rw [mul_sub]
    have he : ((m:ℝ)*(c:ℝ):UnitAddCircle) = 0 := by
      rw [← Int.cast_mul]
      exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨m*c,by simp⟩
    rw [AddCircle.coe_sub,he,sub_zero]
  simp_rw [hmode]
  rw [stationaryWeight_change_branch hIC hinj hAs]
  apply positive_circle_branch_fold (q₀ := fun x => ‖A₀ x‖^2)
    (hqc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hA₀.norm.pow 2).measurable) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun x hx => by rw [hAe x hx])
    (by intro x hx; apply has; intro hz; apply hx; simp [hz])
    (by intro x hx; apply hAs; intro hz; apply hx; simp [hz])
    (hv.const_mul (m:ℝ)) (contDiff_const.mul hV) (fun x hx => by rw [hVe x hx])
    hIo (hinj.mono hIC) hd

end ThreeTorus
end
end

section

/-! Actual old densities for amplitudes depending on both slow coordinates. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators ENNReal
namespace ThreeTorus

lemma map_fst_withDensity_marginal
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {q : X × Y → ℝ≥0∞} (hq : Measurable q) :
    ((μ.prod ν).withDensity q).map Prod.fst =
      μ.withDensity (fun x => ∫⁻ y, q (x,y) ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs,← lintegral_indicator (measurable_fst hs),
    ← lintegral_indicator hs,lintegral_prod _ (hq.indicator (measurable_fst hs)).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]
    apply lintegral_congr
    intro y
    exact Set.indicator_of_mem (show (x,y) ∈ Prod.fst ⁻¹' s from hx) q
  · simp only [Set.indicator_of_notMem hx]
    have hz (y : Y) : ((Prod.fst ⁻¹' s).indicator q) (x,y) = 0 :=
      Set.indicator_of_notMem (show (x,y) ∉ Prod.fst ⁻¹' s from hx) q
    simp only [hz,lintegral_zero]

lemma continuous_slowMarginal {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hA : Continuous A) :
    Continuous (fun u => ∫ a, ‖A (u,a)‖^2 ∂AddCircle.haarAddCircle) := by
  have hc : Continuous (uncurry (fun (u a : UnitAddCircle) => ‖A (u,a)‖^2)) := hA.norm.pow 2
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (X := UnitAddCircle) (Y := UnitAddCircle)
      (μ := AddCircle.haarAddCircle) hc isCompact_univ

lemma packetSpectralMeasure_marginal {φ : UnitAddCircle → UnitAddCircle}
    {A : UnitAddCircle × UnitAddCircle → ℂ} {m : ℤ}
    (hφ : Measurable φ) (hA : Continuous A) :
    packetSpectralMeasure φ m A =
      (AddCircle.haarAddCircle.withDensity (fun u => ENNReal.ofReal
        (∫ a, ‖A (u,a)‖^2 ∂AddCircle.haarAddCircle))).map (fun u => m • φ u) := by
  unfold packetSpectralMeasure slowVolume
  change Measure.map ((fun u => m • φ u) ∘ Prod.fst) _ = _
  rw [← Measure.map_map (show Measurable (fun u => m • φ u) from hφ.const_smul m) measurable_fst,
    map_fst_withDensity_marginal (q := fun p => ENNReal.ofReal (‖A p‖^2))
      (by simpa only [Pi.pow_apply] using (hA.norm.pow 2).measurable.ennreal_ofReal)]
  congr 2
  funext u
  exact (ofReal_integral_eq_lintegral_ofReal
    (((hA.comp (continuous_const.prodMk continuous_id)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (ae_of_all _ (fun a => sq_nonneg _))).symm

lemma branchDensity_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (I : Set ℝ) (J g D : ℝ → ℝ) (q : ℝ × Ω → ℝ) (s : ℝ) :
    branchDensity I J g D (fun u => ∫ a, q (u,a) ∂ν) s =
      ∫ a, branchDensity I J g D (fun u => q (u,a)) s ∂ν := by
  classical
  unfold branchDensity
  by_cases hs : s ∈ J '' I
  · simp only [Set.indicator_of_mem hs,integral_div]
  · simp only [Set.indicator_of_notMem hs,integral_zero]

/-- An arbitrary smooth/continuous old packet has the stationary marginal as
its temporal density. Spare-coordinate independence is not required. -/
theorem oldPacket_spectralDensity
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {v : UnitAddCircle → ℝ} {V : ℝ → ℝ} {m c : ℤ} {o : ℝ} {C I : Set ℝ}
    (hA : Continuous A) (hA₀ : Continuous A₀.uncurry)
    (hAe : ∀ a x, x ∈ Ioc o (o+1) → A ((x:UnitAddCircle),a) = A₀ a x)
    (has : ∀ a, support (A₀ a) ⊆ Ioc o (o+1)) (hAs : ∀ a, support (A₀ a) ⊆ I)
    (hv : Measurable v) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hVe : ∀ x ∈ I, v (x:UnitAddCircle) = V x)
    (hIo : IsOpen I) (hIC : I ⊆ C) (hinj : InjOn (fun x => (m:ℝ)*V x) C)
    (hd : ∀ x ∈ I, deriv (fun x => (m:ℝ)*V x) x ≠ 0) :
    packetSpectralMeasure (fun a => ((v a-c:ℝ):UnitAddCircle)) m A =
      AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal
        (foldCircleDensity (fun s => ∫ a, stationaryWeight C (fun x => (m:ℝ)*V x)
          (A₀ a) s ∂AddCircle.haarAddCircle) z)) := by
  let q : UnitAddCircle → ℝ := fun u => ∫ a, ‖A (u,a)‖^2 ∂AddCircle.haarAddCircle
  let q₀ : ℝ → ℝ := fun x => ∫ a, ‖A₀ a x‖^2 ∂AddCircle.haarAddCircle
  have hqc : Continuous q := continuous_slowMarginal hA
  have hq₀c : Continuous q₀ := by
    have hc : Continuous (uncurry (fun (x : ℝ) (a : UnitAddCircle) => ‖A₀ a x‖^2)) :=
      (hA₀.comp continuous_swap).norm.pow 2
    simpa only [q₀,setIntegral_univ] using
      continuous_parametric_integral_of_continuous (X := ℝ) (Y := UnitAddCircle)
        (μ := AddCircle.haarAddCircle) hc isCompact_univ
  have hs (K : Set ℝ) (hK : ∀ a, support (A₀ a) ⊆ K) : support q₀ ⊆ K := by
    intro x hx
    by_contra hnot
    apply hx
    have hz (a : UnitAddCircle) : A₀ a x = 0 := by
      by_contra hn
      exact hnot (hK a hn)
    simp only [q₀,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),integral_zero]
  have hmap := packetSpectralMeasure_marginal (m := m) (A := A)
    (φ := fun a => (((v a-(c:ℝ)) : ℝ):UnitAddCircle))
    (AddCircle.measurable_mk'.comp (hv.sub measurable_const)) hA
  rw [hmap]
  have hmode (a : UnitAddCircle) : m • ((v a-c:ℝ):UnitAddCircle) =
      (((m:ℝ)*v a:ℝ):UnitAddCircle) := by
    rw [← AddCircle.coe_zsmul]
    simp only [zsmul_eq_mul]
    rw [mul_sub]
    have he : ((m:ℝ)*(c:ℝ):UnitAddCircle) = 0 := by
      rw [← Int.cast_mul]
      exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨m*c,by simp⟩
    rw [AddCircle.coe_sub,he,sub_zero]
  simp_rw [hmode]
  have hb : branchDensity I (fun x => (m:ℝ)*V x)
      (invFunOn (fun x => (m:ℝ)*V x) I) (deriv (fun x => (m:ℝ)*V x)) q₀ =
      fun s => ∫ a, stationaryWeight C (fun x => (m:ℝ)*V x) (A₀ a) s
        ∂AddCircle.haarAddCircle := by
    funext s
    rw [show q₀ = fun x => ∫ a, ‖A₀ a x‖^2 ∂AddCircle.haarAddCircle from rfl,
      branchDensity_integral (q := fun p : ℝ × UnitAddCircle => ‖A₀ p.2 p.1‖^2)]
    apply integral_congr_ae
    filter_upwards [] with a
    exact congrFun (stationaryWeight_change_branch hIC hinj (hAs a)).symm s
  rw [← hb]
  exact positive_circle_branch_fold
    (hqc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hq₀c.measurable (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun x hx => integral_congr_ae (ae_of_all _ (fun a => by dsimp only; rw [hAe a x hx])))
    (hs _ has) (hs _ hAs) (hv.const_mul (m:ℝ)) (contDiff_const.mul hV)
    (fun x hx => by rw [hVe x hx]) hIo (hinj.mono hIC) hd

end ThreeTorus
end
end

section

/-! The unchanged old spectral marginal, as a signed pushforward, for applying
L¹ contraction to physical cutoffs. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators ENNReal
namespace ThreeTorus

lemma signed_circle_branch_fold
    {q : UnitAddCircle → ℝ} {q₀ J₀ : ℝ → ℝ}
    {J : UnitAddCircle → ℝ} {o : ℝ} {I : Set ℝ}
    (hq : Integrable q AddCircle.haarAddCircle) (hqm : Measurable q₀)
    (hq₀ : ∀ x ∈ Ioc o (o+1), q (x:UnitAddCircle) = q₀ x)
    (hq₀s : support q₀ ⊆ Ioc o (o+1)) (hqs : support q₀ ⊆ I)
    (hj : Measurable J) (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀)
    (hJe : ∀ x ∈ I, J (x:UnitAddCircle) = J₀ x)
    (hIo : IsOpen I) (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0) :
    Integrable (foldCircleDensity (branchDensity I J₀ (invFunOn J₀ I) (deriv J₀) q₀))
      AddCircle.haarAddCircle ∧
    (AddCircle.haarAddCircle.withDensityᵥ q).map (fun a => (J a:UnitAddCircle)) =
      AddCircle.haarAddCircle.withDensityᵥ
        (foldCircleDensity (branchDensity I J₀ (invFunOn J₀ I) (deriv J₀) q₀)) := by
  let w := branchDensity I J₀ (invFunOn J₀ I) (deriv J₀) q₀
  have hqi : Integrable q₀ := by
    rw [← circleDensityLift_eq hq₀ hq₀s]
    exact integrable_circleDensityLift hq o
  have hD : ∀ x ∈ I, HasDerivWithinAt J₀ (deriv J₀ x) I x :=
    fun x _ => (hJ.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
  have hIm := (isOpen_image_of_deriv_ne_zero hJ hIo hd).measurableSet
  have hwi : Integrable w := integrable_branchDensity hIo.measurableSet hIm hD hinj
    (fun _ hx => hinj.leftInvOn_invFunOn hx) hd hqi.integrableOn
  have hwm : Measurable w := measurable_branchDensity_smooth hJ hIo hinj hd hqm
  have hmap := circle_branch_pushforward hq hq₀ hq₀s hqs hj hJ.continuous.measurable hJe
    hIo.measurableSet hIm hD hinj (fun _ hx => hinj.leftInvOn_invFunOn hx) hd
  refine ⟨integrable_foldCircleDensity hwm hwi,?_⟩
  rw [← foldCircleDensity_pushforward hwm hwi,← hmap]
  exact (vectorMeasure_map_comp _ hj AddCircle.measurable_mk').symm

theorem oldStationaryMarginal_map
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {v : UnitAddCircle → ℝ} {V : ℝ → ℝ} {m : ℤ} {o : ℝ} {C I : Set ℝ}
    (hA : Continuous A) (hA₀ : Continuous A₀.uncurry)
    (hAe : ∀ a x, x ∈ Ioc o (o+1) → A ((x:UnitAddCircle),a) = A₀ a x)
    (has : ∀ a, support (A₀ a) ⊆ Ioc o (o+1)) (hAs : ∀ a, support (A₀ a) ⊆ I)
    (hv : Measurable v) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hVe : ∀ x ∈ I, v (x:UnitAddCircle) = V x)
    (hIo : IsOpen I) (hIC : I ⊆ C) (hinj : InjOn (fun x => (m:ℝ)*V x) C)
    (hd : ∀ x ∈ I, deriv (fun x => (m:ℝ)*V x) x ≠ 0) :
    let p := foldCircleDensity (fun s => ∫ a, stationaryWeight C (fun x => (m:ℝ)*V x)
      (A₀ a) s ∂AddCircle.haarAddCircle)
    Integrable p AddCircle.haarAddCircle ∧
      (AddCircle.haarAddCircle.withDensityᵥ (fun u => ∫ a, ‖A (u,a)‖^2
        ∂AddCircle.haarAddCircle)).map (fun u => (((m:ℝ)*v u : ℝ):UnitAddCircle)) =
          AddCircle.haarAddCircle.withDensityᵥ p := by
  dsimp only
  let q : UnitAddCircle → ℝ := fun u => ∫ a, ‖A (u,a)‖^2 ∂AddCircle.haarAddCircle
  let q₀ : ℝ → ℝ := fun x => ∫ a, ‖A₀ a x‖^2 ∂AddCircle.haarAddCircle
  have hqc : Continuous q := continuous_slowMarginal hA
  have hq₀c : Continuous q₀ := by
    have hc : Continuous (uncurry (fun (x : ℝ) (a : UnitAddCircle) => ‖A₀ a x‖^2)) :=
      (hA₀.comp continuous_swap).norm.pow 2
    simpa only [q₀,setIntegral_univ] using
      continuous_parametric_integral_of_continuous (X := ℝ) (Y := UnitAddCircle)
        (μ := AddCircle.haarAddCircle) hc isCompact_univ
  have hs (K : Set ℝ) (hK : ∀ a, support (A₀ a) ⊆ K) : support q₀ ⊆ K := by
    intro x hx
    by_contra hnot
    apply hx
    have hz (a : UnitAddCircle) : A₀ a x = 0 := by
      by_contra hn
      exact hnot (hK a hn)
    simp only [q₀,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),integral_zero]
  have hb : branchDensity I (fun x => (m:ℝ)*V x)
      (invFunOn (fun x => (m:ℝ)*V x) I) (deriv (fun x => (m:ℝ)*V x)) q₀ =
      fun s => ∫ a, stationaryWeight C (fun x => (m:ℝ)*V x) (A₀ a) s
        ∂AddCircle.haarAddCircle := by
    funext s
    rw [show q₀ = fun x => ∫ a, ‖A₀ a x‖^2 ∂AddCircle.haarAddCircle from rfl,
      branchDensity_integral (q := fun p : ℝ × UnitAddCircle => ‖A₀ p.2 p.1‖^2)]
    apply integral_congr_ae
    filter_upwards [] with a
    exact congrFun (stationaryWeight_change_branch hIC hinj (hAs a)).symm s
  rw [← hb]
  exact signed_circle_branch_fold
    (hqc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hq₀c.measurable
    (fun x hx => integral_congr_ae (ae_of_all _ (fun a => by dsimp only; rw [hAe a x hx])))
    (hs _ has) (hs _ hAs) (hv.const_mul (m:ℝ)) (contDiff_const.mul hV)
    (fun x hx => by rw [hVe x hx]) hIo (hinj.mono hIC) hd

end ThreeTorus
end
end

section

/-! The neutral passage's old cutoff reference differs from the actual old
packet density by at most its physical missing mass. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

lemma cutoff_slowMarginal_l1
    {A : UnitAddCircle × UnitAddCircle → ℂ} {ψ : UnitAddCircle → ℝ}
    (hA : Continuous A) (hψc : Continuous ψ) (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1)
    {B : ℝ} (_hB : 0 ≤ B) (hAb : ∀ p, ‖A p‖^2 ≤ B) :
    (∫ u, |(∫ a, ‖A (u,a)‖^2 ∂AddCircle.haarAddCircle)-
      (∫ a, ‖(ψ a:ℂ)*A (u,a)‖^2 ∂AddCircle.haarAddCircle)| ∂AddCircle.haarAddCircle) ≤
      B*(∫ a, (1-ψ a^2) ∂AddCircle.haarAddCircle) := by
  let D := B*(∫ a, (1-ψ a^2) ∂AddCircle.haarAddCircle)
  have hd : ∀ u, |(∫ a, ‖A (u,a)‖^2 ∂AddCircle.haarAddCircle)-
      (∫ a, ‖(ψ a:ℂ)*A (u,a)‖^2 ∂AddCircle.haarAddCircle)| ≤ D := by
    intro u
    have ha : Continuous (fun a => ‖A (u,a)‖^2) :=
      (hA.comp (continuous_const.prodMk continuous_id)).norm.pow 2
    have hap : Continuous (fun a => ‖(ψ a:ℂ)*A (u,a)‖^2) :=
      ((Complex.continuous_ofReal.comp hψc).mul
        (hA.comp (continuous_const.prodMk continuous_id))).norm.pow 2
    have hc : Continuous (fun a => ‖A (u,a)‖^2-‖(ψ a:ℂ)*A (u,a)‖^2) := ha.sub hap
    have he (a : UnitAddCircle) : ‖A (u,a)‖^2-‖(ψ a:ℂ)*A (u,a)‖^2 =
        (1-ψ a^2)*‖A (u,a)‖^2 := by
      simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      ring
    have hz (a : UnitAddCircle) : 0 ≤ ‖A (u,a)‖^2-‖(ψ a:ℂ)*A (u,a)‖^2 := by
      rw [he]
      exact mul_nonneg (by nlinarith [(hψ a).1,(hψ a).2]) (sq_nonneg _)
    rw [← integral_sub (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      abs_of_nonneg (integral_nonneg hz)]
    have hbound : Continuous (fun a => B*(1-ψ a^2)) :=
      continuous_const.mul (continuous_const.sub (hψc.pow 2))
    calc
      _ ≤ ∫ a, B*(1-ψ a^2) ∂AddCircle.haarAddCircle := by
        apply integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hbound.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        intro a
        dsimp only
        rw [he,mul_comm B]
        exact mul_le_mul_of_nonneg_left (hAb _) (by nlinarith [(hψ a).1,(hψ a).2])
      _ = D := by rw [integral_const_mul]
  calc
    _ ≤ ∫ _ : UnitAddCircle, D ∂AddCircle.haarAddCircle := by
      exact integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (integrable_const D)
        (ae_of_all _ hd)
    _ = _ := by simp [D]

/-- The reference in the neutral Riemann estimate is genuinely the cutoff
old spectrum. Its loss is bounded independently of slope, residue modulus or
passage integer. -/
theorem oldStationaryMarginal_cutoff_l1
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {v : UnitAddCircle → ℝ} {V : ℝ → ℝ} {m : ℤ} {o : ℝ} {C I : Set ℝ}
    (hA : Continuous A) (hA₀ : Continuous A₀.uncurry)
    (hAe : ∀ a x, x ∈ Ioc o (o+1) → A ((x:UnitAddCircle),a) = A₀ a x)
    (has : ∀ a, support (A₀ a) ⊆ Ioc o (o+1)) (hAs : ∀ a, support (A₀ a) ⊆ I)
    (hv : Measurable v) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hVe : ∀ x ∈ I, v (x:UnitAddCircle) = V x)
    (hIo : IsOpen I) (hIC : I ⊆ C) (hinj : InjOn (fun x => (m:ℝ)*V x) C)
    (hd : ∀ x ∈ I, deriv (fun x => (m:ℝ)*V x) x ≠ 0)
    {ψ : UnitAddCircle → ℝ} (hψc : Continuous ψ) (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hAb : ∀ p, ‖A p‖^2 ≤ B) :
    let p := foldCircleDensity (fun s => ∫ a, stationaryWeight C (fun x => (m:ℝ)*V x)
      (A₀ a) s ∂AddCircle.haarAddCircle)
    let pψ := foldCircleDensity (fun s => ∫ a, stationaryWeight C (fun x => (m:ℝ)*V x)
      (fun x => (ψ a:ℂ)*A₀ a x) s ∂AddCircle.haarAddCircle)
    (∫ z, |pψ z-p z| ∂AddCircle.haarAddCircle) ≤
      B*(∫ a, (1-ψ a^2) ∂AddCircle.haarAddCircle) := by
  dsimp only
  let Aψ : UnitAddCircle × UnitAddCircle → ℂ := fun p => (ψ p.2:ℂ)*A p
  let A₀ψ : UnitAddCircle → ℝ → ℂ := fun a x => (ψ a:ℂ)*A₀ a x
  have hAψ : Continuous Aψ := ((Complex.continuous_ofReal.comp hψc).comp continuous_snd).mul hA
  have hA₀ψ : Continuous A₀ψ.uncurry :=
    ((Complex.continuous_ofReal.comp hψc).comp continuous_fst).mul hA₀
  have hs (K : Set ℝ) (hK : ∀ a, support (A₀ a) ⊆ K) : ∀ a, support (A₀ψ a) ⊆ K := by
    intro a x hx
    exact hK a (right_ne_zero_of_mul hx)
  have he : ∀ a x, x ∈ Ioc o (o+1) → Aψ ((x:UnitAddCircle),a) = A₀ψ a x := by
    intro a x hx
    dsimp only [Aψ,A₀ψ]
    rw [hAe a x hx]
  obtain ⟨hpi,hmap⟩ := oldStationaryMarginal_map hA hA₀ hAe has hAs hv hV hVe hIo hIC hinj hd
  obtain ⟨hψi,hψmap⟩ := oldStationaryMarginal_map hAψ hA₀ψ he (hs _ has) (hs _ hAs)
    hv hV hVe hIo hIC hinj hd
  have hq := continuous_slowMarginal hA
  have hqψ := continuous_slowMarginal hAψ
  have hb := l1_pushforward_difference
    (hqψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hψi hpi
    (AddCircle.measurable_mk'.comp (hv.const_mul (m:ℝ))) hψmap hmap
  refine hb.trans ?_
  simp only [Aψ,abs_sub_comm]
  exact cutoff_slowMarginal_l1 hA hψc hψ hB hAb

end ThreeTorus
end
end

section

/-! Quantitative physical and spectral conclusions for the same actual packet.
This is the analytic (not yet geometric finite-stage) transmission boundary. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators FourierTransform
namespace ThreeTorus

lemma sq_norm_sub_le_two (x y z : ℂ) :
    ‖x-z‖^2 ≤ 2*‖x-y‖^2+2*‖y-z‖^2 := by
  have hh : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
    convert norm_add_le (x-y) (y-z) using 1
    congr 1
    ring
  have h0 := norm_nonneg (x-z)
  have h1 := norm_nonneg (x-y)
  have h2 := norm_nonneg (y-z)
  nlinarith [sq_nonneg (‖x-y‖-‖y-z‖)]

lemma continuous_passageChart {H : UnitAddCircle → UnitAddCircle} (hH : Continuous H) :
    Continuous (passageChart H) := by
  change Continuous (fun x : TripleTorus => (x.2.1,x.2.2,x.1+(-H x.2.1)))
  exact continuous_snd.fst.prodMk (continuous_snd.snd.prodMk
    (continuous_fst.add (hH.comp continuous_snd.fst).neg))

lemma continuous_retainedPassage {ψ : UnitAddCircle → ℝ}
    {χ : ℝ → UnitAddCircle → ℝ} {m : ℤ}
    {H : ℕ → UnitAddCircle → UnitAddCircle} {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hψ : Continuous ψ) (hχ : Continuous χ.uncurry)
    (hH : ∀ n, Continuous (H n)) (hA : Continuous A) (n : ℕ) (S : Finset ℤ) :
    Continuous (retainedPassage m (H n) A S (fun j => χ ((j:ℝ)/n)) ψ) := by
  change Continuous (fun x => ∑ j ∈ S, packet j (retainedAmplitude ψ χ m H A n j) x)
  exact continuous_finsetSum _ (fun j _ => continuous_packet
    (continuous_retainedAmplitude hψ hχ hH hA n j))

lemma cutoff_packet_error_eq {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hmod : ∀ u a, ‖A (u,a)‖ = ‖A (u,0)‖) (ψ : UnitAddCircle → ℝ) (m : ℤ) :
    (∫ x : TripleTorus, ‖packet m A x-(ψ x.2.2:ℂ)*packet m A x‖^2 ∂tripleVolume) =
      (∫ u, ‖A (u,0)‖^2 ∂AddCircle.haarAddCircle)*
      (∫ a, (1-ψ a)^2 ∂AddCircle.haarAddCircle) := by
  have he (x : TripleTorus) : ‖packet m A x-(ψ x.2.2:ℂ)*packet m A x‖^2 =
      ‖A (x.2.1,0)‖^2*(1-ψ x.2.2)^2 := by
    rw [show packet m A x-(ψ x.2.2:ℂ)*packet m A x =
      (1-(ψ x.2.2:ℂ))*packet m A x by ring]
    simp only [packet,norm_mul,fourier_apply,Circle.norm_coe,mul_one]
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,hmod]
    ring
  simp_rw [he]
  change (∫ x : UnitAddCircle × (UnitAddCircle × UnitAddCircle),
    ‖A (x.2.1,0)‖^2*(1-ψ x.2.2)^2 ∂AddCircle.haarAddCircle.prod slowVolume) = _
  rw [integral_fun_snd (μ := AddCircle.haarAddCircle) (ν := slowVolume)
    (fun p : UnitAddCircle × UnitAddCircle => ‖A (p.1,0)‖^2*(1-ψ p.2)^2)]
  simpa only [probReal_univ,one_smul] using
    (integral_prod_mul (μ := AddCircle.haarAddCircle) (ν := AddCircle.haarAddCircle)
      (fun u => ‖A (u,0)‖^2) (fun a => (1-ψ a)^2))

lemma cutoff_packet_error_le {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hmod : ∀ u a, ‖A (u,a)‖ = ‖A (u,0)‖) {δ : ℝ}
    (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8) (m : ℤ) :
    (∫ x : TripleTorus,
      ‖packet m A x-(neutralCircleCutoff c x.2.2:ℂ)*packet m A x‖^2 ∂tripleVolume) ≤
      (∫ u, ‖A (u,0)‖^2 ∂AddCircle.haarAddCircle)*(4*δ) := by
  rw [cutoff_packet_error_eq hmod]
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg (fun _ => sq_nonneg _))
  have hc := continuous_neutralCircleCutoff c
  have hi : Integrable (fun a => (1-neutralCircleCutoff c a^2)) AddCircle.haarAddCircle :=
    (continuous_const.sub (hc.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ a, (1-neutralCircleCutoff c a^2) ∂AddCircle.haarAddCircle := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) hi
      exact ae_of_all _ (fun a => by
        have h := neutralCircleCutoff_bounds c hδ a
        nlinarith)
    _ ≤ _ := neutralCircleCutoff_error c hδ hδ'

/-- Removing the good-arc cutoff adds no assumed physical approximation.
Its missing mass is explicitly paid. -/
lemma uncut_retainedPassage_error_le
    {A : UnitAddCircle × UnitAddCircle → ℂ} {m : ℤ}
    {H : ℕ → UnitAddCircle → UnitAddCircle} {χ : ℝ → UnitAddCircle → ℝ}
    (hA : Continuous A) (hH : ∀ n, Continuous (H n)) (hχ : Continuous χ.uncurry)
    (hmod : ∀ u a, ‖A (u,a)‖ = ‖A (u,0)‖) {δ : ℝ}
    (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8) (n : ℕ) (S : Finset ℤ) :
    (∫ x : TripleTorus,
      ‖packet m A x-retainedPassage m (H n) A S (fun j => χ ((j:ℝ)/n))
        (neutralCircleCutoff c) (passageChart (H n) x)‖^2 ∂tripleVolume) ≤
      8*δ*(∫ u, ‖A (u,0)‖^2 ∂AddCircle.haarAddCircle)+
      2*(∫ x : TripleTorus,
      ‖(neutralCircleCutoff c x.2.2:ℂ)*packet m A x-
        retainedPassage m (H n) A S (fun j => χ ((j:ℝ)/n))
          (neutralCircleCutoff c) (passageChart (H n) x)‖^2 ∂tripleVolume) := by
  let f := packet m A
  let g := fun x : TripleTorus => (neutralCircleCutoff c x.2.2:ℂ)*f x
  let h := fun x : TripleTorus => retainedPassage m (H n) A S (fun j => χ ((j:ℝ)/n))
    (neutralCircleCutoff c) (passageChart (H n) x)
  have hf : Continuous f := continuous_packet hA
  have hg : Continuous g := (Complex.continuous_ofReal.comp
    ((continuous_neutralCircleCutoff c).comp continuous_snd.snd)).mul hf
  have hh : Continuous h :=
    (continuous_retainedPassage (continuous_neutralCircleCutoff c) hχ hH hA n S).comp
      (continuous_passageChart (hH n))
  have hi (v w : TripleTorus → ℂ) (hv : Continuous v) (hw : Continuous w) :
      Integrable (fun x => ‖v x-w x‖^2) tripleVolume :=
    ((hv.sub hw).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfg := hi f g hf hg
  have hgh := hi g h hg hh
  calc
    _ ≤ ∫ x, (2*‖f x-g x‖^2+2*‖g x-h x‖^2) ∂tripleVolume := by
      apply integral_mono (hi f h hf hh) ((hfg.const_mul 2).add (hgh.const_mul 2))
      intro x
      exact sq_norm_sub_le_two (f x) (g x) (h x)
    _ = 2*(∫ x, ‖f x-g x‖^2 ∂tripleVolume)+2*(∫ x, ‖g x-h x‖^2 ∂tripleVolume) := by
      rw [integral_add (hfg.const_mul 2) (hgh.const_mul 2),integral_const_mul,integral_const_mul]
    _ ≤ _ := by
      have hh := cutoff_packet_error_le hmod c hδ hδ' m
      change (∫ x, ‖f x-g x‖^2 ∂tripleVolume) ≤ _ at hh
      dsimp only [g,h]
      nlinarith

/-- A single actual quantile passage simultaneously satisfies the physical,
spectral, smoothness and all bilateral-moment conclusions. The passage integer
remains arbitrarily large after the law, cutoffs and amplitudes are fixed. -/
theorem exact_quantile_passage
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {Pr V : ℝ → ℝ} {m : ℤ} {Δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R : ℝ}
    (hm : m ≠ 0)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(Pr x+Δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hAd : Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ p.1) p.2))
    (hAr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ a, support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Pr)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv Pr = V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (h0 : 0 ∉ (fun x => (m:ℝ)*V x) '' Icc l u)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hΔt : Tendsto Δ atTop (𝓝 0))
    (hmod : ∀ a x, ‖A₀ a x‖ = ‖A₀ 0 x‖)
    (hmodA : ∀ u a, ‖A (u,a)‖ = ‖A (u,0)‖)
    (hAs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A (p.1,p.2)))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hρm : ∫ y, ρ y = 1)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |ρ y| ≤ C/(1+y^2)) {D : ℝ}
    (hF : ∀ v, D < |v| → 𝓕 (fun y => (ρ y : ℂ)) v = 0)
    {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8)
    {χ : ℝ → UnitAddCircle → ℝ}
    (hχs : CylinderSmooth χ.uncurry)
    (hχc : Continuous χ.uncurry) (hcχ : HasCompactSupport χ.uncurry) (hzχ : ∀ a, χ 0 a = 0)
    (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s ≠ 0 → χ s a = 1)
    {g : UnitAddCircle → ℝ} (hg : Continuous g) {ε : ℝ}
    (hideal : ∀ s ∈ support (stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ 0)),
      ∀ y, |foldCircleDensity (scaledDensity ρ s) y-g y| ≤ ε)
    {η : ℝ} (hη : 0 < η) :
    let w := stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ 0)
    ∃ S : ℕ → Finset ℤ,
      (∀ n, 0 < n → ∀ j ∈ S n, j ≠ 0) ∧
      (∀ n, 0 < n → ∀ j ∉ S n, ∀ a, χ ((j:ℝ)/n) a = 0) ∧
      ∀ᶠ n : ℕ in atTop,
        let ψ := neutralCircleCutoff c
        let J := quantileCircleJitter ρ c
        let φ := fun a => (((1+J a/n)/n:ℝ):UnitAddCircle)
        let f := retainedPassage m (H n) A (S n) (fun j => χ ((j:ℝ)/n)) ψ
        let p := exactRetainedPacketDensity (Ioo δ (1-δ)) (lawJitter ρ c) ψ χ m H A (S n) n
        (∫ x : TripleTorus, ‖packet m A x-f (passageChart (H n) x)‖^2 ∂tripleVolume) <
          8*δ*(∫ u, ‖A (u,0)‖^2 ∂AddCircle.haarAddCircle)+η ∧
        (∫ z, |p z-foldCircleDensity w z*g ((n:ℤ) • z)| ∂AddCircle.haarAddCircle) <
          (∫ s, w s)*(4*δ+ε)+η ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => p x) ∧
        (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter φ k x) ∂tripleVolume) =
          ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle) ∧
        (∀ j u a, ‖retainedAmplitude ψ χ m H A n j (u,a)‖ =
          ‖retainedAmplitude ψ χ m H A n j (u,0)‖) := by
  dsimp only
  obtain ⟨S,hSN,hST,hsp⟩ := exact_quantile_circle_spectral_estimate hm hH hA hA₀ hAc hAd hAr
    hsupp hlo huo hlu hR hPr hV hPV hdV h0 hHc hAcont hΔt hmod
    hρ hi hp hρm hC hb hF c hδ hδ' hχc hcχ hzχ hχ hχW hg hideal hη
  refine ⟨S,hSN,hST,?_⟩
  have hψc := continuous_neutralCircleCutoff c
  have hph := exact_physical_retainedPassage_tendsto hm hH hA hA₀ hAc hAd hsupp
    hlo huo hlu hR hPr hV hPV hdV hHc hAcont hΔt hχc hχ
    (neutralCircleCutoff c) hψc (neutralCircleCutoff_bounds c hδ) hχW S hST
  have hJs := lawJitter_smooth c hρ hi hp hρm
  have hJinj := lawJitter_injOn c hρ.continuous hi hp hρm hδ
  have hJd : ∀ x ∈ Ioo δ (1-δ), deriv (lawJitter ρ c) x ≠ 0 := by
    intro x hx
    obtain ⟨hd,hdp⟩ := lawJitter_deriv_pos c hρ hi hp hρm hδ hx
    rw [hd.deriv]
    exact hdp.ne'
  have hψs : tsupport c.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) := by
    intro x hx
    have hh := c.ψ_support hx
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
  have heψ : ∀ x ∈ Ioc (0:ℝ) (0+1), neutralCircleCutoff c (x:UnitAddCircle) = c.ψ x := by
    intro x hx
    exact lawPsi_eq c hδ ⟨hx.1.le,by simpa using hx.2⟩
  have hψsupport : ∀ x ∈ Ioc (0:ℝ) 1,
      neutralCircleCutoff c (x:UnitAddCircle) ≠ 0 → x ∈ Ioo δ (1-δ) := by
    intro x hx hn
    rw [heψ x (by simpa using hx)] at hn
    exact (hψs (subset_tsupport c.ψ hn)).2
  have hHl : ∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (n:ℝ)*(Pr x+Δ n*x)) :=
    fun _ => contDiff_const.mul (hPr.add (contDiff_const.mul contDiff_id))
  filter_upwards [hsp,hph.eventually (eventually_lt_nhds (half_pos hη)),
    eventually_gt_atTop (0:ℕ)] with n hnsp hnph hn
  refine ⟨?_,hnsp,?_,?_,?_⟩
  · have hh := uncut_retainedPassage_error_le (m := m) hAcont hHc hχc hmodA c hδ hδ' n (S n)
    exact hh.trans_lt (by linarith)
  · exact exactRetainedPacketDensity_smooth_lift hJs isOpen_Ioo hJinj hJd
      c.ψ_smooth c.ψ_compact heψ hψs hχs hHl hH hAs hn (hSN n hn)
  · intro k
    exact retainedPassage_spectral_moment hψc hχc hHc hAcont hψsupport
      (continuous_quantileCircleJitter c hρ hi hp hρm) hJs
      (fun x _ => quantileCircleJitter_coe ρ c x) isOpen_Ioo hJinj hJd hn (hSN n hn) k
  · exact fun _ _ _ => retainedAmplitude_modulus _ _ _ _ _ _ _ _ _

end ThreeTorus
end
end

section

/-! Quantitative good-arc cutoff losses for genuine two-coordinate amplitudes.
This does not presume spare-coordinate independence. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

lemma continuous_stationaryWeight_parameter {Ω : Type*} [TopologicalSpace Ω]
    {A : Ω → ℝ → ℂ} (hA : Continuous A.uncurry) (C : Set ℝ) (J : ℝ → ℝ) (s : ℝ) :
    Continuous (fun a => stationaryWeight C J (A a) s) := by
  classical
  unfold stationaryWeight branchDensity
  by_cases hs : s ∈ J '' C
  · simp only [Set.indicator_of_mem hs]
    exact ((hA.comp (continuous_id.prodMk continuous_const)).norm.pow 2).div_const _
  · simp only [Set.indicator_of_notMem hs]
    exact continuous_const

lemma stationaryCutoffLift_marginal {A : UnitAddCircle → ℝ → ℂ}
    {ψ : UnitAddCircle → ℝ} {ψ₀ : ℝ → ℝ} {o : ℝ}
    (heψ : ∀ x ∈ Ioc o (o+1), ψ₀ x = ψ (x:UnitAddCircle))
    (hsψ : support ψ₀ ⊆ Ioc o (o+1)) (C : Set ℝ) (J : ℝ → ℝ) (s : ℝ) :
    (∫ a : ℝ, stationaryCutoffLift C J
      (fun p : ℝ × ℝ => A (p.2:UnitAddCircle) p.1) ψ₀ (a,s)) =
      ∫ a, stationaryWeight C J (fun x => (ψ a:ℂ)*A a x) s ∂AddCircle.haarAddCircle := by
  let q : UnitAddCircle → ℝ := fun a => ψ a^2*stationaryWeight C J (A a) s
  have he : circleDensityLift o q = fun a => stationaryCutoffLift C J
      (fun p : ℝ × ℝ => A (p.2:UnitAddCircle) p.1) ψ₀ (a,s) := by
    apply circleDensityLift_eq
    · intro x hx
      simp only [q,stationaryCutoffLift,heψ x hx]
    · intro x hx
      apply hsψ
      intro hz
      exact hx (by simp [stationaryCutoffLift,hz])
  rw [← he,circle_integral_lift]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [stationaryWeight_mul]
  simp [q,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma packet_cutoff_error_uniform {A : UnitAddCircle × UnitAddCircle → ℂ}
    {ψ : UnitAddCircle → ℝ} (hψc : Continuous ψ) (hψ : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hAb : ∀ p, ‖A p‖^2 ≤ B) (m : ℤ) :
    (∫ x : TripleTorus, ‖packet m A x-(ψ x.2.2:ℂ)*packet m A x‖^2 ∂tripleVolume) ≤
      B*(∫ a, (1-ψ a^2) ∂AddCircle.haarAddCircle) := by
  have hc : Continuous (fun x : TripleTorus => B*(1-ψ x.2.2^2)) :=
    continuous_const.mul (continuous_const.sub ((hψc.comp continuous_snd.snd).pow 2))
  have hi := hc.integrable_of_hasCompactSupport (μ := tripleVolume)
    (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x : TripleTorus, B*(1-ψ x.2.2^2) ∂tripleVolume := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) hi
      filter_upwards [] with x
      have he : ‖packet m A x-(ψ x.2.2:ℂ)*packet m A x‖^2 =
          ‖A (x.2.1,x.2.2)‖^2*(1-ψ x.2.2)^2 := by
        rw [show packet m A x-(ψ x.2.2:ℂ)*packet m A x =
          (1-(ψ x.2.2:ℂ))*packet m A x by ring]
        simp only [packet,norm_mul,fourier_apply,Circle.norm_coe,mul_one]
        rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          mul_pow,sq_abs]
        ring
      rw [he]
      have h := hψ x.2.2
      calc
        _ ≤ B*(1-ψ x.2.2)^2 := mul_le_mul_of_nonneg_right (hAb _) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ = _ := by
      change (∫ x : UnitAddCircle × (UnitAddCircle × UnitAddCircle),
        B*(1-ψ x.2.2^2) ∂AddCircle.haarAddCircle.prod slowVolume) = _
      rw [integral_fun_snd (μ := AddCircle.haarAddCircle (T := (1:ℝ))) (ν := slowVolume)
        (fun p : UnitAddCircle × UnitAddCircle => B*(1-ψ p.2^2))]
      simp only [probReal_univ,one_smul]
      change (∫ x : UnitAddCircle × UnitAddCircle, B*(1-ψ x.2^2)
        ∂AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) = _
      rw [integral_fun_snd (μ := AddCircle.haarAddCircle (T := (1:ℝ)))
        (ν := AddCircle.haarAddCircle) (fun a : UnitAddCircle => B*(1-ψ a^2))]
      simp only [probReal_univ,one_smul,integral_const_mul]

lemma packet_neutral_cutoff_error {A : UnitAddCircle × UnitAddCircle → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hAb : ∀ p, ‖A p‖^2 ≤ B) {δ : ℝ}
    (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8) (m : ℤ) :
    (∫ x : TripleTorus, ‖packet m A x-(neutralCircleCutoff c x.2.2:ℂ)*packet m A x‖^2
      ∂tripleVolume) ≤ B*(4*δ) :=
  (packet_cutoff_error_uniform (continuous_neutralCircleCutoff c)
    (neutralCircleCutoff_bounds c hδ) hB hAb m).trans
      (mul_le_mul_of_nonneg_left (neutralCircleCutoff_error c hδ hδ') hB)

lemma uncut_retainedPassage_uniform_error
    {A : UnitAddCircle × UnitAddCircle → ℂ} {m : ℤ}
    {H : ℕ → UnitAddCircle → UnitAddCircle} {χ : ℝ → UnitAddCircle → ℝ}
    (hA : Continuous A) (hH : ∀ n, Continuous (H n)) (hχ : Continuous χ.uncurry)
    {B : ℝ} (hB : 0 ≤ B) (hAb : ∀ p, ‖A p‖^2 ≤ B) {δ : ℝ}
    (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8) (n : ℕ) (S : Finset ℤ) :
    (∫ x : TripleTorus,
      ‖packet m A x-retainedPassage m (H n) A S (fun j => χ ((j:ℝ)/n))
        (neutralCircleCutoff c) (passageChart (H n) x)‖^2 ∂tripleVolume) ≤
      8*δ*B+2*(∫ x : TripleTorus,
      ‖(neutralCircleCutoff c x.2.2:ℂ)*packet m A x-
        retainedPassage m (H n) A S (fun j => χ ((j:ℝ)/n))
          (neutralCircleCutoff c) (passageChart (H n) x)‖^2 ∂tripleVolume) := by
  let f := packet m A
  let g := fun x : TripleTorus => (neutralCircleCutoff c x.2.2:ℂ)*f x
  let h := fun x : TripleTorus => retainedPassage m (H n) A S (fun j => χ ((j:ℝ)/n))
    (neutralCircleCutoff c) (passageChart (H n) x)
  have hf : Continuous f := continuous_packet hA
  have hg : Continuous g := (Complex.continuous_ofReal.comp
    ((continuous_neutralCircleCutoff c).comp continuous_snd.snd)).mul hf
  have hh : Continuous h :=
    (continuous_retainedPassage (continuous_neutralCircleCutoff c) hχ hH hA n S).comp
      (continuous_passageChart (hH n))
  have hi (v w : TripleTorus → ℂ) (hv : Continuous v) (hw : Continuous w) :
      Integrable (fun x => ‖v x-w x‖^2) tripleVolume :=
    ((hv.sub hw).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfg := hi f g hf hg
  have hgh := hi g h hg hh
  calc
    _ ≤ ∫ x, (2*‖f x-g x‖^2+2*‖g x-h x‖^2) ∂tripleVolume := by
      apply integral_mono (hi f h hf hh) ((hfg.const_mul 2).add (hgh.const_mul 2))
      intro x
      exact sq_norm_sub_le_two (f x) (g x) (h x)
    _ = 2*(∫ x, ‖f x-g x‖^2 ∂tripleVolume)+2*(∫ x, ‖g x-h x‖^2 ∂tripleVolume) := by
      rw [integral_add (hfg.const_mul 2) (hgh.const_mul 2),integral_const_mul,integral_const_mul]
    _ ≤ _ := by
      have hh := packet_neutral_cutoff_error hB hAb c hδ hδ' m
      change (∫ x, ‖f x-g x‖^2 ∂tripleVolume) ≤ _ at hh
      dsimp only [g,h]
      nlinarith

end ThreeTorus
end
end

section

/-! The actual neutral refresh: a single retained vector simultaneously
approximates the old physical packet and its old temporal spectrum. The
amplitude may depend on both slow coordinates. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

theorem exact_neutral_passage
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {Pr V : ℝ → ℝ} {m : ℤ} {Δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R : ℝ}
    (hm : m ≠ 0)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(Pr x+Δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hAd : Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ p.1) p.2))
    (hAr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ a, support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Pr)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv Pr = V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (h0 : 0 ∉ (fun x => (m:ℝ)*V x) '' Icc l u)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hΔt : Tendsto Δ atTop (𝓝 0))
    (hAs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A (p.1,p.2)))
    {v : UnitAddCircle → ℝ} (hv : Measurable v) (hVe : ∀ x : ℝ, v (x:UnitAddCircle) = V x)
    {B : ℝ} (hB : 0 ≤ B) (hAb : ∀ p, ‖A p‖^2 ≤ B)
    {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8)
    {χ : ℝ → UnitAddCircle → ℝ}
    (hχs : CylinderSmooth χ.uncurry)
    (hχc : Continuous χ.uncurry) (hcχ : HasCompactSupport χ.uncurry) (hzχ : ∀ a, χ 0 a = 0)
    (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s ≠ 0 → χ s a = 1) :
    let pold := foldCircleDensity (fun s => ∫ a, stationaryWeight (Icc (l-R) (u+R))
      (fun x => (m:ℝ)*V x) (A₀ a) s ∂AddCircle.haarAddCircle)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ β : ℝ,
      ∃ S : ℕ → Finset ℤ,
        (∀ n, 0 < n → ∀ j ∈ S n, j ≠ 0) ∧
        (∀ n, 0 < n → ∀ j ∉ S n, ∀ a, χ ((j:ℝ)/n) a = 0) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
          let ψ := neutralCircleCutoff c
          let J := neutralJitter c L β
          let φ := fun a => (((1+J a/n)/n:ℝ):UnitAddCircle)
          let f := retainedPassage m (H n) A (S n) (fun j => χ ((j:ℝ)/n)) ψ
          let p := exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal c L β)
            ψ χ m H A (S n) n
          (∫ x : TripleTorus, ‖packet m A x-f (passageChart (H n) x)‖^2 ∂tripleVolume) <
            8*δ*B+η ∧
          (∫ z, |p z-pold z| ∂AddCircle.haarAddCircle) < C/L+4*δ*B+η ∧
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => p x) ∧
          (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter φ k x) ∂tripleVolume) =
            ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle) ∧
          (∀ j u a, ‖retainedAmplitude ψ χ m H A n j (u,a)‖ =
            ‖retainedAmplitude ψ χ m H A n j (u,0)‖) := by
  dsimp only
  let ψ := neutralCircleCutoff c
  let W := fun s a => stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s
  let pold := foldCircleDensity (fun s => ∫ a, W s a ∂AddCircle.haarAddCircle)
  let pcut := foldCircleDensity (fun s => ∫ a, stationaryWeight (Icc (l-R) (u+R))
    (fun x => (m:ℝ)*V x) (fun x => (ψ a:ℂ)*A₀ a x) s ∂AddCircle.haarAddCircle)
  let F := stationaryCutoffLift (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
    (fun p : ℝ × ℝ => A₀ (p.2:UnitAddCircle) p.1) c.ψ
  have hψc := continuous_neutralCircleCutoff c
  have hψs : tsupport c.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) := by
    intro x hx
    have hh := c.ψ_support hx
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
  have heψ : ∀ x ∈ Ioc (0:ℝ) (0+1), c.ψ x = ψ (x:UnitAddCircle) := by
    intro x hx
    exact (lawPsi_eq c hδ ⟨hx.1.le,by simpa using hx.2⟩).symm
  have hψsupport : ∀ x ∈ Ioc (0:ℝ) 1, ψ (x:UnitAddCircle) ≠ 0 → x ∈ Ioo δ (1-δ) := by
    intro x hx hn
    rw [← heψ x (by simpa using hx)] at hn
    exact (hψs (subset_tsupport c.ψ hn)).2
  have hcut : (∫ z, |pcut z-pold z| ∂AddCircle.haarAddCircle) ≤ B*(4*δ) := by
    have hs₁ : ∀ a, support (A₀ a) ⊆ Ioc o (o+1) := by
      intro a x hx
      have hh := hsupp a hx
      exact ⟨lt_of_le_of_lt hlo hh.1,hh.2.trans huo⟩
    have hs₂ : ∀ a, support (A₀ a) ⊆ Ioo (l-R) (u+R) := by
      intro a x hx
      have hh := hsupp a hx
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    have hb := oldStationaryMarginal_cutoff_l1 hAcont hAc hA hs₁ hs₂ hv hV
      (fun x _ => hVe x) isOpen_Ioo Ioo_subset_Icc_self
      (scaled_speed_good_branch hm hR hV hdV).1 (scaled_speed_good_branch hm hR hV hdV).2
      hψc (neutralCircleCutoff_bounds c hδ) hB hAb
    exact hb.trans (mul_le_mul_of_nonneg_left (neutralCircleCutoff_error c hδ hδ') hB)
  have hmarg : (fun s => ∫ a, F (a,s)) = fun s => ∫ a,
      stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
        (fun x => (ψ a:ℂ)*A₀ a x) s ∂AddCircle.haarAddCircle := by
    funext s
    exact stationaryCutoffLift_marginal heψ
      (fun x hx => (hψs (subset_tsupport c.ψ hx)).1) _ _ s
  obtain ⟨C,hC,hsp⟩ := exact_neutral_circle_spectral_estimate hm hH hA hA₀ hAc hAd hAr
    hsupp hlo huo hlu hR hPr hV hPV hdV h0 hHc hAcont hΔt isOpen_Ioo
    c.ψ_smooth c.ψ_compact hψs heψ hψc hχc hcχ hzχ
    (neutralCircleCutoff_bounds c hδ) hχ hχW (Q := 1) (by decide) 0
  refine ⟨C,hC,?_⟩
  intro L hL β
  have hJs := neutralJitterReal_smooth c L β
  have hJc := continuous_neutralJitter c L β
  have heJ : ∀ a ∈ Ioo δ (1-δ), neutralJitterReal c L β a = L*a+β :=
    fun a ha => neutralJitterReal_affine c hδ L β ⟨ha.1.le,ha.2.le⟩
  have hJinj : InjOn (neutralJitterReal c L β) (Ioo δ (1-δ)) := by
    intro a ha b hb hab
    rw [heJ a ha,heJ b hb] at hab
    nlinarith
  have hJd : ∀ a ∈ Ioo δ (1-δ), deriv (neutralJitterReal c L β) a ≠ 0 := by
    intro a ha
    rw [neutralJitterReal_deriv c hδ L β ha]
    exact hL.ne'
  obtain ⟨S,hSN,hST,ht⟩ := hsp L hL β (neutralJitterReal c L β) (neutralJitter c L β)
    heJ hJs hJc.measurable (fun x _ => neutralJitter_coe c L β x)
  simp only [Nat.cast_one,mul_one,zero_add,inv_one,one_mul] at hSN hST ht
  refine ⟨S,hSN,hST,?_⟩
  intro η hη
  have hph := exact_physical_retainedPassage_tendsto hm hH hA hA₀ hAc hAd hsupp
    hlo huo hlu hR hPr hV hPV hdV hHc hAcont hΔt hχc hχ
    ψ hψc (neutralCircleCutoff_bounds c hδ) hχW S hST
  have hpi (n : ℕ) (hn : 0 < n) := exactRetainedPacketDensity_integrable (m := m) hJs isOpen_Ioo hJinj hJd
    hψc hχc hHc hAcont hn (hSN n hn)
  have hpcuti : Integrable pcut AddCircle.haarAddCircle := by
    have hreg := exact_cutoff_weight_regular hm hR hV hdV hAr
      (fun a => (hsupp a).trans Ioc_subset_Icc_self) c.ψ_smooth c.ψ_compact h0
    have hi := compact_slice_integral_regular
      ((hreg.1.comp (contDiff_snd.prodMk contDiff_fst)).continuous)
      (hreg.2.1.comp_homeomorph (Homeomorph.prodComm ℝ ℝ))
    dsimp only [pcut]
    rw [← hmarg]
    exact integrable_foldCircleDensity hi.1.measurable hi.2
  have hpoldi : Integrable pold AddCircle.haarAddCircle := by
    have hs₁ : ∀ a, support (A₀ a) ⊆ Ioc o (o+1) := fun a x hx =>
      ⟨lt_of_le_of_lt hlo (hsupp a hx).1,(hsupp a hx).2.trans huo⟩
    have hs₂ : ∀ a, support (A₀ a) ⊆ Ioo (l-R) (u+R) := by
      intro a x hx
      have hh := hsupp a hx
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    exact (oldStationaryMarginal_map hAcont hAc hA hs₁ hs₂ hv hV
      (fun x _ => hVe x) isOpen_Ioo Ioo_subset_Icc_self
      (scaled_speed_good_branch hm hR hV hdV).1 (scaled_speed_good_branch hm hR hV hdV).2).1
  have hspec := ht (η/2) (half_pos hη)
  change ∀ᶠ n : ℕ in atTop, (∫ z, |exactRetainedPacketDensity (Ioo δ (1-δ))
    (neutralJitterReal c L β) ψ χ m H A (S n) n z-foldCircleDensity (fun s => ∫ a, F (a,s)) z|
      ∂AddCircle.haarAddCircle) < C/L+η/2 at hspec
  rw [hmarg] at hspec
  have hHl : ∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (n:ℝ)*(Pr x+Δ n*x)) :=
    fun _ => contDiff_const.mul (hPr.add (contDiff_const.mul contDiff_id))
  filter_upwards [hspec,hph.eventually (eventually_lt_nhds (half_pos hη)),
    eventually_gt_atTop (0:ℕ)] with n hnsp hnph hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := uncut_retainedPassage_uniform_error (m := m) hAcont hHc hχc hB hAb c hδ hδ' n (S n)
    exact hh.trans_lt (by linarith)
  · exact (integral_abs_sub_triangle (hpi n hn) hpcuti hpoldi).trans_lt (by linarith)
  · exact exactRetainedPacketDensity_smooth_lift hJs isOpen_Ioo hJinj hJd
      c.ψ_smooth c.ψ_compact (fun x hx => (heψ x hx).symm) hψs hχs hHl hH hAs hn (hSN n hn)
  · intro k
    exact retainedPassage_spectral_moment hψc hχc hHc hAcont hψsupport hJc hJs
      (fun x _ => neutralJitter_coe c L β x) isOpen_Ioo hJinj hJd hn (hSN n hn) k
  · exact fun _ _ _ => retainedAmplitude_modulus _ _ _ _ _ _ _ _ _

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.PassageFamilies ===
section

namespace OAI

/-! Rounded common primitives, neutral and quantile families, exact indices, signal passages, and support tracking. -/

section

/-! The exact family of passage primitives used by the analytic estimates is
constructed from a periodic speed. The rounding is chosen before any jitter.
No smoothness or perturbation conclusion is assumed. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology
namespace ThreeTorus

lemma deriv_real_primitive {V : ℝ → ℝ} (hV : Continuous V) :
    deriv (fun x => ∫ t in 0..x, V t) = V := by
  funext x
  exact (intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable 0 x)
    hV.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt).deriv

/-- One integer-rounded primitive sequence works for every later choice of jitter.
In particular the estimates for a finite list can all use exactly this sequence. -/
theorem exists_rounded_primitive_family {V : ℝ → ℝ}
    (hp : Periodic V 1) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) :
    ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, V t)+Δ n*x):UnitAddCircle)) ∧
      ∀ J : ℝ → ℝ, ∀ hJp : Periodic J 1,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J →
        let σ := fun (n : ℕ) (a : UnitAddCircle) => (((1+hJp.lift a/(n:ℝ))/(n:ℝ):ℝ):UnitAddCircle)
        (∀ n, Smooth (torusPassage (H n) (σ n)) ∧
          Smooth (torusPassage (H n) (σ n)).symm ∧
          MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
        (∀ n, 0 < n → ∀ x : Cover,
          torusPassage (H n) (σ n) (project x) =
            project (passageFamily V J 1 ((n:ℝ)⁻¹,Δ n) x) ∧
          (torusPassage (H n) (σ n)).symm (project x) =
            project (passageFamily V J (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
        ∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
          TendstoUniformlyOn
            (fun (n : ℕ) x => iteratedFDeriv ℝ d (passageFamily V J r ((n:ℝ)⁻¹,Δ n)) x)
            (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*V (y 1),y 1,y 2]) x)
            atTop K := by
  classical
  have hr : ∀ n : ℕ, ∃ d : ℝ, ∃ k : ℤ,
      (0 < n → |d| ≤ (n:ℝ)⁻¹) ∧ (n:ℝ)*((∫ t in 0..1, V t)+d) = k := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨d,k,hd,hk⟩ := passage_rounding (∫ t in 0..1, V t) hn
      exact ⟨d,k,fun _ => hd,hk⟩
    · have he : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      exact ⟨0,0,by simp⟩
  choose Δ k hΔ hk using hr
  have hsp (n : ℕ) : Periodic (fun x => (n:ℝ)*(V x+Δ n)) 1 :=
    (passage_rounded_slope hp hV.continuous n (Δ n) (hk n)).1
  have hsi (n : ℕ) : (∫ t in 0..1, (n:ℝ)*(V t+Δ n)) = k n :=
    (passage_rounded_slope hp hV.continuous n (Δ n) (hk n)).2
  have hsc (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => (n:ℝ)*(V x+Δ n)) :=
    contDiff_const.mul (hV.add contDiff_const)
  let H n := circlePrimitive (hsp n) (hsc n).continuous (hsi n)
  have hHe (n : ℕ) (x : ℝ) : H n (x:UnitAddCircle) =
      ((n:ℝ)*((∫ t in 0..x, V t)+Δ n*x):UnitAddCircle) := by
    rw [show H n (x:UnitAddCircle) = (((∫ t in 0..x, (n:ℝ)*(V t+Δ n)):ℝ):UnitAddCircle) from rfl]
    congr 1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hV.continuous.intervalIntegrable 0 x) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  refine ⟨Δ,H,hΔ,(continuous_snd.tendsto (0,0)).comp (passage_parameters_tendsto hΔ),
    fun n => continuous_circlePrimitive (hsp n) (hsc n).continuous (hsi n),hHe,?_⟩
  intro J hJp hJ
  let σ := fun (n : ℕ) (a : UnitAddCircle) => (((1+hJp.lift a/(n:ℝ))/(n:ℝ):ℝ):UnitAddCircle)
  have htsp (n : ℕ) : Periodic (fun a => (n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a) 1 := by
    intro a
    dsimp only
    rw [hJp a]
  have hσ (n : ℕ) : σ n = circleSpeed (htsp n) := by
    funext a
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      change (((1+J a/(n:ℝ))/(n:ℝ):ℝ):UnitAddCircle) =
        ((((n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a):ℝ):UnitAddCircle)
      congr 1
      simp only [div_eq_mul_inv]
      ring
  refine ⟨?_,?_,?_⟩
  · intro n
    change Smooth (torusPassage (H n) (σ n)) ∧
      Smooth (torusPassage (H n) (σ n)).symm ∧
      MeasurePreserving (torusPassage (H n) (σ n)) μ μ
    rw [hσ]
    exact primitive_passage_properties (hsp n) (htsp n) (hsc n) (passage_speed_smooth hJ n) (hsi n)
  · intro n hn x
    change torusPassage (H n) (σ n) (project x) =
        project (passageFamily V J 1 ((n:ℝ)⁻¹,Δ n) x) ∧
      (torusPassage (H n) (σ n)).symm (project x) =
        project (passageFamily V J (-1) ((n:ℝ)⁻¹,Δ n) x)
    rw [hσ]
    have Hlift (u : ℝ) : H n (u:UnitAddCircle) =
        (((∫ t in 0..u, (n:ℝ)*(V t+Δ n)):ℝ):UnitAddCircle) := rfl
    have hgraphs : torusPassage (H n) (circleSpeed (htsp n)) (project x) =
          project (passageLift (fun u => ∫ t in 0..u, (n:ℝ)*(V t+Δ n))
            (fun a => (n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a) x) ∧
        (torusPassage (H n) (circleSpeed (htsp n))).symm (project x) =
          project (passageInverseLift (fun u => ∫ t in 0..u, (n:ℝ)*(V t+Δ n))
            (fun a => (n:ℝ)⁻¹+(n:ℝ)⁻¹^2*J a) x) := by
      constructor
      · rw [torusPassage_apply]
        ext i
        fin_cases i <;> simp only [project,passageLift,circleSpeed_coe,
          ← AddCircle.coe_add,Hlift,← AddCircle.coe_sub] <;> rfl
      · rw [torusPassage_symm_apply]
        ext i
        fin_cases i <;> simp only [project,passageInverseLift,circleSpeed_coe,
          ← AddCircle.coe_add,Hlift,← AddCircle.coe_sub] <;> rfl
    rw [(passageLift_eq_family (J := J) hV.continuous hn (Δ n)).1,
      (passageLift_eq_family (J := J) hV.continuous hn (Δ n)).2] at hgraphs
    exact hgraphs
  · intro r K hK d
    exact passage_Cinfty_limit hV hJ hΔ r hK d

end ThreeTorus
end
end

section

/-! Finite simultaneous passages preserve all cross correlations exactly.
Distinct old angular indices are orthogonal in the new spare coordinate,
even when their new angular indices overlap. Equal old indices are handled
by the actual cylinder cutoffs, not by a spectral orthogonality assumption. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

lemma continuous_twistIter {φ : UnitAddCircle → UnitAddCircle}
    (hφ : Continuous φ) (n : ℤ) : Continuous (twistIter φ n) :=
  (continuous_fst.add ((hφ.comp (continuous_fst.comp continuous_snd)).const_smul n)).prodMk
    continuous_snd

lemma two_mode_packet_correlation_zero {C D : UnitAddCircle → ℂ}
    (hC : Continuous C) (hD : Continuous D)
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Continuous φ)
    {j k m l : ℤ}
    (hzero : j = k → m = l → ∀ a, starRingEnd ℂ (C a)*D a = 0) (n : ℤ) :
    (∫ x : TripleTorus,
      starRingEnd ℂ (packet j (fun p => C p.1*fourier m p.2) x)*
        packet k (fun p => D p.1*fourier l p.2) (twistIter φ n x) ∂tripleVolume) = 0 := by
  let D' := fun a => fourier n (k • φ a)*D a
  have hD' : Continuous D' := ((fourier n).continuous.comp (hφ.const_smul k)).mul hD
  have he (x : TripleTorus) :
      packet k (fun p => D p.1*fourier l p.2) (twistIter φ n x) =
        packet k (fun p => D' p.1*fourier l p.2) x := by
    rw [packet_twistIter]
    dsimp [packet,D']
    ring
  simp_rw [he]
  have hAC : Continuous (fun p : UnitAddCircle × UnitAddCircle => C p.1*fourier m p.2) :=
    (hC.comp continuous_fst).mul ((fourier m).continuous.comp continuous_snd)
  have hBD : Continuous (fun p : UnitAddCircle × UnitAddCircle => D' p.1*fourier l p.2) :=
    (hD'.comp continuous_fst).mul ((fourier l).continuous.comp continuous_snd)
  rw [integral_packet_pair hAC hBD j k]
  split_ifs with hjk
  · have hi : Integrable (fun p : UnitAddCircle × UnitAddCircle =>
        starRingEnd ℂ (C p.1*fourier m p.2)*(D' p.1*fourier l p.2)) slowVolume :=
      ((Complex.continuous_conj.comp ((hC.comp continuous_fst).mul
        ((fourier m).continuous.comp continuous_snd))).mul
        ((hD'.comp continuous_fst).mul ((fourier l).continuous.comp continuous_snd))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_prod _ hi]
    have hint a : (∫ b : UnitAddCircle,
        starRingEnd ℂ (C a*fourier m b)*(D' a*fourier l b) ∂AddCircle.haarAddCircle) =
          (starRingEnd ℂ (C a)*D' a)*(if m = l then 1 else 0) := by
      simp only [map_mul]
      have hh (b : UnitAddCircle) : starRingEnd ℂ (C a)*starRingEnd ℂ (fourier m b)*(D' a*fourier l b) =
          (starRingEnd ℂ (C a)*D' a)*(starRingEnd ℂ (fourier m b)*fourier l b) := by ring
      simp_rw [hh]
      rw [integral_const_mul,integral_fourier_pair]
    simp_rw [hint]
    split_ifs with hml
    · apply integral_eq_zero_of_ae
      filter_upwards [] with a
      change starRingEnd ℂ (C a)*(fourier n (k • φ a)*D a)*1 = 0
      calc
        _ = fourier n (k • φ a)*(starRingEnd ℂ (C a)*D a) := by ring
        _ = 0 := by rw [hzero hjk hml,mul_zero]
    · simp
  · rfl

lemma retainedPassage_pair_zero
    {ψ : UnitAddCircle → ℝ} {χ ξ : ℝ → UnitAddCircle → ℝ}
    {m l : ℤ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {A B : UnitAddCircle × UnitAddCircle → ℂ}
    (hψ : Continuous ψ) (hχ : Continuous χ.uncurry) (hξ : Continuous ξ.uncurry)
    (hH : ∀ n, Continuous (H n)) (hA : Continuous A) (hB : Continuous B)
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Continuous φ)
    (hd : m = l → ∀ s a, χ s a*ξ s a = 0)
    (N : ℕ) (S T : Finset ℤ) (n : ℤ) :
    (∫ x : TripleTorus,
      starRingEnd ℂ (retainedPassage m (H N) A S (fun j => χ ((j:ℝ)/N)) ψ x)*
        retainedPassage l (H N) B T (fun j => ξ ((j:ℝ)/N)) ψ (twistIter φ n x)
          ∂tripleVolume) = 0 := by
  classical
  let C (j : ℤ) (a : UnitAddCircle) : ℂ := (ψ a:ℂ)*(χ ((j:ℝ)/N) a:ℂ)*exactPassageCoeff m (H N) A j a
  let D (j : ℤ) (a : UnitAddCircle) : ℂ := (ψ a:ℂ)*(ξ ((j:ℝ)/N) a:ℂ)*exactPassageCoeff l (H N) B j a
  have hC j : Continuous (C j) :=
    ((Complex.continuous_ofReal.comp hψ).mul
      (Complex.continuous_ofReal.comp (hχ.comp (continuous_const.prodMk continuous_id)))).mul
      (continuous_exactPassageCoeff (hH N) hA j)
  have hD j : Continuous (D j) :=
    ((Complex.continuous_ofReal.comp hψ).mul
      (Complex.continuous_ofReal.comp (hξ.comp (continuous_const.prodMk continuous_id)))).mul
      (continuous_exactPassageCoeff (hH N) hB j)
  have he (j k : ℤ) : (∫ x : TripleTorus,
      starRingEnd ℂ (packet j (fun p => C j p.1*fourier m p.2) x)*
        packet k (fun p => D k p.1*fourier l p.2) (twistIter φ n x) ∂tripleVolume) = 0 := by
    apply two_mode_packet_correlation_zero (hC j) (hD k) hφ _ n
    intro hjk hml a
    subst k
    have hz : χ ((j:ℝ)/N) a = 0 ∨ ξ ((j:ℝ)/N) a = 0 := mul_eq_zero.mp (hd hml _ _)
    rcases hz with hz | hz <;> simp [C,D,hz]
  have hi (j k : ℤ) : Integrable (fun x : TripleTorus =>
      starRingEnd ℂ (packet j (fun p => C j p.1*fourier m p.2) x)*
        packet k (fun p => D k p.1*fourier l p.2) (twistIter φ n x)) tripleVolume :=
    ((Complex.continuous_conj.comp (continuous_packet ((hC j).comp continuous_fst |>.mul
      ((fourier m).continuous.comp continuous_snd)))).mul
      ((continuous_packet ((hD k).comp continuous_fst |>.mul
        ((fourier l).continuous.comp continuous_snd))).comp (continuous_twistIter hφ n))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  change (∫ x : TripleTorus,
    starRingEnd ℂ (∑ j ∈ S, packet j (fun p => C j p.1*fourier m p.2) x)*
      (∑ k ∈ T, packet k (fun p => D k p.1*fourier l p.2) (twistIter φ n x)) ∂tripleVolume) = 0
  simp_rw [map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  simp_rw [integral_finsetSum _ (fun k _ => hi _ k),he]
  simp

lemma finite_orthogonal_correlation {ι : Type*} [Fintype ι]
    (f : ι → TripleTorus → ℂ) (hf : ∀ i, Continuous (f i))
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Continuous φ)
    (hd : ∀ i j, i ≠ j → ∀ n : ℤ,
      (∫ x, starRingEnd ℂ (f i x)*f j (twistIter φ n x) ∂tripleVolume) = 0)
    (b : ι → ℂ) (n : ℤ) :
    (∫ x, starRingEnd ℂ (∑ i, b i*f i x)*
      (∑ i, b i*f i (twistIter φ n x)) ∂tripleVolume) =
        ∑ i, (‖b i‖^2:ℝ)*(∫ x, starRingEnd ℂ (f i x)*f i (twistIter φ n x) ∂tripleVolume) := by
  classical
  have hi i j : Integrable (fun x => starRingEnd ℂ (f i x)*f j (twistIter φ n x)) tripleVolume :=
    ((Complex.continuous_conj.comp (hf i)).mul ((hf j).comp (continuous_twistIter hφ n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi' i j : Integrable (fun x => starRingEnd ℂ (b i*f i x)*(b j*f j (twistIter φ n x))) tripleVolume := by
    have he : (fun x => starRingEnd ℂ (b i*f i x)*(b j*f j (twistIter φ n x))) =
        fun x => (starRingEnd ℂ (b i)*b j)*(starRingEnd ℂ (f i x)*f j (twistIter φ n x)) := by
      funext x
      simp only [map_mul]
      ring
    rw [he]
    exact (hi i j).const_mul _
  have he i j : (∫ x, starRingEnd ℂ (b i*f i x)*(b j*f j (twistIter φ n x)) ∂tripleVolume) =
      (starRingEnd ℂ (b i)*b j)*(∫ x, starRingEnd ℂ (f i x)*f j (twistIter φ n x) ∂tripleVolume) := by
    have hh x : starRingEnd ℂ (b i*f i x)*(b j*f j (twistIter φ n x)) =
        (starRingEnd ℂ (b i)*b j)*(starRingEnd ℂ (f i x)*f j (twistIter φ n x)) := by
      simp only [map_mul]
      ring
    simp_rw [hh]
    exact integral_const_mul _ _
  simp_rw [map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi' i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi' i j),Finset.sum_eq_single i,he,normSq_complex]
  · intro j _ hji
    rw [he,hd i j hji.symm,mul_zero]
  · intro hh
    exact (hh (Finset.mem_univ i)).elim

/-- Exact spectral density for a finite color list, including constant tags.
Overlapping output angular indices do not cause interference: the old
angular index becomes the new spare Fourier index. -/
theorem retained_family_spectral_moment {ι : Type*} [Fintype ι]
    {ψ : UnitAddCircle → ℝ} {χ : ι → ℝ → UnitAddCircle → ℝ}
    {m : ι → ℤ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    {J : UnitAddCircle → ℝ} {J₀ : ℝ → ℝ} {I : Set ℝ}
    (hψ : Continuous ψ) (hχ : ∀ i, Continuous (χ i).uncurry)
    (hH : ∀ n, Continuous (H n)) (hA : ∀ i, Continuous (A i))
    (hψs : ∀ x ∈ Ioc (0:ℝ) 1, ψ (x:UnitAddCircle) ≠ 0 → x ∈ I)
    (hj : Continuous J) (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀)
    (hJe : ∀ x ∈ I, J (x:UnitAddCircle) = J₀ x)
    (hIo : IsOpen I) (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    (hcut : ∀ i j, i ≠ j → m i = m j → ∀ s a, χ i s a*χ j s a = 0)
    {N : ℕ} {S : ι → Finset ℤ} (hN : 0 < N) (hS : ∀ i j, j ∈ S i → j ≠ 0)
    (b : ι → ℂ) (k : ℤ) :
    let φ := fun a => (((1+J a/N)/N:ℝ):UnitAddCircle)
    let f := fun i => retainedPassage (m i) (H N) (A i) (S i) (fun j => χ i ((j:ℝ)/N)) ψ
    let p := fun i => exactRetainedPacketDensity I J₀ ψ (χ i) (m i) H (A i) (S i) N
    (∫ x : TripleTorus, starRingEnd ℂ (∑ i, b i*f i x)*
      (∑ i, b i*f i (twistIter φ k x)) ∂tripleVolume) =
        ∫ z, ((∑ i, ‖b i‖^2*p i z : ℝ):ℂ)*fourier k z ∂AddCircle.haarAddCircle := by
  classical
  dsimp only
  let φ := fun a => (((1+J a/N)/N:ℝ):UnitAddCircle)
  let f := fun i => retainedPassage (m i) (H N) (A i) (S i) (fun j => χ i ((j:ℝ)/N)) ψ
  let p := fun i => exactRetainedPacketDensity I J₀ ψ (χ i) (m i) H (A i) (S i) N
  have hφ : Continuous φ :=
    (AddCircle.continuous_mk' 1).comp ((continuous_const.add (hj.div_const N)).div_const N)
  have hf i : Continuous (f i) := continuous_retainedPassage hψ (hχ i) hH (hA i) N (S i)
  have hcross i j (hij : i ≠ j) (n : ℤ) :
      (∫ x : TripleTorus, starRingEnd ℂ (f i x)*f j (twistIter φ n x) ∂tripleVolume) = 0 :=
    retainedPassage_pair_zero hψ (hχ i) (hχ j) hH (hA i) (hA j) hφ
      (hcut i j hij) N (S i) (S j) n
  have hmoment i : (∫ x : TripleTorus, starRingEnd ℂ (f i x)*f i (twistIter φ k x) ∂tripleVolume) =
      ∫ z, (p i z:ℂ)*fourier k z ∂AddCircle.haarAddCircle :=
    retainedPassage_spectral_moment hψ (hχ i) hH (hA i) hψs hj hJ hJe hIo hinj hd hN (hS i) k
  have hp i : Integrable (p i) AddCircle.haarAddCircle :=
    exactRetainedPacketDensity_integrable hJ hIo hinj hd hψ (hχ i) hH (hA i) hN (hS i)
  have hi i : Integrable (fun z => (p i z:ℂ)*fourier k z) AddCircle.haarAddCircle :=
    (hp i).ofReal.mul_bdd (fourier k).continuous.aestronglyMeasurable
      (ae_of_all _ (fun z => le_of_eq (Circle.norm_coe _)))
  rw [finite_orthogonal_correlation f hf hφ hcross b k]
  simp_rw [hmoment,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hi i).const_mul ((‖b i‖^2:ℝ):ℂ))]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change ((‖b i‖^2:ℝ):ℂ)*((p i z:ℂ)*fourier k z) =
    (((‖b i‖^2:ℝ):ℂ)*(p i z:ℂ))*fourier k z
  ring

end ThreeTorus
end
end

section

/-! Removing the identically zero retained modes does not alter either the
physical vector or its literal temporal density. This bridges the asymptotic
finite-retention producer and the exact finite index separations. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

lemma sum_eq_of_zero_off {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (f : α → M) (S T : Finset α)
    (hS : ∀ j, j ∉ S → f j = 0) (hT : ∀ j, j ∉ T → f j = 0) :
    ∑ j ∈ S, f j = ∑ j ∈ T, f j := by
  have eS : ∑ j ∈ S ∩ T, f j = ∑ j ∈ S, f j := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro j hj hn
    exact hT j (fun ht => hn (Finset.mem_inter.mpr ⟨hj,ht⟩))
  have eT : ∑ j ∈ S ∩ T, f j = ∑ j ∈ T, f j := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro j hj hn
    exact hS j (fun hs => hn (Finset.mem_inter.mpr ⟨hs,hj⟩))
  exact eS.symm.trans eT

lemma retainedPassage_eq_of_cover (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (S T : Finset ℤ)
    (χ : ℤ → UnitAddCircle → ℝ) (ψ : UnitAddCircle → ℝ)
    (hS : ∀ j, j ∉ S → ∀ a, χ j a = 0) (hT : ∀ j, j ∉ T → ∀ a, χ j a = 0) :
    retainedPassage m H A S χ ψ = retainedPassage m H A T χ ψ := by
  funext x
  apply sum_eq_of_zero_off
  · intro j hj
    simp [hS j hj]
  · intro j hj
    simp [hT j hj]

lemma exactRetainedPacketDensity_eq_of_cover
    (I : Set ℝ) (J₀ : ℝ → ℝ) (ψ : UnitAddCircle → ℝ)
    (χ : ℝ → UnitAddCircle → ℝ) (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (S T : Finset ℤ) (n : ℕ)
    (hS : ∀ j, j ∉ S → ∀ a, χ ((j:ℝ)/n) a = 0)
    (hT : ∀ j, j ∉ T → ∀ a, χ ((j:ℝ)/n) a = 0) :
    exactRetainedPacketDensity I J₀ ψ χ m H A S n =
      exactRetainedPacketDensity I J₀ ψ χ m H A T n := by
  unfold exactRetainedPacketDensity
  congr 1
  funext t
  apply sum_eq_of_zero_off
  · intro j hj
    simp [unfoldedModeDensity,scaledBranchKernel,branchDensity,
      circleDensityLift,retainedCircleWeight,hS j hj]
  · intro j hj
    simp [unfoldedModeDensity,scaledBranchKernel,branchDensity,
      circleDensityLift,retainedCircleWeight,hT j hj]

lemma scalar_cutoff_stationary_one {C K : Set ℝ} {V : ℝ → ℝ} {m : ℤ}
    {A : ℝ → ℂ} {ξ : ℝ → ℝ}
    (hA : support A ⊆ K)
    (hξ : ∀ s ∈ (fun u => (m:ℝ)*V u) '' K, ξ =ᶠ[𝓝 s] 1) :
    ∀ s, stationaryWeight C (fun u => (m:ℝ)*V u) A s ≠ 0 → ξ s = 1 := by
  intro s hs
  exact (hξ s (stationaryWeight_support_subset hA hs)).self_of_nhds

/-- The actual second-passage coefficients have no spare-dependent modulus;
in particular their support is controlled by the actual first core. -/
lemma core_character_support (C : ℝ → ℂ) (m : ℤ) (b : UnitAddCircle) :
    support (fun u => C u*fourier m b) ⊆ tsupport C := by
  intro u hu
  exact subset_tsupport C (left_ne_zero_of_mul hu)

/-- The exact finite sampling set, with no identically zero extra modes. -/
theorem cylinder_cutoff_exact_indices {ι : Type*}
    (χ : ι → ℝ → UnitAddCircle → ℝ)
    (hc : ∀ i, HasCompactSupport (χ i).uncurry) (hz : ∀ i a, χ i 0 a = 0) :
    ∃ S : ℕ → ι → Finset ℤ,
      (∀ n i j, j ∈ S n i → j ≠ 0) ∧
      ∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ ∃ a, χ i ((j:ℝ)/n) a ≠ 0 := by
  classical
  have hex (n : ℕ) (i : ι) : ∃ S : Finset ℤ,
      (∀ j ∈ S, j ≠ 0) ∧
      (0 < n → ∀ j, j ∈ S ↔ ∃ a, χ i ((j:ℝ)/n) a ≠ 0) := by
    by_cases hn : 0 < n
    · obtain ⟨S,hS,hS'⟩ := cylinder_cutoff_finite_indices (hc i) (hz i) n hn
      refine ⟨S.filter (fun j => ∃ a, χ i ((j:ℝ)/n) a ≠ 0),?_,?_⟩
      · intro j hj hz
        subst j
        exact hS (Finset.mem_filter.mp hj).1
      · intro _ j
        constructor
        · exact fun hj => (Finset.mem_filter.mp hj).2
        · intro hj
          refine Finset.mem_filter.mpr ⟨?_,hj⟩
          by_contra hh
          obtain ⟨a,ha⟩ := hj
          exact ha (hS' j hh a)
    · exact ⟨∅,by simp,fun hh => (hn hh).elim⟩
  choose S hS hSe using hex
  exact ⟨S,hS,fun n hn i => hSe n i hn⟩

end ThreeTorus
end
end

section

/-! The simultaneous neutral passage with an actual integer-rounded common
primitive. Its complete geometry and all spectral estimates are supplied by
one and the same sequence of smooth Haar-preserving maps. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

/-- The jitter, all packet lists and all cutoffs are fixed before the final
passage integer. No primitive, convergence, or spectral data are assumed. -/
theorem exists_simultaneous_neutral_passage {ι : Type*} [Fintype ι]
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ} {A₀ : ι → UnitAddCircle → ℝ → ℂ}
    {V : ℝ → ℝ} {m : ι → ℤ} {o l u R : ℝ}
    (hm : ∀ i, m i ≠ 0)
    (hA : ∀ i a x, x ∈ Ioc o (o+1) → A i ((x : UnitAddCircle),a) = A₀ i a x)
    (hA₀ : ∀ i a, ContDiff ℝ 2 (A₀ i a)) (hAc : ∀ i, Continuous (A₀ i).uncurry)
    (hAd : ∀ i, Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ i p.1) p.2))
    (hAr : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ i (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ i a, support (A₀ i a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hp : Periodic V 1) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (h0 : ∀ i, 0 ∉ (fun x => (m i:ℝ)*V x) '' Icc l u)
    (hAcont : ∀ i, Continuous (A i))
    (hAs : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A i (p.1,p.2)))
    {B : ι → ℝ} (hB : ∀ i, 0 ≤ B i) (hAb : ∀ i p, ‖A i p‖^2 ≤ B i)
    {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8)
    {χ : ι → ℝ → UnitAddCircle → ℝ}
    (hχs : ∀ i, CylinderSmooth (χ i).uncurry)
    (hχc : ∀ i, Continuous (χ i).uncurry) (hcχ : ∀ i, HasCompactSupport (χ i).uncurry)
    (hzχ : ∀ i a, χ i 0 a = 0) (hχ : ∀ i s a, 0 ≤ χ i s a ∧ χ i s a ≤ 1)
    (hχW : ∀ i s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m i:ℝ)*V x)
      (A₀ i a) s ≠ 0 → χ i s a = 1) :
    ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, V t)+Δ n*x):UnitAddCircle)) ∧
      ∃ C : ι → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ L : ℝ, 0 < L → ∀ β : ℝ,
        let ψ := neutralCircleCutoff c
        let J := neutralJitter c L β
        let J₀ := neutralJitterReal c L β
        let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
        (∀ n, Smooth (torusPassage (H n) (σ n)) ∧
          Smooth (torusPassage (H n) (σ n)).symm ∧
          MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
        (∀ n, 0 < n → ∀ x : Cover,
          torusPassage (H n) (σ n) (project x) =
            project (passageFamily V J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
          (torusPassage (H n) (σ n)).symm (project x) =
            project (passageFamily V J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
        (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
          TendstoUniformlyOn
            (fun (n : ℕ) x => iteratedFDeriv ℝ d (passageFamily V J₀ r ((n:ℝ)⁻¹,Δ n)) x)
            (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*V (y 1),y 1,y 2]) x)
            atTop K) ∧
        ∃ S : ℕ → ι → Finset ℤ,
          (∀ n, 0 < n → ∀ i j, j ∈ S n i → j ≠ 0) ∧
          (∀ n, 0 < n → ∀ i j, j ∉ S n i → ∀ a, χ i ((j:ℝ)/n) a = 0) ∧
          (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ ∃ a, χ i ((j:ℝ)/n) a ≠ 0) ∧
          ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
            0 < n ∧ ∀ i,
            let f := retainedPassage (m i) (H n) (A i) (S n i) (fun j => χ i ((j:ℝ)/n)) ψ
            let p := exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (χ i) (m i) H (A i) (S n i) n
            let pold := foldCircleDensity (fun s => ∫ a, stationaryWeight (Icc (l-R) (u+R))
              (fun x => (m i:ℝ)*V x) (A₀ i a) s ∂AddCircle.haarAddCircle)
            (∫ x : TripleTorus, ‖packet (m i) (A i) x-f (passageChart (H n) x)‖^2 ∂tripleVolume) <
              8*δ*B i+η ∧
            (∫ z, |p z-pold z| ∂AddCircle.haarAddCircle) < C i/L+4*δ*B i+η ∧
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => p x) ∧
            (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter (σ n) k x) ∂tripleVolume) =
              ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle) ∧
            (∀ j u a, ‖retainedAmplitude ψ (χ i) (m i) H (A i) n j (u,a)‖ =
              ‖retainedAmplitude ψ (χ i) (m i) H (A i) n j (u,0)‖) := by
  classical
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,hgeo⟩ := exists_rounded_primitive_family hp hV
  have hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ t in 0..x, V t) :=
    contDiff_real_primitive hV
  have hPV : deriv (fun x => ∫ t in 0..x, V t) = V := deriv_real_primitive hV.continuous
  have hv : Continuous hp.lift := by
    apply Continuous.quotient_lift
    exact hV.continuous
  have heV (x : ℝ) : hp.lift (x:UnitAddCircle) = V x := rfl
  have hneutral i := exact_neutral_passage (hm i) hHe (hA i) (hA₀ i) (hAc i) (hAd i)
    (hAr i) (hsupp i) hlo huo hlu hR hPr hV hPV hdV (h0 i) hHc (hAcont i) hΔt (hAs i)
    hv.measurable heV (hB i) (hAb i) c hδ hδ' (hχs i) (hχc i) (hcχ i) (hzχ i) (hχ i) (hχW i)
  choose C hC hrest using hneutral
  refine ⟨Δ,H,hΔ,hΔt,hHc,hHe,C,hC,?_⟩
  intro L hL β
  dsimp only
  obtain ⟨hg,hgraph,hlimit⟩ := hgeo (neutralJitterReal c L β)
    (neutralJitterReal_periodic c L β) (neutralJitterReal_smooth c L β)
  refine ⟨hg,hgraph,hlimit,?_⟩
  choose S hSN hST hgood using fun i => hrest i L hL β
  obtain ⟨T,hTN,hTE⟩ := cylinder_cutoff_exact_indices χ hcχ hzχ
  have hTZ n (hn : 0 < n) i j (hj : j ∉ T n i) a : χ i ((j:ℝ)/n) a = 0 := by
    by_contra hh
    exact hj ((hTE n hn i j).mpr ⟨a,hh⟩)
  refine ⟨T,fun n _ i => hTN n i,hTZ,hTE,?_⟩
  intro η hη
  have hgall := (Filter.eventually_all).mpr (fun i => hgood i η hη)
  filter_upwards [eventually_gt_atTop (0:ℕ),hgall] with n hn hall
  refine ⟨hn,fun i => ?_⟩
  have ef := retainedPassage_eq_of_cover (m i) (H n) (A i) (S i n) (T n i)
    (fun j => χ i ((j:ℝ)/n)) (neutralCircleCutoff c) (hST i n hn) (hTZ n hn i)
  have ep := exactRetainedPacketDensity_eq_of_cover (Ioo δ (1-δ))
    (neutralJitterReal c L β) (neutralCircleCutoff c) (χ i) (m i) H (A i)
    (S i n) (T n i) n (hST i n hn) (hTZ n hn i)
  simpa only [ef,ep] using hall i

end ThreeTorus
end
end

section

/-! Closure of the literal output coefficient class under a passage.
The next passage uses these very coefficients, rather than new placeholders. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

public def retainedRealCore (ψ₀ : ℝ → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (s : ℝ) (j : ℤ) (u : ℝ) : ℂ :=
  (ψ₀ u:ℂ)*(χ s (u:UnitAddCircle):ℂ)*exactPassageCoeff m H A j (u:UnitAddCircle)

public def retainedRealAmplitude (ψ₀ : ℝ → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (s : ℝ) (j : ℤ)
    (b : UnitAddCircle) (u : ℝ) : ℂ :=
  retainedRealCore ψ₀ χ m H A s j u*fourier m b

lemma retainedRealCore_smooth {ψ₀ : ℝ → ℝ} {χ : ℝ → UnitAddCircle → ℝ}
    {m : ℤ} {H : UnitAddCircle → UnitAddCircle} {Hl : ℝ → ℝ}
    {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀) (hχ : CylinderSmooth χ.uncurry)
    (hHl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Hl)
    (hH : ∀ t : ℝ, H (t:UnitAddCircle) = (Hl t:UnitAddCircle))
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A (p.1,p.2)))
    (s : ℝ) (j : ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (retainedRealCore ψ₀ χ m H A s j) := by
  have hχ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : ℝ => χ s (u:UnitAddCircle)) :=
    hχ.comp (contDiff_const.prodMk contDiff_id)
  exact ((Complex.ofRealCLM.contDiff.comp hψ).mul
    (Complex.ofRealCLM.contDiff.comp hχ')).mul (smooth_exactPassageCoeff hHl hH hA j)

lemma retainedRealAmplitude_support (ψ₀ : ℝ → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (s : ℝ) (j : ℤ) (b : UnitAddCircle) :
    support (retainedRealAmplitude ψ₀ χ m H A s j b) ⊆ support ψ₀ := by
  intro u hu hz
  exact hu (by simp [retainedRealAmplitude,retainedRealCore,hz])

/-- Every analytic lift condition required by the next stationary-phase
passage follows from the smooth real core and the spare character. -/
lemma retainedRealAmplitude_regular {C : ℝ → ℂ}
    (hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C) (m : ℤ) :
    (∀ b : UnitAddCircle, ContDiff ℝ 2 (fun u : ℝ => C u*fourier m b)) ∧
    Continuous (fun p : UnitAddCircle × ℝ => C p.2*fourier m p.1) ∧
    Continuous (fun p : UnitAddCircle × ℝ => deriv (fun u : ℝ => C u*fourier m p.1) p.2) ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => C p.1*fourier m (p.2:UnitAddCircle)) := by
  refine ⟨fun _ => (hC.mul contDiff_const).of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)),
    (hC.continuous.comp continuous_snd).mul ((fourier m).continuous.comp continuous_fst),?_,
    (hC.comp contDiff_fst).mul ((smooth_fourier_lift m).comp contDiff_snd)⟩
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv C) :=
    (contDiff_infty_iff_deriv.mp hC).2
  have he (p : UnitAddCircle × ℝ) : deriv (fun u : ℝ => C u*fourier m p.1) p.2 =
      deriv C p.2*fourier m p.1 := deriv_mul_const (hC.differentiable (by simp) p.2) _
  simp_rw [he]
  exact (hD.continuous.comp continuous_snd).mul ((fourier m).continuous.comp continuous_fst)

lemma retainedRealAmplitude_matches {ψ : UnitAddCircle → ℝ} {ψ₀ : ℝ → ℝ}
    (χ : ℝ → UnitAddCircle → ℝ) (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (n : ℕ) (j : ℤ) {o : ℝ}
    (he : ∀ u ∈ Ioc o (o+1), ψ (u:UnitAddCircle) = ψ₀ u) :
    ∀ b u, u ∈ Ioc o (o+1) →
      retainedAmplitude ψ χ m H A n j ((u:UnitAddCircle),b) =
        retainedRealAmplitude ψ₀ χ m (H n) A ((j:ℝ)/n) j b u := by
  intro b u hu
  simp only [retainedAmplitude,retainedRealAmplitude,retainedRealCore,he u hu]

lemma retainedAmplitude_smooth_lift
    {ψ : UnitAddCircle → ℝ} {χ : ℝ → UnitAddCircle → ℝ}
    {m : ℤ} {H : ℕ → UnitAddCircle → UnitAddCircle} {Hl : ℕ → ℝ → ℝ}
    {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : ℝ => ψ u))
    (hχ : CylinderSmooth χ.uncurry)
    (hHl : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n))
    (hH : ∀ n (t : ℝ), H n (t:UnitAddCircle) = (Hl n t:UnitAddCircle))
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A (p.1,p.2)))
    (n : ℕ) (j : ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => retainedAmplitude ψ χ m H A n j (p.1,p.2)) := by
  have hs := smooth_retained_amplitude (m := m) (j := j) ((j:ℝ)/n) (hHl n) (hH n) hA hχ hψ
  convert hs using 1
  funext p
  dsimp [retainedAmplitude]
  ring

end ThreeTorus

namespace ThreeTorus
open Set

lemma retainedRealCore_tsupport_subset (ψ₀ : ℝ → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (s : ℝ) (j : ℤ) :
    tsupport (retainedRealCore ψ₀ χ m H A s j) ⊆ tsupport ψ₀ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro u hu
  apply subset_tsupport ψ₀
  intro hz
  exact hu (by simp [retainedRealCore,hz])

lemma retainedRealCore_tsupport_cylinder (ψ₀ : ℝ → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (s : ℝ) (j : ℤ) :
    tsupport (retainedRealCore ψ₀ χ m H A s j) ⊆
      (fun u : ℝ => (s,(u:UnitAddCircle))) ⁻¹' tsupport χ.uncurry := by
  apply closure_minimal _
    ((isClosed_tsupport _).preimage (continuous_const.prodMk continuous_quot_mk))
  intro u hu
  apply subset_tsupport χ.uncurry
  intro hz
  exact hu (by simp [retainedRealCore,show χ s (u:UnitAddCircle) = 0 from hz])

lemma retainedRealCore_disjoint {ψ₀ : ℝ → ℝ} {χ ξ : ℝ → UnitAddCircle → ℝ}
    {m q : ℤ} {H : UnitAddCircle → UnitAddCircle}
    {A B : UnitAddCircle × UnitAddCircle → ℂ} (s : ℝ) (j : ℤ)
    (hd : Disjoint (tsupport χ.uncurry) (tsupport ξ.uncurry)) :
    Disjoint (tsupport (retainedRealCore ψ₀ χ m H A s j))
      (tsupport (retainedRealCore ψ₀ ξ q H B s j)) := by
  apply (hd.preimage (fun u : ℝ => (s,(u:UnitAddCircle)))).mono
    (retainedRealCore_tsupport_cylinder _ _ _ _ _ _ _)
    (retainedRealCore_tsupport_cylinder _ _ _ _ _ _ _)

/-- The buffered real integration interval can always be fixed before the
next passage integer, even when all the coefficients are zero. -/
lemma compact_inside_buffered_interval {K : Set ℝ} {a b : ℝ}
    (hK : IsCompact K) (hab : a < b) (hKI : K ⊆ Ioo a b) :
    ∃ l u R : ℝ, a < l ∧ l < u ∧ u < b ∧ 0 < R ∧
      K ⊆ Ioc l u ∧ Icc (l-2*R) (u+2*R) ⊆ Ioo a b := by
  let K' := insert ((a+b)/2) K
  have hc : IsCompact K' := hK.insert _
  have hsub : K' ⊆ Ioo a b := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · constructor <;> linarith
    · exact hKI hx
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn (insert_nonempty _ _) continuous_id.continuousOn
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn (insert_nonempty _ _) continuous_id.continuousOn
  have hx' := hsub hx
  have hy' := hsub hy
  have hxy : x ≤ y := hmin hy
  let l := (a+x)/2
  let u := (y+b)/2
  have hal : a < l := by dsimp [l]; linarith [hx'.1]
  have hlu : l < u := by dsimp [l,u]; linarith [hx'.1,hy'.2]
  have hub : u < b := by dsimp [u]; linarith [hy'.2]
  let R := min (l-a) (b-u)/4
  have hR : 0 < R := div_pos (lt_min (sub_pos.mpr hal) (sub_pos.mpr hub)) (by norm_num)
  have hR₁ : 4*R ≤ l-a := by dsimp [R]; linarith [min_le_left (l-a) (b-u)]
  have hR₂ : 4*R ≤ b-u := by dsimp [R]; linarith [min_le_right (l-a) (b-u)]
  refine ⟨l,u,R,hal,hlu,hub,hR,?_,?_⟩
  · intro z hz
    have hz' : z ∈ K' := mem_insert_of_mem _ hz
    have hminz := hmin hz'
    have hmaxz := hmax hz'
    constructor <;> dsimp [l,u] at * <;> linarith
  · intro z hz
    constructor <;> linarith [hz.1,hz.2]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter
open scoped Topology
namespace ThreeTorus

end ThreeTorus
end
end

section

/-! The second exact support separation, applied to the literal coefficients
of the first passage. No abstract output-support or disjoint-index oracle is
assumed. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

public abbrev PassageOutputIndex {ι : Type*} (S : ι → Finset ℤ) := Σ i, {j // j ∈ S i}

public def passageOutputCore {ι : Type*} (S : ι → Finset ℤ) (ψ₀ : ℝ → ℝ)
    (χ : ι → ℝ → UnitAddCircle → ℝ) (m : ι → ℤ)
    (H : UnitAddCircle → UnitAddCircle) (A : ι → UnitAddCircle × UnitAddCircle → ℂ)
    (n : ℕ) (i : PassageOutputIndex S) : ℝ → ℂ :=
  retainedRealCore ψ₀ (χ i.1) (m i.1) H (A i.1) ((i.2.val:ℝ)/n) i.2.val

lemma passageOutputCore_disjoint {ι : Type*} {S : ι → Finset ℤ} {ψ₀ : ℝ → ℝ}
    {χ : ι → ℝ → UnitAddCircle → ℝ} {m : ι → ℤ}
    {H : UnitAddCircle → UnitAddCircle} {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    {n : ℕ} (hd : Pairwise (fun i j => Disjoint (tsupport (χ i).uncurry) (tsupport (χ j).uncurry)))
    (i k : PassageOutputIndex S) (hne : i ≠ k) (he : i.2.val = k.2.val) :
    Disjoint (tsupport (passageOutputCore S ψ₀ χ m H A n i))
      (tsupport (passageOutputCore S ψ₀ χ m H A n k)) := by
  have hne' : i.1 ≠ k.1 := by
    intro h
    apply hne
    cases i with
    | mk r i =>
      cases k with
      | mk t k =>
        dsimp at h he
        cases h
        exact congrArg (Sigma.mk r) (Subtype.ext he)
  dsimp [passageOutputCore]
  rw [he]
  exact retainedRealCore_disjoint _ _ (hd hne')

/-- After the first finite passage integer is fixed, a single integral
carrier and a family of smooth scalar-only cutoffs give the second passage
exactly disjoint final angular index sets. These cutoffs are one near the
stationary images of the actual first output supports. -/
theorem second_separation_of_actual_output {ι : Type*} [Fintype ι]
    (S : ι → Finset ℤ) (ψ₀ : ℝ → ℝ) (χ : ι → ℝ → UnitAddCircle → ℝ)
    (m : ι → ℤ) (H : UnitAddCircle → UnitAddCircle)
    (A : ι → UnitAddCircle × UnitAddCircle → ℂ) (n : ℕ)
    (hS : ∀ i j, j ∈ S i → j ≠ 0)
    (hψ : HasCompactSupport ψ₀) (I : Set ℝ) (hψI : tsupport ψ₀ ⊆ I)
    (hχd : Pairwise (fun i j => Disjoint (tsupport (χ i).uncurry) (tsupport (χ j).uncurry)))
    (φ : UnitAddCircle → ℝ) (hφ : Continuous φ)
    (hi : InjOn (fun u : ℝ => φ (u:UnitAddCircle)) I) :
    ∃ c : ℕ, 0 < c ∧
      (∀ u : ℝ, (c:ℝ)+φ (u:UnitAddCircle) ≠ 0) ∧
      ∃ (ξ : PassageOutputIndex S → ℝ → ℝ) (T : ℕ → PassageOutputIndex S → Finset ℤ),
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ξ i) ∧ HasCompactSupport (ξ i) ∧
        ξ i 0 = 0 ∧ (∀ s, 0 ≤ ξ i s ∧ ξ i s ≤ 1) ∧
        ∀ s ∈ (fun u : ℝ => (i.2.val:ℝ)*((c:ℝ)+φ (u:UnitAddCircle))) ''
          tsupport (passageOutputCore S ψ₀ χ m H A n i), ξ i =ᶠ[𝓝 s] 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (ξ i)) (tsupport (ξ j))) ∧
      (∀ N i, (0:ℤ) ∉ T N i) ∧
      (∀ N, Pairwise (fun i j => Disjoint (T N i) (T N j))) ∧
      ∀ N, 0 < N → ∀ i j, j ∈ T N i ↔ ξ i ((j:ℝ)/N) ≠ 0 := by
  classical
  let q : PassageOutputIndex S → ℤ := fun i => i.2.val
  have hq (i : PassageOutputIndex S) : q i ≠ 0 := hS i.1 i.2.val i.2.property
  let q' : Option (PassageOutputIndex S) → ℤ := fun i => i.elim 1 q
  have hq' (i : Option (PassageOutputIndex S)) : q' i ≠ 0 := by
    cases i with
    | none => norm_num [q']
    | some i => exact hq i
  obtain ⟨c,hc,hc0,hsep⟩ := exists_integral_speed_separation q' φ hq' hφ
  have h0 (u : ℝ) : (c:ℝ)+φ (u:UnitAddCircle) ≠ 0 := by
    simpa [q'] using hc0 none (u:UnitAddCircle)
  let V : ℝ → ℝ := fun u => (c:ℝ)+φ (u:UnitAddCircle)
  let K (i : PassageOutputIndex S) := tsupport (passageOutputCore S ψ₀ χ m H A n i)
  have hK i : IsCompact (K i) := hψ.of_isClosed_subset (isClosed_tsupport _)
    (retainedRealCore_tsupport_subset _ _ _ _ _ _ _)
  have hKI i : K i ⊆ I := (retainedRealCore_tsupport_subset _ _ _ _ _ _ _).trans hψI
  have hVi : InjOn V I := fun x hx y hy he => hi hx hy (add_left_cancel he)
  have hV : Continuous V := continuous_const.add (hφ.comp continuous_quot_mk)
  have hd (i j : PassageOutputIndex S) (hne : i ≠ j) (he : q i = q j) :
      Disjoint (K i) (K j) := passageOutputCore_disjoint hχd i j hne he
  have hs i j x (_hx : x ∈ I) y (_hy : y ∈ I)
      (he : (q i:ℝ)*V x = (q j:ℝ)*V y) : q i = q j :=
    hsep (some i) (some j) (x:UnitAddCircle) (y:UnitAddCircle) he
  obtain ⟨ξ,T,hξ,hξd,hT0,hTd,hT⟩ := second_separation_cutoffs q V I K
    (fun _ => univ) hq hV hVi hK hKI (fun x _ => h0 x) hs hd
    (fun _ => isOpen_univ) (fun _ _ _ => mem_univ _)
  refine ⟨c,hc,h0,ξ,T,?_,hξd,hT0,hTd,hT⟩
  intro i
  have hz : ξ i 0 = 0 := by
    by_contra hh
    have hm := (hT 1 (by norm_num) i 0).mpr (by simpa using hh)
    exact hT0 1 i hm
  exact ⟨(hξ i).1,(hξ i).2.1,hz,(hξ i).2.2.2⟩

end ThreeTorus
end
end

section

/-! A concrete closed class for finite passage iteration.  The constructor
below uses the literal retained amplitudes; it does not postulate a next
packet state or any of its analytic regularity. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- All input data used by the proved simultaneous passage theorems.  No
asymptotic estimate, transport, density, or conclusion is a field. -/
public structure PassagePackets (ι : Type*) where
  m : ι → ℤ
  nonzero : ∀ i, m i ≠ 0
  A : ι → UnitAddCircle × UnitAddCircle → ℂ
  A₀ : ι → UnitAddCircle → ℝ → ℂ
  o : ℝ
  l : ℝ
  u : ℝ
  R : ℝ
  lo : o ≤ l
  uo : u ≤ o+1
  lu : l ≤ u
  Rpos : 0 < R
  lift_matches : ∀ i a x, x ∈ Ioc o (o+1) → A i ((x:UnitAddCircle),a) = A₀ i a x
  two : ∀ i a, ContDiff ℝ 2 (A₀ i a)
  continuous_lift : ∀ i, Continuous (A₀ i).uncurry
  continuous_deriv : ∀ i, Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ i p.1) p.2)
  smooth_lift : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × ℝ => A₀ i (p.2:UnitAddCircle) p.1)
  support_lift : ∀ i a, support (A₀ i a) ⊆ Ioc l u
  continuous_amplitude : ∀ i, Continuous (A i)
  smooth_amplitude : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × ℝ => A i (p.1,p.2))
  V : ℝ → ℝ
  periodic : Periodic V 1
  smooth_speed : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V
  positive_deriv : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x

public def PassagePackets.SpareIndependent {ι : Type*} (F : PassagePackets ι) : Prop :=
  (∀ i a x, ‖F.A₀ i a x‖ = ‖F.A₀ i 0 x‖) ∧
    ∀ i u a, ‖F.A i (u,a)‖ = ‖F.A i (u,0)‖

lemma smooth_new_speed {J : ℝ → ℝ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => (1+J u/n)/n) :=
  (contDiff_const.add (hJ.div_const _)).div_const _

lemma positive_deriv_new_speed {J : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hn : 0 < n) (hd : 0 < deriv J x) :
    0 < deriv (fun u => (1+J u/n)/n) x := by
  simpa only [deriv_div_const,deriv_const_add] using
    div_pos (div_pos hd (show (0:ℝ)<n by exact_mod_cast hn)) (show (0:ℝ)<n by exact_mod_cast hn)

/-- A neutral or quantile passage produces a valid input family for the next
passage, with all real lifts supported in one common compact good interval.
The jitter may be arbitrarily broad. The constructor works at EVERY positive
passage integer, independently of the spectral/physical approximation bounds. -/
theorem literal_output_packets {ι : Type*} [Fintype ι]
    (m : ι → ℤ) (A : ι → UnitAddCircle × UnitAddCircle → ℂ)
    (H : ℕ → UnitAddCircle → UnitAddCircle) (Hl : ℕ → ℝ → ℝ)
    (χ : ι → ℝ → UnitAddCircle → ℝ) (S : ι → Finset ℤ)
    (hS : ∀ i j, j ∈ S i → j ≠ 0)
    (hAc : ∀ i, Continuous (A i))
    (hAs : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A i (p.1,p.2)))
    (hχ : ∀ i, CylinderSmooth (χ i).uncurry) (hχc : ∀ i, Continuous (χ i).uncurry)
    (hHc : ∀ n, Continuous (H n))
    (hHl : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n))
    (hHe : ∀ n (x : ℝ), H n (x:UnitAddCircle) = (Hl n x:UnitAddCircle))
    {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8)
    {J : ℝ → ℝ} (hpJ : Periodic J 1) (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J)
    (hdJ : ∀ x ∈ Ioo δ (1-δ), 0 < deriv J x) {n : ℕ} (hn : 0 < n) :
    ∃ F : PassagePackets (PassageOutputIndex S),
      (∀ i, F.m i = i.2.val) ∧
      (∀ i, F.A i = retainedAmplitude (neutralCircleCutoff c) (χ i.1) (m i.1) H (A i.1) n i.2.val) ∧
      (∀ i, F.A₀ i = retainedRealAmplitude c.ψ (χ i.1) (m i.1) (H n) (A i.1)
        ((i.2.val:ℝ)/n) i.2.val) ∧
      F.V = (fun x => (1+J x/n)/n) ∧ F.o = 0 ∧
      δ < F.l ∧ F.u < 1-δ ∧ F.SpareIndependent := by
  obtain ⟨l,u,R,hδl,hlu,huδ,hR,hKI,hbuffer⟩ := compact_inside_buffered_interval
    c.ψ_compact (by linarith : δ < 1-δ) c.ψ_support
  let ψ := neutralCircleCutoff c
  have hψs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => ψ x) := by
    simp only [ψ,neutralCircleCutoff_coe]
    exact contDiff_periodize c.ψ_smooth c.ψ_compact
  have hψe : ∀ x ∈ Ioc (0:ℝ) (0+1), ψ (x:UnitAddCircle) = c.ψ x := by
    intro x hx
    rw [show ψ (x:UnitAddCircle) = lawPsi c x from neutralCircleCutoff_coe c x]
    exact periodize_eq_on_unit ((subset_tsupport c.ψ).trans
      (c.ψ_support.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
  let A' (i : PassageOutputIndex S) := retainedAmplitude ψ (χ i.1) (m i.1) H (A i.1) n i.2.val
  let A₀' (i : PassageOutputIndex S) := retainedRealAmplitude c.ψ (χ i.1) (m i.1) (H n) (A i.1)
    ((i.2.val:ℝ)/n) i.2.val
  have hcore (i : PassageOutputIndex S) := retainedRealCore_smooth (m := m i.1) c.ψ_smooth (hχ i.1)
    (hHl n) (hHe n) (hAs i.1) ((i.2.val:ℝ)/n) i.2.val
  have hreg (i : PassageOutputIndex S) := retainedRealAmplitude_regular (hcore i) (m i.1)
  have hA' i : Continuous (A' i) := by
    dsimp [A',retainedAmplitude]
    exact (((Complex.continuous_ofReal.comp ((continuous_neutralCircleCutoff c).comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp ((hχc i.1).comp (continuous_const.prodMk continuous_fst)))).mul
      ((continuous_exactPassageCoeff (hHc n) (hAc i.1) _).comp continuous_fst)).mul
      ((fourier (m i.1)).continuous.comp continuous_snd)
  let F : PassagePackets (PassageOutputIndex S) := {
    m := fun i => i.2.val
    nonzero := fun i => hS i.1 i.2.val i.2.property
    A := A'
    A₀ := A₀'
    o := 0
    l := l
    u := u
    R := R
    lo := hδ.le.trans hδl.le
    uo := by linarith
    lu := hlu.le
    Rpos := hR
    lift_matches := fun i => retainedRealAmplitude_matches (χ i.1) (m i.1) H (A i.1) n i.2.val hψe
    two := fun i => (hreg i).1
    continuous_lift := fun i => (hreg i).2.1
    continuous_deriv := fun i => (hreg i).2.2.1
    smooth_lift := fun i => (hreg i).2.2.2
    support_lift := fun i a => (retainedRealAmplitude_support _ _ _ _ _ _ _ a).trans
      ((subset_tsupport c.ψ).trans hKI)
    continuous_amplitude := hA'
    smooth_amplitude := fun i => retainedAmplitude_smooth_lift hψs (hχ i.1) hHl hHe (hAs i.1) n i.2.val
    V := fun x => (1+J x/n)/n
    periodic := fun x => by dsimp; rw [hpJ x]
    smooth_speed := smooth_new_speed hJ n
    positive_deriv := fun x hx => positive_deriv_new_speed hn (hdJ x (hbuffer hx)) }
  refine ⟨F,fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,hδl,huδ,?_,?_⟩
  · intro i a x
    dsimp [F,A₀',retainedRealAmplitude]
    simp only [norm_mul, Circle.norm_coe]
  · intro i v a
    exact retainedAmplitude_modulus ψ (χ i.1) (m i.1) H (A i.1) n i.2.val v a

lemma output_index_injective {ι : Type*} {S : ι → Finset ℤ}
    (hd : Pairwise (fun i j => Disjoint (S i) (S j))) :
    Injective (fun i : PassageOutputIndex S => i.2.val) := by
  intro i j he
  have hij : i.1 = j.1 := by
    by_contra h
    exact Finset.disjoint_left.mp (hd h) i.2.property (by simpa only [he] using j.2.property)
  cases i with
  | mk i k =>
    cases j with
    | mk j l =>
      dsimp at hij he
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext he)

end ThreeTorus
end
end

section

/-! A finite quantile passage, using one and the same rounded primitive and
literal finite retained Fourier coefficients for all physical and spectral
conclusions. The law and all finite input data precede the final integer. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators FourierTransform
namespace ThreeTorus

theorem exists_simultaneous_quantile_passage {ι : Type*} [Fintype ι]
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ} {A₀ : ι → UnitAddCircle → ℝ → ℂ}
    {V : ℝ → ℝ} {m : ι → ℤ} {o l u R : ℝ}
    (hm : ∀ i, m i ≠ 0)
    (hA : ∀ i a x, x ∈ Ioc o (o+1) → A i ((x : UnitAddCircle),a) = A₀ i a x)
    (hA₀ : ∀ i a, ContDiff ℝ 2 (A₀ i a)) (hAc : ∀ i, Continuous (A₀ i).uncurry)
    (hAd : ∀ i, Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ i p.1) p.2))
    (hAr : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ i (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ i a, support (A₀ i a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hpV : Periodic V 1) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (h0 : ∀ i, 0 ∉ (fun x => (m i:ℝ)*V x) '' Icc l u)
    (hAcont : ∀ i, Continuous (A i))
    (hAs : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A i (p.1,p.2)))
    (hmod : ∀ i a x, ‖A₀ i a x‖ = ‖A₀ i 0 x‖)
    (hmodA : ∀ i u a, ‖A i (u,a)‖ = ‖A i (u,0)‖)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hi : Integrable ρ)
    (hp : ∀ y, 0 < ρ y) (hρm : ∫ y, ρ y = 1)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |ρ y| ≤ C/(1+y^2)) {D : ℝ}
    (hF : ∀ v, D < |v| → 𝓕 (fun y => (ρ y : ℂ)) v = 0)
    {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8)
    {χ : ι → ℝ → UnitAddCircle → ℝ}
    (hχs : ∀ i, CylinderSmooth (χ i).uncurry)
    (hχc : ∀ i, Continuous (χ i).uncurry) (hcχ : ∀ i, HasCompactSupport (χ i).uncurry)
    (hzχ : ∀ i a, χ i 0 a = 0) (hχ : ∀ i s a, 0 ≤ χ i s a ∧ χ i s a ≤ 1)
    (hχW : ∀ i s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m i:ℝ)*V x)
      (A₀ i a) s ≠ 0 → χ i s a = 1)
    {g : ι → UnitAddCircle → ℝ} (hg : ∀ i, Continuous (g i)) {ε : ℝ}
    (hideal : ∀ i, ∀ s ∈ support (stationaryWeight (Icc (l-R) (u+R))
      (fun x => (m i:ℝ)*V x) (A₀ i 0)),
      ∀ y, |foldCircleDensity (scaledDensity ρ s) y-g i y| ≤ ε) :
    ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, V t)+Δ n*x):UnitAddCircle)) ∧
      let ψ := neutralCircleCutoff c
      let J := quantileCircleJitter ρ c
      let J₀ := lawJitter ρ c
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧
        Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily V J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily V J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ d (passageFamily V J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*V (y 1),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ,
        (∀ n, 0 < n → ∀ i j, j ∈ S n i → j ≠ 0) ∧
        (∀ n, 0 < n → ∀ i j, j ∉ S n i → ∀ a, χ i ((j:ℝ)/n) a = 0) ∧
        (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ ∃ a, χ i ((j:ℝ)/n) a ≠ 0) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
          0 < n ∧ ∀ i,
          let f := retainedPassage (m i) (H n) (A i) (S n i) (fun j => χ i ((j:ℝ)/n)) ψ
          let p := exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (χ i) (m i) H (A i) (S n i) n
          let w := stationaryWeight (Icc (l-R) (u+R)) (fun x => (m i:ℝ)*V x) (A₀ i 0)
          (∫ x : TripleTorus, ‖packet (m i) (A i) x-f (passageChart (H n) x)‖^2 ∂tripleVolume) <
            8*δ*(∫ u, ‖A i (u,0)‖^2 ∂AddCircle.haarAddCircle)+η ∧
          (∫ z, |p z-foldCircleDensity w z*g i ((n:ℤ) • z)| ∂AddCircle.haarAddCircle) <
            (∫ s, w s)*(4*δ+ε)+η ∧
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => p x) ∧
          (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter (σ n) k x) ∂tripleVolume) =
            ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle) ∧
          (∀ j u a, ‖retainedAmplitude ψ (χ i) (m i) H (A i) n j (u,a)‖ =
            ‖retainedAmplitude ψ (χ i) (m i) H (A i) n j (u,0)‖) := by
  classical
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,hgeo⟩ := exists_rounded_primitive_family hpV hV
  have hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ t in 0..x, V t) :=
    contDiff_real_primitive hV
  have hPV : deriv (fun x => ∫ t in 0..x, V t) = V := deriv_real_primitive hV.continuous
  obtain ⟨hg,hgraph,hlimit⟩ := hgeo (lawJitter ρ c) (periodize_periodic _)
    (lawJitter_smooth c hρ hi hp hρm)
  obtain ⟨T,hTN,hTE⟩ := cylinder_cutoff_exact_indices χ hcχ hzχ
  have hTZ n (hn : 0 < n) i j (hj : j ∉ T n i) a : χ i ((j:ℝ)/n) a = 0 := by
    by_contra hh
    exact hj ((hTE n hn i j).mpr ⟨a,hh⟩)
  refine ⟨Δ,H,hΔ,hΔt,hHc,hHe,hg,hgraph,hlimit,T,fun n _ i => hTN n i,hTZ,hTE,?_⟩
  intro η hη
  have hpass i := exact_quantile_passage (hm i) hHe (hA i) (hA₀ i) (hAc i) (hAd i)
    (hAr i) (hsupp i) hlo huo hlu hR hPr hV hPV hdV (h0 i) hHc (hAcont i) hΔt
    (hmod i) (hmodA i) (hAs i) hρ hi hp hρm hC hb hF c hδ hδ'
    (hχs i) (hχc i) (hcχ i) (hzχ i) (hχ i) (hχW i) (hg := ‹∀ i, Continuous (g i)› i)
    (hideal i) hη
  choose S hSN hST hgood using hpass
  have hgall := (Filter.eventually_all).mpr hgood
  filter_upwards [eventually_gt_atTop (0:ℕ),hgall] with n hn hall
  refine ⟨hn,fun i => ?_⟩
  have ef := retainedPassage_eq_of_cover (m i) (H n) (A i) (S i n) (T n i)
    (fun j => χ i ((j:ℝ)/n)) (neutralCircleCutoff c) (hST i n hn) (hTZ n hn i)
  have ep := exactRetainedPacketDensity_eq_of_cover (Ioo δ (1-δ)) (lawJitter ρ c)
    (neutralCircleCutoff c) (χ i) (m i) H (A i) (S i n) (T n i) n (hST i n hn) (hTZ n hn i)
  simpa only [ef,ep] using hall i

end ThreeTorus
end
end

section

/-! All law and finite-family uniformity hypotheses of the actual quantile
passage are discharged by the source's explicit positive signal law. Its
modulus and strength bound precede every future scale and packet family. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators FourierTransform
namespace ThreeTorus

universe u

theorem exists_signal_family_law
    {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ α : ℝ, ∃ L : ℕ, ∃ γ₀ : ℝ,
      0 < α ∧ α < b/2 ∧ 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (ι : Type u) [Fintype ι], ∀ B : ℝ, 0 < B → ∀ m : ι → ℤ, (∀ i, b ≤ |(m i:ℝ)/B|) →
      ∀ φ : ℝ → ℝ, Continuous φ → ∀ K : Set ℝ, IsCompact K →
      ∀ A : ι → ℝ → ℂ, (∀ i, support (A i) ⊆ K) → ∀ C₀ : Set ℝ,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
        0 < c ∧
        let ρ := signalJitter α γ d (signalPrimeProduct L) B c
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧ Integrable ρ ∧
        (∀ y, 0 < ρ y) ∧ (∫ y, ρ y = 1) ∧
        (∃ C > 0, (∀ y, |ρ y| ≤ C/(1+y^2)) ∧
          ∀ v, c*B*D < |v| → 𝓕 (fun y => (ρ y : ℂ)) v = 0) ∧
        ∀ i, ∀ s ∈ support (stationaryWeight C₀ (fun x => (m i:ℝ)*(c+φ x)) (A i)),
          ∀ y, |foldCircleDensity (scaledDensity ρ s) y-
            signalCircleModel (signalPrimeProduct L) γ B d (m i) y| ≤ ε := by
  obtain ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,hγ⟩ := exists_signal_positive_law hb hd hdc hdr hd0 hds
  refine ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,?_⟩
  intro γ hγp hγs
  obtain ⟨hlaw,hdb,_⟩ := hγ γ hγp hγs
  refine ⟨hdb,?_⟩
  intro ι inst B hB m hm φ hφ K hK A hA C₀ ε hε
  obtain ⟨V₀,hV₀⟩ := (hK.image hφ).isBounded.exists_norm_le
  have hV x (hx : x ∈ K) : |φ x| ≤ V₀ := hV₀ _ (mem_image_of_mem φ hx)
  have hbound h R := (hlaw h).2.2.2 R
  have hαb' : α < b := by linarith
  have hαD : α ≤ D := (hαb'.trans hbD).le
  have hf i := signalCircleModel_uniform_on_weight hα hαb' hαD hB hb hLD γ hd hdc hdr hd0 hds
    (C := C₀) (m i) (hm i) hbound (hA i) hV ε hε
  have hall := (Filter.eventually_all).mpr hf
  filter_upwards [eventually_gt_atTop (0:ℝ),hall] with c hc hcmodel
  refine ⟨hc,?_⟩
  obtain ⟨hρ,hρi,hρp,hρm,C,hC,hCb,hCF⟩ := signalJitter_law_regular hα hB hc hαD hd hdc hdr
    hd0 hds (signalPrimeProduct L) hbound
  exact ⟨hρ,hρi,hρp,hρm,⟨C,hC,hCb,hCF⟩,hcmodel⟩

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter
open scoped Topology
namespace ThreeTorus

/-- The integral carrier can meet every additional lower bound, as required
when the signal strength and approximation tolerance are selected first. -/
theorem eventually_integral_speed_separation {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [CompactSpace X] (m : ι → ℤ) (φ : X → ℝ)
    (hm : ∀ i, m i ≠ 0) (hφ : Continuous φ) :
    ∀ᶠ c : ℕ in Filter.atTop, 0 < c ∧
      (∀ i x, (m i : ℝ) * ((c:ℝ) + φ x) ≠ 0) ∧
      (∀ i j x y, (m i : ℝ) * ((c:ℝ) + φ x) =
        (m j : ℝ) * ((c:ℝ) + φ y) → m i = m j) := by
  obtain ⟨R,hR⟩ := (isCompact_range hφ).isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := (Set.finite_range (fun i => (m i : ℝ))).isCompact.isBounded.exists_norm_le
  let B := max R 0
  let M := max D 0
  have hB : 0 ≤ B := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  have hφB x : |φ x| ≤ B := (hR _ (mem_range_self x)).trans (le_max_left _ _)
  have hmM i : |(m i : ℝ)| ≤ M := (hD _ (mem_range_self i)).trans (le_max_left _ _)
  have hct := (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun c : ℕ => (c:ℝ))
    Filter.atTop Filter.atTop).eventually (Filter.eventually_gt_atTop (2*M*B+B+1))
  filter_upwards [hct] with c hc
  have hMB : 0 ≤ M*B := mul_nonneg hM hB
  have hcB : B < (c:ℝ) := by nlinarith
  have hcp : (0:ℝ) < c := hB.trans_lt hcB
  refine ⟨by exact_mod_cast hcp,?_,?_⟩
  · intro i x
    apply mul_ne_zero (by exact_mod_cast hm i)
    have ht := (abs_le.mp (hφB x)).1
    linarith
  · intro i j x y he
    by_contra hij
    have hd : 1 ≤ |((m i-m j : ℤ):ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
    have he' : ((m i:ℝ)-(m j:ℝ))*(c:ℝ) = (m j:ℝ)*φ y-(m i:ℝ)*φ x := by
      nlinarith [he]
    have hh : |(m j:ℝ)*φ y-(m i:ℝ)*φ x| ≤ 2*M*B := calc
      _ ≤ |(m j:ℝ)*φ y|+|(m i:ℝ)*φ x| := abs_sub _ _
      _ = |(m j:ℝ)| *|φ y|+|(m i:ℝ)| *|φ x| := by rw [abs_mul,abs_mul]
      _ ≤ M*B+M*B := add_le_add
        (mul_le_mul (hmM j) (hφB y) (abs_nonneg _) hM)
        (mul_le_mul (hmM i) (hφB x) (abs_nonneg _) hM)
      _ = 2*M*B := by ring
    rw [← he',abs_mul,abs_of_pos hcp] at hh
    simp only [Int.cast_sub] at hd
    nlinarith

end ThreeTorus
end
end

section

/-! A genuine signal passage, not an abstract transmission oracle. The signal
prime modulus and strength bound precede all packet scales; one sufficiently
large integral carrier fixes the explicit positive law, and the SAME literal
retained coefficients satisfy geometry, physical and spectral conclusions. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators FourierTransform
namespace ThreeTorus

universe u

/-- The full conclusion of the actual quantile passage. This abbreviation
contains geometry, exact Fourier coefficients, all moments, and both errors;
its constructor below assumes no one of these output conclusions. -/
public def ActualQuantileFamily {ι : Type*}
    (A : ι → UnitAddCircle × UnitAddCircle → ℂ)
    (A₀ : ι → UnitAddCircle → ℝ → ℂ) (V : ℝ → ℝ) (m : ι → ℤ)
    (l u R : ℝ) (ρ : ℝ → ℝ) {δ : ℝ} (c : LawCutoffs δ)
    (χ : ι → ℝ → UnitAddCircle → ℝ) (g : ι → UnitAddCircle → ℝ) (ε : ℝ) : Prop :=
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧ Integrable ρ ∧
    (∀ y, 0 < ρ y) ∧ (∫ y, ρ y = 1) ∧
    ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, V t)+Δ n*x):UnitAddCircle)) ∧
      let ψ := neutralCircleCutoff c
      let J := quantileCircleJitter ρ c
      let J₀ := lawJitter ρ c
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧
        Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily V J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily V J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ d (passageFamily V J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*V (y 1),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ,
        (∀ n, 0 < n → ∀ i j, j ∈ S n i → j ≠ 0) ∧
        (∀ n, 0 < n → ∀ i j, j ∉ S n i → ∀ a, χ i ((j:ℝ)/n) a = 0) ∧
        (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ ∃ a, χ i ((j:ℝ)/n) a ≠ 0) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
          0 < n ∧ ∀ i,
          let f := retainedPassage (m i) (H n) (A i) (S n i) (fun j => χ i ((j:ℝ)/n)) ψ
          let p := exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (χ i) (m i) H (A i) (S n i) n
          let w := stationaryWeight (Icc (l-R) (u+R)) (fun x => (m i:ℝ)*V x) (A₀ i 0)
          (∫ x : TripleTorus, ‖packet (m i) (A i) x-f (passageChart (H n) x)‖^2 ∂tripleVolume) <
            8*δ*(∫ u, ‖A i (u,0)‖^2 ∂AddCircle.haarAddCircle)+η ∧
          (∫ z, |p z-foldCircleDensity w z*g i ((n:ℤ) • z)| ∂AddCircle.haarAddCircle) <
            (∫ s, w s)*(4*δ+ε)+η ∧
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => p x) ∧
          (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter (σ n) k x) ∂tripleVolume) =
            ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle) ∧
          (∀ j u a, ‖retainedAmplitude ψ (χ i) (m i) H (A i) n j (u,a)‖ =
            ‖retainedAmplitude ψ (χ i) (m i) H (A i) n j (u,0)‖)

theorem exists_actual_signal_family
    {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ α : ℝ, ∃ L : ℕ, ∃ γ₀ : ℝ,
      0 < α ∧ α < b/2 ∧ 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (ι : Type u) [Fintype ι], ∀ (B : ℝ), 0 < B → ∀ (m : ι → ℤ), (∀ i, b ≤ |(m i:ℝ)/B|) →
      ∀ (A : ι → UnitAddCircle × UnitAddCircle → ℂ)
        (A₀ : ι → UnitAddCircle → ℝ → ℂ) (φ : ℝ → ℝ) (o l u R : ℝ),
      (∀ i a x, x ∈ Ioc o (o+1) → A i ((x : UnitAddCircle),a) = A₀ i a x) →
      (∀ i a, ContDiff ℝ 2 (A₀ i a)) → (∀ i, Continuous (A₀ i).uncurry) →
      (∀ i, Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ i p.1) p.2)) →
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × ℝ => A₀ i (p.2 : UnitAddCircle) p.1)) →
      (∀ i a, support (A₀ i a) ⊆ Ioc l u) →
      o ≤ l → u ≤ o+1 → l ≤ u → 0 < R →
      Periodic φ 1 → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv φ x) →
      (∀ i, Continuous (A i)) →
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A i (p.1,p.2))) →
      (∀ i a x, ‖A₀ i a x‖ = ‖A₀ i 0 x‖) →
      (∀ i u a, ‖A i (u,a)‖ = ‖A i (u,0)‖) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ C : ℕ in atTop,
        0 < C ∧
        (∀ i j x y, (m i:ℝ)*((C:ℝ)+φ x) = (m j:ℝ)*((C:ℝ)+φ y) → m i = m j) ∧
        ∀ δ : ℝ, ∀ c : LawCutoffs δ, 0 < δ → δ < 1/8 →
        ∀ χ : ι → ℝ → UnitAddCircle → ℝ,
        (∀ i, CylinderSmooth (χ i).uncurry) →
        (∀ i, Continuous (χ i).uncurry) → (∀ i, HasCompactSupport (χ i).uncurry) →
        (∀ i a, χ i 0 a = 0) → (∀ i s a, 0 ≤ χ i s a ∧ χ i s a ≤ 1) →
        (∀ i s a, stationaryWeight (Icc (l-R) (u+R))
          (fun x => (m i:ℝ)*((C:ℝ)+φ x)) (A₀ i a) s ≠ 0 → χ i s a = 1) →
        ActualQuantileFamily A A₀ (fun x => (C:ℝ)+φ x) m l u R
          (signalJitter α γ d (signalPrimeProduct L) B C) c χ
          (fun i => signalCircleModel (signalPrimeProduct L) γ B d (m i)) ε := by
  obtain ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,hγ⟩ :=
    exists_signal_family_law hb hbD hd hdc hdr hd0 hds
  refine ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,?_⟩
  intro γ hγp hγs
  obtain ⟨hdb,hlaw⟩ := hγ γ hγp hγs
  refine ⟨hdb,?_⟩
  intro ι inst B hB m hm A A₀ φ o l u R hA hA₀ hAc hAd hAr hsupp hlo huo hlu hR
    hpφ hφ hdφ hAcont hAs hmod hmodA ε hε
  have hmn i : m i ≠ 0 := by
    intro hz
    have hh := hm i
    simp only [hz,Int.cast_zero,zero_div,abs_zero] at hh
    linarith
  have hφcircle : Continuous hpφ.lift := by
    apply Continuous.quotient_lift
    exact hφ.continuous
  have hsep := eventually_integral_speed_separation m hpφ.lift hmn hφcircle
  have hρ := (tendsto_natCast_atTop_atTop : Tendsto (fun C : ℕ => (C:ℝ)) atTop atTop).eventually
    (hlaw ι B hB m hm φ hφ.continuous (Icc l u) isCompact_Icc (fun i => A₀ i 0)
      (fun i => (hsupp i 0).trans Ioc_subset_Icc_self) (Icc (l-R) (u+R)) ε hε)
  filter_upwards [hsep,hρ] with C hsepC hρC
  obtain ⟨_hCp,hρs,hρi,hρp,hρm,⟨C₁,hC₁,hC₁b,hρF⟩,hideal⟩ := hρC
  refine ⟨hsepC.1,fun i j x y => hsepC.2.2 i j (x:UnitAddCircle) (y:UnitAddCircle),?_⟩
  intro δ c hδ hδ' χ hχs hχc hcχ hzχ hχ hχW
  have hpV : Periodic (fun x => (C:ℝ)+φ x) 1 := fun x => by
    change (C:ℝ)+φ (x+1) = (C:ℝ)+φ x
    rw [hpφ x]
  have hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (C:ℝ)+φ x) :=
    contDiff_const.add hφ
  have hdV x (hx : x ∈ Icc (l-2*R) (u+2*R)) :
      0 < deriv (fun x => (C:ℝ)+φ x) x := by
    simpa only [deriv_const_add] using hdφ x hx
  have h0 i : 0 ∉ (fun x => (m i:ℝ)*((C:ℝ)+φ x)) '' Icc l u := by
    rintro ⟨x,_hx,he⟩
    exact hsepC.2.1 i (x:UnitAddCircle) he
  refine ⟨hρs,hρi,hρp,hρm,?_⟩
  exact exists_simultaneous_quantile_passage hmn hA hA₀ hAc hAd hAr hsupp hlo huo hlu hR
    hpV hV hdV h0 hAcont hAs hmod hmodA hρs hρi hρp hρm hC₁.le hC₁b hρF
    c hδ hδ' hχs hχc hcχ hzχ hχ hχW
    (fun i => continuous_signalCircleModel (signalPrimeProduct L) γ B d (m i)) hideal

end ThreeTorus
end
end

section

/-! Exact support tracking for the literal passage cutoffs.  The cutoffs are
chosen before the passage integer.  Every retained point is linked to a point
of the old support, so temporal tracking is not inferred from weak convergence.
The integral carrier disappears on the actual temporal circle. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- Scalar cutoffs with an arbitrarily small stationary-image enlargement,
exactly disjoint angular ranges, and the required identity on the true weights. -/
theorem tracked_frequency_cutoffs {ι : Type*} [Finite ι]
    (m : ι → ℤ) (V : ℝ → ℝ) (K : ι → Set ℝ)
    (hV : Continuous V) (hK : ∀ i, IsCompact (K i))
    (h0 : ∀ i, 0 ∉ (fun x => (m i:ℝ)*V x) '' K i)
    (hsep : Pairwise (fun i j => Disjoint ((fun x => (m i:ℝ)*V x) '' K i)
      ((fun x => (m j:ℝ)*V x) '' K j)))
    {η : ℝ} (hη : 0 < η) :
    ∃ χ : ι → ℝ → ℝ,
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        χ i 0 = 0 ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        (∀ s ∈ (fun x => (m i:ℝ)*V x) '' K i, χ i =ᶠ[𝓝 s] 1) ∧
        (∀ s ∈ tsupport (χ i), ∃ x ∈ K i, |s-(m i:ℝ)*V x| < η) ∧
        ∀ (C : Set ℝ) (A : ℝ → ℂ), support A ⊆ K i →
          ∀ s, stationaryWeight C (fun x => (m i:ℝ)*V x) A s ≠ 0 → χ i s = 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) := by
  let E i := (fun x => (m i:ℝ)*V x) '' K i
  let O i := Metric.thickening η (E i) ∩ ({0}:Set ℝ)ᶜ
  have hE i : IsCompact (E i) := (hK i).image (continuous_const.mul hV)
  have hO i : IsOpen (O i) := Metric.isOpen_thickening.inter isOpen_compl_singleton
  have hEO i : E i ⊆ O i := fun s hs =>
    ⟨Metric.self_subset_thickening hη _ hs,fun he => h0 i (show 0 ∈ E i from he ▸ hs)⟩
  obtain ⟨χ,hχ,hd⟩ := finite_disjoint_frequency_cutoffs E O hE hO hEO hsep
  refine ⟨χ,fun i => ⟨(hχ i).1,(hχ i).2.1,?_,(hχ i).2.2.2.1,
    (hχ i).2.2.2.2,?_,?_⟩,hd⟩
  · by_contra hz
    exact ((hχ i).2.2.1 (subset_tsupport (χ i) hz)).2 rfl
  · intro s hs
    obtain ⟨z,⟨x,hx,rfl⟩,hz⟩ := Metric.mem_thickening_iff.mp (((hχ i).2.2.1 hs).1)
    exact ⟨x,hx,by simpa only [Real.dist_eq] using hz⟩
  · intro C A hA s hs
    exact ((hχ i).2.2.2.2 s (stationaryWeight_support_subset hA hs)).self_of_nhds

lemma circle_dist_le_real (x y : ℝ) :
    dist (x:UnitAddCircle) (y:UnitAddCircle) ≤ |x-y| := by
  rw [dist_eq_norm,← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

lemma integral_carrier_circle (m c : ℤ) (v : ℝ) :
    ((m:ℝ)*((c:ℝ)+v):UnitAddCircle) = ((m:ℝ)*v:UnitAddCircle) := by
  rw [mul_add,AddCircle.coe_add]
  have he : ((m:ℝ)*(c:ℝ):UnitAddCircle) = 0 := by
    rw [← Int.cast_mul]
    exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨m*c,by simp⟩
  rw [he,zero_add]

/-- The temporal displacement uses the SAME old support point as the index
location.  A large jitter changes only the final lower bound on `n`. -/
lemma passage_temporal_drift {s v J η : ℝ} {m c : ℤ} {n : ℕ}
    (hn : 0 < n) (hs : |s-(m:ℝ)*((c:ℝ)+v)| ≤ η) :
    dist ((s+s*J/n:ℝ):UnitAddCircle) ((m:ℝ)*v:UnitAddCircle) ≤
      η+|s| *|J|/n := by
  rw [← integral_carrier_circle m c v]
  apply (circle_dist_le_real _ _).trans
  calc
    |s+s*J/n-(m:ℝ)*((c:ℝ)+v)| = |(s-(m:ℝ)*((c:ℝ)+v))+s*J/n| := by congr 1; ring
    _ ≤ |s-(m:ℝ)*((c:ℝ)+v)|+|s*J/n| := abs_add_le _ _
    _ ≤ η+|s| *|J|/n := by
      rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ)<n by exact_mod_cast hn)]
      exact add_le_add hs le_rfl

lemma passage_index_drift {s v c B D P η : ℝ} {m : ℤ}
    (hc : 0 < c) (hB : 0 < B) (hD : |(m:ℝ)/B| ≤ D) (hP : |v| ≤ P)
    (hs : |s-(m:ℝ)*(c+v)| ≤ η) :
    |s/(c*B)-(m:ℝ)/B| ≤ D*P/c+η/(c*B) := by
  have hBn : B ≠ 0 := ne_of_gt hB
  have hcn : c ≠ 0 := ne_of_gt hc
  have he : s/(c*B)-(m:ℝ)/B = ((m:ℝ)/B)*v/c+(s-(m:ℝ)*(c+v))/(c*B) := by
    field_simp
    ring
  have hPn : 0 ≤ P := (abs_nonneg _).trans hP
  rw [he]
  calc
    _ ≤ |((m:ℝ)/B)*v/c|+|(s-(m:ℝ)*(c+v))/(c*B)| := abs_add_le _ _
    _ = |(m:ℝ)/B| *|v|/c+|s-(m:ℝ)*(c+v)|/(c*B) := by
      simp only [abs_div,abs_mul,abs_of_pos hc,abs_of_pos hB]
    _ ≤ D*P/c+η/(c*B) := add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul hD hP (abs_nonneg _) ((abs_nonneg _).trans hD)) hc.le)
      (div_le_div_of_nonneg_right hs (mul_pos hc hB).le)

lemma passage_retained_size {s v c P η : ℝ} {m : ℤ}
    (hc : 0 ≤ c) (hP : |v| ≤ P) (hs : |s-(m:ℝ)*(c+v)| ≤ η) :
    |s| ≤ |(m:ℝ)| *(c+P)+η := by
  calc
    |s| = |(m:ℝ)*(c+v)+(s-(m:ℝ)*(c+v))| := by congr 1; ring
    _ ≤ |(m:ℝ)*(c+v)|+|s-(m:ℝ)*(c+v)| := abs_add_le _ _
    _ ≤ |(m:ℝ)| *(c+P)+η := by
      apply add_le_add _ hs
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_add_le c v).trans (by rw [abs_of_nonneg hc]; linarith))
        (abs_nonneg _)

end ThreeTorus
end
end

end OAI
end


namespace OAI.ThreeTorus
public def _milestoneProp_2 : Prop := ∀ {s v c P η : ℝ} {m : ℤ}, 0 ≤ c → |v| ≤ P → |s - (m : ℝ) * (c + v)| ≤ η → |s| ≤ |(m : ℝ)| * (c + P) + η
end OAI.ThreeTorus

namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1

def H1 : Prop := OAI.ThreeTorus._milestoneProp_2

def H2 : Prop := OAI.ThreeTorus._milestoneProp_2 → OAI.ThreeTorus._banachTarget

theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1
