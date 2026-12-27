import OMAReductions.R_mo_222316_R1_H2_R1_H1_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The logarithmic Brunn-Minkowski conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/Geometry/LogVolume/BrunnMinkowski.lean, license Apache-2.0.
Statement mo-222316 and reductions R1, R1.H2.R1 credited to their Left to Solve authors.
This closed atomic R1 reduction tree packages `OAI.LogBrunnMinkowski.main` together with the
K_M(u) log-Brunn-Minkowski product-body bridge proving `OMA.R_mo_222316_R1_H2_R1.H1` (n = 2).
-/

noncomputable section
namespace OAI

section
open scoped Real
namespace LocalPeetre
noncomputable section
lemma rpow_compare {a b c r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : a ≤ b*c) (h₂ : b ≤ a*c) : a^r ≤ c^|r| * b^r := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
    calc
      a^r ≤ (b*c)^r := Real.rpow_le_rpow ha.le h₁ hr
      _ = c^r*b^r := by rw [Real.mul_rpow hb.le hc.le]; ring
  · have ht : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hr)
    have hh := Real.rpow_le_rpow hb.le h₂ ht
    rw [Real.mul_rpow ha.le hc.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le] at hh
    rw [abs_of_neg (lt_of_not_ge hr), Real.rpow_neg hc.le]
    have hpa : 0 < a^r := Real.rpow_pos_of_pos ha r
    have hpb : 0 < b^r := Real.rpow_pos_of_pos hb r
    have hpc : 0 < c^r := Real.rpow_pos_of_pos hc r
    rw [Real.rpow_neg hc.le] at hh
    have hprod : a^r*c^r ≤ b^r := by
      exact (inv_le_inv₀ hpb (mul_pos hpa hpc)).mp (by simpa only [mul_inv] using hh)
    rw [mul_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀ hpc).mpr hprod
variable {E : Type*} [SeminormedAddCommGroup E]
public def weight (s : ℝ) (x : E) : ℝ := (1+‖x‖^2)^(s/2)
lemma quadratic_add (x y : E) : 1+‖x+y‖^2 ≤ 2*(1+‖x‖^2)*(1+‖y‖^2) := by
  have ht := norm_add_le x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hxy := norm_nonneg (x+y)
  nlinarith [sq_nonneg (‖x‖-‖y‖), mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]
lemma weight_pos (s : ℝ) (x : E) : 0 < weight s x := by
  apply Real.rpow_pos_of_pos
  positivity
theorem weight_sub (s : ℝ) (x y : E) :
    weight s x ≤ 2^(|s|/2)*weight |s| y*weight s (x-y) := by
  have h₁ : 1+‖x‖^2 ≤ (1+‖x-y‖^2)*(2*(1+‖y‖^2)) := by
    simpa only [sub_add_cancel, mul_assoc, mul_left_comm] using quadratic_add (x-y) y
  have h₂ : 1+‖x-y‖^2 ≤ (1+‖x‖^2)*(2*(1+‖y‖^2)) := by
    simpa only [← sub_eq_add_neg,norm_neg,mul_assoc,mul_left_comm] using quadratic_add x (-y)
  have hh := rpow_compare (r:=s/2) (by positivity) (by positivity) (by positivity) h₁ h₂
  simpa only [weight, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), Real.mul_rpow (by positivity : (0:ℝ) ≤ 2)
    (by positivity : 0 ≤ 1+‖y‖^2)] using hh
end
end LocalPeetre
open MeasureTheory
open scoped Topology
namespace LocalConvolution
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
lemma integral_mul_le_L2 {c d : X → ℝ} (hc : MemLp c 2 μ) (hd : MemLp d 2 μ) :
    (∫ x, c x * d x ∂μ) ≤ ‖hc.toLp c‖ * ‖hd.toLp d‖ := by
  have he : (∫ x, c x * d x ∂μ) = inner ℝ (hc.toLp c) (hd.toLp d) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp, hd.coeFn_toLp] with x hx hy
    simp [hx,hy,mul_comm]
  rw [he]
  exact real_inner_le_norm _ _
lemma integral_sq_eq_norm_sq {d : X → ℝ} (hd : MemLp d 2 μ) :
    (∫ x, d x ^ 2 ∂μ) = ‖hd.toLp d‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hd.coeFn_toLp] with x hx
  simp [hx,pow_two]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem norm_le_convolution_majorant {b c d : E → ℝ}
    (hb : Integrable b) (hc₁ : Integrable c) (hc : MemLp c 2 volume)
    (hd : MemLp d 2 volume) (hdcont : Continuous d)
    (hbn : ∀ x, 0 ≤ b x) (hdn : ∀ x, 0 ≤ d x)
    (hdBound : ∃ D, ∀ x, ‖d x‖ ≤ D)
    (hmajor : ∀ x, d x ≤ ∫ y, b y * c (x-y)) :
    ‖hd.toLp d‖ ≤ (∫ y, b y) * ‖hc.toLp c‖ := by
  obtain ⟨D,hD⟩ := hdBound
  have hh₀ : Integrable (fun p : E × E => b p.2 * c (p.1-p.2))
      (volume.prod volume) := hb.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hc₁
  have hh : Integrable (fun p : E × E => d p.1 * (b p.2*c (p.1-p.2)))
      (volume.prod volume) := hh₀.bdd_mul (hdcont.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hD p.1)
  have hcs (y : E) : (∫ x, c (x-y)*d x) ≤ ‖hc.toLp c‖*‖hd.toLp d‖ := by
    have hp : MeasurePreserving (fun x : E => x-y) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure E) (-y)
    have ht := hc.comp_measurePreserving hp
    have hn : ‖ht.toLp (c ∘ (fun x : E => x-y))‖ = ‖hc.toLp c‖ :=
      Lp.norm_compMeasurePreserving (hc.toLp c) hp
    simpa only [hn,Function.comp_apply] using integral_mul_le_L2 ht hd
  have hnorm : ‖hd.toLp d‖^2 ≤ ((∫ y, b y)*‖hc.toLp c‖)*‖hd.toLp d‖ := by
    calc
      ‖hd.toLp d‖^2 = ∫ x, d x^2 := (integral_sq_eq_norm_sq hd).symm
      _ ≤ ∫ x, ∫ y, d x * (b y*c (x-y)) := by
        apply integral_mono hd.integrable_sq hh.integral_prod_left
        intro x
        change d x^2 ≤ ∫ y, d x*(b y*c (x-y))
        rw [integral_const_mul]
        simpa only [pow_two] using mul_le_mul_of_nonneg_left (hmajor x) (hdn x)
      _ = ∫ y, ∫ x, d x * (b y*c (x-y)) := integral_integral_swap hh
      _ = ∫ y, b y * (∫ x, c (x-y)*d x) := by
        congr 1
        ext y
        rw [← integral_const_mul]
        congr 1
        ext x
        ring
      _ ≤ ∫ y, b y * (‖hc.toLp c‖*‖hd.toLp d‖) := by
        apply integral_mono ?_ (hb.mul_const _)
        · intro y
          exact mul_le_mul_of_nonneg_left (hcs y) (hbn y)
        · convert hh.integral_prod_right using 1
          ext y
          rw [← integral_const_mul]
          congr 1
          ext x
          ring
      _ = ((∫ y, b y)*‖hc.toLp c‖)*‖hd.toLp d‖ := by rw [integral_mul_const]; ring
  by_cases he : ‖hd.toLp d‖ = 0
  · rw [he]
    exact mul_nonneg (integral_nonneg hbn) (norm_nonneg _)
  · have hp : 0 < ‖hd.toLp d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
    nlinarith
end
end LocalConvolution
open MeasureTheory FourierTransform Convolution
open scoped SchwartzMap
namespace LocalFourier
noncomputable section
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
lemma fourierInv_pairing (a : 𝓢(E,ℂ)) (f : 𝓢(E,F)) :
    𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) a f) =
    SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (𝓕⁻ a) (𝓕⁻ f) := by
  simp [SchwartzMap.convolution]
omit [CompleteSpace F] in
lemma fourierInv_apply (f : 𝓢(E,F)) (x : E) : (𝓕⁻ f) x = (𝓕 f) (-x) := rfl
lemma fourier_pairing_apply (a : 𝓢(E,ℂ)) (f : 𝓢(E,F)) (x : E) :
    𝓕 (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) a f) x =
    ∫ y, (𝓕 a) y • (𝓕 f) (x-y) := by
  have he := congrArg (fun (g : 𝓢(E,F)) => g (-x)) (fourierInv_pairing a f)
  rw [fourierInv_apply, neg_neg, SchwartzMap.convolution_apply] at he
  change _ = ∫ y, ((𝓕⁻ a) y) • ((𝓕⁻ f) (-x-y)) at he
  rw [he]
  simp only [fourierInv_apply, neg_sub]
  convert integral_neg_eq_self (fun y : E => (𝓕 a) y • (𝓕 f) (x-y)) volume using 1
  congr 1
  ext y
  congr 1
  congr 1
  abel
end
end LocalFourier
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap Topology
noncomputable section
namespace SobolevModel
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
public abbrev Model (E : Type*) (F : Type*) [NormedAddCommGroup F]
    [MeasureSpace E] : Type _ := Lp F 2 (volume : Measure E)
variable (E F) in
public def embedding (s : ℝ) : Model E F →L[ℂ] 𝓢'(E,F) :=
  besselPotential E F (-s) ∘L Lp.toTemperedDistributionCLM F volume 2
lemma embedding_injective (s : ℝ) : Function.Injective (embedding E F s) := by
  intro f g h
  have hh := congrArg (besselPotential E F s) h
  simp only [embedding, ContinuousLinearMap.comp_apply,
    besselPotential_besselPotential_apply, neg_add_cancel, besselPotential_zero,
    ContinuousLinearMap.id_apply] at hh
  exact LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F:=F) (μ:=volume)) hh
lemma embedding_memSobolev (s : ℝ) (f : Model E F) :
    MemSobolev s 2 (embedding E F s f) := by
  refine ⟨f, ?_⟩
  simp [embedding]
lemma memSobolev_iff_range (s : ℝ) (u : 𝓢'(E,F)) :
    MemSobolev s 2 u ↔ u ∈ Set.range (embedding E F s) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f, ?_⟩
    change besselPotential E F (-s) (f : 𝓢'(E,F)) = u
    rw [← hf, besselPotential_besselPotential_apply]
    simp
  · rintro ⟨f,rfl⟩
    exact embedding_memSobolev s f
variable (E F) in
public def schwartzBessel (s : ℝ) : 𝓢(E,F) →L[ℂ] 𝓢(E,F) :=
  SchwartzMap.fourierMultiplierCLM F
    (fun x => Complex.ofReal ((1+‖x‖^2)^(s/2)))
lemma schwartzBessel_add (s t : ℝ) (f : 𝓢(E,F)) :
    schwartzBessel E F s (schwartzBessel E F t f) = schwartzBessel E F (s+t) f := by
  rw [schwartzBessel, schwartzBessel,
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  congr 2
  ext x
  simp only [Pi.mul_apply, ← Complex.ofReal_mul]
  rw [← Real.rpow_add (by positivity)]
  congr 2
  ring
@[simp] lemma schwartzBessel_zero (f : 𝓢(E,F)) : schwartzBessel E F 0 f = f := by
  simp [schwartzBessel]
lemma schwartzBessel_surjective (s : ℝ) : Function.Surjective (schwartzBessel E F s) := by
  intro f
  exact ⟨schwartzBessel E F (-s) f, by rw [schwartzBessel_add]; simp⟩
variable (E F) in
public def coordinate (s : ℝ) : 𝓢(E,F) →L[ℂ] Model E F :=
  SchwartzMap.toLpCLM ℂ F 2 volume ∘L schwartzBessel E F s
lemma schwartzBessel_distribution (s : ℝ) (f : 𝓢(E,F)) :
    (schwartzBessel E F s f : 𝓢'(E,F)) = besselPotential E F s (f : 𝓢'(E,F)) := by
  exact (TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (by fun_prop) f).symm
@[simp] lemma embedding_coordinate (s : ℝ) (f : 𝓢(E,F)) :
    embedding E F s (coordinate E F s f) = (f : 𝓢'(E,F)) := by
  change besselPotential E F (-s)
    (((schwartzBessel E F s f).toLp 2 volume) : 𝓢'(E,F)) = _
  rw [Lp.toTemperedDistribution_toLp_eq, schwartzBessel_distribution,
    besselPotential_besselPotential_apply]
  simp
lemma denseRange_coordinate (s : ℝ) : DenseRange (coordinate E F s) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  exact hd.comp (schwartzBessel_surjective s).denseRange (SchwartzMap.toLpCLM ℂ F 2 volume).continuous
theorem lift_operator {s t C : ℝ} (hC : 0 ≤ C)
    (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)) (Q : 𝓢(E,F) →L[ℂ] 𝓢(E,F))
    (hcompat : ∀ f : 𝓢(E,F), P (f : 𝓢'(E,F)) = (Q f : 𝓢'(E,F)))
    (hbound : ∀ f, ‖coordinate E F t (Q f)‖ ≤ C * ‖coordinate E F s f‖) :
    ∃ R : Model E F →L[ℂ] Model E F, ‖R‖ ≤ C ∧
      ∀ f, embedding E F t (R f) = P (embedding E F s f) := by
  let e := (coordinate E F s).toLinearMap
  let q := ((coordinate E F t).comp Q).toLinearMap
  have hd : DenseRange e := denseRange_coordinate s
  let R := q.extendOfNorm e
  refine ⟨R, LinearMap.opNorm_extendOfNorm_le hd hC hbound, ?_⟩
  intro f
  refine hd.induction_on f (isClosed_eq ((embedding E F t).continuous.comp R.continuous)
    (P.continuous.comp (embedding E F s).continuous)) ?_
  intro g
  change embedding E F t (q.extendOfNorm e (e g)) = P (embedding E F s (e g))
  rw [LinearMap.extendOfNorm_eq hd ⟨C,hbound⟩]
  change embedding E F t (coordinate E F t (Q g)) =
    P (embedding E F s (coordinate E F s g))
  rw [embedding_coordinate, embedding_coordinate, hcompat]
end SobolevModel
namespace LocalSobolev
section
open MeasureTheory FourierTransform
open scoped SchwartzMap
open LocalPeetre
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma weight_growth (s : ℝ) : (fun x : E => Complex.ofReal (weight s x)).HasTemperateGrowth := by
  unfold weight
  fun_prop
public def weighted (s : ℝ) : 𝓢(E,F) →L[ℂ] 𝓢(E,F) :=
  SchwartzMap.smulLeftCLM F (fun x => Complex.ofReal (weight s x))
omit [CompleteSpace F] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma weighted_apply (s : ℝ) (f : 𝓢(E,F)) (x : E) :
    weighted s f x = (Complex.ofReal (weight s x)) • f x := by
  exact SchwartzMap.smulLeftCLM_apply_apply (weight_growth s) f x
omit [CompleteSpace F] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_weighted (s : ℝ) (f : 𝓢(E,F)) (x : E) :
    ‖weighted s f x‖ = weight s x * ‖f x‖ := by
  rw [weighted_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos s x)]
lemma norm_coordinate (s : ℝ) (f : 𝓢(E,F)) :
    ‖SobolevModel.coordinate E F s f‖ = ‖(weighted s (𝓕 f)).toLp 2‖ := by
  simp only [SobolevModel.coordinate, ContinuousLinearMap.comp_apply,
    SchwartzMap.toLpCLM_apply]
  rw [← SchwartzMap.norm_fourier_toL2_eq (SobolevModel.schwartzBessel E F s f)]
  simp only [SobolevModel.schwartzBessel, SchwartzMap.fourierMultiplierCLM_apply,
    fourier_fourierInv_eq]
  rfl
omit [CompleteSpace F] in
lemma integrable_norm_product (a : 𝓢(E,ℂ)) (f : 𝓢(E,F)) (x : E) :
    Integrable (fun y => ‖a y‖ * ‖f (x-y)‖) := by
  apply a.integrable.norm.mul_bdd
    ((f.continuous.comp (continuous_const.sub continuous_id)).norm.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by simpa using f.norm_le_seminorm ℂ (x-y)
lemma weighted_fourier_majorant (s : ℝ) (a : 𝓢(E,ℂ)) (f : 𝓢(E,F)) (x : E) :
    ‖weighted s (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) a f)) x‖ ≤
      ∫ y, (2^(|s|/2) * ‖weighted |s| (𝓕 a) y‖) * ‖weighted s (𝓕 f) (x-y)‖ := by
  rw [norm_weighted,LocalFourier.fourier_pairing_apply]
  calc
    weight s x * ‖∫ y, (𝓕 a) y • (𝓕 f) (x-y)‖ ≤
        weight s x * (∫ y, ‖(𝓕 a) y‖ * ‖(𝓕 f) (x-y)‖) := by
      apply mul_le_mul_of_nonneg_left _ (weight_pos s x).le
      calc
        _ ≤ ∫ y, ‖(𝓕 a) y • (𝓕 f) (x-y)‖ := norm_integral_le_integral_norm _
        _ = _ := by
          congr 1
          ext y
          exact norm_smul ((𝓕 a) y) ((𝓕 f) (x-y))
    _ = ∫ y, weight s x * (‖(𝓕 a) y‖ * ‖(𝓕 f) (x-y)‖) :=
      (integral_const_mul _ _).symm
    _ ≤ _ := by
      apply integral_mono ((integrable_norm_product (𝓕 a) (𝓕 f) x).const_mul _)
        (by
          convert (integrable_norm_product (weighted |s| (𝓕 a)) (weighted s (𝓕 f)) x).const_mul
            (2^(|s|/2)) using 1
          simp only [mul_assoc])
      intro y
      dsimp only
      rw [norm_weighted,norm_weighted]
      nlinarith [mul_le_mul_of_nonneg_right (weight_sub s x y)
        (mul_nonneg (norm_nonneg ((𝓕 a) y)) (norm_nonneg ((𝓕 f) (x-y))))]
omit [CompleteSpace F] in
lemma toLp_norm_norm (f : 𝓢(E,F)) :
    ‖(f.memLp 2 volume).norm.toLp (fun x => ‖f x‖)‖ = ‖f.toLp 2‖ := by
  rw [Lp.norm_toLp,eLpNorm_norm,SchwartzMap.norm_toLp]
theorem multiplication_bound (s : ℝ) (a : 𝓢(E,ℂ)) (f : 𝓢(E,F)) :
    ‖SobolevModel.coordinate E F s
      (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) a f)‖ ≤
      (2^(|s|/2) * ‖(weighted |s| (𝓕 a)).toLp 1‖) *
        ‖SobolevModel.coordinate E F s f‖ := by
  let d := weighted s (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) a f))
  let c := weighted s (𝓕 f)
  let b := weighted |s| (𝓕 a)
  have hb : Integrable (fun y => 2^(|s|/2) * ‖b y‖) := b.integrable.norm.const_mul _
  have hh := LocalConvolution.norm_le_convolution_majorant hb c.integrable.norm
    (c.memLp 2 volume).norm (d.memLp 2 volume).norm d.continuous.norm
    (fun y => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _))
    (fun y => norm_nonneg (d y))
    ⟨SchwartzMap.seminorm ℂ 0 0 d, fun y => by simpa using d.norm_le_seminorm ℂ y⟩
    (weighted_fourier_majorant s a f)
  rw [toLp_norm_norm,toLp_norm_norm,integral_const_mul,← SchwartzMap.norm_toLp_one] at hh
  simpa only [norm_coordinate,d,c,b] using hh
omit [CompleteSpace F] in
lemma multiplication_distribution (a : 𝓢(E,ℂ)) (f : 𝓢(E,F)) :
    TemperedDistribution.smulLeftCLM F a (f : 𝓢'(E,F)) =
      (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) a f : 𝓢'(E,F)) := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply,
    SchwartzMap.coe_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth,
    SchwartzMap.pairing_apply_apply]
  simpa only [smul_smul, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    smul_comm (a x) (φ x) (f x)
theorem multiplication_lift (s : ℝ) (a : 𝓢(E,ℂ)) :
    ∃ R : SobolevModel.Model E F →L[ℂ] SobolevModel.Model E F,
      ‖R‖ ≤ 2^(|s|/2) * ‖(weighted |s| (𝓕 a)).toLp 1‖ ∧
      ∀ f, SobolevModel.embedding E F s (R f) =
        TemperedDistribution.smulLeftCLM F a (SobolevModel.embedding E F s f) := by
  exact SobolevModel.lift_operator (by positivity)
    (TemperedDistribution.smulLeftCLM F a)
    (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) a)
    (multiplication_distribution a) (multiplication_bound s a)
lemma continuous_multiplier_gauge (s : ℝ) :
    Continuous (fun a : 𝓢(E,ℂ) => 2^(|s|/2) * ‖(weighted |s| (𝓕 a)).toLp 1‖) := by
  exact continuous_const.mul (((SchwartzMap.toLpCLM ℂ ℂ 1 volume).continuous.comp
    ((weighted |s|).continuous.comp (fourierCLM ℂ (𝓢(E,ℂ))).continuous)).norm)
end
open MeasureTheory FourierTransform LocalPeetre
open scoped SchwartzMap
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma weight_add (s t : ℝ) (x : E) : weight (s+t) x = weight s x * weight t x := by
  unfold weight
  rw [show (s+t)/2=s/2+t/2 by ring, Real.rpow_add (by positivity)]
lemma fourier_multiplier_bound {s t C : ℝ} {p : E → ℂ}
    (hp : p.HasTemperateGrowth) (hb : ∀ x, weight (t-s) x * ‖p x‖ ≤ C)
    (f : 𝓢(E,F)) :
    ‖SobolevModel.coordinate E F t (SchwartzMap.fourierMultiplierCLM F p f)‖ ≤
      C * ‖SobolevModel.coordinate E F s f‖ := by
  rw [norm_coordinate, norm_coordinate]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [SchwartzMap.coeFn_toLp (weighted t (𝓕 (SchwartzMap.fourierMultiplierCLM F p f))) (p:=2) (μ:=volume),
    SchwartzMap.coeFn_toLp (weighted s (𝓕 f)) (p:=2) (μ:=volume)] with x hx hy
  rw [hx,hy,norm_weighted,norm_weighted,SchwartzMap.fourierMultiplierCLM_apply,
    fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply hp,norm_smul]
  have ht : weight t x = weight (t-s) x * weight s x := by
    rw [← weight_add]; congr 1; ring
  rw [ht]
  nlinarith [mul_le_mul_of_nonneg_right (hb x)
    (mul_nonneg (weight_pos s x).le (norm_nonneg ((𝓕 f) x)))]
theorem fourier_multiplier_lift {s t C : ℝ} (hC : 0 ≤ C) {p : E → ℂ}
    (hp : p.HasTemperateGrowth) (hb : ∀ x, weight (t-s) x * ‖p x‖ ≤ C) :
    ∃ R : SobolevModel.Model E F →L[ℂ] SobolevModel.Model E F, ‖R‖ ≤ C ∧
      ∀ f, SobolevModel.embedding E F t (R f) =
        TemperedDistribution.fourierMultiplierCLM F p (SobolevModel.embedding E F s f) := by
  exact SobolevModel.lift_operator hC (TemperedDistribution.fourierMultiplierCLM F p)
    (SchwartzMap.fourierMultiplierCLM F p)
    (fun f => TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hp f)
    (fourier_multiplier_bound hp hb)
end LocalSobolev
namespace SobolevModel
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
lemma kernel_eq_zero_of_small (s : ℝ) (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F))
    (R : Model E F →L[ℂ] Model E F) (hR : ‖R‖ < 1)
    (compat : ∀ v, embedding E F s (R v) = P (embedding E F s v))
    {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u) (heq : u-P u=0) : u=0 := by
  obtain ⟨v,rfl⟩ := (memSobolev_iff_range s u).mp hu
  have he : (1-R) v = 0 := by
    apply embedding_injective s
    simp only [map_zero, sub_apply, one_apply_eq_self,
      map_sub,compat,heq]
  have hi : Function.Injective ((1-R) : Model E F →L[ℂ] Model E F) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_one_sub_of_norm_lt_one hR)).1
  have hv : v=0 := hi (by simpa using he)
  simp [hv]
theorem regularity_of_small_perturbation {s t : ℝ} (hst : s ≤ t)
    (P : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F))
    (Rs Rt : Model E F →L[ℂ] Model E F) (hs : ‖Rs‖ < 1) (ht : ‖Rt‖ < 1)
    (cs : ∀ v, embedding E F s (Rs v) = P (embedding E F s v))
    (ct : ∀ v, embedding E F t (Rt v) = P (embedding E F t v))
    {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u) (hPu : MemSobolev t 2 (u-P u)) :
    MemSobolev t 2 u := by
  obtain ⟨w, hw⟩ := (memSobolev_iff_range t (u-P u)).mp hPu
  obtain ⟨v,hv⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp
    (isUnit_one_sub_of_norm_lt_one ht)).2 w
  have he : embedding E F t v - P (embedding E F t v) = u-P u := by
    rw [← ct, ← map_sub]
    exact (congrArg (embedding E F t) hv).trans hw
  have hmem := (embedding_memSobolev t v).mono hst
  have hzero : u-embedding E F t v=0 := by
    apply kernel_eq_zero_of_small s P Rs hs cs (hu.sub hmem)
    rw [map_sub]
    calc
      _ = (u-P u) - (embedding E F t v-P (embedding E F t v)) := by abel
      _ = 0 := sub_eq_zero.mpr he.symm
  rw [sub_eq_zero] at hzero
  rw [hzero]
  exact embedding_memSobolev t v
end SobolevModel
namespace LocalParametrix
open MeasureTheory FourierTransform TemperedDistribution LocalPeetre LocalSobolev
open scoped SchwartzMap BigOperators
variable {E : Type*} {F : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype ι]
public def coefficientGauge (s : ℝ) (a : 𝓢(E,ℂ)) : ℝ :=
  2^(|s|/2) * ‖(weighted |s| (𝓕 a)).toLp 1‖
lemma coefficientGauge_nonneg (s : ℝ) (a : 𝓢(E,ℂ)) : 0 ≤ coefficientGauge s a := by
  unfold coefficientGauge
  positivity
@[simp] lemma coefficientGauge_zero (s : ℝ) : coefficientGauge s (0 : 𝓢(E,ℂ)) = 0 := by
  change 2^(|s|/2) * ‖(SchwartzMap.toLpCLM ℂ ℂ 1 volume) (weighted |s| (𝓕 (0 : 𝓢(E,ℂ))))‖ = 0
  change 2^(|s|/2) * ‖(SchwartzMap.toLpCLM ℂ ℂ 1 volume) (weighted |s| ((fourierCLM ℂ (𝓢(E,ℂ))) 0))‖ = 0
  simp only [map_zero, norm_zero, mul_zero]
lemma continuous_coefficientGauge (s : ℝ) : Continuous (coefficientGauge (E:=E) s) :=
  continuous_multiplier_gauge s
public def perturbation (q : E → ℂ) (p : ι → E → ℂ) (a : ι → 𝓢(E,ℂ)) :
    𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  (TemperedDistribution.fourierMultiplierCLM F q).comp
    (∑ i, (TemperedDistribution.smulLeftCLM F (a i)).comp
      (TemperedDistribution.fourierMultiplierCLM F (p i)))
theorem perturbation_lift (s m Cq : ℝ) (Cp : ι → ℝ) (hCq : 0 ≤ Cq)
    (hCp : ∀ i, 0 ≤ Cp i) {q : E → ℂ} (hq : q.HasTemperateGrowth)
    (hbq : ∀ x, weight m x * ‖q x‖ ≤ Cq)
    {p : ι → E → ℂ} (hp : ∀ i, (p i).HasTemperateGrowth)
    (hbp : ∀ i x, weight (-m) x * ‖p i x‖ ≤ Cp i) (a : ι → 𝓢(E,ℂ)) :
    ∃ R : SobolevModel.Model E F →L[ℂ] SobolevModel.Model E F,
      ‖R‖ ≤ Cq * ∑ i, coefficientGauge (s-m) (a i) * Cp i ∧
      ∀ f, SobolevModel.embedding E F s (R f) =
        perturbation (F:=F) q p a (SobolevModel.embedding E F s f) := by
  obtain ⟨Q,hQ,cQ⟩ := fourier_multiplier_lift (s:=s-m) (t:=s) (F:=F) hCq hq
    (by convert hbq using 1; ring_nf)
  have hD : ∀ i, ∃ D : SobolevModel.Model E F →L[ℂ] SobolevModel.Model E F,
      ‖D‖ ≤ Cp i ∧ ∀ f, SobolevModel.embedding E F (s-m) (D f) =
        TemperedDistribution.fourierMultiplierCLM F (p i) (SobolevModel.embedding E F s f) := by
    intro i
    apply fourier_multiplier_lift (hCp i) (hp i)
    convert hbp i using 1; ring_nf
  choose D hD cD using hD
  have hA : ∀ i, ∃ A : SobolevModel.Model E F →L[ℂ] SobolevModel.Model E F,
      ‖A‖ ≤ coefficientGauge (s-m) (a i) ∧
      ∀ f, SobolevModel.embedding E F (s-m) (A f) =
        TemperedDistribution.smulLeftCLM F (a i) (SobolevModel.embedding E F (s-m) f) :=
    fun i => multiplication_lift (s-m) (a i)
  choose A hA cA using hA
  refine ⟨Q.comp (∑ i, (A i).comp (D i)), ?_, ?_⟩
  · calc
      _ ≤ ‖Q‖ * ‖∑ i, (A i).comp (D i)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Cq * ∑ i, coefficientGauge (s-m) (a i) * Cp i := by
        apply mul_le_mul hQ _ (norm_nonneg _) hCq
        calc
          _ ≤ ∑ i, ‖(A i).comp (D i)‖ := norm_sum_le _ _
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro i hi
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hA i) (hD i) (norm_nonneg _) (coefficientGauge_nonneg _ _))
  · intro f
    simp only [ContinuousLinearMap.comp_apply, cQ, map_sum,
      sum_apply, cA, cD, perturbation]
theorem gain_of_small_principal {s t m Cq : ℝ} (hst : s ≤ t) (Cp : ι → ℝ)
    (hCq : 0 ≤ Cq) (hCp : ∀ i, 0 ≤ Cp i) {q : E → ℂ} (hq : q.HasTemperateGrowth)
    (hbq : ∀ x, weight m x * ‖q x‖ ≤ Cq)
    {p : ι → E → ℂ} (hp : ∀ i, (p i).HasTemperateGrowth)
    (hbp : ∀ i x, weight (-m) x * ‖p i x‖ ≤ Cp i) (a : ι → 𝓢(E,ℂ))
    (hs : Cq * ∑ i, coefficientGauge (s-m) (a i) * Cp i < 1)
    (ht : Cq * ∑ i, coefficientGauge (t-m) (a i) * Cp i < 1)
    {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u)
    (hf : MemSobolev t 2 (u - perturbation (F:=F) q p a u)) : MemSobolev t 2 u := by
  obtain ⟨Rs,hRs,cRs⟩ := perturbation_lift (F:=F) s m Cq Cp hCq hCp hq hbq hp hbp a
  obtain ⟨Rt,hRt,cRt⟩ := perturbation_lift (F:=F) t m Cq Cp hCq hCp hq hbq hp hbp a
  exact SobolevModel.regularity_of_small_perturbation hst _ Rs Rt
    (hRs.trans_lt hs) (hRt.trans_lt ht) cRs cRt hu hf
theorem eventually_small_coefficients {α : Type*} {l : Filter α}
    {a : α → ι → 𝓢(E,ℂ)} (ha : ∀ i, Filter.Tendsto (fun r => a r i) l (nhds 0))
    (s t m Cq : ℝ) (Cp : ι → ℝ) :
    ∀ᶠ r in l,
      Cq * ∑ i, coefficientGauge (s-m) (a r i) * Cp i < 1 ∧
      Cq * ∑ i, coefficientGauge (t-m) (a r i) * Cp i < 1 := by
  have hbound : ∀ z : ℝ, Filter.Tendsto
      (fun r => Cq * ∑ i, coefficientGauge (z-m) (a r i) * Cp i) l (nhds 0) := by
    intro z
    have hi : ∀ i, Filter.Tendsto (fun r => coefficientGauge (z-m) (a r i) * Cp i)
        l (nhds (0:ℝ)) := by
      intro i
      simpa using (((continuous_coefficientGauge (z-m)).continuousAt.tendsto.comp
        (ha i)).mul_const (Cp i))
    simpa using (Filter.Tendsto.const_mul Cq (tendsto_finsetSum Finset.univ (fun i _ => hi i)))
  exact ((hbound s).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).and
    ((hbound t).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
end LocalParametrix
end
open MeasureTheory TemperedDistribution FourierTransform LineDeriv
open scoped SchwartzMap ContDiff
noncomputable section
namespace LocalDifferential
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
public def product (a b : 𝓢(E,ℂ)) : 𝓢(E,ℂ) := SchwartzMap.smulLeftCLM ℂ a b
@[simp] lemma product_apply (a b : 𝓢(E,ℂ)) (x : E) : product a b x = a x * b x := by
  exact SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth b x
lemma schwartz_product_derivative (v : E) (a b : 𝓢(E,ℂ)) :
    ∂_{v} (product a b) = product (∂_{v} a) b + product a (∂_{v} b) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have heq : (product a b : E → ℂ) = (fun y => a y * b y) := funext (product_apply a b)
  rw [heq]
  rw [fderiv_fun_mul a.differentiableAt b.differentiableAt]
  simp [product_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm, add_comm]
lemma product_neg_right (a b : 𝓢(E,ℂ)) : product a (-b) = -(product a b) := by
  ext x; simp
theorem derivative_multiply (v : E) (a : 𝓢(E,ℂ)) (u : 𝓢'(E,F)) :
    ∂_{v} (TemperedDistribution.smulLeftCLM F a u) =
      TemperedDistribution.smulLeftCLM F (∂_{v} a : 𝓢(E,ℂ)) u +
      TemperedDistribution.smulLeftCLM F a (∂_{v} u) := by
  ext φ
  simp only [TemperedDistribution.lineDerivOp_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, add_apply, map_neg]
  change -u (product a (∂_{v} φ)) =
    u (product (∂_{v} a) φ) + -u (∂_{v} (product a φ))
  rw [schwartz_product_derivative, map_add]
  abel
public def derivative : List E → 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)
  | [] => ContinuousLinearMap.id ℂ _
  | v::vs => (lineDerivOpCLM ℂ 𝓢'(E,F) v).comp (derivative vs)
@[simp] theorem derivative_nil (u : 𝓢'(E,F)) : derivative [] u = u := rfl
@[simp] theorem derivative_cons (v : E) (vs : List E) (u : 𝓢'(E,F)) :
    derivative (v::vs) u = ∂_{v} (derivative vs u) := rfl
variable [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
theorem derivative_sobolev {s : ℝ} {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u) (vs : List E) :
    MemSobolev (s-(vs.length:ℝ)) 2 (derivative vs u) := by
  induction vs with
  | nil => simpa using hu
  | cons v vs ih =>
      simpa only [derivative_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        sub_add_eq_sub_sub] using (ih.lineDerivOp (m:=v))
end LocalDifferential
namespace LocalBootstrap
open MeasureTheory TemperedDistribution FourierTransform LineDeriv LocalSobolev LocalDifferential
open scoped SchwartzMap BigOperators
variable {E : Type*} {F : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
theorem multiply_sobolev {s : ℝ} {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u) (a : 𝓢(E,ℂ)) :
    MemSobolev s 2 (TemperedDistribution.smulLeftCLM F a u) := by
  obtain ⟨f,rfl⟩ := (SobolevModel.memSobolev_iff_range s u).mp hu
  obtain ⟨R,_,hR⟩ := multiplication_lift (F:=F) s a
  rw [←hR f]
  exact SobolevModel.embedding_memSobolev s (R f)
theorem commutator_sobolev {s : ℝ} {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u)
    (a : 𝓢(E,ℂ)) (vs : List E) :
    MemSobolev (s-(vs.length:ℝ)+1) 2
      (derivative vs (TemperedDistribution.smulLeftCLM F a u) -
        TemperedDistribution.smulLeftCLM F a (derivative vs u)) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      have heq : derivative (v::vs) (TemperedDistribution.smulLeftCLM F a u) -
          TemperedDistribution.smulLeftCLM F a (derivative (v::vs) u) =
          ∂_{v} (derivative vs (TemperedDistribution.smulLeftCLM F a u) -
            TemperedDistribution.smulLeftCLM F a (derivative vs u)) +
          TemperedDistribution.smulLeftCLM F (∂_{v} a : 𝓢(E,ℂ)) (derivative vs u) := by
        simp only [derivative_cons]
        change _ = (lineDerivOpCLM ℂ 𝓢'(E,F) v) (_ - _) + _
        rw [map_sub]
        change _ = ∂_{v} (derivative vs (TemperedDistribution.smulLeftCLM F a u)) -
          ∂_{v} (TemperedDistribution.smulLeftCLM F a (derivative vs u)) + _
        rw [derivative_multiply]
        abel
      rw [heq]
      have h1 : MemSobolev (s-(vs.length:ℝ)) 2
          (∂_{v} (derivative vs (TemperedDistribution.smulLeftCLM F a u) -
            TemperedDistribution.smulLeftCLM F a (derivative vs u))) := by
        convert ih.lineDerivOp (m:=v) using 1
        ring
      have h2 := multiply_sobolev (derivative_sobolev hu vs) (∂_{v} a)
      convert h1.add h2 using 1
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
lemma sobolev_finset_sum {s : ℝ} (I : Finset ι) (u : ι → 𝓢'(E,F))
    (hu : ∀ i ∈ I, MemSobolev s 2 (u i)) : MemSobolev s 2 (∑ i ∈ I, u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hu i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))
theorem lower_order_sobolev [Fintype ι] {s : ℝ} {m : ℕ} {u : 𝓢'(E,F)}
    (hu : MemSobolev s 2 u) (a : ι → 𝓢(E,ℂ)) (vs : ι → List E)
    (horder : ∀ i, (vs i).length < m) :
    MemSobolev (s-(m:ℝ)+1) 2
      (∑ i, TemperedDistribution.smulLeftCLM F (a i) (derivative (vs i) u)) := by
  apply sobolev_finset_sum
  intro i hi
  apply (multiply_sobolev (derivative_sobolev hu (vs i)) (a i)).mono
  have hh : ((vs i).length:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast horder i
  linarith
theorem gain_from_frozen_equation [Fintype ι] {s m Cq : ℝ}
    (Cp : ι → ℝ) (hCq : 0 ≤ Cq) (hCp : ∀ i, 0 ≤ Cp i)
    {q p₀ : E → ℂ} (hq : q.HasTemperateGrowth) (hp₀ : p₀.HasTemperateGrowth)
    (hinv : ∀ x, p₀ x * q x = 1)
    (hbq : ∀ x, LocalPeetre.weight m x * ‖q x‖ ≤ Cq)
    {p : ι → E → ℂ} (hp : ∀ i, (p i).HasTemperateGrowth)
    (hbp : ∀ i x, LocalPeetre.weight (-m) x * ‖p i x‖ ≤ Cp i)
    (a : ι → 𝓢(E,ℂ))
    (hs : Cq * ∑ i, LocalParametrix.coefficientGauge (s-m) (a i) * Cp i < 1)
    (ht : Cq * ∑ i, LocalParametrix.coefficientGauge (s+1-m) (a i) * Cp i < 1)
    {u f : 𝓢'(E,F)} (hu : MemSobolev s 2 u) (hf : MemSobolev (s-m+1) 2 f)
    (heq : TemperedDistribution.fourierMultiplierCLM F p₀ u -
      ∑ i, TemperedDistribution.smulLeftCLM F (a i)
        (TemperedDistribution.fourierMultiplierCLM F (p i) u) = f) :
    MemSobolev (s+1) 2 u := by
  apply LocalParametrix.gain_of_small_principal (by linarith) Cp hCq hCp hq hbq hp hbp a hs ht hu
  obtain ⟨Q,_,hQ⟩ := fourier_multiplier_lift (s:=s-m+1) (t:=s+1) (F:=F) hCq hq
    (by convert hbq using 1; ring_nf)
  obtain ⟨v,hv⟩ := (SobolevModel.memSobolev_iff_range (s-m+1) f).mp hf
  have hreg : MemSobolev (s+1) 2 (TemperedDistribution.fourierMultiplierCLM F q f) := by
    rw [←hv, ←hQ]
    exact SobolevModel.embedding_memSobolev (s+1) (Q v)
  have he := congrArg (TemperedDistribution.fourierMultiplierCLM F q) heq
  rw [map_sub, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hp₀ hq] at he
  have hpq : p₀*q = 1 := by ext x; exact hinv x
  rw [hpq] at he
  have hone : TemperedDistribution.fourierMultiplierCLM F (1 : E → ℂ) u = u := by
    change TemperedDistribution.fourierMultiplierCLM F (fun _ => 1) u = u
    simp
  rw [hone] at he
  have he' : u - LocalParametrix.perturbation (F:=F) q p a u =
      TemperedDistribution.fourierMultiplierCLM F q f := by
    simpa only [LocalParametrix.perturbation, ContinuousLinearMap.comp_apply, sum_apply] using he
  rw [he']
  exact hreg
end LocalBootstrap
namespace LocalDifferential
open MeasureTheory FourierTransform TemperedDistribution LineDeriv
open scoped SchwartzMap Real
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
public def symbol : List E → E → ℂ
  | [] => fun _ => 1
  | v::vs => fun x => symbol vs x * ((2 * Real.pi * Complex.I) * Complex.ofReal (inner ℝ x v))
public def symbolConstant : List E → ℝ
  | [] => 1
  | v::vs => symbolConstant vs * (‖(2 * Real.pi * Complex.I : ℂ)‖ * ‖v‖)
omit [InnerProductSpace ℝ E] in
lemma symbolConstant_nonneg (vs : List E) : 0 ≤ symbolConstant vs := by
  induction vs with
  | nil => norm_num [symbolConstant]
  | cons v vs ih => exact mul_nonneg ih (by positivity)
lemma symbol_growth (vs : List E) : (symbol vs).HasTemperateGrowth := by
  induction vs with
  | nil => exact Function.HasTemperateGrowth.const _
  | cons v vs ih =>
    exact ih.mul (by fun_prop)
omit [InnerProductSpace ℝ E] in
lemma norm_le_weight_one (x : E) : ‖x‖ ≤ (1+‖x‖^2)^((1:ℝ)/2) := by
  rw [←Real.sqrt_eq_rpow]
  apply (Real.le_sqrt (norm_nonneg x) (by positivity)).mpr
  nlinarith
lemma symbol_bound (vs : List E) (x : E) :
    ‖symbol vs x‖ ≤ symbolConstant vs * (1+‖x‖^2)^((vs.length:ℝ)/2) := by
  induction vs with
  | nil => simp [symbol, symbolConstant]
  | cons v vs ih =>
    have h1 : ‖Complex.ofReal (inner ℝ x v)‖ ≤ (1+‖x‖^2)^((1:ℝ)/2) * ‖v‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right (norm_le_weight_one x) (norm_nonneg v))
    calc
      ‖symbol (v::vs) x‖ = ‖symbol vs x‖ * (‖(2 * Real.pi * Complex.I : ℂ)‖ * ‖Complex.ofReal (inner ℝ x v)‖) := by simp only [symbol, norm_mul]
      _ ≤ (symbolConstant vs * (1+‖x‖^2)^((vs.length:ℝ)/2)) *
        (‖(2 * Real.pi * Complex.I : ℂ)‖ * ((1+‖x‖^2)^((1:ℝ)/2) * ‖v‖)) := by
          gcongr
          exact mul_nonneg (symbolConstant_nonneg vs) (by positivity)
      _ = symbolConstant (v::vs) * (1+‖x‖^2)^(((v::vs).length:ℝ)/2) := by
        simp only [symbolConstant, List.length_cons, Nat.cast_add, Nat.cast_one, add_div,
          Real.rpow_add (by positivity : 0 < 1+‖x‖^2)]
        ring
lemma weighted_symbol_bound (vs : List E) (x : E) :
    (1+‖x‖^2)^(-(vs.length:ℝ)/2) * ‖symbol vs x‖ ≤ symbolConstant vs := by
  calc
    _ ≤ (1+‖x‖^2)^(-(vs.length:ℝ)/2) *
      (symbolConstant vs * (1+‖x‖^2)^((vs.length:ℝ)/2)) :=
        mul_le_mul_of_nonneg_left (symbol_bound vs x) (by positivity)
    _ = symbolConstant vs := by
      rw [neg_div, Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖^2)]
      field_simp
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma derivative_fourier (vs : List E) (u : 𝓢'(E,F)) :
    derivative vs u = fourierMultiplierCLM F (symbol vs) u := by
  induction vs with
  | nil => simp [symbol]
  | cons v vs ih =>
    rw [derivative_cons, ih, lineDeriv_eq_fourierMultiplierCLM]
    rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (symbol_growth vs) (by fun_prop)]
    rw [←smul_apply, ←fourierMultiplierCLM_smul ((symbol_growth vs).mul (by fun_prop))]
    congr 2
    ext x
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, symbol]
    ring
end LocalDifferential
namespace LocalSupport
open MeasureTheory TemperedDistribution LineDeriv Filter
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
public def SupportedIn (u : 𝓢'(E,F)) (K : Set E) : Prop :=
  ∀ φ : 𝓢(E,ℂ), (∀ x ∈ K, (φ : E → ℂ) =ᶠ[𝓝 x] 0) → u φ = 0
lemma supported_multiply (χ : 𝓢(E,ℂ)) (u : 𝓢'(E,F)) :
    SupportedIn (smulLeftCLM F χ u) (tsupport χ) := by
  intro φ hφ
  rw [smulLeftCLM_apply_apply]
  have hz : SchwartzMap.smulLeftCLM ℂ χ φ = 0 := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth]
    by_cases hx : χ x = 0
    · simp [hx]
    · have hpx := (hφ x (subset_tsupport χ (Function.mem_support.mpr hx))).self_of_nhds
      simp [hpx]
  rw [hz, map_zero]
lemma SupportedIn.lineDeriv {u : 𝓢'(E,F)} {K : Set E} (hu : SupportedIn u K) (v : E) :
    SupportedIn (∂_{v} u) K := by
  intro φ hφ
  rw [TemperedDistribution.lineDerivOp_apply_apply]
  rw [map_neg, hu (∂_{v} φ) ?_, neg_zero]
  intro x hx
  have he := (hφ x hx).fderiv (𝕜:=ℝ)
  filter_upwards [he] with y hy
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_zero, Pi.zero_apply, zero_apply]
    using congrArg (fun A : E →L[ℝ] ℂ => A v) hy
lemma SupportedIn.derivative {u : 𝓢'(E,F)} {K : Set E} (hu : SupportedIn u K) (vs : List E) :
    SupportedIn (LocalDifferential.derivative vs u) K := by
  induction vs with
  | nil => exact hu
  | cons v vs ih => exact ih.lineDeriv v
lemma SupportedIn.multiply_congr {u : 𝓢'(E,F)} {K : Set E} (hu : SupportedIn u K)
    {a b : E → ℂ} (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (hab : ∀ x ∈ K, a =ᶠ[𝓝 x] b) : smulLeftCLM F a u = smulLeftCLM F b u := by
  ext φ
  change u (SchwartzMap.smulLeftCLM ℂ a φ) = u (SchwartzMap.smulLeftCLM ℂ b φ)
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply hu
  intro x hx
  filter_upwards [hab x hx] with y hy
  simp only [sub_apply, SchwartzMap.smulLeftCLM_apply_apply ha,
    SchwartzMap.smulLeftCLM_apply_apply hb, hy, sub_self, Pi.zero_apply]
lemma SupportedIn.cutoff_identity {u : 𝓢'(E,F)} {K : Set E} (hu : SupportedIn u K)
    (η : 𝓢(E,ℂ)) (hη : ∀ x ∈ K, (η : E → ℂ) =ᶠ[𝓝 x] 1) :
    smulLeftCLM F η u = u := by
  have he := hu.multiply_congr η.hasTemperateGrowth (Function.HasTemperateGrowth.const (1:ℂ)) hη
  simpa using he
end LocalSupport
namespace LocalOperator
open MeasureTheory TemperedDistribution FourierTransform LocalDifferential LocalBootstrap LocalSupport
open scoped SchwartzMap BigOperators
variable {E : Type*} {F : Type*} {ι : Type*} {κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
public def operator (a : ι → 𝓢(E,ℂ)) (vs : ι → List E) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  ∑ i, (smulLeftCLM F (a i)).comp (derivative (vs i))
lemma operator_apply (a : ι → 𝓢(E,ℂ)) (vs : ι → List E) (u : 𝓢'(E,F)) :
    operator a vs u = ∑ i, smulLeftCLM F (a i) (derivative (vs i) u) := by
  simp only [operator, sum_apply, ContinuousLinearMap.comp_apply]
lemma multiply_comm (a b : 𝓢(E,ℂ)) (u : 𝓢'(E,F)) :
    smulLeftCLM F a (smulLeftCLM F b u) = smulLeftCLM F b (smulLeftCLM F a u) := by
  rw [smulLeftCLM_smulLeftCLM_apply b.hasTemperateGrowth a.hasTemperateGrowth,
    smulLeftCLM_smulLeftCLM_apply a.hasTemperateGrowth b.hasTemperateGrowth, mul_comm]
lemma operator_cutoff (a : ι → 𝓢(E,ℂ)) (vs : ι → List E) (χ : 𝓢(E,ℂ)) (u : 𝓢'(E,F)) :
    operator a vs (smulLeftCLM F χ u) =
      smulLeftCLM F χ (operator a vs u) +
        ∑ i, smulLeftCLM F (a i) (derivative (vs i) (smulLeftCLM F χ u) -
          smulLeftCLM F χ (derivative (vs i) u)) := by
  simp only [operator_apply, map_sum, map_sub]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [multiply_comm χ (a i)]
  abel
public def perturbCoefficient (c : ι → ℂ) (η : 𝓢(E,ℂ)) (a : ι → 𝓢(E,ℂ)) (i : ι) : 𝓢(E,ℂ) :=
  c i • η - a i
omit [Fintype ι] in
lemma perturb_on_cutoff (c : ι → ℂ) (η χ : 𝓢(E,ℂ)) (a : ι → 𝓢(E,ℂ))
    (hη : ∀ x ∈ tsupport χ, (η : E → ℂ) =ᶠ[nhds x] 1)
    (vs : ι → List E) (u : 𝓢'(E,F)) (i : ι) :
    smulLeftCLM F (perturbCoefficient c η a i) (derivative (vs i) (smulLeftCLM F χ u)) =
      c i • derivative (vs i) (smulLeftCLM F χ u) -
        smulLeftCLM F (a i) (derivative (vs i) (smulLeftCLM F χ u)) := by
  have hcut := ((supported_multiply χ u).derivative (vs i)).cutoff_identity η hη
  change smulLeftCLM F (c i • (η : E → ℂ) - (a i : E → ℂ)) _ = _
  have hg : (c i • (η : E → ℂ)).HasTemperateGrowth := by
    simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
      (Function.HasTemperateGrowth.const (c i)).smul η.hasTemperateGrowth
  rw [smulLeftCLM_sub hg (a i).hasTemperateGrowth,
    sub_apply, smulLeftCLM_smul η.hasTemperateGrowth, smul_apply, hcut]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def frozenSymbol (c : ι → ℂ) (vs : ι → List E) : E → ℂ :=
  (fun _ => 1) + (fun x => ∑ i, (c i • symbol (vs i)) x)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma frozenSymbol_growth (c : ι → ℂ) (vs : ι → List E) :
    (frozenSymbol c vs).HasTemperateGrowth := by
  apply (Function.HasTemperateGrowth.const (1:ℂ)).add
  apply Function.HasTemperateGrowth.sum
  intro i hi
  simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
    (Function.HasTemperateGrowth.const (c i)).smul (symbol_growth (vs i))
lemma fourier_add {a b : E → ℂ} (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth)
    (u : 𝓢'(E,F)) : fourierMultiplierCLM F (a+b) u =
      fourierMultiplierCLM F a u + fourierMultiplierCLM F b u := by
  simp only [fourierMultiplierCLM_apply, smulLeftCLM_add ha hb, add_apply, fourierInv_add]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sumSymbol_growth (c : ι → ℂ) (vs : ι → List E) :
    (fun x => ∑ i, (c i • symbol (vs i)) x).HasTemperateGrowth := by
  apply Function.HasTemperateGrowth.sum
  intro i hi
  simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
    (Function.HasTemperateGrowth.const (c i)).smul (symbol_growth (vs i))
lemma sumSymbol_operator (c : ι → ℂ) (vs : ι → List E) (u : 𝓢'(E,F)) :
    fourierMultiplierCLM F (fun x => ∑ i, (c i • symbol (vs i)) x) u =
      ∑ i, c i • derivative (vs i) u := by
  have hg : ∀ i ∈ (Finset.univ : Finset ι), (c i • symbol (vs i)).HasTemperateGrowth := by
    intro i hi
    simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
      (Function.HasTemperateGrowth.const (c i)).smul (symbol_growth (vs i))
  rw [fourierMultiplierCLM_sum F hg, sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [fourierMultiplierCLM_smul (symbol_growth (vs i)), smul_apply, ←derivative_fourier]
lemma frozenSymbol_operator (c : ι → ℂ) (vs : ι → List E) (u : 𝓢'(E,F)) :
    fourierMultiplierCLM F (frozenSymbol c vs) u = u + ∑ i, c i • derivative (vs i) u := by
  rw [frozenSymbol, fourier_add (Function.HasTemperateGrowth.const (1:ℂ)) (sumSymbol_growth c vs),
    sumSymbol_operator]
  congr 1
  simp only [fourierMultiplierCLM_const, ContinuousLinearMap.id_apply, one_smul]
lemma frozen_equation (c : ι → ℂ) (η χ : 𝓢(E,ℂ)) (a : ι → 𝓢(E,ℂ))
    (hη : ∀ x ∈ tsupport χ, (η : E → ℂ) =ᶠ[nhds x] 1)
    (vs : ι → List E) (u : 𝓢'(E,F)) :
    fourierMultiplierCLM F (frozenSymbol c vs) (smulLeftCLM F χ u) -
      ∑ i, smulLeftCLM F (perturbCoefficient c η a i)
        (fourierMultiplierCLM F (symbol (vs i)) (smulLeftCLM F χ u)) =
      smulLeftCLM F χ u + operator a vs (smulLeftCLM F χ u) := by
  simp only [frozenSymbol_operator, ←derivative_fourier,
    perturb_on_cutoff c η χ a hη vs u, operator_apply, Finset.sum_sub_distrib]
  abel
variable [CompleteSpace F] [Fintype κ]
theorem gain_for_localized_operator {s Cq : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (c : ι → ℂ) (η χ : 𝓢(E,ℂ)) (a : ι → 𝓢(E,ℂ)) (b : κ → 𝓢(E,ℂ))
    (vs : ι → List E) (ws : κ → List E) (hvs : ∀ i, (vs i).length = m)
    (hws : ∀ i, (ws i).length < m)
    (hη : ∀ x ∈ tsupport χ, (η : E → ℂ) =ᶠ[nhds x] 1)
    {q : E → ℂ} (hq : q.HasTemperateGrowth) (hCq : 0 ≤ Cq)
    (hinv : ∀ x, frozenSymbol c vs x * q x = 1)
    (hbq : ∀ x, LocalPeetre.weight (m:ℝ) x * ‖q x‖ ≤ Cq)
    (hs : Cq * ∑ i, LocalParametrix.coefficientGauge (s-(m:ℝ))
      (perturbCoefficient c η a i) * symbolConstant (vs i) < 1)
    (ht : Cq * ∑ i, LocalParametrix.coefficientGauge (s+1-(m:ℝ))
      (perturbCoefficient c η a i) * symbolConstant (vs i) < 1)
    {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u)
    (hP : smulLeftCLM F χ (operator a vs u + operator b ws u) = 0) :
    MemSobolev (s+1) 2 (smulLeftCLM F χ u) := by
  have hv := multiply_sobolev hu χ
  have hlow : MemSobolev (s-(m:ℝ)+1) 2 (smulLeftCLM F χ (operator b ws u)) := by
    apply multiply_sobolev
    simpa only [operator_apply] using lower_order_sobolev hu b ws hws
  have hcomm : MemSobolev (s-(m:ℝ)+1) 2
      (∑ i, smulLeftCLM F (a i) (derivative (vs i) (smulLeftCLM F χ u) -
        smulLeftCLM F χ (derivative (vs i) u))) := by
    apply sobolev_finset_sum
    intro i hi
    have hh := multiply_sobolev (commutator_sobolev hu χ (vs i)) (a i)
    simpa only [hvs i] using hh
  have hcut : smulLeftCLM F χ (operator a vs u) = - smulLeftCLM F χ (operator b ws u) := by
    rw [map_add] at hP
    exact eq_neg_of_add_eq_zero_left hP
  have hf : MemSobolev (s-(m:ℝ)+1) 2
      (smulLeftCLM F χ u + operator a vs (smulLeftCLM F χ u)) := by
    rw [operator_cutoff, hcut]
    apply (hv.mono ?_).add (hlow.neg.add hcomm)
    have hh : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  apply gain_from_frozen_equation (fun i => symbolConstant (vs i)) hCq
    (fun i => symbolConstant_nonneg (vs i)) hq (frozenSymbol_growth c vs) hinv hbq
    (fun i => symbol_growth (vs i)) ?_ (perturbCoefficient c η a) hs ht hv hf
    (frozen_equation c η χ a hη vs u)
  intro i x
  simpa only [LocalPeetre.weight, hvs i] using weighted_symbol_bound (vs i) x
end LocalOperator
end
open Filter Function
open scoped SchwartzMap Topology ContDiff
noncomputable section
namespace LocalSchwartz
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma contDiff_partial_iterated (g : ℝ → E → F)
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ n (g p.1) p.2) := by
  induction n with
  | zero =>
      simpa +unfoldPartialApp only [iteratedFDeriv_zero_eq_comp,Function.comp_def, Function.uncurry_def, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
        ((continuousMultilinearCurryFin0 ℝ E F).symm : F →L[ℝ] E [×0]→L[ℝ] F).contDiff.comp hg
  | succ n ih =>
      have hpar : ContDiff ℝ ∞ (fun q : (ℝ × E) × E =>
          iteratedFDeriv ℝ n (g q.1.1) q.2) :=
        ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
      have hd := ContDiff.fderiv (f:=fun p : ℝ × E => iteratedFDeriv ℝ n (g p.1))
        (g:=fun p : ℝ × E => p.2) hpar (contDiff_snd (n:=∞)) (by simp)
      simpa +unfoldPartialApp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_def, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm :
          (E →L[ℝ] E [×n]→L[ℝ] F) →L[ℝ] E [×(n+1)]→L[ℝ] F).contDiff.comp hd
lemma tendsto_zero_of_compact_support {a : ℝ → 𝓢(E,F)} {K : Set E}
    (hK : IsCompact K) (hsupp : ∀ r, tsupport (a r) ⊆ K) (ha0 : a 0 = 0)
    (hder : ∀ n, Continuous (fun p : ℝ × E => iteratedFDeriv ℝ n (a p.1) p.2)) :
    Tendsto a (𝓝 0) (𝓝 0) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  have hc : Continuous (fun p : ℝ × E => ‖p.2‖^k * ‖iteratedFDeriv ℝ n (a p.1) p.2‖) :=
    (continuous_snd.norm.pow k).mul (hder n).norm
  have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ K,
      ‖x‖^k * ‖iteratedFDeriv ℝ n (a r) x‖ < ε/2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hh : ‖x‖^k * ‖iteratedFDeriv ℝ n (a 0) x‖ < ε/2 := by
      simp [ha0, half_pos hε]
    exact hc.continuousAt.eventually (gt_mem_nhds hh)
  filter_upwards [he] with r hr
  simp only [sub_zero, SchwartzMap.schwartzSeminormFamily_apply]
  apply lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (a r) (le_of_lt (half_pos hε)) ?_)
    (half_lt_self hε)
  intro x
  by_cases hx : x ∈ K
  · exact (hr x hx).le
  · have hz : iteratedFDeriv ℝ n (a r) x = 0 := by
      apply Function.notMem_support.mp
      intro hc
      exact hx (hsupp r (support_iteratedFDeriv_subset n hc))
    simp [hz, (half_pos hε).le]
variable [NormedSpace ℂ F]
public def frozenDifference (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ)
    (v : E → ℂ) (hv : ContDiff ℝ ∞ v) (x₀ : E) (r : ℝ) : 𝓢(E,ℂ) :=
  (hχ.mul_right (f':=fun x => v (x₀+r • x)-v x₀)).toSchwartzMap
    (χ.smooth'.mul ((hv.comp (contDiff_const.add (contDiff_id.const_smul r))).sub contDiff_const))
theorem frozenDifference_tendsto (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ)
    (v : E → ℂ) (hv : ContDiff ℝ ∞ v) (x₀ : E) :
    Tendsto (frozenDifference χ hχ v hv x₀) (𝓝 0) (𝓝 0) := by
  apply tendsto_zero_of_compact_support hχ
  · intro r
    exact tsupport_mul_subset_left
  · ext x
    simp [frozenDifference]
  · intro n
    apply (contDiff_partial_iterated (fun r x => χ x * (v (x₀+r • x)-v x₀)) ?_ n).continuous
    exact (χ.smooth'.comp contDiff_snd).mul
      ((hv.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))).sub contDiff_const)
end LocalSchwartz
namespace LocalOperator
open MeasureTheory TemperedDistribution Filter LocalDifferential LocalSchwartz
open scoped SchwartzMap Topology ContDiff
variable {E : Type*} {F : Type*} {ι : Type*} {κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [Fintype κ]
public def frozenCoefficient (η : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (a : E → ℂ) (ha : ContDiff ℝ ∞ a) (x₀ : E) (r : ℝ) : 𝓢(E,ℂ) :=
  a x₀ • η + frozenDifference η hη a ha x₀ r
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma frozenCoefficient_apply (η : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (a : E → ℂ) (ha : ContDiff ℝ ∞ a) (x₀ : E) (r : ℝ) (x : E) :
    frozenCoefficient η hη a ha x₀ r x = η x * a (x₀+r • x) := by
  change a x₀ * η x + η x * (a (x₀+r • x)-a x₀) = _
  ring
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
lemma perturb_frozen_tendsto (η : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (a : ι → E → ℂ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (x₀ : E) (i : ι) :
    Tendsto (fun r => perturbCoefficient (fun j => a j x₀) η
      (fun j => frozenCoefficient η hη (a j) (ha j) x₀ r) i) (𝓝 0) (𝓝 0) := by
  have he : (fun r => perturbCoefficient (fun j => a j x₀) η
      (fun j => frozenCoefficient η hη (a j) (ha j) x₀ r) i) =
      fun r => -frozenDifference η hη (a i) (ha i) x₀ r := by
    funext r
    simp [perturbCoefficient, frozenCoefficient]
  rw [he]
  simpa using (frozenDifference_tendsto η hη (a i) (ha i) x₀).neg
theorem frozen_coefficients_eventually_small (η : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (a : ι → E → ℂ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (x₀ : E)
    (s t m Cq : ℝ) (vs : ι → List E) :
    ∀ᶠ r in 𝓝 (0:ℝ),
      Cq * ∑ i, LocalParametrix.coefficientGauge (s-m)
        (perturbCoefficient (fun j => a j x₀) η
          (fun j => frozenCoefficient η hη (a j) (ha j) x₀ r) i) * symbolConstant (vs i) < 1 ∧
      Cq * ∑ i, LocalParametrix.coefficientGauge (t-m)
        (perturbCoefficient (fun j => a j x₀) η
          (fun j => frozenCoefficient η hη (a j) (ha j) x₀ r) i) * symbolConstant (vs i) < 1 := by
  exact LocalParametrix.eventually_small_coefficients (perturb_frozen_tendsto η hη a ha x₀)
    s t m Cq (fun i => symbolConstant (vs i))
theorem eventually_gain_rescaled {s Cq : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (η χ : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (a : ι → E → ℂ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (x₀ : E)
    (vs : ι → List E) (ws : κ → List E)
    (hvs : ∀ i, (vs i).length = m) (hws : ∀ i, (ws i).length < m)
    (hcov : ∀ x ∈ tsupport χ, (η : E → ℂ) =ᶠ[nhds x] 1)
    {q : E → ℂ} (hq : q.HasTemperateGrowth) (hCq : 0 ≤ Cq)
    (hinv : ∀ x, frozenSymbol (fun i => a i x₀) vs x * q x = 1)
    (hbq : ∀ x, LocalPeetre.weight (m:ℝ) x * ‖q x‖ ≤ Cq) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ (b : κ → 𝓢(E,ℂ)) (u : 𝓢'(E,F)), MemSobolev s 2 u →
      smulLeftCLM F χ (operator (fun i => frozenCoefficient η hη (a i) (ha i) x₀ r) vs u +
        operator b ws u) = 0 → MemSobolev (s+1) 2 (smulLeftCLM F χ u) := by
  filter_upwards [frozen_coefficients_eventually_small η hη a ha x₀ s (s+1) m Cq vs] with r hr
  intro b u hu hP
  exact gain_for_localized_operator hm (fun i => a i x₀) η χ _ b vs ws hvs hws hcov
    hq hCq hinv hbq hr.1 hr.2 hu hP
end LocalOperator
namespace AffineDistribution
section
open MeasureTheory FourierTransform TemperedDistribution LineDeriv
open scoped SchwartzMap Real Topology ENNReal
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
public def homothety (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
@[simp] lemma homothety_apply (r : ℝ) (hr : r ≠ 0) (x : E) :
    homothety (E:=E) r hr x = r • x := rfl
public def translate (a : E) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  PointwiseConvergenceCLM.precomp F (SchwartzMap.compSubConstCLM ℂ a)
@[simp] lemma translate_apply (a : E) (u : 𝓢'(E,F)) (φ : 𝓢(E,ℂ)) :
    translate a u φ = u (SchwartzMap.compSubConstCLM ℂ a φ) := rfl
public def jac (r : ℝ) : ℝ := |(r ^ Module.finrank ℝ E)⁻¹|
public def dilate (r : ℝ) (hr : r ≠ 0) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  (Complex.ofReal (jac (E:=E) r)) •
    PointwiseConvergenceCLM.precomp F
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (homothety (E:=E) r hr).symm)
@[simp] lemma dilate_apply (r : ℝ) (hr : r ≠ 0) (u : 𝓢'(E,F)) (φ : 𝓢(E,ℂ)) :
    dilate r hr u φ = (Complex.ofReal (jac (E:=E) r)) •
      u (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (homothety (E:=E) r hr).symm φ) := rfl
@[simp] lemma homothety_symm_apply (r : ℝ) (hr : r ≠ 0) (x : E) :
    (homothety (E:=E) r hr).symm x = r⁻¹ • x := rfl
lemma dilate_lineDeriv (r : ℝ) (hr : r ≠ 0) (v : E) (u : 𝓢'(E,F)) :
    ∂_{v} (dilate r hr u) = dilate r hr (∂_{r • v} u) := by
  ext φ
  simp only [TemperedDistribution.lineDerivOp_apply_apply, dilate_apply]
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  simp [homothety_symm_apply, smul_smul, hr]
lemma dilate_multiply (r : ℝ) (hr : r ≠ 0) (a : E → ℂ)
    (ha : a.HasTemperateGrowth) (u : 𝓢'(E,F)) :
    dilate r hr (TemperedDistribution.smulLeftCLM F a u) =
      TemperedDistribution.smulLeftCLM F (fun x => a (r • x)) (dilate r hr u) := by
  have ha' : (fun x : E => a (r • x)).HasTemperateGrowth := by fun_prop
  ext φ
  simp only [dilate_apply, TemperedDistribution.smulLeftCLM_apply_apply]
  congr 2
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply ha, SchwartzMap.smulLeftCLM_apply_apply ha',
    homothety_symm_apply, smul_smul, hr]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
omit [InnerProductSpace ℂ F] [CompleteSpace F] in
lemma memLp_dilate {p : ℝ≥0∞} {f : E → F} (hf : MemLp f p volume)
    (r : ℝ) (hr : r ≠ 0) : MemLp (fun x => f (r • x)) p volume := by
  have hh := hf.smul_measure (ENNReal.ofReal_ne_top (r:=jac (E:=E) r))
  change MemLp f p (ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • volume) at hh
  rw [←Measure.map_addHaar_smul (E:=E) volume hr] at hh
  exact hh.comp_of_map (by fun_prop)
lemma dilate_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F p (volume : Measure E))
    (r : ℝ) (hr : r ≠ 0) :
    dilate r hr (f : 𝓢'(E,F)) =
      ((memLp_dilate (Lp.memLp f) r hr).toLp (fun x => f (r • x)) : 𝓢'(E,F)) := by
  ext φ
  simp only [dilate_apply, Lp.toTemperedDistribution_apply]
  have hrep : (∫ x, φ x • (((memLp_dilate (Lp.memLp f) r hr).toLp
      (fun y => f (r • y))) : E → F) x) = ∫ x, φ x • f (r • x) := by
    apply integral_congr_ae
    filter_upwards [(memLp_dilate (Lp.memLp f) r hr).coeFn_toLp] with x hx
    rw [hx]
  rw [hrep]
  have he := Measure.integral_comp_smul volume
    (fun x : E => φ (r⁻¹ • x) • f x) r
  simp only [inv_smul_smul₀ hr] at he
  simpa only [jac, Complex.coe_smul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, homothety_symm_apply] using he.symm
omit [CompleteSpace F] in
lemma fourier_comp_dilate (f : E → F) (r : ℝ) (hr : r ≠ 0) (ξ : E) :
    𝓕 (fun x => f (r • x)) ξ = jac (E:=E) r • (𝓕 f) (r⁻¹ • ξ) := by
  have he := Measure.integral_comp_smul volume
    (fun x : E => Real.fourierChar (-inner ℝ x (r⁻¹ • ξ)) • f x) r
  simpa only [Real.fourier_eq, jac, inner_smul_left, inner_smul_right,
    conj_trivial, inv_mul_cancel_left₀ hr] using he
lemma fourier_schwartz_dilate (φ : 𝓢(E,ℂ)) (r : ℝ) (hr : r ≠ 0) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (homothety (E:=E) r hr) φ) =
      (Complex.ofReal (jac (E:=E) r)) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (homothety (E:=E) r hr).symm (𝓕 φ) := by
  ext ξ
  change 𝓕 (fun x => φ (r • x)) ξ = (Complex.ofReal (jac (E:=E) r)) •
    (𝓕 (φ : E → ℂ)) (r⁻¹ • ξ)
  simpa only [Complex.coe_smul] using fourier_comp_dilate (φ : E → ℂ) r hr ξ
omit [CompleteSpace F] in
lemma fourier_dilate_test (r : ℝ) (hr : r ≠ 0) (u : 𝓢'(E,F)) (φ : 𝓢(E,ℂ)) :
    𝓕 (dilate r hr u) φ =
      (𝓕 u) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (homothety (E:=E) r hr) φ) := by
  simp only [TemperedDistribution.fourier_apply, dilate_apply, fourier_schwartz_dilate, map_smul]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma jac_inv (r : ℝ) : jac (E:=E) r⁻¹ = (jac (E:=E) r)⁻¹ := by
  simp [jac, inv_pow, abs_inv]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma jac_ne_zero (r : ℝ) (hr : r ≠ 0) : jac (E:=E) r ≠ 0 := by
  simp [jac, hr]
omit [CompleteSpace F] in
lemma fourier_dilate (r : ℝ) (hr : r ≠ 0) (u : 𝓢'(E,F)) :
    𝓕 (dilate r hr u) = (Complex.ofReal (jac (E:=E) r)) •
      dilate r⁻¹ (inv_ne_zero hr) (𝓕 u) := by
  ext φ
  have heq : (homothety (E:=E) r⁻¹ (inv_ne_zero hr)).symm = homothety r hr := by
    ext x; simp
  have hj : Complex.ofReal (jac (E:=E) r) ≠ 0 := by
    exact_mod_cast jac_ne_zero (E:=E) r hr
  simp only [smul_apply, dilate_apply, heq, jac_inv, Complex.ofReal_inv, smul_smul,
    mul_inv_cancel₀ hj, one_smul,
    fourier_dilate_test]
public def scaleWeight (s r : ℝ) (x : E) : ℂ :=
  Complex.ofReal ((1+‖r • x‖^2)^(s/2) * (1+‖x‖^2)^(-s/2))
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma scaleWeight_growth (s r : ℝ) : (scaleWeight (E:=E) s r).HasTemperateGrowth := by
  have h1 : (fun x : E => (1+‖r • x‖^2)^(s/2)).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s/2)).comp (by fun_prop)
  have h2 := Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-s/2)
  exact (Complex.ofRealCLM.hasTemperateGrowth).comp (h1.mul h2)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma scaleWeight_bounded (s r : ℝ) (hr : r ≠ 0) :
    ∃ C, ∀ x : E, ‖scaleWeight s r x‖ ≤ C := by
  by_cases hs : 0 ≤ s
  · refine ⟨(max 1 (r^2))^(s/2), fun x => ?_⟩
    have hx : 0 < 1+‖x‖^2 := by positivity
    have he : 1+‖r • x‖^2 ≤ max 1 (r^2)*(1+‖x‖^2) := by
      have h1 := le_max_left (1:ℝ) (r^2)
      have h2 := le_max_right (1:ℝ) (r^2)
      have hn := sq_nonneg ‖x‖
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith
    have hq : (1+‖r • x‖^2)/(1+‖x‖^2) ≤ max 1 (r^2) :=
      (div_le_iff₀ hx).mpr he
    have hp : 0 < 1+‖r • x‖^2 := by positivity
    rw [scaleWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      neg_div, Real.rpow_neg hx.le, ←div_eq_mul_inv, ←Real.div_rpow hp.le hx.le]
    exact Real.rpow_le_rpow (by positivity) hq (by positivity)
  · refine ⟨(min 1 (r^2))^(s/2), fun x => ?_⟩
    have hx : 0 < 1+‖x‖^2 := by positivity
    have hc : 0 < min 1 (r^2) := lt_min (by norm_num) (sq_pos_of_ne_zero hr)
    have he : min 1 (r^2)*(1+‖x‖^2) ≤ 1+‖r • x‖^2 := by
      have h1 := min_le_left (1:ℝ) (r^2)
      have h2 := min_le_right (1:ℝ) (r^2)
      have hn := sq_nonneg ‖x‖
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith
    have hq : min 1 (r^2) ≤ (1+‖r • x‖^2)/(1+‖x‖^2) :=
      (le_div_iff₀ hx).mpr he
    have hp : 0 < 1+‖r • x‖^2 := by positivity
    rw [scaleWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      neg_div, Real.rpow_neg hx.le, ←div_eq_mul_inv, ←Real.div_rpow hp.le hx.le]
    exact Real.rpow_le_rpow_of_nonpos hc hq (by linarith)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma scaleWeight_mul (s r : ℝ) (x : E) :
    Complex.ofReal ((1+‖x‖^2)^(s/2)) * scaleWeight s r x =
      Complex.ofReal ((1+‖r • x‖^2)^(s/2)) := by
  have hx : 0 < 1+‖x‖^2 := by positivity
  simp only [scaleWeight, ←Complex.ofReal_mul]
  congr 1
  rw [neg_div, Real.rpow_neg hx.le]
  field_simp
lemma rescaled_fourier_Lp {s : ℝ} {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u)
    (r : ℝ) (hr : r ≠ 0) : ∃ f' : Lp F 2 (volume : Measure E),
      smulLeftCLM F (fun x => Complex.ofReal ((1+‖r • x‖^2)^(s/2))) (𝓕 u) = f' := by
  obtain ⟨f,hf⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.mp hu
  obtain ⟨C,hC⟩ := scaleWeight_bounded (E:=E) s r hr
  let a := scaleWeight (E:=E) s r
  have ha : a.HasTemperateGrowth := scaleWeight_growth s r
  let ab := BoundedContinuousFunction.ofNormedAddCommGroup a ha.1.continuous C hC
  let f' : Lp F 2 (volume : Measure E) := (ab.memLp_top.toLp _ (μ := volume)) • f
  have hf' : (f' : 𝓢'(E,F)) =
      smulLeftCLM F (fun x => Complex.ofReal ((1+‖r • x‖^2)^(s/2))) (𝓕 u) := by
    change (((ab.memLp_top.toLp _ (μ := volume)) • f : Lp F 2 volume) : 𝓢'(E,F)) = _
    rw [Lp.toTemperedDistribution_smul_eq (by apply ha), ← hf]
    change smulLeftCLM F a
      (smulLeftCLM F (fun x : E => Complex.ofReal ((1+‖x‖^2)^(s/2))) (𝓕 u)) = _
    rw [smulLeftCLM_smulLeftCLM_apply (by fun_prop :
      (fun x : E => Complex.ofReal ((1+‖x‖^2)^(s/2))).HasTemperateGrowth) ha]
    congr 2
    ext x
    exact scaleWeight_mul s r x
  exact ⟨f', hf'.symm⟩
theorem memSobolev_dilate {s : ℝ} {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u)
    (r : ℝ) (hr : r ≠ 0) : MemSobolev s 2 (dilate r hr u) := by
  obtain ⟨f',hf'⟩ := rescaled_fourier_Lp hu r hr
  rw [memSobolev_iff_exists_smulLeftCLM_fourier]
  use (Complex.ofReal (jac (E:=E) r)) •
    (memLp_dilate (Lp.memLp f') r⁻¹ (inv_ne_zero hr)).toLp (fun x => f' (r⁻¹ • x))
  rw [←Lp.toTemperedDistributionCLM_apply, map_smul]
  change _ = (Complex.ofReal (jac (E:=E) r)) •
    (((memLp_dilate (Lp.memLp f') r⁻¹ (inv_ne_zero hr)).toLp
      (fun x => f' (r⁻¹ • x))) : 𝓢'(E,F))
  rw [←dilate_Lp f' r⁻¹ (inv_ne_zero hr)]
  rw [fourier_dilate r hr, map_smul, ←hf']
  apply congrArg (fun v : 𝓢'(E,F) => (Complex.ofReal (jac (E:=E) r)) • v)
  have hw : (fun x : E => Complex.ofReal ((1+‖r • x‖^2)^(s/2))).HasTemperateGrowth :=
    (Complex.ofRealCLM.hasTemperateGrowth).comp
      ((Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s/2)).comp (by fun_prop))
  rw [dilate_multiply r⁻¹ (inv_ne_zero hr) _ hw]
  congr 2
  ext x
  simp [smul_smul, hr]
end
open MeasureTheory TemperedDistribution LineDeriv LocalDifferential
open scoped SchwartzMap
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
lemma test_translate_lineDeriv (a v : E) (φ : 𝓢(E,ℂ)) :
    ∂_{v} (SchwartzMap.compSubConstCLM ℂ a φ) =
      SchwartzMap.compSubConstCLM ℂ a (∂_{v} φ) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : (SchwartzMap.compSubConstCLM ℂ a φ : E → ℂ) = fun y => φ (y-a) := rfl
  rw [he]
  have hd : HasFDerivAt (fun y : E => y-a) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const a
  have hd' : HasFDerivAt (fun y => φ (y-a)) (fderiv ℝ φ (x-a)) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (φ.differentiableAt.hasFDerivAt.comp x hd)
  rw [hd'.fderiv]
  rfl
lemma translate_lineDeriv (a v : E) (u : 𝓢'(E,F)) :
    ∂_{v} (translate a u) = translate a (∂_{v} u) := by
  ext φ
  simp only [TemperedDistribution.lineDerivOp_apply_apply, translate_apply, map_neg]
  rw [test_translate_lineDeriv]
lemma translate_derivative (a : E) (vs : List E) (u : 𝓢'(E,F)) :
    derivative vs (translate a u) = translate a (derivative vs u) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [derivative_cons, ih, translate_lineDeriv, derivative_cons]
lemma dilate_derivative (r : ℝ) (hr : r ≠ 0) (vs : List E) (u : 𝓢'(E,F)) :
    derivative vs (dilate r hr u) = (Complex.ofReal (r^vs.length)) •
      dilate r hr (derivative vs u) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      rw [derivative_cons, ih, lineDerivOp_smul, dilate_lineDeriv,
        lineDerivOp_left_smul, ContinuousLinearMap.map_smul_of_tower]
      simp only [derivative_cons, List.length_cons, pow_succ, Complex.ofReal_mul,
        Complex.coe_smul, smul_smul, mul_comm]
      rw [←Complex.ofReal_mul, Complex.coe_smul]
lemma translate_multiply (x₀ : E) (a : E → ℂ) (ha : a.HasTemperateGrowth)
    (u : 𝓢'(E,F)) :
    translate x₀ (smulLeftCLM F a u) =
      smulLeftCLM F (fun x => a (x+x₀)) (translate x₀ u) := by
  have ha' : (fun x => a (x+x₀)).HasTemperateGrowth := by fun_prop
  ext φ
  simp only [translate_apply, TemperedDistribution.smulLeftCLM_apply_apply]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply ha, SchwartzMap.smulLeftCLM_apply_apply ha']
@[simp] lemma translate_translate (a b : E) (u : 𝓢'(E,F)) :
    translate a (translate b u) = translate (a+b) u := by
  ext φ
  simp only [translate_apply]
  congr 1
  ext x
  simp
@[simp] lemma translate_zero (u : 𝓢'(E,F)) : translate 0 u = u := by
  ext φ
  simp only [translate_apply]
  congr 1
  ext x
  simp
@[simp] lemma dilate_inv_dilate (r : ℝ) (hr : r ≠ 0) (u : 𝓢'(E,F)) :
    dilate r⁻¹ (inv_ne_zero hr) (dilate r hr u) = u := by
  ext φ
  simp only [dilate_apply, smul_smul, ←Complex.ofReal_mul, jac_inv,
    inv_mul_cancel₀ (jac_ne_zero r hr), Complex.ofReal_one, one_smul]
  congr 1
  ext x
  simp [homothety_symm_apply, smul_smul, hr]
lemma dilate_derivative_inverse (r : ℝ) (hr : r ≠ 0) (vs : List E) (u : 𝓢'(E,F)) :
    dilate r hr (derivative vs u) = (Complex.ofReal (r⁻¹^vs.length)) •
      derivative vs (dilate r hr u) := by
  rw [dilate_derivative r hr, smul_smul, ←Complex.ofReal_mul, ←mul_pow,
    inv_mul_cancel₀ hr, one_pow, Complex.ofReal_one, one_smul]
end AffineDistribution
namespace TranslationSobolev
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap Real
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
public def translate (a : E) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  PointwiseConvergenceCLM.precomp F (SchwartzMap.compSubConstCLM ℂ a)
omit [CompleteSpace F] in
lemma translate_schwartz (a : E) (f : 𝓢(E,F)) :
    translate a (f : 𝓢'(E,F)) =
      (SchwartzMap.compSubConstCLM ℂ (-a) f : 𝓢'(E,F)) := by
  ext φ
  change (∫ x, φ (x-a) • f x) = ∫ x, φ x • f (x-(-a))
  have he := integral_add_right_eq_self (μ:=volume) (fun x : E => φ (x-a) • f x) a
  simpa only [add_sub_cancel_right, sub_neg_eq_add] using he.symm
omit [CompleteSpace F] in
lemma norm_fourier_translate (a : E) (f : E → F) (ξ : E) :
    ‖𝓕 (fun x => f (x+a)) ξ‖ = ‖𝓕 f ξ‖ := by
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    volume (innerₗ E) f a) ξ
  have hn := congrArg norm he
  rw [Circle.norm_smul] at hn
  simpa only [Real.fourier_eq, VectorFourier.fourierIntegral,
    Function.comp_apply, innerₗ_apply_apply] using hn
public def weighted (s : ℝ) : 𝓢(E,F) →L[ℂ] 𝓢(E,F) :=
  SchwartzMap.smulLeftCLM F (fun x => Complex.ofReal ((1+‖x‖^2)^(s/2)))
lemma norm_coordinate (s : ℝ) (f : 𝓢(E,F)) :
    ‖SobolevModel.coordinate E F s f‖ = ‖(weighted s (𝓕 f)).toLp 2‖ := by
  simp only [SobolevModel.coordinate, ContinuousLinearMap.comp_apply,
    SchwartzMap.toLpCLM_apply]
  rw [← SchwartzMap.norm_fourier_toL2_eq (SobolevModel.schwartzBessel E F s f)]
  simp only [SobolevModel.schwartzBessel, SchwartzMap.fourierMultiplierCLM_apply,
    fourier_fourierInv_eq]
  rfl
lemma norm_coordinate_translate_le (s : ℝ) (a : E) (f : 𝓢(E,F)) :
    ‖SobolevModel.coordinate E F s (SchwartzMap.compSubConstCLM ℂ (-a) f)‖ ≤
      1 * ‖SobolevModel.coordinate E F s f‖ := by
  rw [norm_coordinate, norm_coordinate]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [SchwartzMap.coeFn_toLp
    (weighted s (𝓕 (SchwartzMap.compSubConstCLM ℂ (-a) f))) (p:=2) (μ:=volume),
    SchwartzMap.coeFn_toLp (weighted s (𝓕 f)) (p:=2) (μ:=volume)] with x hx hy
  rw [hx,hy]
  simp only [weighted, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop :
    (fun x : E => Complex.ofReal ((1+‖x‖^2)^(s/2))).HasTemperateGrowth), norm_smul,
    one_mul]
  have hn : ‖𝓕 (SchwartzMap.compSubConstCLM ℂ (-a) f) x‖ = ‖𝓕 f x‖ := by
    change ‖𝓕 (fun x => f (x-(-a))) x‖ = ‖𝓕 (f : E → F) x‖
    simpa only [sub_neg_eq_add] using norm_fourier_translate a (f : E → F) x
  rw [hn]
theorem memSobolev_translate {s : ℝ} {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u) (a : E) :
    MemSobolev s 2 (translate a u) := by
  obtain ⟨R,_,hR⟩ := SobolevModel.lift_operator (by norm_num : (0:ℝ) ≤ 1)
    (translate (F:=F) a) (SchwartzMap.compSubConstCLM ℂ (-a))
    (translate_schwartz a) (norm_coordinate_translate_le s a)
  obtain ⟨f,rfl⟩ := (SobolevModel.memSobolev_iff_range s u).mp hu
  rw [←hR]
  exact SobolevModel.embedding_memSobolev s (R f)
end TranslationSobolev
namespace AffineDistribution
section
open MeasureTheory TemperedDistribution LineDeriv LocalDifferential
open scoped SchwartzMap
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
public def transform (x₀ : E) (r : ℝ) (hr : r ≠ 0) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  (dilate r hr).comp (translate x₀)
lemma transform_multiply (x₀ : E) (r : ℝ) (hr : r ≠ 0) (a : E → ℂ)
    (ha : a.HasTemperateGrowth) (u : 𝓢'(E,F)) :
    transform x₀ r hr (smulLeftCLM F a u) =
      smulLeftCLM F (fun x => a (x₀+r • x)) (transform x₀ r hr u) := by
  change dilate r hr (translate x₀ (smulLeftCLM F a u)) = _
  rw [translate_multiply x₀ a ha, dilate_multiply r hr _ (by fun_prop)]
  simp only [add_comm]
  rfl
lemma transform_derivative (x₀ : E) (r : ℝ) (hr : r ≠ 0) (vs : List E) (u : 𝓢'(E,F)) :
    transform x₀ r hr (derivative vs u) = Complex.ofReal (r⁻¹^vs.length) •
      derivative vs (transform x₀ r hr u) := by
  change dilate r hr (translate x₀ (derivative vs u)) = _
  rw [←translate_derivative, dilate_derivative_inverse]
  rfl
public def physicalCutoff (x₀ : E) (r : ℝ) (hr : r ≠ 0) (χ : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  SchwartzMap.compSubConstCLM ℂ x₀
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (homothety r hr).symm χ)
@[simp] lemma physicalCutoff_apply (x₀ : E) (r : ℝ) (hr : r ≠ 0) (χ : 𝓢(E,ℂ)) (x : E) :
    physicalCutoff x₀ r hr χ x = χ (r⁻¹ • (x-x₀)) := rfl
lemma transform_cutoff (x₀ : E) (r : ℝ) (hr : r ≠ 0) (χ : 𝓢(E,ℂ)) (u : 𝓢'(E,F)) :
    transform x₀ r hr (smulLeftCLM F (physicalCutoff x₀ r hr χ) u) =
      smulLeftCLM F χ (transform x₀ r hr u) := by
  rw [transform_multiply x₀ r hr _ (physicalCutoff x₀ r hr χ).hasTemperateGrowth]
  congr 2
  ext x
  simp [physicalCutoff_apply, smul_smul, hr]
lemma inverse_transform (x₀ : E) (r : ℝ) (hr : r ≠ 0) (u : 𝓢'(E,F)) :
    translate (-x₀) (dilate r⁻¹ (inv_ne_zero hr) (transform x₀ r hr u)) = u := by
  change translate (-x₀) (dilate r⁻¹ (inv_ne_zero hr) (dilate r hr (translate x₀ u))) = _
  rw [dilate_inv_dilate, translate_translate, neg_add_cancel, translate_zero]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
lemma memSobolev_transform {s : ℝ} {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u)
    (x₀ : E) (r : ℝ) (hr : r ≠ 0) : MemSobolev s 2 (transform x₀ r hr u) := by
  have ht : MemSobolev s 2 (translate x₀ u) := TranslationSobolev.memSobolev_translate hu x₀
  exact memSobolev_dilate ht r hr
lemma memSobolev_of_transform {s : ℝ} {u : 𝓢'(E,F)} (x₀ : E) (r : ℝ) (hr : r ≠ 0)
    (hu : MemSobolev s 2 (transform x₀ r hr u)) : MemSobolev s 2 u := by
  have hs := memSobolev_dilate hu r⁻¹ (inv_ne_zero hr)
  have ht : MemSobolev s 2 (translate (-x₀) (dilate r⁻¹ (inv_ne_zero hr) (transform x₀ r hr u))) :=
    TranslationSobolev.memSobolev_translate hs (-x₀)
  rwa [inverse_transform] at ht
lemma memSobolev_physicalCutoff {s : ℝ} {u : 𝓢'(E,F)} (x₀ : E) (r : ℝ) (hr : r ≠ 0)
    (χ : 𝓢(E,ℂ)) (hu : MemSobolev s 2 (smulLeftCLM F χ (transform x₀ r hr u))) :
    MemSobolev s 2 (smulLeftCLM F (physicalCutoff x₀ r hr χ) u) := by
  apply memSobolev_of_transform x₀ r hr
  rwa [transform_cutoff]
end
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator
open scoped SchwartzMap
variable {E : Type*} {F : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
lemma frozen_cutoff (η χ : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (hcov : ∀ x ∈ tsupport χ, η x = 1) (a : 𝓢(E,ℂ)) (x₀ : E) (r : ℝ)
    (u : 𝓢'(E,F)) :
    smulLeftCLM F χ (smulLeftCLM F (frozenCoefficient η hη a a.smooth' x₀ r) u) =
      smulLeftCLM F χ (smulLeftCLM F (fun x => a (x₀+r • x)) u) := by
  rw [smulLeftCLM_smulLeftCLM_apply
    (frozenCoefficient η hη a a.smooth' x₀ r).hasTemperateGrowth χ.hasTemperateGrowth,
    smulLeftCLM_smulLeftCLM_apply (by fun_prop) χ.hasTemperateGrowth]
  congr 2
  ext x
  by_cases hx : x ∈ tsupport χ
  · simp [frozenCoefficient_apply, hcov x hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]
lemma power_normalize (r : ℝ) (hr : r ≠ 0) {k m : ℕ} (hkm : k ≤ m) :
    r^m * r⁻¹^k = r^(m-k) := by
  have he : m = m-k+k := (Nat.sub_add_cancel hkm).symm
  conv_lhs => rw [he, pow_add]
  rw [mul_assoc, ←mul_pow, mul_inv_cancel₀ hr, one_pow, mul_one]
lemma transform_term (χ a : 𝓢(E,ℂ)) (x₀ : E) (r : ℝ) (hr : r ≠ 0)
    (vs : List E) (u : 𝓢'(E,F)) :
    transform x₀ r hr (smulLeftCLM F (physicalCutoff x₀ r hr χ)
      (smulLeftCLM F a (derivative vs u))) =
      Complex.ofReal (r⁻¹^vs.length) • smulLeftCLM F χ
        (smulLeftCLM F (fun x => a (x₀+r • x))
          (derivative vs (transform x₀ r hr u))) := by
  rw [transform_cutoff, transform_multiply x₀ r hr a a.hasTemperateGrowth,
    transform_derivative, map_smul, map_smul]
lemma normalized_term (η χ : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (hcov : ∀ x ∈ tsupport χ, η x = 1) (a : 𝓢(E,ℂ))
    (x₀ : E) (r : ℝ) (hr : r ≠ 0) (vs : List E) {m : ℕ} (hvm : vs.length ≤ m)
    (u : 𝓢'(E,F)) :
    Complex.ofReal (r^m) • transform x₀ r hr
      (smulLeftCLM F (physicalCutoff x₀ r hr χ) (smulLeftCLM F a (derivative vs u))) =
      smulLeftCLM F χ
        (smulLeftCLM F (Complex.ofReal (r^(m-vs.length)) •
          (frozenCoefficient η hη a a.smooth' x₀ r : E → ℂ))
          (derivative vs (transform x₀ r hr u))) := by
  rw [transform_term, smul_smul, ←Complex.ofReal_mul, power_normalize r hr hvm,
    smulLeftCLM_smul (frozenCoefficient η hη a a.smooth' x₀ r).hasTemperateGrowth,
    smul_apply, map_smul, frozen_cutoff η χ hη hcov]
lemma normalized_operator (η χ : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (hcov : ∀ x ∈ tsupport χ, η x = 1) (a : ι → 𝓢(E,ℂ))
    (x₀ : E) (r : ℝ) (hr : r ≠ 0) (vs : ι → List E) {m : ℕ}
    (hvm : ∀ i, (vs i).length ≤ m) (u : 𝓢'(E,F)) :
    Complex.ofReal (r^m) • transform x₀ r hr
      (smulLeftCLM F (physicalCutoff x₀ r hr χ) (operator a vs u)) =
      smulLeftCLM F χ (operator (fun i => Complex.ofReal (r^(m-(vs i).length)) •
        frozenCoefficient η hη (a i) (a i).smooth' x₀ r) vs (transform x₀ r hr u)) := by
  simp only [operator_apply, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact normalized_term η χ hη hcov (a i) x₀ r hr (vs i) (hvm i) u
variable {κ : Type*} [Fintype κ]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
lemma normalized_weak_equation (η χ : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (hcov : ∀ x ∈ tsupport χ, η x = 1) (a : ι → 𝓢(E,ℂ)) (b : κ → 𝓢(E,ℂ))
    (x₀ : E) (r : ℝ) (hr : r ≠ 0) (vs : ι → List E) (ws : κ → List E) {m : ℕ}
    (hvs : ∀ i, (vs i).length = m) (hws : ∀ i, (ws i).length ≤ m)
    (u : 𝓢'(E,F))
    (hP : smulLeftCLM F (physicalCutoff x₀ r hr χ) (operator a vs u + operator b ws u) = 0) :
    smulLeftCLM F χ (operator (fun i => frozenCoefficient η hη (a i) (a i).smooth' x₀ r)
      vs (transform x₀ r hr u) +
      operator (fun i => Complex.ofReal (r^(m-(ws i).length)) •
        frozenCoefficient η hη (b i) (b i).smooth' x₀ r) ws (transform x₀ r hr u)) = 0 := by
  have he := congrArg (fun v => Complex.ofReal (r^m) • transform x₀ r hr v) hP
  simp only [map_add, smul_add, map_zero, smul_zero] at he
  rw [normalized_operator η χ hη hcov a x₀ r hr vs (fun i => (hvs i).le),
    normalized_operator η χ hη hcov b x₀ r hr ws hws] at he
  simpa only [hvs, Nat.sub_self, pow_zero, Complex.ofReal_one, one_smul, map_add] using he
theorem eventually_physical_gain {s Cq : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (η χ : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (a : ι → 𝓢(E,ℂ)) (b : κ → 𝓢(E,ℂ)) (x₀ : E)
    (vs : ι → List E) (ws : κ → List E)
    (hvs : ∀ i, (vs i).length = m) (hws : ∀ i, (ws i).length < m)
    (hcov : ∀ x ∈ tsupport χ, (η : E → ℂ) =ᶠ[nhds x] 1)
    {q : E → ℂ} (hq : q.HasTemperateGrowth) (hCq : 0 ≤ Cq)
    (hinv : ∀ x, frozenSymbol (fun i => a i x₀) vs x * q x = 1)
    (hbq : ∀ x, LocalPeetre.weight (m:ℝ) x * ‖q x‖ ≤ Cq) :
    ∀ᶠ r in nhds (0:ℝ), ∀ (hr : r ≠ 0) (u : 𝓢'(E,F)), MemSobolev s 2 u →
      smulLeftCLM F (physicalCutoff x₀ r hr χ) (operator a vs u + operator b ws u) = 0 →
      MemSobolev (s+1) 2 (smulLeftCLM F (physicalCutoff x₀ r hr χ) u) := by
  filter_upwards [eventually_gain_rescaled (F:=F) hm η χ hη
    (fun i => (a i : E → ℂ)) (fun i => (a i).smooth') x₀ vs ws hvs hws hcov
    hq hCq hinv hbq (s:=s)] with r hgain
  intro hr u hu hP
  apply memSobolev_physicalCutoff x₀ r hr
  apply hgain _ _ (memSobolev_transform hu x₀ r hr)
  exact normalized_weak_equation η χ hη (fun x hx => (hcov x hx).self_of_nhds)
    a b x₀ r hr vs ws hvs (fun i => (hws i).le) u hP
end AffineDistribution
namespace LocalSupport
open MeasureTheory TemperedDistribution Filter
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
lemma supported_multiply_growth (a : E → ℂ) (ha : a.HasTemperateGrowth) (u : 𝓢'(E,F)) :
    SupportedIn (smulLeftCLM F a u) (tsupport a) := by
  intro φ hφ
  rw [smulLeftCLM_apply_apply]
  have hz : SchwartzMap.smulLeftCLM ℂ a φ = 0 := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply ha]
    by_cases hx : a x = 0
    · simp [hx]
    · have hpx := (hφ x (subset_tsupport a (Function.mem_support.mpr hx))).self_of_nhds
      simp [hpx]
  rw [hz, map_zero]
lemma SupportedIn.annihilate {u : 𝓢'(E,F)} {K : Set E} (hu : SupportedIn u K)
    (a : E → ℂ) (ha : a.HasTemperateGrowth)
    (hz : ∀ x ∈ K, a =ᶠ[𝓝 x] 0) : smulLeftCLM F a u = 0 := by
  ext φ
  rw [smulLeftCLM_apply_apply, zero_apply]
  apply hu
  intro x hx
  filter_upwards [hz x hx] with y hy
  simp only [SchwartzMap.smulLeftCLM_apply_apply ha, hy, Pi.zero_apply, zero_smul]
lemma cutoff_derivative_eq (θ χ : 𝓢(E,ℂ))
    (hθ : ∀ x ∈ tsupport χ, (θ : E → ℂ) =ᶠ[𝓝 x] 1)
    (vs : List E) (u : 𝓢'(E,F)) :
    smulLeftCLM F χ (LocalDifferential.derivative vs (smulLeftCLM F θ u)) =
      smulLeftCLM F χ (LocalDifferential.derivative vs u) := by
  have hg : ((1 : E → ℂ) - (θ : E → ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1:ℂ)).sub θ.hasTemperateGrowth
  have hg1 : (1:E → ℂ).HasTemperateGrowth := Function.HasTemperateGrowth.const (1:ℂ)
  have he : smulLeftCLM F ((1 : E → ℂ) - (θ : E → ℂ)) u = u - smulLeftCLM F θ u := by
    rw [smulLeftCLM_sub hg1 θ.hasTemperateGrowth,
      sub_apply]
    congr 1
    change smulLeftCLM F (fun _ : E => (1:ℂ)) u = u
    rw [smulLeftCLM_const, one_smul]
  have hs := (supported_multiply_growth ((1 : E → ℂ)-(θ : E → ℂ)) hg u).derivative vs
  have hz : ∀ x ∈ tsupport ((1 : E → ℂ)-(θ : E → ℂ)), (χ : E → ℂ) =ᶠ[𝓝 x] 0 := by
    intro x hx
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hxχ
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [hθ x hxχ] with y hy
    simp only [Pi.sub_apply, Pi.one_apply, hy, sub_self, Pi.zero_apply]
  have hh := hs.annihilate χ χ.hasTemperateGrowth hz
  rw [he, map_sub, map_sub] at hh
  exact (sub_eq_zero.mp hh).symm
end LocalSupport
namespace SobolevGerms
open MeasureTheory TemperedDistribution LocalDifferential LocalBootstrap
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
public def At (s : ℝ) (u : 𝓢'(E,F)) (x : E) : Prop :=
  ∃ χ : 𝓢(E,ℂ), (χ : E → ℂ) =ᶠ[𝓝 x] 1 ∧ MemSobolev s 2 (smulLeftCLM F χ u)
public def aggregate : List (𝓢(E,ℂ)) → 𝓢(E,ℂ)
  | [] => 0
  | a::as => a + aggregate as - product a (aggregate as)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma aggregate_eq_one {as : List (𝓢(E,ℂ))} {x : E}
    (h : ∃ a ∈ as, a x = 1) : aggregate as x = 1 := by
  induction as with
  | nil => simp at h
  | cons a as ih =>
      obtain ⟨b,hb,hbx⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · simp [aggregate, hbx]
      · simp [aggregate, ih ⟨b,hb,hbx⟩]
lemma aggregate_sobolev {s : ℝ} {u : 𝓢'(E,F)} (as : List (𝓢(E,ℂ)))
    (h : ∀ a ∈ as, MemSobolev s 2 (smulLeftCLM F a u)) :
    MemSobolev s 2 (smulLeftCLM F (aggregate as) u) := by
  induction as with
  | nil =>
      change MemSobolev s 2 (smulLeftCLM F (fun _ => 0) u)
      simp
  | cons a as ih =>
      have ha := h a (List.mem_cons_self ..)
      have hb := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have hab := multiply_sobolev hb a
      have he : (product a (aggregate as) : E → ℂ) = (aggregate as : E → ℂ) * a := by
        ext x
        simp [mul_comm]
      change MemSobolev s 2 (smulLeftCLM F ((a : E → ℂ) + (aggregate as : E → ℂ) - (product a (aggregate as) : E → ℂ)) u)
      rw [smulLeftCLM_sub (a.hasTemperateGrowth.add (aggregate as).hasTemperateGrowth)
        (product a (aggregate as)).hasTemperateGrowth, sub_apply,
        smulLeftCLM_add a.hasTemperateGrowth (aggregate as).hasTemperateGrowth, add_apply,
        he, ←smulLeftCLM_smulLeftCLM_apply (aggregate as).hasTemperateGrowth a.hasTemperateGrowth]
      exact (ha.add hb).sub hab
theorem compact_cutoff {s : ℝ} {u : 𝓢'(E,F)} (hu : ∀ x, At s u x)
    (φ : 𝓢(E,ℂ)) (hφ : HasCompactSupport φ) :
    MemSobolev s 2 (smulLeftCLM F φ u) := by
  classical
  choose χ hχ hreg using hu
  let U : E → Set E := fun x => interior {y | χ x y = 1}
  have hxU : ∀ x, x ∈ U x := by
    intro x
    exact mem_interior_iff_mem_nhds.mpr (hχ x)
  obtain ⟨J,hJ⟩ := hφ.elim_finite_subcover U (fun _ => isOpen_interior) (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨x,hxU x⟩)
  let as := J.toList.map χ
  have has : MemSobolev s 2 (smulLeftCLM F (aggregate as) u) := by
    apply aggregate_sobolev
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact hreg x
  have h1 : ∀ x ∈ tsupport φ, aggregate as x = 1 := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hJ hx)
    apply aggregate_eq_one
    exact ⟨χ y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩,
      (show x ∈ {z | χ y z = 1} from interior_subset hxy)⟩
  have he : (aggregate as : E → ℂ) * φ = φ := by
    ext x
    by_cases hx : x ∈ tsupport φ
    · simp [h1 x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hh := multiply_sobolev has φ
  rw [smulLeftCLM_smulLeftCLM_apply (aggregate as).hasTemperateGrowth φ.hasTemperateGrowth,
    he] at hh
  exact hh
end SobolevGerms
namespace LocalBumps
open MeasureTheory Filter Metric
open scoped SchwartzMap Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def complexBump (f : ContDiffBump (0:E)) : 𝓢(E,ℂ) :=
  (f.hasCompactSupport.comp_left (by simp : Complex.ofReal (0:ℝ) = 0)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.contDiff)
@[simp] lemma complexBump_apply (f : ContDiffBump (0:E)) (x : E) :
    complexBump f x = Complex.ofReal (f x) := rfl
lemma complexBump_tsupport (f : ContDiffBump (0:E)) :
    tsupport (complexBump f) = closedBall 0 f.rOut := by
  change tsupport (Complex.ofReal ∘ (f : E → ℝ)) = _
  rw [tsupport_comp_eq (by simp), f.tsupport_eq]
lemma complexBump_compact (f : ContDiffBump (0:E)) : HasCompactSupport (complexBump f) := by
  rw [HasCompactSupport, complexBump_tsupport]
  exact isCompact_closedBall _ _
lemma complexBump_one (f : ContDiffBump (0:E)) {x : E} (hx : x ∈ ball 0 f.rIn) :
    (complexBump f : E → ℂ) =ᶠ[𝓝 x] 1 := by
  filter_upwards [f.eventuallyEq_one_of_mem_ball hx] with y hy
  simp only [complexBump_apply, hy, Pi.one_apply, Complex.ofReal_one]
public def innerBump : ContDiffBump (0:E) := ⟨1/2, 1, by norm_num, by norm_num⟩
public def outerBump : ContDiffBump (0:E) := ⟨2, 3, by norm_num, by norm_num⟩
public def inner : 𝓢(E,ℂ) := complexBump innerBump
public def outer : 𝓢(E,ℂ) := complexBump outerBump
lemma inner_compact : HasCompactSupport (inner : 𝓢(E,ℂ)) := complexBump_compact _
lemma outer_compact : HasCompactSupport (outer : 𝓢(E,ℂ)) := complexBump_compact _
lemma inner_tsupport : tsupport (inner : 𝓢(E,ℂ)) = closedBall 0 1 := complexBump_tsupport _
lemma inner_one : (inner : E → ℂ) =ᶠ[𝓝 0] 1 :=
  complexBump_one _ (mem_ball_self (by norm_num : (0:ℝ) < 1/2))
lemma outer_covers_inner (x : E) (hx : x ∈ tsupport (inner : 𝓢(E,ℂ))) :
    (outer : E → ℂ) =ᶠ[𝓝 x] 1 := by
  apply complexBump_one
  rw [inner_tsupport, mem_closedBall, dist_zero_right] at hx
  rw [mem_ball, dist_zero_right]
  change ‖x‖ < 2
  linarith
end LocalBumps
namespace AffineDistribution
open MeasureTheory TemperedDistribution Filter Metric
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
omit [FiniteDimensional ℝ E] in
lemma physicalCutoff_one (x₀ : E) (r : ℝ) (hr : r ≠ 0) (χ : 𝓢(E,ℂ))
    (hχ : (χ : E → ℂ) =ᶠ[𝓝 0] 1) :
    (physicalCutoff x₀ r hr χ : E → ℂ) =ᶠ[𝓝 x₀] 1 := by
  have ht : Tendsto (fun x : E => r⁻¹ • (x-x₀)) (𝓝 x₀) (𝓝 0) := by
    simpa using (show Continuous (fun x : E => r⁻¹ • (x-x₀)) by fun_prop).tendsto x₀
  filter_upwards [hχ.comp_tendsto ht] with x hx
  exact hx
lemma physical_inner_bound (x₀ : E) (r : ℝ) (hr : r ≠ 0) (x : E)
    (hx : x ∈ tsupport (physicalCutoff x₀ r hr (LocalBumps.inner : 𝓢(E,ℂ)))) :
    dist x x₀ ≤ |r| := by
  have hx' : r⁻¹ • (x-x₀) ∈ tsupport (LocalBumps.inner : 𝓢(E,ℂ)) :=
    tsupport_comp_subset_preimage (f:=fun y : E => r⁻¹ • (y-x₀))
      (LocalBumps.inner : E → ℂ) (by fun_prop) hx
  rw [LocalBumps.inner_tsupport, mem_closedBall, dist_zero_right] at hx'
  have hid : x-x₀ = r • (r⁻¹ • (x-x₀)) := by simp [smul_smul, hr]
  calc
    dist x x₀ = ‖x-x₀‖ := dist_eq_norm _ _
    _ = |r| * ‖r⁻¹ • (x-x₀)‖ := by
      conv_lhs => rw [hid]
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hx' (abs_nonneg _)
    _ = |r| := mul_one _
lemma eventually_physical_covered (x₀ : E) (θ : 𝓢(E,ℂ))
    (hθ : (θ : E → ℂ) =ᶠ[𝓝 x₀] 1) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ (hr : r ≠ 0) x,
      x ∈ tsupport (physicalCutoff x₀ r hr (LocalBumps.inner : 𝓢(E,ℂ))) →
      (θ : E → ℂ) =ᶠ[𝓝 x] 1 := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hθ
  have he : ∀ᶠ r in 𝓝 (0:ℝ), |r| < ε :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε)
  filter_upwards [he] with r hr
  intro hr0 x hx
  have hxball : x ∈ ball x₀ ε := lt_of_le_of_lt (physical_inner_bound x₀ r hr0 x hx) hr
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds hxball) hball
end AffineDistribution
namespace LocalSupport
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
lemma cutoff_operator_eq (θ χ : 𝓢(E,ℂ))
    (hθ : ∀ x ∈ tsupport χ, (θ : E → ℂ) =ᶠ[𝓝 x] 1)
    (a : ι → 𝓢(E,ℂ)) (vs : ι → List E) (u : 𝓢'(E,F)) :
    smulLeftCLM F χ (operator a vs (smulLeftCLM F θ u)) =
      smulLeftCLM F χ (operator a vs u) := by
  simp only [operator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [multiply_comm χ (a i), cutoff_derivative_eq θ χ hθ,
    multiply_comm (a i) χ]
lemma cutoff_multiply_eq (θ χ : 𝓢(E,ℂ))
    (hθ : ∀ x ∈ tsupport χ, (θ : E → ℂ) =ᶠ[𝓝 x] 1) (u : 𝓢'(E,F)) :
    smulLeftCLM F χ (smulLeftCLM F θ u) = smulLeftCLM F χ u := by
  rw [multiply_comm χ θ]
  exact (supported_multiply χ u).cutoff_identity θ hθ
lemma cutoff_zero (θ χ : 𝓢(E,ℂ))
    (hθ : ∀ x ∈ tsupport χ, (θ : E → ℂ) =ᶠ[𝓝 x] 1)
    (u : 𝓢'(E,F)) (hu : smulLeftCLM F θ u = 0) : smulLeftCLM F χ u = 0 := by
  rw [←cutoff_multiply_eq θ χ hθ u, hu, map_zero]
end LocalSupport
namespace LocalElliptic
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator AffineDistribution
open LocalSupport Filter Metric
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} {ι : Type*} {κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [Fintype κ]
theorem gain_at {s Cq : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (a : ι → 𝓢(E,ℂ)) (b : κ → 𝓢(E,ℂ)) (x₀ : E)
    (vs : ι → List E) (ws : κ → List E)
    (hvs : ∀ i, (vs i).length = m) (hws : ∀ i, (ws i).length < m)
    {q : E → ℂ} (hq : q.HasTemperateGrowth) (hCq : 0 ≤ Cq)
    (hinv : ∀ x, frozenSymbol (fun i => a i x₀) vs x * q x = 1)
    (hbq : ∀ x, LocalPeetre.weight (m:ℝ) x * ‖q x‖ ≤ Cq)
    {u : 𝓢'(E,F)} (hu : SobolevGerms.At s u x₀)
    (hP : ∃ ψ : 𝓢(E,ℂ), (ψ : E → ℂ) =ᶠ[𝓝 x₀] 1 ∧
      smulLeftCLM F ψ (operator a vs u + operator b ws u) = 0) :
    SobolevGerms.At (s+1) u x₀ := by
  obtain ⟨θ,hθ,hreg⟩ := hu
  obtain ⟨ψ,hψ,hzero⟩ := hP
  have hev := eventually_physical_gain hm LocalBumps.outer LocalBumps.inner
    LocalBumps.outer_compact a b x₀ vs ws hvs hws LocalBumps.outer_covers_inner
    hq hCq hinv hbq (s:=s) (F:=F)
  have hθv := eventually_physical_covered x₀ θ hθ
  have hψv := eventually_physical_covered x₀ ψ hψ
  obtain ⟨δ,hδ,hδball⟩ := Metric.mem_nhds_iff.mp ((hev.and hθv).and hψv)
  have hd : 0 < δ/2 := half_pos hδ
  have hr : δ/2 ≠ 0 := ne_of_gt hd
  have hmem : δ/2 ∈ ball (0:ℝ) δ := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hd]
    exact half_lt_self hδ
  have hh := hδball hmem
  let χ := physicalCutoff x₀ (δ/2) hr (LocalBumps.inner : 𝓢(E,ℂ))
  have hθχ : ∀ x ∈ tsupport χ, (θ : E → ℂ) =ᶠ[𝓝 x] 1 := hh.1.2 hr
  have hψχ : ∀ x ∈ tsupport χ, (ψ : E → ℂ) =ᶠ[𝓝 x] 1 := hh.2 hr
  refine ⟨χ, physicalCutoff_one x₀ (δ/2) hr _ LocalBumps.inner_one, ?_⟩
  have heq : smulLeftCLM F χ
      (operator a vs (smulLeftCLM F θ u) + operator b ws (smulLeftCLM F θ u)) = 0 := by
    rw [map_add, cutoff_operator_eq θ χ hθχ, cutoff_operator_eq θ χ hθχ, ←map_add]
    exact cutoff_zero ψ χ hψχ _ hzero
  have hgain := hh.1.1 hr _ hreg heq
  rwa [cutoff_multiply_eq θ χ hθχ] at hgain
end LocalElliptic
namespace SobolevGerms
open MeasureTheory TemperedDistribution LocalDifferential LocalBootstrap
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
theorem compact_cutoff_on {s : ℝ} {u : 𝓢'(E,F)}
    (φ : 𝓢(E,ℂ)) (hφ : HasCompactSupport φ) (hu : ∀ x ∈ tsupport φ, At s u x) :
    MemSobolev s 2 (smulLeftCLM F φ u) := by
  classical
  have hu' : ∀ x : tsupport φ, At s u x := fun x => hu x x.property
  choose χ hχ hreg using hu'
  let U : tsupport φ → Set E := fun x => interior {y | χ x y = 1}
  have hxU : ∀ x : tsupport φ, (x:E) ∈ U x := by
    intro x
    exact mem_interior_iff_mem_nhds.mpr (hχ x)
  obtain ⟨J,hJ⟩ := hφ.elim_finite_subcover U (fun _ => isOpen_interior) (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  let as := J.toList.map χ
  have has : MemSobolev s 2 (smulLeftCLM F (aggregate as) u) := by
    apply aggregate_sobolev
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact hreg x
  have h1 : ∀ x ∈ tsupport φ, aggregate as x = 1 := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hJ hx)
    apply aggregate_eq_one
    exact ⟨χ y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩,
      (show x ∈ {z | χ y z = 1} from interior_subset hxy)⟩
  have he : (aggregate as : E → ℂ) * φ = φ := by
    ext x
    by_cases hx : x ∈ tsupport φ
    · simp [h1 x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hh := multiply_sobolev has φ
  rw [smulLeftCLM_smulLeftCLM_apply (aggregate as).hasTemperateGrowth φ.hasTemperateGrowth,
    he] at hh
  exact hh
end SobolevGerms
end
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap Topology ContDiff
noncomputable section
namespace SobolevSmooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma weighted_L1_of_distribution_eq (f g : Lp ℂ 1 (volume : Measure E))
    {w : E → ℂ} (hw : w.HasTemperateGrowth)
    (heq : TemperedDistribution.smulLeftCLM ℂ w (f : 𝓢'(E,ℂ)) = (g : 𝓢'(E,ℂ))) :
    Integrable (fun x => w x * f x) := by
  have hae : (fun x => w x * f x) =ᵐ[volume] g := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp f).locallyIntegrable (by norm_num) |>.continuous_mul hw.1.continuous)
      ((Lp.memLp g).locallyIntegrable (by norm_num))
    intro φ hφ hφc
    let Φ : 𝓢(E,ℂ) := (hφc.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hφ)
    have hh := congrArg (fun T : 𝓢'(E,ℂ) => T Φ) heq
    simp only [TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply] at hh
    convert hh using 1 <;> apply integral_congr_ae <;> filter_upwards [] with x
    · rw [SchwartzMap.smulLeftCLM_apply_apply hw]
      simp [Φ, smul_eq_mul, mul_assoc, mul_left_comm]
    · simp [Φ]
  exact (memLp_one_iff_integrable.mp (Lp.memLp g)).congr hae.symm
theorem exists_fourier_all_moments {u : 𝓢'(E,ℂ)}
    (hu : ∀ n : ℕ, MemSobolev (n:ℝ) 2 u) :
    ∃ f : Lp ℂ 1 (volume : Measure E), 𝓕 u = (f : 𝓢'(E,ℂ)) ∧
      ∀ n : ℕ, Integrable (fun x => ‖x‖^n * ‖f x‖) := by
  let d := Module.finrank ℝ E + 1
  have hd : (Module.finrank ℝ E : ℝ) < 2*(d:ℝ) := by dsimp [d]; norm_cast; omega
  obtain ⟨f,hf⟩ := (hu d).fourier_memL1 hd
  refine ⟨f,hf,?_⟩
  intro n
  have hnu : MemSobolev (d:ℝ) 2 (besselPotential E ℂ (n:ℝ) u) := by
    apply memSobolev_besselPotential_iff.mpr
    simpa only [Nat.cast_add] using hu (n+d)
  obtain ⟨g,hg⟩ := hnu.fourier_memL1 hd
  rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,hf] at hg
  have hi := weighted_L1_of_distribution_eq f g (by fun_prop) hg
  apply Integrable.mono' hi.norm
    (by fun_prop : AEStronglyMeasurable (fun x => ‖x‖^n * ‖f x‖) volume)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hr : ‖x‖^n = (‖x‖^2)^((n:ℝ)/2) := by
    rw [← Real.rpow_natCast ‖x‖ n, ← Real.rpow_natCast ‖x‖ 2,
      ← Real.rpow_mul (norm_nonneg x)]
    congr 1; ring
  rw [hr]
  exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
theorem exists_smooth_fourier_representative {u : 𝓢'(E,ℂ)}
    (hu : ∀ n : ℕ, MemSobolev (n:ℝ) 2 u) :
    ∃ f : Lp ℂ 1 (volume : Measure E), 𝓕 u = (f : 𝓢'(E,ℂ)) ∧
      ContDiff ℝ ∞ (𝓕 (f : E → ℂ)) := by
  obtain ⟨f,hf,hm⟩ := exists_fourier_all_moments hu
  exact ⟨f,hf, Real.contDiff_fourier (fun n _ => hm n)⟩
theorem smooth_representative {u : 𝓢'(E,ℂ)}
    (hu : ∀ n : ℕ, MemSobolev (n:ℝ) 2 u) :
    ∃ v : E → ℂ, ContDiff ℝ ∞ v ∧
      ∀ φ : 𝓢(E,ℂ), u φ = ∫ x, φ x * v x := by
  obtain ⟨f,hf,hm⟩ := exists_fourier_all_moments hu
  refine ⟨𝓕⁻ (f : E → ℂ), ?_, ?_⟩
  · have hd : ContDiff ℝ ∞ (𝓕 (f : E → ℂ)) :=
      Real.contDiff_fourier (fun n _ => hm n)
    have heq : 𝓕⁻ (f : E → ℂ) = (fun x => 𝓕 (f : E → ℂ) (-x)) :=
      funext (Real.fourierInv_eq_fourier_neg _)
    rw [heq]
    exact hd.comp contDiff_id.neg
  · intro φ
    calc
      u φ = (𝓕⁻ (𝓕 u)) φ := by rw [fourierInv_fourier_eq]
      _ = ∫ x, (𝓕⁻ φ) x * f x := by
        rw [hf, TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
        simp only [smul_eq_mul]
      _ = ∫ x, φ x * (𝓕⁻ (f : E → ℂ)) x := by
        simpa [SchwartzMap.fourierInv_coe, smul_eq_mul, FourierTransformInv.fourierInv,
          VectorFourier.fourierIntegral, real_inner_comm, SchwartzMap.fourier_coe,
          Real.fourier_eq] using!
          (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ E) (μ := volume) (ν := volume)
            Real.continuous_fourierChar continuous_inner.neg φ.integrable
            (memLp_one_iff_integrable.mp (Lp.memLp f)))
    all_goals rfl
end SobolevSmooth
namespace LocalElliptic
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator AffineDistribution
open LocalSupport Filter Metric
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} {ι : Type*} {κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [Fintype κ]
theorem all_orders_at {Cq : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (a : ι → 𝓢(E,ℂ)) (b : κ → 𝓢(E,ℂ)) (x₀ : E)
    (vs : ι → List E) (ws : κ → List E)
    (hvs : ∀ i, (vs i).length = m) (hws : ∀ i, (ws i).length < m)
    {q : E → ℂ} (hq : q.HasTemperateGrowth) (hCq : 0 ≤ Cq)
    (hinv : ∀ x, frozenSymbol (fun i => a i x₀) vs x * q x = 1)
    (hbq : ∀ x, LocalPeetre.weight (m:ℝ) x * ‖q x‖ ≤ Cq)
    {u : 𝓢'(E,F)} (hu : SobolevGerms.At 0 u x₀)
    (hP : ∃ ψ : 𝓢(E,ℂ), (ψ : E → ℂ) =ᶠ[𝓝 x₀] 1 ∧
      smulLeftCLM F ψ (operator a vs u + operator b ws u) = 0) :
    ∀ n : ℕ, SobolevGerms.At (n:ℝ) u x₀ := by
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero] using hu
  | succ n ih =>
    simpa only [Nat.cast_add, Nat.cast_one] using
      gain_at hm a b x₀ vs ws hvs hws hq hCq hinv hbq ih hP
lemma at_of_memSobolev {s : ℝ} {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u) (x₀ : E) :
    SobolevGerms.At s u x₀ := by
  refine ⟨physicalCutoff x₀ 1 one_ne_zero LocalBumps.inner,
    physicalCutoff_one x₀ 1 one_ne_zero _ LocalBumps.inner_one, ?_⟩
  exact LocalBootstrap.multiply_sobolev hu _
omit [MeasurableSpace E] [BorelSpace E] in
lemma physical_inner_compact (x₀ : E) (r : ℝ) (hr : r ≠ 0) :
    HasCompactSupport (physicalCutoff x₀ r hr (LocalBumps.inner : 𝓢(E,ℂ))) := by
  apply (isCompact_closedBall x₀ |r|).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  exact physical_inner_bound x₀ r hr x hx
theorem local_smooth_cutoffs {u : 𝓢'(E,ℂ)}
    (hu : ∀ n : ℕ, ∀ x, SobolevGerms.At (n:ℝ) u x) (x₀ : E) :
    ∃ χ : 𝓢(E,ℂ), (χ : E → ℂ) =ᶠ[𝓝 x₀] 1 ∧
      ∃ v : E → ℂ, ContDiff ℝ ∞ v ∧
        ∀ φ : 𝓢(E,ℂ), smulLeftCLM ℂ χ u φ = ∫ x, φ x * v x := by
  let χ := physicalCutoff x₀ 1 one_ne_zero (LocalBumps.inner : 𝓢(E,ℂ))
  refine ⟨χ, physicalCutoff_one x₀ 1 one_ne_zero _ LocalBumps.inner_one, ?_⟩
  exact SobolevSmooth.smooth_representative (fun n =>
    SobolevGerms.compact_cutoff (hu n) χ (physical_inner_compact x₀ 1 one_ne_zero))
end LocalElliptic
namespace SmoothPatching
open MeasureTheory TemperedDistribution Filter
open scoped SchwartzMap Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma cutoff_rep_ae (f : Lp ℂ 2 (volume : Measure E)) (χ : 𝓢(E,ℂ))
    (v : E → ℂ) (hv : Continuous v)
    (hrep : ∀ φ : 𝓢(E,ℂ), smulLeftCLM ℂ χ (f : 𝓢'(E,ℂ)) φ = ∫ x, φ x * v x) :
    (fun x => χ x * f x) =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp f).locallyIntegrable (by norm_num) |>.continuous_mul χ.continuous)
    hv.locallyIntegrable
  intro φ hφ hφc
  let Φ : 𝓢(E,ℂ) := (hφc.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  have he := hrep Φ
  rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply] at he
  convert he using 1 <;> apply integral_congr_ae <;> filter_upwards [] with x
  · rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth]
    simp [Φ, smul_eq_mul, mul_assoc, mul_left_comm]
  · simp [Φ]
theorem patch (f : Lp ℂ 2 (volume : Measure E))
    (hlocal : ∀ x₀ : E, ∃ χ : 𝓢(E,ℂ), (χ : E → ℂ) =ᶠ[𝓝 x₀] 1 ∧
      ∃ v : E → ℂ, ContDiff ℝ ∞ v ∧
        ∀ φ : 𝓢(E,ℂ), smulLeftCLM ℂ χ (f : 𝓢'(E,ℂ)) φ = ∫ x, φ x * v x) :
    ∃ w : E → ℂ, ContDiff ℝ ∞ w ∧ (f : E → ℂ) =ᵐ[volume] w := by
  classical
  choose χ hχ v hv hrep using hlocal
  have hae (x : E) : (fun y => χ x y * f y) =ᵐ[volume] v x :=
    cutoff_rep_ae f (χ x) (v x) (hv x).continuous (hrep x)
  have hcompat (x y : E) : (fun z => χ y z * v x z) = (fun z => χ x z * v y z) := by
    apply Measure.eq_of_ae_eq (μ := volume) _ ((χ y).continuous.mul (hv x).continuous)
      ((χ x).continuous.mul (hv y).continuous)
    filter_upwards [hae x, hae y] with z hz₁ hz₂
    simp only [Pi.mul_apply]
    rw [←hz₁, ←hz₂]
    ring
  let w : E → ℂ := fun x => v x x
  have hpoint (x y : E) (hy : χ x y = 1) : w y = v x y := by
    have he := congrFun (hcompat x y) y
    have hyy : χ y y = 1 := (hχ y).self_of_nhds
    simpa only [hy,hyy,one_mul] using he.symm
  have hgerm (x : E) : w =ᶠ[𝓝 x] v x := by
    filter_upwards [hχ x] with y hy
    exact hpoint x y hy
  have hw : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hv x).contDiffAt.congr_of_eventuallyEq (hgerm x)
  refine ⟨w,hw,?_⟩
  let U : E → Set E := fun x => interior {y | χ x y = 1}
  have hxU (x : E) : x ∈ U x := mem_interior_iff_mem_nhds.mpr (hχ x)
  obtain ⟨S,hS,hcover⟩ := isLindelof_univ.elim_countable_subcover U
    (fun _ => isOpen_interior) (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨x,hxU x⟩)
  let : Countable S := hS.to_subtype
  have hloc (x : E) : ∀ᵐ y ∂volume, y ∈ U x → f y = w y := by
    filter_upwards [hae x] with y hy
    intro hyU
    have hχy : χ x y = 1 := (show y ∈ {z | χ x z = 1} from interior_subset hyU)
    rw [hχy,one_mul] at hy
    exact hy.trans (hpoint x y hχy).symm
  have hall : ∀ᵐ y ∂volume, ∀ x : S, y ∈ U x → f y = w y :=
    (ae_all_iff).mpr (fun x => hloc x)
  filter_upwards [hall] with y hy
  obtain ⟨x,hxS,hxy⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ y))
  exact hy ⟨x,hxS⟩ hxy
end SmoothPatching
namespace LocalElliptic
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator
open scoped SchwartzMap Topology
variable {E : Type*} {ι : Type*} {κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [Fintype κ]
theorem smooth_of_elliptic_Lp {m : ℕ} (hm : 1 ≤ m)
    (a : E → ι → 𝓢(E,ℂ)) (b : E → κ → 𝓢(E,ℂ))
    (vs : ι → List E) (ws : κ → List E)
    (hvs : ∀ i, (vs i).length = m) (hws : ∀ i, (ws i).length < m)
    (q : E → E → ℂ) (Cq : E → ℝ)
    (hq : ∀ x₀, (q x₀).HasTemperateGrowth) (hCq : ∀ x₀, 0 ≤ Cq x₀)
    (hinv : ∀ x₀ x, frozenSymbol (fun i => a x₀ i x₀) vs x * q x₀ x = 1)
    (hbq : ∀ x₀ x, LocalPeetre.weight (m:ℝ) x * ‖q x₀ x‖ ≤ Cq x₀)
    (f : Lp ℂ 2 (volume : Measure E))
    (hP : ∀ x₀, ∃ ψ : 𝓢(E,ℂ), (ψ : E → ℂ) =ᶠ[𝓝 x₀] 1 ∧
      smulLeftCLM ℂ ψ (operator (a x₀) vs (f : 𝓢'(E,ℂ)) +
        operator (b x₀) ws (f : 𝓢'(E,ℂ))) = 0) :
    ∃ w : E → ℂ, ContDiff ℝ ∞ w ∧ (f : E → ℂ) =ᵐ[volume] w := by
  apply SmoothPatching.patch f
  apply local_smooth_cutoffs
  intro n x₀
  have hf : MemSobolev 0 2 (f : 𝓢'(E,ℂ)) := memSobolev_zero_iff.mpr ⟨f,rfl⟩
  exact all_orders_at hm (a x₀) (b x₀) x₀ vs ws hvs hws
    (hq x₀) (hCq x₀) (hinv x₀) (hbq x₀) (at_of_memSobolev hf x₀) (hP x₀) n
end LocalElliptic
namespace DistributionExpansion
section
open MeasureTheory TemperedDistribution LocalDifferential LineDeriv
open scoped SchwartzMap
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
public abbrev Term (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := 𝓢(E,ℂ) × List E
public def evalTerm (t : Term E) (u : 𝓢'(E,F)) : 𝓢'(E,F) :=
  smulLeftCLM F t.1 (derivative t.2 u)
public def eval (ts : List (Term E)) (u : 𝓢'(E,F)) : 𝓢'(E,F) :=
  (ts.map (fun t => evalTerm t u)).sum
@[simp] lemma eval_nil (u : 𝓢'(E,F)) : eval [] u = 0 := rfl
@[simp] lemma eval_cons (t : Term E) (ts : List (Term E)) (u : 𝓢'(E,F)) :
    eval (t::ts) u = evalTerm t u + eval ts u := rfl
lemma derivative_add (v : E) (u w : 𝓢'(E,F)) :
    ∂_{v} (u+w) = ∂_{v} u + ∂_{v} w :=
  map_add (lineDerivOpCLM ℂ 𝓢'(E,F) v) u w
public def differentiate (v : E) (ts : List (Term E)) : List (Term E) :=
  ts.flatMap (fun t => [(∂_{v} t.1,t.2),(t.1,v::t.2)])
lemma eval_differentiate (v : E) (ts : List (Term E)) (u : 𝓢'(E,F)) :
    eval (differentiate v ts) u = ∂_{v} (eval ts u) := by
  induction ts with
  | nil => simp [differentiate]
  | cons t ts ih =>
    change evalTerm (∂_{v} t.1,t.2) u +
      (evalTerm (t.1,v::t.2) u + eval (differentiate v ts) u) =
      ∂_{v} (evalTerm t u + eval ts u)
    rw [ih,derivative_add]
    simp only [evalTerm,derivative_cons,derivative_multiply]
    abel
lemma differentiate_order {k : ℕ} (v : E) (ts : List (Term E))
    (hts : ∀ t ∈ ts, t.2.length ≤ k) :
    ∀ t ∈ differentiate v ts, t.2.length ≤ k+1 := by
  intro t ht
  obtain ⟨t',ht',ht⟩ := List.mem_flatMap.mp ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact (hts t' ht').trans (Nat.le_succ _)
  · simpa using Nat.succ_le_succ (hts t' ht')
public def lower : List E → 𝓢(E,ℂ) → List (Term E)
  | [], _ => []
  | v::vs, a => (∂_{v} a,vs) :: differentiate v (lower vs a)
lemma derivative_multiply_expansion (vs : List E) (a : 𝓢(E,ℂ)) (u : 𝓢'(E,F)) :
    derivative vs (smulLeftCLM F a u) =
      smulLeftCLM F a (derivative vs u) + eval (lower vs a) u := by
  induction vs with
  | nil => simp [lower]
  | cons v vs ih =>
    simp only [derivative_cons,lower,eval_cons,eval_differentiate]
    rw [ih]
    rw [derivative_add,derivative_multiply]
    simp only [evalTerm]
    abel
lemma lower_order (vs : List E) (a : 𝓢(E,ℂ)) :
    ∀ t ∈ lower vs a, t.2.length < vs.length := by
  induction vs with
  | nil => simp [lower]
  | cons v vs ih =>
    intro t ht
    simp only [lower,List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp
    · obtain ⟨t',ht',ht⟩ := List.mem_flatMap.mp ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact (ih t' ht').trans (Nat.lt_succ_self _)
      · simpa using Nat.succ_lt_succ (ih t' ht')
end
section
open TemperedDistribution LocalDifferential LineDeriv
open scoped SchwartzMap
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
lemma eval_append (ts ss : List (Term E)) (u : 𝓢'(E,F)) :
    eval (ts++ss) u = eval ts u + eval ss u := by
  simp [eval]
lemma eval_flatten (tss : List (List (Term E))) (u : 𝓢'(E,F)) :
    eval tss.flatten u = (tss.map (fun ts => eval ts u)).sum := by
  induction tss with
  | nil => rfl
  | cons ts tss ih =>
    simpa only [List.flatten_cons,eval_append,List.map_cons,List.sum_cons] using
      congrArg (fun z => eval ts u+z) ih
lemma eval_ofFn {N : ℕ} (ts : Fin N → Term E) (u : 𝓢'(E,F)) :
    eval (List.ofFn ts) u = ∑ i, evalTerm (ts i) u := by
  simp [eval,List.map_ofFn,List.sum_ofFn]
lemma eval_eq_sum (ts : List (Term E)) (u : 𝓢'(E,F)) :
    eval ts u = ∑ i : Fin ts.length, evalTerm ts[i.val] u := by
  simpa only [List.ofFn_getElem] using eval_ofFn (fun i : Fin ts.length => ts[i.val]) u
lemma eval_flatten_ofFn {N : ℕ} (tss : Fin N → List (Term E)) (u : 𝓢'(E,F)) :
    eval (List.ofFn tss).flatten u = ∑ i, eval (tss i) u := by
  rw [eval_flatten,List.map_ofFn,List.sum_ofFn]
  rfl
public def divergence {N : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (u : 𝓢'(E,F)) : 𝓢'(E,F) := ∑ i, derivative (vs i) (smulLeftCLM F (a i) u)
public def lowerTerms {N M : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (b : Fin M → 𝓢(E,ℂ)) (ws : Fin M → List E) : List (Term E) :=
  (List.ofFn (fun i => lower (vs i) (a i))).flatten ++
  (List.ofFn (fun i => (b i,ws i) :: lower (ws i) (b i))).flatten
lemma divergence_expansion {N M : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (b : Fin M → 𝓢(E,ℂ)) (ws : Fin M → List E) (u : 𝓢'(E,F)) :
    divergence a vs u + divergence b ws u =
      (∑ i, smulLeftCLM F (a i) (derivative (vs i) u)) + eval (lowerTerms a vs b ws) u := by
  simp only [divergence,derivative_multiply_expansion,Finset.sum_add_distrib,
    lowerTerms,eval_append,eval_flatten_ofFn,eval_cons,evalTerm]
  abel
lemma lowerTerms_order {N M m : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (b : Fin M → 𝓢(E,ℂ)) (ws : Fin M → List E)
    (hvs : ∀ i, (vs i).length = m) (hws : ∀ i, (ws i).length < m) :
    ∀ t ∈ lowerTerms a vs b ws, t.2.length < m := by
  intro t ht
  simp only [lowerTerms,List.mem_append,List.mem_flatten,List.mem_ofFn] at ht
  rcases ht with ⟨ts,⟨i,rfl⟩,ht⟩ | ⟨ts,⟨i,rfl⟩,ht⟩
  · simpa only [hvs i] using lower_order (vs i) (a i) t ht
  · simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hws i
    · exact (lower_order (ws i) (b i) t ht).trans (hws i)
end
section
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator
open scoped SchwartzMap Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem smooth_of_divergence_Lp {N M m : ℕ} (hm : 1 ≤ m)
    (a : E → Fin N → 𝓢(E,ℂ)) (b : E → Fin M → 𝓢(E,ℂ))
    (vs : Fin N → List E) (ws : Fin M → List E)
    (hvs : ∀ i, (vs i).length = m) (hws : ∀ i, (ws i).length < m)
    (q : E → E → ℂ) (Cq : E → ℝ)
    (hq : ∀ x₀, (q x₀).HasTemperateGrowth) (hCq : ∀ x₀, 0 ≤ Cq x₀)
    (hinv : ∀ x₀ x, frozenSymbol (fun i => a x₀ i x₀) vs x * q x₀ x = 1)
    (hbq : ∀ x₀ x, LocalPeetre.weight (m:ℝ) x * ‖q x₀ x‖ ≤ Cq x₀)
    (f : Lp ℂ 2 (volume : Measure E))
    (hP : ∀ x₀, ∃ ψ : 𝓢(E,ℂ), (ψ : E → ℂ) =ᶠ[𝓝 x₀] 1 ∧
      smulLeftCLM ℂ ψ (divergence (a x₀) vs (f : 𝓢'(E,ℂ)) +
        divergence (b x₀) ws (f : 𝓢'(E,ℂ))) = 0) :
    ∃ w : E → ℂ, ContDiff ℝ ∞ w ∧ (f : E → ℂ) =ᵐ[volume] w := by
  classical
  apply SmoothPatching.patch f
  apply LocalElliptic.local_smooth_cutoffs
  intro n x₀
  let ts := lowerTerms (a x₀) vs (b x₀) ws
  let c : Fin ts.length → 𝓢(E,ℂ) := fun i => (ts[i.val]).1
  let zs : Fin ts.length → List E := fun i => (ts[i.val]).2
  have hzs (i : Fin ts.length) : (zs i).length < m :=
    lowerTerms_order (a x₀) vs (b x₀) ws hvs hws _ (List.getElem_mem i.isLt)
  have he : operator (a x₀) vs (f : 𝓢'(E,ℂ)) + operator c zs (f : 𝓢'(E,ℂ)) =
      divergence (a x₀) vs (f : 𝓢'(E,ℂ)) + divergence (b x₀) ws (f : 𝓢'(E,ℂ)) := by
    rw [divergence_expansion,operator_apply,operator_apply]
    rw [eval_eq_sum]
    rfl
  have hf : MemSobolev 0 2 (f : 𝓢'(E,ℂ)) := memSobolev_zero_iff.mpr ⟨f,rfl⟩
  apply LocalElliptic.all_orders_at hm (a x₀) c x₀ vs zs hvs hzs
    (hq x₀) (hCq x₀) (hinv x₀) (hbq x₀) (LocalElliptic.at_of_memSobolev hf x₀) _ n
  simpa only [he] using hP x₀
end
open MeasureTheory TemperedDistribution LocalDifferential LineDeriv
open scoped SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def testDerivative : List E → 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | v::vs => (testDerivative vs).comp (lineDerivOpCLM ℂ 𝓢(E,ℂ) v)
lemma derivative_pairing (vs : List E) (u : 𝓢'(E,ℂ)) (φ : 𝓢(E,ℂ)) :
    derivative vs u φ = (-1:ℂ)^vs.length * u (testDerivative vs φ) := by
  induction vs generalizing φ with
  | nil => simp [testDerivative]
  | cons v vs ih =>
    rw [derivative_cons,TemperedDistribution.lineDerivOp_apply_apply,ih]
    simp only [List.length_cons,pow_succ,testDerivative,ContinuousLinearMap.comp_apply,map_neg]
    change (-1:ℂ)^vs.length * -u (testDerivative vs (∂_{v} φ)) =
      ((-1:ℂ)^vs.length * -1) * u (testDerivative vs (∂_{v} φ))
    ring
public def testOperator {N : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (φ : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  ∑ i, (-1:ℂ)^(vs i).length • product (a i) (testDerivative (vs i) φ)
lemma divergence_pairing {N : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (u : 𝓢'(E,ℂ)) (φ : 𝓢(E,ℂ)) :
    divergence a vs u φ = u (testOperator a vs φ) := by
  simp only [divergence,sum_apply,derivative_pairing,
    TemperedDistribution.smulLeftCLM_apply_apply,testOperator,map_sum,map_smul,smul_eq_mul]
  rfl
lemma localized_vanishes {N M : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (b : Fin M → 𝓢(E,ℂ)) (ws : Fin M → List E) (χ : 𝓢(E,ℂ))
    (u : 𝓢'(E,ℂ))
    (hweak : ∀ φ : 𝓢(E,ℂ), u (testOperator a vs (product χ φ) +
      testOperator b ws (product χ φ)) = 0) :
    smulLeftCLM ℂ χ (divergence a vs u + divergence b ws u) = 0 := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply,add_apply,
    divergence_pairing,divergence_pairing,←map_add]
  exact hweak φ
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma localized_vanishes_Lp {N M : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (b : Fin M → 𝓢(E,ℂ)) (ws : Fin M → List E) (χ : 𝓢(E,ℂ))
    (f : Lp ℂ 2 (volume : Measure E))
    (hweak : ∀ φ : 𝓢(E,ℂ), (∫ x,
      (testOperator a vs (product χ φ) x + testOperator b ws (product χ φ) x) * f x) = 0) :
    smulLeftCLM ℂ χ (divergence a vs (f : 𝓢'(E,ℂ)) +
      divergence b ws (f : 𝓢'(E,ℂ))) = 0 := by
  apply localized_vanishes
  intro φ
  rw [Lp.toTemperedDistribution_apply]
  exact hweak φ
end DistributionExpansion
namespace SchwartzOperator
section
open LocalDifferential LineDeriv
open scoped SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public abbrev Term (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := 𝓢(E,ℂ) × List E
public def derivative : List E → 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | v::vs => (lineDerivOpCLM ℂ 𝓢(E,ℂ) v).comp (derivative vs)
@[simp] lemma derivative_nil (φ : 𝓢(E,ℂ)) : derivative [] φ = φ := rfl
@[simp] lemma derivative_cons (v : E) (vs : List E) (φ : 𝓢(E,ℂ)) :
    derivative (v::vs) φ = ∂_{v} (derivative vs φ) := rfl
lemma derivative_append (vs ws : List E) (φ : 𝓢(E,ℂ)) :
    derivative (vs++ws) φ = derivative vs (derivative ws φ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,derivative_cons,ih]
public def term (t : Term E) : 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ t.1).comp (derivative t.2)
public def operator (ts : List (Term E)) : 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ) := (ts.map term).sum
@[simp] lemma term_apply (t : Term E) (φ : 𝓢(E,ℂ)) :
    term t φ = product t.1 (derivative t.2 φ) := rfl
@[simp] lemma operator_nil (φ : 𝓢(E,ℂ)) : operator [] φ = 0 := rfl
@[simp] lemma operator_cons (t : Term E) (ts : List (Term E)) (φ : 𝓢(E,ℂ)) :
    operator (t::ts) φ = term t φ + operator ts φ := rfl
lemma operator_append (ts ss : List (Term E)) (φ : 𝓢(E,ℂ)) :
    operator (ts++ss) φ = operator ts φ + operator ss φ := by
  simp only [operator,List.map_append,List.sum_append,add_apply]
lemma operator_map_coefficient (a : 𝓢(E,ℂ)) (ts : List (Term E)) (φ : 𝓢(E,ℂ)) :
    operator (ts.map (fun t => (product a t.1,t.2))) φ = product a (operator ts φ) := by
  induction ts with
  | nil => simp [product]
  | cons t ts ih =>
    simp only [List.map_cons,operator_cons,term_apply,ih]
    ext x
    simp only [product_apply,add_apply]
    ring
public def differentiate (v : E) (ts : List (Term E)) : List (Term E) :=
  ts.flatMap (fun t => [(∂_{v} t.1,t.2),(t.1,v::t.2)])
lemma operator_differentiate (v : E) (ts : List (Term E)) (φ : 𝓢(E,ℂ)) :
    operator (differentiate v ts) φ = ∂_{v} (operator ts φ) := by
  induction ts with
  | nil => simp [differentiate]
  | cons t ts ih =>
    change term (∂_{v} t.1,t.2) φ +
      (term (t.1,v::t.2) φ + operator (differentiate v ts) φ) =
      ∂_{v} (term t φ + operator ts φ)
    rw [ih,lineDerivOp_add]
    simp only [term_apply,derivative_cons,schwartz_product_derivative]
    abel
public def lower : List E → 𝓢(E,ℂ) → List (Term E)
  | [], _ => []
  | v::vs, a => (∂_{v} a,vs) :: differentiate v (lower vs a)
lemma derivative_product (vs : List E) (a φ : 𝓢(E,ℂ)) :
    derivative vs (product a φ) = product a (derivative vs φ) + operator (lower vs a) φ := by
  induction vs with
  | nil => simp [lower]
  | cons v vs ih =>
    simp only [derivative_cons,lower,operator_cons,operator_differentiate]
    rw [ih,lineDerivOp_add,schwartz_product_derivative]
    simp only [term_apply]
    abel
lemma lower_order (vs : List E) (a : 𝓢(E,ℂ)) :
    ∀ t ∈ lower vs a, t.2.length < vs.length := by
  induction vs with
  | nil => simp [lower]
  | cons v vs ih =>
    intro t ht
    simp only [lower,List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp
    · obtain ⟨t',ht',ht⟩ := List.mem_flatMap.mp ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact (ih t' ht').trans (Nat.lt_succ_self _)
      · simpa using Nat.succ_lt_succ (ih t' ht')
lemma operator_append_directions (ts : List (Term E)) (ws : List E) (φ : 𝓢(E,ℂ)) :
    operator (ts.map (fun t => (t.1,t.2++ws))) φ = operator ts (derivative ws φ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons,operator_cons,term_apply,derivative_append,ih]
public def composeLower (t s : Term E) : List (Term E) :=
  (lower t.2 s.1).map (fun r => (product t.1 r.1,r.2++s.2))
public def composeTerm (t s : Term E) : List (Term E) :=
  (product t.1 s.1,t.2++s.2)::composeLower t s
lemma operator_composeTerm (t s : Term E) (φ : 𝓢(E,ℂ)) :
    operator (composeTerm t s) φ = term t (term s φ) := by
  rw [composeTerm,operator_cons,term_apply,term_apply,term_apply,derivative_append,
    derivative_product]
  have he : composeLower t s =
      ((lower t.2 s.1).map (fun r => (r.1,r.2++s.2))).map (fun r => (product t.1 r.1,r.2)) := by
    simp [composeLower,List.map_map,Function.comp_def]
  rw [he,operator_map_coefficient,operator_append_directions]
  ext x
  simp only [product_apply,add_apply]
  ring
lemma composeLower_order (t s : Term E) :
    ∀ r ∈ composeLower t s, r.2.length < t.2.length+s.2.length := by
  intro r hr
  change r ∈ (lower t.2 s.1).map (fun r => (product t.1 r.1,r.2++s.2)) at hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  simpa only [List.length_append] using Nat.add_lt_add_right (lower_order t.2 s.1 z hz) s.2.length
lemma composeTerm_order (t s : Term E) :
    ∀ r ∈ composeTerm t s, r.2.length ≤ t.2.length+s.2.length := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · simp
  · exact (composeLower_order t s r hr).le
public def compose (ts ss : List (Term E)) : List (Term E) :=
  ts.flatMap (fun t => ss.flatMap (composeTerm t))
public def principalCompose (ts ss : List (Term E)) : List (Term E) :=
  ts.flatMap (fun t => ss.map (fun s => (product t.1 s.1,t.2++s.2)))
public def lowerCompose (ts ss : List (Term E)) : List (Term E) :=
  ts.flatMap (fun t => ss.flatMap (composeLower t))
lemma operator_compose_fixed (t : Term E) (ss : List (Term E)) (φ : 𝓢(E,ℂ)) :
    operator (ss.flatMap (composeTerm t)) φ = term t (operator ss φ) := by
  induction ss with
  | nil => simp [product]
  | cons s ss ih =>
    simp only [List.flatMap_cons,operator_append,operator_composeTerm,ih,operator_cons,map_add]
lemma operator_compose (ts ss : List (Term E)) (φ : 𝓢(E,ℂ)) :
    operator (compose ts ss) φ = operator ts (operator ss φ) := by
  induction ts with
  | nil => simp [compose]
  | cons t ts ih =>
    simp only [compose,List.flatMap_cons,operator_append,operator_compose_fixed,operator_cons]
    exact congrArg (fun z => term t (operator ss φ)+z) ih
lemma operator_compose_split_fixed (t : Term E) (ss : List (Term E)) (φ : 𝓢(E,ℂ)) :
    operator (ss.flatMap (composeTerm t)) φ =
      operator (ss.map (fun s => (product t.1 s.1,t.2++s.2))) φ +
      operator (ss.flatMap (composeLower t)) φ := by
  induction ss with
  | nil => simp [product]
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.map_cons,operator_append,operator_cons,composeTerm,ih]
    abel
lemma operator_compose_split (ts ss : List (Term E)) (φ : 𝓢(E,ℂ)) :
    operator (compose ts ss) φ =
      operator (principalCompose ts ss) φ + operator (lowerCompose ts ss) φ := by
  induction ts with
  | nil => simp [compose,principalCompose,lowerCompose]
  | cons t ts ih =>
    simp only [compose,principalCompose,lowerCompose,List.flatMap_cons,operator_append]
    rw [operator_compose_split_fixed]
    change (_+_) + operator (compose ts ss) φ = _
    rw [ih]
    abel
lemma principalCompose_order {m n : ℕ} (ts ss : List (Term E))
    (ht : ∀ t ∈ ts, t.2.length=m) (hs : ∀ s ∈ ss, s.2.length=n) :
    ∀ r ∈ principalCompose ts ss, r.2.length=m+n := by
  intro r hr
  change r ∈ ts.flatMap _ at hr
  obtain ⟨t,hts,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨s,hss,rfl⟩ := List.mem_map.mp hr
  simp [ht t hts,hs s hss]
lemma lowerCompose_order {m n : ℕ} (ts ss : List (Term E))
    (ht : ∀ t ∈ ts, t.2.length=m) (hs : ∀ s ∈ ss, s.2.length=n) :
    ∀ r ∈ lowerCompose ts ss, r.2.length < m+n := by
  intro r hr
  change r ∈ ts.flatMap _ at hr
  obtain ⟨t,hts,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨s,hss,hr⟩ := List.mem_flatMap.mp hr
  simpa only [ht t hts,hs s hss] using composeLower_order t s r hr
lemma compose_order {m n : ℕ} (ts ss : List (Term E))
    (ht : ∀ t ∈ ts, t.2.length ≤ m) (hs : ∀ s ∈ ss, s.2.length ≤ n) :
    ∀ r ∈ compose ts ss, r.2.length ≤ m+n := by
  intro r hr
  change r ∈ ts.flatMap _ at hr
  obtain ⟨t,hts,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨s,hss,hr⟩ := List.mem_flatMap.mp hr
  exact (composeTerm_order t s r hr).trans (Nat.add_le_add (ht t hts) (hs s hss))
public def negTerms (ts : List (Term E)) : List (Term E) := ts.map (fun t => (-t.1,t.2))
lemma operator_negTerms (ts : List (Term E)) (φ : 𝓢(E,ℂ)) :
    operator (negTerms ts) φ = -operator ts φ := by
  induction ts with
  | nil => simp [negTerms]
  | cons t ts ih =>
    change term (-t.1,t.2) φ + operator (negTerms ts) φ = -(term t φ + operator ts φ)
    rw [ih]
    ext x
    simp only [term_apply,product_apply,add_apply,neg_apply]
    ring
public def secondOrderRemainder (ts us : List (Term E)) : List (Term E) :=
  lowerCompose ts ts ++ compose ts us ++ compose us ts ++ compose us us ++ negTerms (ts++us)
lemma secondOrder_square_expansion (ts us : List (Term E)) (φ : 𝓢(E,ℂ)) :
    operator (ts++us) (operator (ts++us) φ-φ) =
      operator (principalCompose ts ts) φ + operator (secondOrderRemainder ts us) φ := by
  rw [operator_append,map_sub,map_sub]
  simp only [operator_append,map_add]
  rw [←operator_compose ts ts,←operator_compose ts us,←operator_compose us ts,
    ←operator_compose us us,operator_compose_split ts ts]
  simp only [secondOrderRemainder,operator_append,operator_negTerms]
  abel
lemma secondOrderRemainder_order (ts us : List (Term E))
    (ht : ∀ t ∈ ts, t.2.length=2) (hu : ∀ t ∈ us, t.2.length ≤ 1) :
    ∀ r ∈ secondOrderRemainder ts us, r.2.length < 4 := by
  intro r hr
  simp only [secondOrderRemainder,List.mem_append] at hr
  rcases hr with (((hr|hr)|hr)|hr)|hr
  · exact lowerCompose_order ts ts ht ht r hr
  · exact (compose_order ts us (fun t h => (ht t h).le) hu r hr).trans_lt (by decide)
  · exact (compose_order us ts hu (fun t h => (ht t h).le) r hr).trans_lt (by decide)
  · exact (compose_order us us hu hu r hr).trans_lt (by decide)
  · change r ∈ (ts++us).map _ at hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hz with hz|hz
    · simp only [ht z hz]; decide
    · exact (hu z hz).trans_lt (by decide)
end
open MeasureTheory TemperedDistribution LocalDifferential LineDeriv
open scoped SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma testDerivative_append (vs ws : List E) (φ : 𝓢(E,ℂ)) :
    DistributionExpansion.testDerivative (vs++ws) φ =
      DistributionExpansion.testDerivative ws (DistributionExpansion.testDerivative vs φ) := by
  induction vs generalizing φ with
  | nil => rfl
  | cons v vs ih =>
    simpa only [List.cons_append,DistributionExpansion.testDerivative,
      ContinuousLinearMap.comp_apply] using ih ((lineDerivOpCLM ℂ 𝓢(E,ℂ) v) φ)
lemma testDerivative_reverse (vs : List E) (φ : 𝓢(E,ℂ)) :
    DistributionExpansion.testDerivative vs.reverse φ = derivative vs φ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.reverse_cons,testDerivative_append,ih]
    rfl
public def adjointTerm (t : Term E) (u : 𝓢'(E,ℂ)) : 𝓢'(E,ℂ) :=
  LocalDifferential.derivative t.2.reverse
    (smulLeftCLM ℂ ((-1:ℂ)^t.2.length • t.1 : 𝓢(E,ℂ)) u)
lemma adjointTerm_pairing (t : Term E) (u : 𝓢'(E,ℂ)) (φ : 𝓢(E,ℂ)) :
    adjointTerm t u φ = u (term t φ) := by
  rw [adjointTerm,DistributionExpansion.derivative_pairing,List.length_reverse,
    TemperedDistribution.smulLeftCLM_apply_apply,testDerivative_reverse]
  change (-1:ℂ)^t.2.length * u (product ((-1:ℂ)^t.2.length • t.1) (derivative t.2 φ)) = _
  have he : product ((-1:ℂ)^t.2.length • t.1) (derivative t.2 φ) =
      (-1:ℂ)^t.2.length • product t.1 (derivative t.2 φ) := by
    ext x
    simp [product_apply,smul_eq_mul,mul_assoc]
  rw [he,map_smul,smul_eq_mul,←mul_assoc,←mul_pow]
  simp only [neg_one_mul,neg_neg,one_pow,one_mul,term_apply]
public def adjoint (ts : List (Term E)) (u : 𝓢'(E,ℂ)) : 𝓢'(E,ℂ) :=
  (ts.map (fun t => adjointTerm t u)).sum
lemma adjoint_pairing (ts : List (Term E)) (u : 𝓢'(E,ℂ)) (φ : 𝓢(E,ℂ)) :
    adjoint ts u φ = u (operator ts φ) := by
  induction ts with
  | nil => simp [adjoint]
  | cons t ts ih =>
    change adjointTerm t u φ + adjoint ts u φ = u (term t φ + operator ts φ)
    rw [adjointTerm_pairing,ih,map_add]
lemma adjoint_ofFn {N : ℕ} (ts : Fin N → Term E) (u : 𝓢'(E,ℂ)) :
    adjoint (List.ofFn ts) u = DistributionExpansion.divergence
      (fun i => (-1:ℂ)^(ts i).2.length • (ts i).1)
      (fun i => (ts i).2.reverse) u := by
  simp [adjoint,List.map_ofFn,List.sum_ofFn,DistributionExpansion.divergence,adjointTerm]
lemma adjoint_eq_divergence (ts : List (Term E)) (u : 𝓢'(E,ℂ)) :
    adjoint ts u = DistributionExpansion.divergence
      (fun i : Fin ts.length => (-1:ℂ)^(ts[i.val]).2.length • (ts[i.val]).1)
      (fun i : Fin ts.length => (ts[i.val]).2.reverse) u := by
  simpa only [List.ofFn_getElem] using adjoint_ofFn (fun i : Fin ts.length => ts[i.val]) u
lemma localized_adjoint_vanishes (ts ss : List (Term E)) (χ : 𝓢(E,ℂ)) (u : 𝓢'(E,ℂ))
    (hweak : ∀ φ : 𝓢(E,ℂ), u (operator ts (product χ φ) + operator ss (product χ φ)) = 0) :
    smulLeftCLM ℂ χ (adjoint ts u + adjoint ss u) = 0 := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply,add_apply,
    adjoint_pairing,adjoint_pairing,←map_add]
  exact hweak φ
end SchwartzOperator
namespace LocalSymbol
section
open Function
open scoped Real ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma rpow_growth {f : E → ℝ} (hf : f.HasTemperateGrowth) (hf_one : ∀ x, 1 ≤ f x)
    (r : ℝ) : (fun x => f x ^ r).HasTemperateGrowth := by
  set t := {y : ℝ | 1 / 2 < y}
  have ht : Set.range f ⊆ t := by
    rintro - ⟨y, rfl⟩
    simp only [Set.mem_ofPred_eq, t]
    exact lt_of_lt_of_le (by norm_num) (hf_one y)
  have hdiff : ContDiffOn ℝ ∞ (fun x ↦ x ^ r) t :=
    contDiffOn_fun_id.rpow_const_of_ne fun x hx ↦ (lt_trans (by norm_num) hx).ne'
  have hunique : UniqueDiffOn ℝ t := (isOpen_lt' (1 / 2)).uniqueDiffOn
  apply HasTemperateGrowth.comp' ht hunique hdiff _ hf
  intro N
  obtain ⟨k, hk⟩ := exists_nat_ge (max r <| (N - r) * Real.log 2 / (Real.log (3 / 2)))
  have hk₁ : r ≤ k := le_sup_left.trans hk
  have hk₂ : Real.log 2 * (N - r) ≤ (Real.log (3 / 2)) * k := by
    have := le_sup_right.trans hk
    field_simp at this
    grind
  use k, ∑ k ∈ Finset.range (N + 1), ‖Polynomial.eval r (descPochhammer ℝ k)‖, by positivity
  intro n hn x hx
  have : ContDiffAt ℝ n (fun x ↦ x ^ r) x :=
    Real.contDiffAt_rpow_const <| Or.inl (lt_trans (by norm_num) hx).ne'
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv hunique this hx, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul]
  gcongr 1
  · have : n ∈ Finset.range (N + 1) := by grind
    apply Finset.single_le_sum (fun _ _ ↦ by positivity) this
  have hx' : 1 / 2 < x := by simpa [t] using hx
  have hx'' : 0 < x := lt_of_lt_of_le (by norm_num) hx'.le
  simp only [Real.norm_eq_abs]
  apply (Real.abs_rpow_le_abs_rpow _ _).trans
  by_cases! h : 0 ≤ r - n
  · have : r - n ≤ k := by simpa using hk₁.trans (by simp)
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (by simp) h).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) this)
  have h : 0 < n - r := by grind
  calc
    _ = x ^ (-(n - r)) := by
      rw [neg_sub]
      congr
      simpa using hx''.le
    _ ≤ (2 : ℝ) ^ (n - r) := by
      simp only [one_div, Set.mem_ofPred_eq, t] at hx
      rw [Real.rpow_neg_eq_inv_rpow]
      gcongr
      exact ((inv_lt_comm₀ hx'' (by norm_num)).mpr hx).le
    _ = Real.exp (Real.log 2 * (n - r)) := by
      rw [Real.rpow_def_of_pos]
      norm_num
    _ ≤ Real.exp (Real.log (3 / 2) * k) := by
      gcongr 1
      apply le_trans _ hk₂
      gcongr
    _ ≤ (3 / 2) ^ k := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos]
      norm_num
    _ ≤ _ := by
      gcongr
      grind
public def quadratic (A : E →L[ℝ] E) (x : E) : ℝ := inner ℝ x (A x)
public def principal (A : E →L[ℝ] E) (x : E) : ℂ := Complex.ofReal (quadratic A x)^2
public def regularized (A : E →L[ℝ] E) (x : E) : ℂ := 1+principal A x
public def inverseSymbol (A : E →L[ℝ] E) (x : E) : ℂ :=
  Complex.ofReal (1+quadratic A x ^ 2)⁻¹
lemma quadratic_growth (A : E →L[ℝ] E) : (quadratic A).HasTemperateGrowth := by
  unfold quadratic
  exact (innerSL ℝ).bilinear_hasTemperateGrowth (by fun_prop) A.hasTemperateGrowth
lemma principal_growth (A : E →L[ℝ] E) : (principal A).HasTemperateGrowth := by
  exact ((Complex.ofRealCLM.hasTemperateGrowth).comp (quadratic_growth A)).pow 2
lemma regularized_growth (A : E →L[ℝ] E) : (regularized A).HasTemperateGrowth := by
  exact (Function.HasTemperateGrowth.const _).add (principal_growth A)
lemma inverseSymbol_growth (A : E →L[ℝ] E) : (inverseSymbol A).HasTemperateGrowth := by
  have hf : (fun x => 1+quadratic A x^2).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).add ((quadratic_growth A).pow 2)
  have hp := rpow_growth hf (by intro x; nlinarith [sq_nonneg (quadratic A x)]) (-1)
  convert (Complex.ofRealCLM.hasTemperateGrowth).comp hp using 1
  ext x
  simp [inverseSymbol, Real.rpow_neg_one]
lemma inverse_identity (A : E →L[ℝ] E) (x : E) :
    regularized A x * inverseSymbol A x = 1 := by
  have hp : 0 < 1+quadratic A x^2 := by positivity
  change (1+Complex.ofReal (quadratic A x)^2) *
    Complex.ofReal ((1+quadratic A x^2)⁻¹) = 1
  rw [←Complex.ofReal_pow, ←Complex.ofReal_one, ←Complex.ofReal_add,
    ←Complex.ofReal_mul, mul_inv_cancel₀ hp.ne']
lemma inverse_order_bound (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x, c*‖x‖^2 ≤ quadratic A x) (x : E) :
    (1+‖x‖^2)^((4:ℝ)/2) * ‖inverseSymbol A x‖ ≤ 2*(1+c⁻¹^2) := by
  have h1 : 0 < 1+quadratic A x^2 := by positivity
  have h2 : 0 ≤ quadratic A x := (by positivity : 0 ≤ c*‖x‖^2).trans (hA x)
  have h3 : ‖x‖^2 ≤ c⁻¹*quadratic A x := by
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hc).mpr
    simpa [mul_comm] using hA x
  have h4 : ‖x‖^4 ≤ c⁻¹^2*quadratic A x^2 := by
    nlinarith [(sq_le_sq₀ (by positivity : 0 ≤ ‖x‖^2) (by positivity : 0 ≤ c⁻¹*quadratic A x)).mpr h3]
  have h5 : (1+‖x‖^2)^2 ≤ 2*(1+‖x‖^4) := by nlinarith [sq_nonneg (1-‖x‖^2)]
  have hb : (1+‖x‖^2)^2 ≤ (2*(1+c⁻¹^2))*(1+quadratic A x^2) := by
    nlinarith [sq_nonneg c⁻¹, sq_nonneg (quadratic A x), mul_nonneg (sq_nonneg c⁻¹) (sq_nonneg (quadratic A x))]
  norm_num only [show (4:ℝ)/2=2 by norm_num, Real.rpow_two]
  rw [inverseSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ←div_eq_mul_inv]
  exact (div_le_iff₀ h1).mpr hb
end
open Metric
open scoped Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma exists_coercivity (A : E →L[ℝ] E)
    (hA : ∀ x : E, x ≠ 0 → 0 < quadratic A x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c*‖x‖^2 ≤ quadratic A x := by
  obtain ⟨c,hc,hbound⟩ := (isCompact_sphere (0:E) 1).exists_forall_le'
    (quadratic_growth A).1.continuous.continuousOn (fun y hy => hA y (by
      intro he
      simp [he] at hy))
  refine ⟨c,hc,?_⟩
  intro x
  by_cases hx : x=0
  · simp [hx,quadratic]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hxunit : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hn]
  have he := hbound _ hxunit
  have hq : quadratic A (‖x‖⁻¹ • x) = ‖x‖⁻¹^2 * quadratic A x := by
    simp only [quadratic, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hq] at he
  have hp := mul_le_mul_of_nonneg_right he (sq_nonneg ‖x‖)
  have heq : (‖x‖⁻¹^2 * quadratic A x) * ‖x‖^2 = quadratic A x := by
    field_simp [hn]
  rwa [heq] at hp
end LocalSymbol
namespace FourthOrderSymbol
open LocalDifferential LocalSymbol
open scoped BigOperators Real
variable {E : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
lemma symbol_append (vs ws : List E) (x : E) :
    symbol (vs++ws) x = symbol vs x * symbol ws x := by
  induction vs with
  | nil => simp [symbol]
  | cons v vs ih => simp only [List.cons_append,symbol,ih]; ring
lemma symbol_pair (v w x : E) :
    symbol [v,w] x = -((2*Real.pi : ℝ)^2 : ℂ) *
      (inner ℝ x v : ℂ) * (inner ℝ x w : ℂ) := by
  simp only [symbol,one_mul]
  push_cast
  calc
    _ = (2*(Real.pi : ℂ))^2 * Complex.I^2 *
      (inner ℝ x v : ℂ) * (inner ℝ x w : ℂ) := by ring
    _ = _ := by rw [Complex.I_sq]; ring
lemma quadratic_expansion (e : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (x : E) :
    quadratic A x = ∑ i, ∑ j, inner ℝ (e i) (A (e j)) * inner ℝ x (e i) * inner ℝ x (e j) := by
  have he : A x = ∑ j, inner ℝ x (e j) • A (e j) := by
    calc
      A x = A (∑ j, inner ℝ x (e j) • e j) := by
        congr 1
        simpa only [real_inner_comm] using (e.sum_repr' x).symm
      _ = _ := by simp only [map_sum,map_smul]
  rw [quadratic,he,inner_sum]
  simp only [real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← e.sum_inner_mul_inner x (A (e j)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma second_symbol (e : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (x : E) :
    (∑ p : ι×ι, (inner ℝ (e p.1) (A (e p.2)) : ℂ) * symbol [e p.1,e p.2] x) =
      -((2*Real.pi : ℝ)^2 : ℂ) * (quadratic A x : ℂ) := by
  simp_rw [symbol_pair]
  rw [quadratic_expansion e A x]
  push_cast
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring
lemma fourth_symbol (e : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (x : E) :
    (∑ p : (ι×ι)×(ι×ι),
      ((inner ℝ (e p.1.1) (A (e p.1.2)) : ℂ) *
        (inner ℝ (e p.2.1) (A (e p.2.2)) : ℂ)) *
        symbol [e p.1.1,e p.1.2,e p.2.1,e p.2.2] x) =
      principal (((2*Real.pi)^2) • A) x := by
  have hsym (p q : ι×ι) : symbol [e p.1,e p.2,e q.1,e q.2] x =
      symbol [e p.1,e p.2] x * symbol [e q.1,e q.2] x :=
    symbol_append [e p.1,e p.2] [e q.1,e q.2] x
  simp_rw [hsym]
  simp only [Fintype.sum_prod_type]
  have he : (∑ p : ι×ι, (inner ℝ (e p.1) (A (e p.2)) : ℂ) * symbol [e p.1,e p.2] x)^2 =
      (∑ i, ∑ j, ∑ k, ∑ l,
        ((inner ℝ (e i) (A (e j)) : ℂ) * (inner ℝ (e k) (A (e l)) : ℂ)) *
        (symbol [e i,e j] x * symbol [e k,e l] x)) := by
    rw [pow_two,Fintype.sum_prod_type,Finset.sum_mul]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [←he,second_symbol]
  simp only [LocalSymbol.principal,LocalSymbol.quadratic,smul_apply,real_inner_smul_right]
  push_cast
  ring
end FourthOrderSymbol
namespace SchwartzOperator
section
open LocalDifferential FourthOrderSymbol
open scoped SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma symbol_reverse (vs : List E) (ξ : E) :
    LocalDifferential.symbol vs.reverse ξ = LocalDifferential.symbol vs ξ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.reverse_cons,symbol_append,ih]
    simp only [LocalDifferential.symbol]
    ring
public def testSymbol (ts : List (Term E)) (x ξ : E) : ℂ :=
  (ts.map (fun t => t.1 x * LocalDifferential.symbol t.2 ξ)).sum
@[simp] lemma testSymbol_nil (x ξ : E) : testSymbol ([] : List (Term E)) x ξ = 0 := rfl
@[simp] lemma testSymbol_cons (t : Term E) (ts : List (Term E)) (x ξ : E) :
    testSymbol (t::ts) x ξ = t.1 x * LocalDifferential.symbol t.2 ξ + testSymbol ts x ξ := rfl
lemma testSymbol_append (ts ss : List (Term E)) (x ξ : E) :
    testSymbol (ts++ss) x ξ = testSymbol ts x ξ + testSymbol ss x ξ := by
  simp [testSymbol]
lemma testSymbol_principal_fixed (t : Term E) (ss : List (Term E)) (x ξ : E) :
    testSymbol (ss.map (fun s => (product t.1 s.1,t.2++s.2))) x ξ =
      (t.1 x * LocalDifferential.symbol t.2 ξ) * testSymbol ss x ξ := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,testSymbol_cons,ih,product_apply,symbol_append]
    ring
lemma testSymbol_principalCompose (ts ss : List (Term E)) (x ξ : E) :
    testSymbol (principalCompose ts ss) x ξ = testSymbol ts x ξ * testSymbol ss x ξ := by
  induction ts with
  | nil => simp [principalCompose]
  | cons t ts ih =>
    change testSymbol (_ ++ principalCompose ts ss) x ξ = _
    rw [testSymbol_append,testSymbol_principal_fixed,ih,testSymbol_cons,add_mul]
lemma testSymbol_ofFn {N : ℕ} (ts : Fin N → Term E) (x ξ : E) :
    testSymbol (List.ofFn ts) x ξ = ∑ i, (ts i).1 x * LocalDifferential.symbol (ts i).2 ξ := by
  simp [testSymbol,List.map_ofFn,List.sum_ofFn]
lemma testSymbol_eq_sum (ts : List (Term E)) (x ξ : E) :
    testSymbol ts x ξ = ∑ i : Fin ts.length, (ts[i.val]).1 x *
      LocalDifferential.symbol (ts[i.val]).2 ξ := by
  simpa only [List.ofFn_getElem] using testSymbol_ofFn (fun i : Fin ts.length => ts[i.val]) x ξ
end
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator
open scoped SchwartzMap Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem smooth_of_weak_square (f : Lp ℂ 2 (volume : Measure E))
    (hlocal : ∀ x₀ : E, ∃ ts us : List (Term E), ∃ A : E →L[ℝ] E,
      (∀ t ∈ ts, t.2.length = 2) ∧ (∀ t ∈ us, t.2.length ≤ 1) ∧
      (∀ ξ : E, ξ ≠ 0 → 0 < LocalSymbol.quadratic A ξ) ∧
      (∀ ξ, testSymbol ts x₀ ξ = (LocalSymbol.quadratic A ξ : ℂ)) ∧
      ∃ ψ : 𝓢(E,ℂ), (ψ : E → ℂ) =ᶠ[𝓝 x₀] 1 ∧
        ∀ φ : 𝓢(E,ℂ), (f : 𝓢'(E,ℂ))
          (operator (ts++us) (operator (ts++us) (product ψ φ) - product ψ φ)) = 0) :
    ∃ w : E → ℂ, ContDiff ℝ ∞ w ∧ (f : E → ℂ) =ᵐ[volume] w := by
  classical
  apply SmoothPatching.patch f
  apply LocalElliptic.local_smooth_cutoffs
  intro n x₀
  obtain ⟨ts,us,A,ht,hu,hA,hsym,ψ,hψ,hweak⟩ := hlocal x₀
  let ps := principalCompose ts ts
  let rs := secondOrderRemainder ts us
  have hp : ∀ t ∈ ps, t.2.length = 4 := principalCompose_order ts ts ht ht
  have hr : ∀ t ∈ rs, t.2.length < 4 := secondOrderRemainder_order ts us ht hu
  let a : Fin ps.length → 𝓢(E,ℂ) := fun i => (-1:ℂ)^(ps[i.val]).2.length • (ps[i.val]).1
  let vs : Fin ps.length → List E := fun i => (ps[i.val]).2.reverse
  let b : Fin rs.length → 𝓢(E,ℂ) := fun i => (-1:ℂ)^(rs[i.val]).2.length • (rs[i.val]).1
  let ws : Fin rs.length → List E := fun i => (rs[i.val]).2.reverse
  have hvs (i : Fin ps.length) : (vs i).length = 4 := by
    simpa only [vs,List.length_reverse] using hp _ (List.getElem_mem i.isLt)
  have hws (i : Fin rs.length) : (ws i).length < 4 := by
    simpa only [ws,List.length_reverse] using hr _ (List.getElem_mem i.isLt)
  have hsymbol (ξ : E) : frozenSymbol (fun i => a i x₀) vs ξ = LocalSymbol.regularized A ξ := by
    change 1 + (∑ i : Fin ps.length, a i x₀ * LocalDifferential.symbol (vs i) ξ) = _
    have hsum : (∑ i : Fin ps.length, a i x₀ * LocalDifferential.symbol (vs i) ξ) =
        testSymbol ps x₀ ξ := by
      rw [testSymbol_eq_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi4 := hp _ (List.getElem_mem i.isLt)
      norm_num [a,vs,hi4,symbol_reverse]
    rw [hsum]
    change 1+testSymbol (principalCompose ts ts) x₀ ξ = _
    rw [testSymbol_principalCompose,hsym]
    simp only [LocalSymbol.regularized,LocalSymbol.principal]
    ring
  obtain ⟨c,hc,hcA⟩ := LocalSymbol.exists_coercivity A hA
  have hinv (ξ : E) : frozenSymbol (fun i => a i x₀) vs ξ * LocalSymbol.inverseSymbol A ξ = 1 := by
    rw [hsymbol]
    exact LocalSymbol.inverse_identity A ξ
  have hbq (ξ : E) : LocalPeetre.weight (4:ℝ) ξ * ‖LocalSymbol.inverseSymbol A ξ‖ ≤ 2*(1+c⁻¹^2) :=
    LocalSymbol.inverse_order_bound A hc hcA ξ
  let ls := DistributionExpansion.lowerTerms a vs b ws
  let d : Fin ls.length → 𝓢(E,ℂ) := fun i => (ls[i.val]).1
  let zs : Fin ls.length → List E := fun i => (ls[i.val]).2
  have hzs (i : Fin ls.length) : (zs i).length < 4 :=
    DistributionExpansion.lowerTerms_order a vs b ws hvs hws _ (List.getElem_mem i.isLt)
  have he : LocalOperator.operator a vs (f : 𝓢'(E,ℂ)) +
      LocalOperator.operator d zs (f : 𝓢'(E,ℂ)) = adjoint ps (f : 𝓢'(E,ℂ)) +
        adjoint rs (f : 𝓢'(E,ℂ)) := by
    rw [adjoint_eq_divergence,adjoint_eq_divergence]
    change _ = DistributionExpansion.divergence a vs _ + DistributionExpansion.divergence b ws _
    rw [DistributionExpansion.divergence_expansion,LocalOperator.operator_apply,
      LocalOperator.operator_apply,DistributionExpansion.eval_eq_sum]
    rfl
  have hf : MemSobolev 0 2 (f : 𝓢'(E,ℂ)) := memSobolev_zero_iff.mpr ⟨f,rfl⟩
  apply LocalElliptic.all_orders_at (m:=4) (by decide) a d x₀ vs zs hvs hzs
    (LocalSymbol.inverseSymbol_growth A) (by positivity : 0 ≤ 2*(1+c⁻¹^2)) hinv hbq
    (LocalElliptic.at_of_memSobolev hf x₀) _ n
  refine ⟨ψ,hψ,?_⟩
  rw [he]
  apply localized_adjoint_vanishes
  intro φ
  simpa only [secondOrder_square_expansion] using hweak φ
end SchwartzOperator
namespace SmoothOperator
section
open LocalDifferential Filter
open scoped SchwartzMap Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public structure Coefficient (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  fn : E → ℂ
  smooth : ContDiff ℝ ∞ fn
public instance : CoeFun (Coefficient E) (fun _ => E → ℂ) := ⟨Coefficient.fn⟩
public abbrev Term (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Coefficient E × List E
public def derivative : List E → (E → ℂ) → E → ℂ
  | [], f => f
  | v::vs, f => fun x => fderiv ℝ (derivative vs f) x v
lemma derivative_smooth (vs : List E) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (derivative vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
lemma derivative_eq_schwartz (vs : List E) (φ : 𝓢(E,ℂ)) :
    derivative vs (φ : E → ℂ) = (SchwartzOperator.derivative vs φ : E → ℂ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    ext x
    simp only [derivative,ih,SchwartzOperator.derivative_cons,SchwartzMap.lineDerivOp_apply_eq_fderiv]
lemma derivative_support (vs : List E) (f : E → ℂ) :
    tsupport (derivative vs f) ⊆ tsupport f := by
  induction vs with
  | nil => exact Set.Subset.rfl
  | cons v vs ih =>
    apply Set.Subset.trans _ ((tsupport_fderiv_subset ℝ).trans ih)
    apply closure_mono
    intro x hx
    change fderiv ℝ (derivative vs f) x ≠ 0
    intro hz
    exact hx (by simp [derivative,hz])
lemma derivative_compact (vs : List E) {f : E → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (derivative vs f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (derivative_support vs f)
public def operator (ts : List (Term E)) (f : E → ℂ) : E → ℂ :=
  (ts.map (fun t => fun x => t.1 x * derivative t.2 f x)).sum
@[simp] lemma operator_nil (f : E → ℂ) : operator ([] : List (Term E)) f = 0 := rfl
@[simp] lemma operator_cons (t : Term E) (ts : List (Term E)) (f : E → ℂ) :
    operator (t::ts) f = (fun x => t.1 x * derivative t.2 f x) + operator ts f := rfl
lemma operator_append (ts ss : List (Term E)) (f : E → ℂ) :
    operator (ts++ss) f = operator ts f + operator ss f := by simp [operator]
lemma operator_smooth (ts : List (Term E)) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (operator ts f) := by
  induction ts with
  | nil => exact contDiff_const
  | cons t ts ih => exact (t.1.smooth.mul (derivative_smooth t.2 hf)).add ih
lemma operator_support (ts : List (Term E)) (f : E → ℂ) :
    tsupport (operator ts f) ⊆ tsupport f := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    change tsupport ((fun x => t.1 x * derivative t.2 f x) + operator ts f) ⊆ _
    exact (tsupport_add _ _).trans (Set.union_subset
      (tsupport_mul_subset_right.trans (derivative_support t.2 f)) ih)
lemma operator_compact (ts : List (Term E)) {f : E → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (operator ts f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (operator_support ts f)
public def localizeTerm (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ) (t : Term E) : SchwartzOperator.Term E :=
  ((hχ.mul_right (f':=(t.1 : E → ℂ))).toSchwartzMap (χ.smooth'.mul t.1.smooth),t.2)
public def localize (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ) (ts : List (Term E)) : List (SchwartzOperator.Term E) :=
  ts.map (localizeTerm χ hχ)
lemma localize_apply (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ) (t : Term E) (x : E) :
    (localizeTerm χ hχ t).1 x = χ x * t.1 x := rfl
lemma localize_operator (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ) (ts : List (Term E)) (φ : 𝓢(E,ℂ)) :
    (SchwartzOperator.operator (localize χ hχ ts) φ : E → ℂ) =
      fun x => χ x * operator ts φ x := by
  induction ts with
  | nil => ext; simp [localize]
  | cons t ts ih =>
    ext x
    change SchwartzOperator.term (localizeTerm χ hχ t) φ x +
      SchwartzOperator.operator (localize χ hχ ts) φ x = _
    rw [SchwartzOperator.term_apply,product_apply,localize_apply,congrFun ih]
    rw [operator_cons,Pi.add_apply,←derivative_eq_schwartz]
    change (χ x * t.1 x) * derivative t.2 φ x + χ x * operator ts φ x = _
    ring
lemma localize_operator_eq (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ) (ts : List (Term E))
    (φ : 𝓢(E,ℂ)) (heq : ∀ x ∈ tsupport φ, χ x = 1) :
    (SchwartzOperator.operator (localize χ hχ ts) φ : E → ℂ) = operator ts φ := by
  rw [localize_operator]
  ext x
  by_cases hx : x ∈ tsupport φ
  · rw [heq x hx,one_mul]
  · have hz : operator ts φ x = 0 := by
      apply Function.notMem_support.mp
      intro hz
      exact hx (operator_support ts φ (subset_tsupport _ hz))
    simp [hz]
lemma localize_append (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ) (ts ss : List (Term E)) :
    localize χ hχ (ts++ss) = localize χ hχ ts ++ localize χ hχ ss := List.map_append
lemma localize_square (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ) (ts : List (Term E))
    (φ : 𝓢(E,ℂ)) (heq : ∀ x ∈ tsupport φ, χ x = 1) :
    (SchwartzOperator.operator (localize χ hχ ts)
      (SchwartzOperator.operator (localize χ hχ ts) φ - φ) : E → ℂ) =
      operator ts (operator ts φ - φ) := by
  have hfirst := localize_operator_eq χ hχ ts φ heq
  have hsecond : ∀ x ∈ tsupport (SchwartzOperator.operator (localize χ hχ ts) φ - φ), χ x = 1 := by
    intro x hx
    have hsub : ((SchwartzOperator.operator (localize χ hχ ts) φ - φ : 𝓢(E,ℂ)) : E → ℂ) =
        operator ts φ - φ := by ext y; exact congrArg (fun z => z-φ y) (congrFun hfirst y)
    rw [hsub] at hx
    exact heq x ((tsupport_sub _ _).trans (Set.union_subset (operator_support ts φ) Set.Subset.rfl) hx)
  rw [localize_operator_eq χ hχ ts _ hsecond]
  congr 1
  ext y
  exact congrArg (fun z => z-φ y) (congrFun hfirst y)
end
open MeasureTheory LocalDifferential Filter Metric TemperedDistribution
open scoped SchwartzMap Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def testSymbol (ts : List (Term E)) (x ξ : E) : ℂ :=
  (ts.map (fun t => t.1 x * LocalDifferential.symbol t.2 ξ)).sum
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma localize_symbol (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ) (ts : List (Term E)) (x ξ : E) :
    SchwartzOperator.testSymbol (localize χ hχ ts) x ξ = χ x * testSymbol ts x ξ := by
  induction ts with
  | nil => simp [localize,testSymbol]
  | cons t ts ih =>
    change SchwartzOperator.testSymbol (localizeTerm χ hχ t :: localize χ hχ ts) x ξ = _
    rw [SchwartzOperator.testSymbol_cons,localize_apply,ih]
    change (χ x * t.1 x) * LocalDifferential.symbol t.2 ξ + χ x * testSymbol ts x ξ =
      χ x * (t.1 x * LocalDifferential.symbol t.2 ξ + testSymbol ts x ξ)
    ring
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma localize_order {m : ℕ} (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ)
    (ts : List (Term E)) (hts : ∀ t ∈ ts, t.2.length = m) :
    ∀ t ∈ localize χ hχ ts, t.2.length = m := by
  intro t ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  exact hts z hz
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma localize_order_le {m : ℕ} (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ)
    (ts : List (Term E)) (hts : ∀ t ∈ ts, t.2.length ≤ m) :
    ∀ t ∈ localize χ hχ ts, t.2.length ≤ m := by
  intro t ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  exact hts z hz
omit [MeasurableSpace E] [BorelSpace E] in
lemma local_cutoff_pair (x₀ : E) :
    ∃ ψ χ : 𝓢(E,ℂ), HasCompactSupport ψ ∧ HasCompactSupport χ ∧
      (ψ : E → ℂ) =ᶠ[𝓝 x₀] 1 ∧ χ x₀ = 1 ∧ ∀ x ∈ tsupport ψ, χ x = 1 := by
  let p : ContDiffBump x₀ := ⟨1/2,1,by norm_num,by norm_num⟩
  let c : ContDiffBump x₀ := ⟨2,3,by norm_num,by norm_num⟩
  let ψ : 𝓢(E,ℂ) := (p.hasCompactSupport.comp_left (show Complex.ofReal (0:ℝ)=0 by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp p.contDiff)
  let χ : 𝓢(E,ℂ) := (c.hasCompactSupport.comp_left (show Complex.ofReal (0:ℝ)=0 by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp c.contDiff)
  have hψs : tsupport ψ = closedBall x₀ 1 := by
    change tsupport (Complex.ofReal ∘ (p : E → ℝ)) = _
    rw [tsupport_comp_eq (by simp),p.tsupport_eq]
  have hχs : tsupport χ = closedBall x₀ 3 := by
    change tsupport (Complex.ofReal ∘ (c : E → ℝ)) = _
    rw [tsupport_comp_eq (by simp),c.tsupport_eq]
  refine ⟨ψ,χ,?_,?_,?_,?_,?_⟩
  · rw [HasCompactSupport,hψs]; exact isCompact_closedBall _ _
  · rw [HasCompactSupport,hχs]; exact isCompact_closedBall _ _
  · filter_upwards [p.eventuallyEq_one_of_mem_ball (mem_ball_self (by norm_num : (0:ℝ)<1/2))] with y hy
    change Complex.ofReal (p y) = 1
    simp only [hy,Pi.one_apply,Complex.ofReal_one]
  · change Complex.ofReal (c x₀) = 1
    rw [c.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0:ℝ)≤2))]
    rfl
  · intro x hx
    change Complex.ofReal (c x) = 1
    rw [c.one_of_mem_closedBall ?_]
    · rfl
    · rw [hψs,mem_closedBall] at hx
      exact mem_closedBall.mpr (hx.trans (by norm_num : (1:ℝ)≤2))
theorem smooth_of_compact_weak_square (ts us : List (Term E))
    (ht : ∀ t ∈ ts, t.2.length = 2) (hu : ∀ t ∈ us, t.2.length ≤ 1)
    (hprincipal : ∀ x₀ : E, ∃ A : E →L[ℝ] E,
      (∀ ξ : E, ξ ≠ 0 → 0 < LocalSymbol.quadratic A ξ) ∧
      ∀ ξ, testSymbol ts x₀ ξ = (LocalSymbol.quadratic A ξ : ℂ))
    (f : Lp ℂ 2 (volume : Measure E))
    (hweak : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, operator (ts++us) (operator (ts++us) φ - φ) x * f x) = 0) :
    ∃ w : E → ℂ, ContDiff ℝ ∞ w ∧ (f : E → ℂ) =ᵐ[volume] w := by
  apply SchwartzOperator.smooth_of_weak_square f
  intro x₀
  obtain ⟨ψ,χ,hψc,hχc,hψ,hχ₀,hχ⟩ := local_cutoff_pair x₀
  obtain ⟨A,hA,hsym⟩ := hprincipal x₀
  refine ⟨localize χ hχc ts,localize χ hχc us,A,
    localize_order χ hχc ts ht,localize_order_le χ hχc us hu,hA,?_,ψ,hψ,?_⟩
  · intro ξ
    rw [localize_symbol,hχ₀,one_mul,hsym]
  · intro φ
    rw [Lp.toTemperedDistribution_apply]
    have hcover : ∀ x ∈ tsupport (product ψ φ), χ x = 1 := by
      intro x hx
      apply hχ
      simp only [show (product ψ φ : E → ℂ) = (fun y => ψ y * φ y) from funext (product_apply ψ φ)] at hx
      exact tsupport_mul_subset_left hx
    have heq := localize_square χ hχc (ts++us) (product ψ φ) hcover
    rw [localize_append] at heq
    simp_rw [congrFun heq]
    apply hweak _ (product ψ φ).smooth'
    change HasCompactSupport ((product ψ φ) : E → ℂ)
    rw [show (product ψ φ : E → ℂ) = (fun y => ψ y * φ y) from funext (product_apply ψ φ)]
    exact hψc.mul_right
end SmoothOperator
namespace RealSmoothOperator
section
open MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public structure Coefficient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  fn : E → ℝ
  smooth : ContDiff ℝ ∞ fn
public instance : CoeFun (Coefficient E) (fun _ => E → ℝ) := ⟨Coefficient.fn⟩
public abbrev Term (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Coefficient E × List E
public def derivative : List E → (E → ℝ) → E → ℝ
  | [], f => f
  | v::vs, f => fun x => fderiv ℝ (derivative vs f) x v
lemma derivative_smooth (vs : List E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (derivative vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
lemma derivative_compact (vs : List E) {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (derivative vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact ih.fderiv_apply ℝ v
public def operator (ts : List (Term E)) (f : E → ℝ) : E → ℝ :=
  (ts.map (fun t => fun x => t.1 x * derivative t.2 f x)).sum
lemma operator_smooth (ts : List (Term E)) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (operator ts f) := by
  induction ts with
  | nil => exact contDiff_const
  | cons t ts ih => exact (t.1.smooth.mul (derivative_smooth t.2 hf)).add ih
lemma operator_compact (ts : List (Term E)) {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (operator ts f) := by
  induction ts with
  | nil => simpa only [operator,List.map_nil,List.sum_nil] using (HasCompactSupport.zero : HasCompactSupport (0 : E → ℝ))
  | cons t ts ih => exact ((derivative_compact t.2 hf).mul_left).add ih
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def complexifyTerm (t : Term E) : SmoothOperator.Term E :=
  (⟨fun x => (t.1 x : ℂ), Complex.ofRealCLM.contDiff.comp t.1.smooth⟩, t.2)
public def complexify (ts : List (Term E)) : List (SmoothOperator.Term E) := ts.map complexifyTerm
lemma derivative_re (vs : List E) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    (fun x => (SmoothOperator.derivative vs f x).re) = derivative vs (fun x => (f x).re) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (fun x => (fderiv ℝ (SmoothOperator.derivative vs f) x v).re) =
      fun x => fderiv ℝ (derivative vs (fun x => (f x).re)) x v
    rw [← ih]
    ext x
    have hh := (Complex.reCLM.hasFDerivAt.comp x
      ((SmoothOperator.derivative_smooth vs hf).differentiable (by simp) x).hasFDerivAt).fderiv
    exact (congrArg (fun L => L v) hh).symm
lemma derivative_im (vs : List E) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    (fun x => (SmoothOperator.derivative vs f x).im) = derivative vs (fun x => (f x).im) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (fun x => (fderiv ℝ (SmoothOperator.derivative vs f) x v).im) =
      fun x => fderiv ℝ (derivative vs (fun x => (f x).im)) x v
    rw [← ih]
    ext x
    have hh := (Complex.imCLM.hasFDerivAt.comp x
      ((SmoothOperator.derivative_smooth vs hf).differentiable (by simp) x).hasFDerivAt).fderiv
    exact (congrArg (fun L => L v) hh).symm
lemma operator_re (ts : List (Term E)) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    (fun x => (SmoothOperator.operator (complexify ts) f x).re) =
      operator ts (fun x => (f x).re) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    ext x
    change ((t.1 x : ℂ) * SmoothOperator.derivative t.2 f x +
      SmoothOperator.operator (complexify ts) f x).re = _
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [congrFun (derivative_re t.2 hf) x,congrFun ih x]
    rfl
lemma operator_im (ts : List (Term E)) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    (fun x => (SmoothOperator.operator (complexify ts) f x).im) =
      operator ts (fun x => (f x).im) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    ext x
    change ((t.1 x : ℂ) * SmoothOperator.derivative t.2 f x +
      SmoothOperator.operator (complexify ts) f x).im = _
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rw [congrFun (derivative_im t.2 hf) x,congrFun ih x]
    rfl
lemma square_re (ts : List (Term E)) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    (fun x => (SmoothOperator.operator (complexify ts)
      (SmoothOperator.operator (complexify ts) f-f) x).re) =
      operator ts (operator ts (fun x => (f x).re) - (fun x => (f x).re)) := by
  rw [operator_re ts (f := SmoothOperator.operator (complexify ts) f-f)
    ((SmoothOperator.operator_smooth (complexify ts) hf).sub hf)]
  congr 1
  ext x
  simp only [Pi.sub_apply,Complex.sub_re]
  rw [congrFun (operator_re ts hf) x]
lemma square_im (ts : List (Term E)) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    (fun x => (SmoothOperator.operator (complexify ts)
      (SmoothOperator.operator (complexify ts) f-f) x).im) =
      operator ts (operator ts (fun x => (f x).im) - (fun x => (f x).im)) := by
  rw [operator_im ts (f := SmoothOperator.operator (complexify ts) f-f)
    ((SmoothOperator.operator_smooth (complexify ts) hf).sub hf)]
  congr 1
  ext x
  simp only [Pi.sub_apply,Complex.sub_im]
  rw [congrFun (operator_im ts hf) x]
variable [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [BorelSpace E]
lemma complex_weak_square (ts : List (Term E)) (f : E → ℝ) (hf : MemLp f 2 μ)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, operator ts (operator ts φ-φ) x*f x ∂μ)=0)
    {φ : E → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, SmoothOperator.operator (complexify ts)
      (SmoothOperator.operator (complexify ts) φ-φ) x*(f x : ℂ) ∂μ)=0 := by
  let q := SmoothOperator.operator (complexify ts) (SmoothOperator.operator (complexify ts) φ-φ)
  have hqs : ContDiff ℝ ∞ q :=
    SmoothOperator.operator_smooth _ ((SmoothOperator.operator_smooth _ hφ).sub hφ)
  have hqc : HasCompactSupport q :=
    SmoothOperator.operator_compact _ ((SmoothOperator.operator_compact _ hc).sub hc)
  have hqi : Integrable (fun x => q x*(f x : ℂ)) μ :=
    (hqs.continuous.memLp_of_hasCompactSupport hqc (p:=2)).integrable_mul hf.ofReal
  have hr := hw (fun x => (φ x).re) (Complex.reCLM.contDiff.comp hφ)
    (hc.comp_left (show Complex.re (0:ℂ)=0 from rfl))
  have hi := hw (fun x => (φ x).im) (Complex.imCLM.contDiff.comp hφ)
    (hc.comp_left (show Complex.im (0:ℂ)=0 from rfl))
  apply Complex.ext
  · change Complex.reCLM (∫ x, q x*(f x : ℂ) ∂μ) = 0
    rw [← Complex.reCLM.integral_comp_comm hqi]
    change (∫ x, (q x*(f x : ℂ)).re ∂μ) = 0
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    simpa only [q,congrFun (square_re ts hφ)] using hr
  · change Complex.imCLM (∫ x, q x*(f x : ℂ) ∂μ) = 0
    rw [← Complex.imCLM.integral_comp_comm hqi]
    change (∫ x, (q x*(f x : ℂ)).im ∂μ) = 0
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    simpa only [q,congrFun (square_im ts hφ)] using hi
end
section
open MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma complexify_append (ts us : List (Term E)) :
    complexify (ts++us) = complexify ts ++ complexify us := List.map_append
theorem smooth_of_weak_square (ts us : List (Term E))
    (ht : ∀ t ∈ ts, t.2.length = 2) (hu : ∀ t ∈ us, t.2.length ≤ 1)
    (hsym : ∀ x₀ : E, ∃ A : E →L[ℝ] E,
      (∀ ξ : E, ξ ≠ 0 → 0 < LocalSymbol.quadratic A ξ) ∧
      ∀ ξ, SmoothOperator.testSymbol (complexify ts) x₀ ξ = (LocalSymbol.quadratic A ξ : ℂ))
    (f : E → ℝ) (hf : MemLp f 2 (volume : Measure E))
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, operator (ts++us) (operator (ts++us) φ-φ) x*f x)=0) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ f =ᵐ[volume] w := by
  let fc : Lp ℂ 2 (volume : Measure E) := hf.ofReal.toLp (fun x => (f x : ℂ))
  have hfc : (fc : E → ℂ) =ᵐ[volume] (fun x => (f x : ℂ)) := hf.ofReal.coeFn_toLp
  have htc : ∀ t ∈ complexify ts, t.2.length = 2 := by
    intro t ht'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht'
    exact ht z hz
  have huc : ∀ t ∈ complexify us, t.2.length ≤ 1 := by
    intro t ht'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht'
    exact hu z hz
  obtain ⟨w,hwc,hwe⟩ := SmoothOperator.smooth_of_compact_weak_square
    (complexify ts) (complexify us) htc huc hsym fc (by
      intro φ hφ hφc
      rw [← complexify_append]
      calc
        _ = ∫ x, SmoothOperator.operator (complexify (ts++us))
          (SmoothOperator.operator (complexify (ts++us)) φ-φ) x * (f x : ℂ) := by
            apply integral_congr_ae
            filter_upwards [hfc] with x hx
            rw [hx]
        _ = 0 := complex_weak_square volume (ts++us) f hf hw hφ hφc)
  refine ⟨fun x => (w x).re,Complex.reCLM.contDiff.comp hwc,?_⟩
  filter_upwards [hfc,hwe] with x hx hy
  have hh := congrArg Complex.re (hx.symm.trans hy)
  exact hh
end
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
public def pushTerm (e : E ≃L[ℝ] F) (t : Term E) : Term F :=
  (⟨t.1.fn ∘ e.symm, t.1.smooth.comp e.symm.contDiff⟩,t.2.map e)
public def push (e : E ≃L[ℝ] F) (ts : List (Term E)) : List (Term F) := ts.map (pushTerm e)
lemma derivative_push (e : E ≃L[ℝ] F) (vs : List E) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    derivative (vs.map e) (f ∘ e.symm) = derivative vs f ∘ e.symm := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,derivative]
    rw [ih]
    ext x
    have hh := (((derivative_smooth vs hf).differentiable (by simp) (e.symm x)).hasFDerivAt.comp x e.symm.hasFDerivAt).fderiv
    rw [hh]
    simp
lemma operator_push (e : E ≃L[ℝ] F) (ts : List (Term E)) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    operator (push e ts) (f ∘ e.symm) = operator ts f ∘ e.symm := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    ext x
    change t.1 (e.symm x) * derivative (List.map e t.2) (f ∘ e.symm) x +
      operator (push e ts) (f ∘ e.symm) x = _
    rw [congrFun (derivative_push e t.2 hf) x,congrFun ih x]
    rfl
lemma square_push (e : E ≃L[ℝ] F) (ts : List (Term E)) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    operator (push e ts) (operator (push e ts) (f ∘ e.symm) - (f ∘ e.symm)) =
      operator ts (operator ts f-f) ∘ e.symm := by
  rw [operator_push e ts hf]
  have he : operator ts f ∘ e.symm - f ∘ e.symm = (operator ts f-f) ∘ e.symm := rfl
  rw [he,operator_push e ts (f := operator ts f-f) ((operator_smooth ts hf).sub hf)]
lemma square_pull (e : E ≃L[ℝ] F) (ts : List (Term E)) {f : F → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    operator (push e ts) (operator (push e ts) f-f) ∘ e =
      operator ts (operator ts (f ∘ e) - (f ∘ e)) := by
  have hh := square_push e ts (hf.comp e.contDiff)
  have he : (f ∘ e) ∘ e.symm = f := by ext x; simp
  rw [he] at hh
  ext x
  simpa using congrFun hh (e x)
end
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma push_append (e : E ≃L[ℝ] F) (ts us : List (Term E)) :
    push e (ts++us) = push e ts ++ push e us := List.map_append
end RealSmoothOperator
namespace MatrixOperator
section
open MeasureTheory RealSmoothOperator Matrix
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public abbrev Space (ι : Type*) := ι → ℝ
public abbrev Euclid (ι : Type*) := EuclideanSpace ℝ ι
public def e (i : ι) : Space ι := Pi.single i 1
public def A (τ : Space ι → Matrix ι ι ℝ) (f : Space ι → ℝ) (x : Space ι) : ℝ :=
  (∑ i, x i * fderiv ℝ f x (e i)) -
    ∑ i, ∑ j, τ x i j * fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i)
public def principal (τ : Space ι → Matrix ι ι ℝ)
    (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) : List (Term (Space ι)) :=
  (Finset.univ : Finset (ι×ι)).toList.map (fun p =>
    (⟨fun x => -τ x p.1 p.2,(hτ p.1 p.2).neg⟩,[e p.1,e p.2]))
public def drift : List (Term (Space ι)) :=
  (Finset.univ : Finset ι).toList.map (fun i => (⟨fun x => x i,(ContinuousLinearMap.proj i : Space ι →L[ℝ] ℝ).contDiff⟩,[e i]))
lemma principal_length (τ : Space ι → Matrix ι ι ℝ)
    (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) :
    ∀ t ∈ principal τ hτ, t.2.length = 2 := by
  intro t ht
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
  rfl
lemma drift_length : ∀ t ∈ (drift : List (Term (Space ι))), t.2.length ≤ 1 := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  norm_num
lemma operator_actual (τ : Space ι → Matrix ι ι ℝ)
    (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (f : Space ι → ℝ) :
    operator (principal τ hτ++drift) f = A τ f := by
  ext x
  simp only [operator,principal,drift,List.map_append,List.sum_append,List.map_map,
    Function.comp_def,Finset.sum_map_toList,Finset.sum_apply,Pi.add_apply,
    Fintype.sum_prod_type,derivative,e,A,neg_mul,Finset.sum_neg_distrib]
  ring
public def coordinates : Space ι ≃L[ℝ] Euclid ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
lemma principal_push_length (τ : Space ι → Matrix ι ι ℝ)
    (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) :
    ∀ t ∈ push coordinates (principal τ hτ), t.2.length = 2 := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  simpa [pushTerm] using principal_length τ hτ s hs
lemma drift_push_length :
    ∀ t ∈ push (coordinates (ι:=ι)) drift, t.2.length ≤ 1 := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  simpa [pushTerm] using drift_length s hs
lemma inner_coordinates_e (ξ : Euclid ι) (i : ι) :
    inner ℝ ξ (coordinates (e i)) = ξ.ofLp i := by
  change inner ℝ ξ (EuclideanSpace.single i 1) = _
  simp [EuclideanSpace.inner_single_right]
lemma symbol_two (ξ : Euclid ι) (i j : ι) :
    LocalDifferential.symbol [coordinates (e i),coordinates (e j)] ξ =
      (-(4*Real.pi^2*(ξ.ofLp i)*(ξ.ofLp j)) : ℝ) := by
  simp only [LocalDifferential.symbol,inner_coordinates_e,one_mul]
  push_cast
  calc
    _ = 4*(Real.pi : ℂ)^2*((ξ.ofLp i : ℂ)*(ξ.ofLp j : ℂ))*Complex.I^2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring
lemma principal_symbol (τ : Space ι → Matrix ι ι ℝ)
    (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (x ξ : Euclid ι) :
    SmoothOperator.testSymbol (complexify (push coordinates (principal τ hτ))) x ξ =
      (4*Real.pi^2*(ξ.ofLp ⬝ᵥ (τ x.ofLp *ᵥ ξ.ofLp)) : ℝ) := by
  simp only [SmoothOperator.testSymbol,complexify,push,principal,List.map_map,
    Function.comp_def,Finset.sum_map_toList,Fintype.sum_prod_type]
  change (∑ i, ∑ j, ((-τ x.ofLp i j : ℝ) : ℂ) *
    LocalDifferential.symbol [coordinates (e i),coordinates (e j)] ξ) = _
  simp_rw [symbol_two]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_neg]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring
public def frozen (τ : Matrix ι ι ℝ) : Euclid ι →L[ℝ] Euclid ι :=
  (4*Real.pi^2) • (Matrix.toLpLin 2 2 τ).toContinuousLinearMap
lemma quadratic_frozen (τ : Matrix ι ι ℝ) (ξ : Euclid ι) :
    LocalSymbol.quadratic (frozen τ) ξ = 4*Real.pi^2*(ξ.ofLp ⬝ᵥ (τ *ᵥ ξ.ofLp)) := by
  change inner ℝ ξ ((4*Real.pi^2) • WithLp.toLp 2 (τ *ᵥ ξ.ofLp)) = _
  rw [inner_smul_right,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [dotProduct_comm]
lemma principal_elliptic (τ : Space ι → Matrix ι ι ℝ)
    (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (hp : ∀ x, (τ x).PosDef) :
    ∀ x₀ : Euclid ι, ∃ B : Euclid ι →L[ℝ] Euclid ι,
      (∀ ξ : Euclid ι, ξ ≠ 0 → 0 < LocalSymbol.quadratic B ξ) ∧
      ∀ ξ, SmoothOperator.testSymbol (complexify (push coordinates (principal τ hτ))) x₀ ξ =
        (LocalSymbol.quadratic B ξ : ℂ) := by
  intro x₀
  refine ⟨frozen (τ x₀.ofLp),?_,?_⟩
  · intro ξ hξ
    rw [quadratic_frozen]
    apply mul_pos (by positivity)
    have hne : ξ.ofLp ≠ 0 := by
      intro he
      apply hξ
      exact (WithLp.linearEquiv 2 ℝ (ι → ℝ)).injective he
    simpa only [star_trivial] using (hp x₀.ofLp).dotProduct_mulVec_pos hne
  · intro ξ
    rw [principal_symbol,quadratic_frozen]
lemma weak_coordinate_square
    (τ : Space ι → Matrix ι ι ℝ) (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j))
    (f : Space ι → ℝ)
    (hw : ∀ ψ : Space ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x : Space ι, A τ (A τ ψ-ψ) x*f x)=0)
    (ψ : Euclid ι → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x : Euclid ι, operator (push coordinates (principal τ hτ)++push coordinates drift)
      (operator (push coordinates (principal τ hτ)++push coordinates drift) ψ-ψ) x *
      f (coordinates.symm x)) = 0 := by
  let φ : Space ι → ℝ := ψ ∘ coordinates
  have hφ : ContDiff ℝ ∞ φ := hψ.comp (coordinates (ι:=ι)).contDiff
  have hφc : HasCompactSupport φ := hc.comp_homeomorph coordinates.toHomeomorph
  have he : φ ∘ coordinates.symm = ψ := by ext x; simp [φ]
  have hs := square_push (E := Space ι) (F := Euclid ι) coordinates (principal τ hτ++drift) hφ
  rw [he,push_append] at hs
  simp only [operator_actual] at hs
  rw [hs]
  change (∫ x : Euclid ι, A τ (A τ φ-φ) (coordinates.symm x)*f (coordinates.symm x)) = 0
  have hm := (PiLp.volume_preserving_ofLp ι).integral_comp
    coordinates.symm.toHomeomorph.measurableEmbedding
    (fun x : Space ι => A τ (A τ φ-φ) x*f x)
  change (∫ x : Euclid ι, A τ (A τ φ-φ) (coordinates.symm x)*f (coordinates.symm x)) = _ at hm
  rw [hm]
  exact hw φ hφ hφc
end
open MeasureTheory RealSmoothOperator
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem smooth_of_weak_square
    (τ : Space ι → Matrix ι ι ℝ) (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j))
    (hp : ∀ x, (τ x).PosDef) (f : Space ι → ℝ) (hf : MemLp f 2 volume)
    (hw : ∀ ψ : Space ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, A τ (A τ ψ-ψ) x*f x)=0) :
    ∃ w : Space ι → ℝ, ContDiff ℝ ∞ w ∧ f =ᵐ[volume] w := by
  let fc : Euclid ι → ℝ := f ∘ (coordinates (ι:=ι)).symm
  have hfc : MemLp fc 2 volume := hf.comp_measurePreserving (PiLp.volume_preserving_ofLp ι)
  obtain ⟨w,hws,hwe⟩ := RealSmoothOperator.smooth_of_weak_square (E := Euclid ι)
    (push (coordinates (ι:=ι)) (principal τ hτ)) (push (coordinates (ι:=ι)) (drift (ι:=ι)))
    (principal_push_length τ hτ) (drift_push_length (ι:=ι)) (principal_elliptic τ hτ hp) fc hfc (weak_coordinate_square τ hτ f hw)
  refine ⟨w ∘ (coordinates (ι:=ι)),hws.comp (coordinates (ι:=ι)).contDiff,?_⟩
  have hh := (PiLp.volume_preserving_toLp ι).quasiMeasurePreserving.ae hwe
  filter_upwards [hh] with x hx
  exact hx
end MatrixOperator
namespace WeightedRegularity
open MeasureTheory
open scoped ContDiff
variable {E : Type*} [MeasurableSpace E]
public def densityMeasure (μ : Measure E) (ρ : E → ℝ) : Measure E :=
  μ.withDensity (fun x => ENNReal.ofReal (ρ x))
lemma density_absolutelyContinuous (μ : Measure E) {ρ : E → ℝ}
    (hm : Measurable ρ) (hp : ∀ x, 0 < ρ x) : μ ≪ densityMeasure μ ρ := by
  exact withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp hm).aemeasurable
    (Filter.Eventually.of_forall fun x => by exact (ENNReal.ofReal_pos.mpr (hp x)).ne')
lemma integral_density (μ : Measure E) {ρ : E → ℝ}
    (hm : Measurable ρ) (hp : ∀ x, 0 ≤ ρ x) (f : E → ℝ) :
    (∫ x, f x ∂densityMeasure μ ρ) = ∫ x, ρ x*f x ∂μ := by
  have hh := integral_withDensity_eq_integral_toReal_smul
    (μ:=μ) (f := fun x => ENNReal.ofReal (ρ x))
    (ENNReal.measurable_ofReal.comp hm)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
  simpa only [densityMeasure,Function.comp_apply,ENNReal.toReal_ofReal (hp _),smul_eq_mul] using hh
lemma density_mul_memLp (μ : Measure E) {ρ : E → ℝ}
    (hm : Measurable ρ) (hp : ∀ x, 0 < ρ x) {C : ℝ} (hC : ∀ x, ρ x ≤ C)
    {g : E → ℝ} (hg : MemLp g 2 (densityMeasure μ ρ)) :
    MemLp (fun x => ρ x*g x) 2 μ := by
  have hga : AEStronglyMeasurable g μ := hg.aestronglyMeasurable.mono_ac
    (density_absolutelyContinuous μ hm hp)
  have ha : AEStronglyMeasurable (fun x => ρ x*g x) μ := hm.aestronglyMeasurable.mul hga
  apply (memLp_two_iff_integrable_sq ha).mpr
  have hi : Integrable (fun x => ρ x*(g x)^2) μ := by
    have hh := (integrable_withDensity_iff_integrable_smul'
      (ENNReal.measurable_ofReal.comp hm) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hg.integrable_sq
    simpa only [Function.comp_apply,ENNReal.toReal_ofReal (hp _).le,smul_eq_mul] using hh
  apply (hi.const_mul C).mono' (ha.pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hb := mul_le_mul_of_nonneg_right (hC x) (mul_nonneg (hp x).le (sq_nonneg (g x)))
  change (ρ x*g x)^2 ≤ C*(ρ x*g x^2)
  nlinarith
lemma weighted_weak (μ : Measure E) {ρ : E → ℝ}
    (hm : Measurable ρ) (hp : ∀ x, 0 ≤ ρ x) (g q : E → ℝ)
    (h : (∫ x, q x*g x ∂densityMeasure μ ρ)=0) :
    (∫ x, q x*(ρ x*g x) ∂μ)=0 := by
  rw [integral_density μ hm hp] at h
  simpa only [mul_left_comm (ρ _) (q _)] using h
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
omit [BorelSpace E] in
lemma smooth_density_quotient (μ : Measure E) {ρ g w : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hp : ∀ x, 0 < ρ x) (hw : ContDiff ℝ ∞ w)
    (he : (fun x => ρ x*g x) =ᵐ[μ] w) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ g =ᵐ[densityMeasure μ ρ] v := by
  refine ⟨fun x => w x/ρ x,hw.div hρ (fun x => (hp x).ne'),?_⟩
  apply (withDensity_absolutelyContinuous μ _).ae_le
  filter_upwards [he] with x hx
  rw [← hx,mul_div_cancel_left₀ _ (hp x).ne']
omit [NormedSpace ℝ E] in
lemma integral_reflect (μ : Measure E) [μ.IsNegInvariant] {ρ : E → ℝ}
    (hm : Measurable ρ) (hp : ∀ x, 0 ≤ ρ x) (he : ∀ x, ρ (-x)=ρ x)
    (f : E → ℝ) :
    (∫ x, f (-x) ∂densityMeasure μ ρ) = ∫ x, f x ∂densityMeasure μ ρ := by
  rw [integral_density μ hm hp,integral_density μ hm hp]
  have hh := integral_neg_eq_self (fun x => ρ x*f x) μ
  simpa only [he] using hh
end WeightedRegularity
namespace MatrixOperator
open MeasureTheory WeightedRegularity
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem smooth_of_weighted_weak_square
    (τ : Space ι → Matrix ι ι ℝ) (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j))
    (hp : ∀ x, (τ x).PosDef) (ρ : Space ι → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hρp : ∀ x, 0 < ρ x) {C : ℝ} (hρC : ∀ x, ρ x ≤ C)
    (f : Space ι → ℝ) (hf : MemLp f 2 (densityMeasure volume ρ))
    (hw : ∀ ψ : Space ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, A τ (A τ ψ-ψ) x*f x ∂densityMeasure volume ρ)=0) :
    ∃ w : Space ι → ℝ, ContDiff ℝ ∞ w ∧ f =ᵐ[densityMeasure volume ρ] w := by
  have hf' := density_mul_memLp volume hρ.continuous.measurable hρp hρC hf
  obtain ⟨w,hws,hwe⟩ := smooth_of_weak_square τ hτ hp (fun x => ρ x*f x) hf' (by
    intro ψ hψ hc
    exact weighted_weak volume hρ.continuous.measurable (fun x => (hρp x).le)
      f (A τ (A τ ψ-ψ)) (hw ψ hψ hc))
  exact smooth_density_quotient volume hρ hρp hws hwe
end MatrixOperator
end
open MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace WeightedCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def D (v : E) (f : E → ℝ) : E → ℝ := fun x => fderiv ℝ f x v
public def adjoint (V : E → ℝ) (v : E) (f : E → ℝ) : E → ℝ :=
  fun x => D v V x * f x - D v f x
public def weight (V : E → ℝ) : E → ℝ := fun x => Real.exp (-V x)
lemma smooth_D {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (D v f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
lemma compact_D {f : E → ℝ} (hf : HasCompactSupport f) (v : E) :
    HasCompactSupport (D v f) := hf.fderiv_apply ℝ v
lemma D_add {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : E) :
    D v (fun x => f x + g x) = fun x => D v f x + D v g x := by
  funext x
  simp only [D, fderiv_fun_add (hf x) (hg x), add_apply]
lemma D_sub {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : E) :
    D v (fun x => f x - g x) = fun x => D v f x - D v g x := by
  funext x
  simp only [D, fderiv_fun_sub (hf x) (hg x), sub_apply]
lemma D_mul {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : E) :
    D v (fun x => f x * g x) = fun x => D v f x * g x + f x * D v g x := by
  funext x
  simp only [D, fderiv_fun_mul (hf x) (hg x), add_apply,
    smul_apply, smul_eq_mul]
  ring
lemma D_comm {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v w : E) :
    D v (D w f) = D w (D v f) := by
  have hdf := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  funext x
  change fderiv ℝ (fun x => fderiv ℝ f x w) x v =
    fderiv ℝ (fun x => fderiv ℝ f x v) x w
  simp only [fderiv_clm_apply (hdf x) (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  apply hf.contDiffAt.isSymmSndFDerivAt _ v w
  simp only [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
lemma smooth_adjoint {V f : E → ℝ} (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (v : E) : ContDiff ℝ ∞ (adjoint V v f) := by
  exact ((smooth_D hV v).mul hf).sub (smooth_D hf v)
lemma compact_adjoint {V f : E → ℝ} (hf : HasCompactSupport f) (v : E) :
    HasCompactSupport (adjoint V v f) := by
  exact hf.mul_left.sub (compact_D hf v)
lemma smooth_weight {V : E → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (weight V) := hV.neg.exp
lemma D_weight {V : E → ℝ} (hV : ContDiff ℝ ∞ V) (v : E) :
    D v (weight V) = fun x => -D v V x * weight V x := by
  funext x
  have hx := ((hV.differentiable (by simp) x).hasFDerivAt.neg.exp).fderiv
  change fderiv ℝ (fun x => Real.exp (-V x)) x v =
    -fderiv ℝ V x v * Real.exp (-V x)
  simpa [smul_apply, mul_comm] using congrArg (fun A => A v) hx
lemma commutator {V f : E → ℝ} (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (v w : E) : D w (adjoint V v f) =
      fun x => D w (D v V) x * f x + adjoint V v (D w f) x := by
  have hV' := (smooth_D hV v).differentiable (by simp)
  have hf' := (smooth_D hf v).differentiable (by simp)
  unfold adjoint
  rw [D_sub (f := fun x => D v V x * f x) (g := D v f)
      (fun x => (hV' x).mul (hf.differentiable (by simp) x)) hf',
    D_mul hV' (hf.differentiable (by simp)), D_comm hf w v]
  funext x
  ring
section FiniteDirections
variable {ι : Type*} [Fintype ι]
lemma D_sum (f : ι → E → ℝ) (hf : ∀ i, Differentiable ℝ (f i)) (v : E) :
    D v (fun x => ∑ i, f i x) = fun x => ∑ i, D v (f i) x := by
  funext x
  simp only [D, fderiv_fun_sum (fun i _ => hf i x), sum_apply]
lemma smooth_sum (f : ι → E → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∑ i, f i x) := ContDiff.sum (fun i _ => hf i)
omit [NormedSpace ℝ E] in
lemma compact_sum (f : ι → E → ℝ) (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i, f i x) := by
  have heq : (fun x => ∑ i, f i x) = ∑ i, f i := by
    funext x
    exact (Finset.sum_apply x Finset.univ f).symm
  rw [heq]
  exact HasCompactSupport.finset_sum (fun i _ => hf i)
public def divergence (V : E → ℝ) (e : ι → E) (W : ι → E → ℝ) : E → ℝ :=
  fun x => ∑ i, adjoint V (e i) (W i) x
lemma smooth_divergence {V : E → ℝ} {e : ι → E} {W : ι → E → ℝ}
    (hV : ContDiff ℝ ∞ V) (hW : ∀ i, ContDiff ℝ ∞ (W i)) :
    ContDiff ℝ ∞ (divergence V e W) :=
  smooth_sum _ (fun i => smooth_adjoint hV (hW i) (e i))
lemma compact_divergence {V : E → ℝ} {e : ι → E} {W : ι → E → ℝ}
    (hW : ∀ i, HasCompactSupport (W i)) :
    HasCompactSupport (divergence V e W) :=
  compact_sum _ (fun i => compact_adjoint (V := V) (hW i) (e i))
lemma D_divergence {V : E → ℝ} {e : ι → E} {W : ι → E → ℝ}
    (hV : ContDiff ℝ ∞ V) (hW : ∀ i, ContDiff ℝ ∞ (W i)) (v : E) :
    D v (divergence V e W) = fun x => ∑ i,
      (D v (D (e i) V) x * W i x + adjoint V (e i) (D v (W i)) x) := by
  unfold divergence
  rw [D_sum _ (fun i => (smooth_adjoint hV (hW i) (e i)).differentiable (by simp))]
  simp_rw [commutator hV (hW _) _ v]
end FiniteDirections
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]
public def expectation (V f : E → ℝ) : ℝ := ∫ x, f x * weight V x ∂μ
omit [FiniteDimensional ℝ E] in
lemma integrable_weighted {V f : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun x => f x * weight V x) μ :=
  (hf.mul (smooth_weight hV).continuous).integrable_of_hasCompactSupport hfc.mul_right
theorem integration_by_parts {V f g : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfc : HasCompactSupport f)
    (v : E) :
    expectation μ V (fun x => D v g x * f x) =
      expectation μ V (fun x => g x * adjoint V v f x) := by
  let fw : E → ℝ := fun x => f x * weight V x
  have hfw : ContDiff ℝ ∞ fw := hf.mul (smooth_weight hV)
  have hfwc : HasCompactSupport fw := hfc.mul_right
  have hi₁ : Integrable (fun x => D v fw x * g x) μ :=
    ((smooth_D hfw v).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (compact_D hfwc v).mul_right
  have hi₂ : Integrable (fun x => fw x * D v g x) μ :=
    (hfw.continuous.mul (smooth_D hg v).continuous).integrable_of_hasCompactSupport
      hfwc.mul_right
  have hi₃ : Integrable (fun x => fw x * g x) μ :=
    (hfw.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfwc.mul_right
  have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₃
    (fun x _ => hfw.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)
  calc
    _ = ∫ x, fw x * D v g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [expectation, fw]
      ring
    _ = -∫ x, D v fw x * g x ∂μ := hp
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [fw] at *
      rw [D_mul (hf.differentiable (by simp))
        ((smooth_weight hV).differentiable (by simp)), D_weight hV v]
      dsimp [adjoint]
      ring
variable {ι : Type*} [Fintype ι]
omit [FiniteDimensional ℝ E] in
lemma expectation_add {V f g : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    expectation μ V (fun x => f x + g x) = expectation μ V f + expectation μ V g := by
  simp only [expectation, add_mul]
  exact integral_add (integrable_weighted μ hV hf hfc) (integrable_weighted μ hV hg hgc)
omit [FiniteDimensional ℝ E] in
lemma expectation_sum {V : E → ℝ} (hV : ContDiff ℝ ∞ V)
    (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i))
    (hfc : ∀ i, HasCompactSupport (f i)) :
    expectation μ V (fun x => ∑ i, f i x) = ∑ i, expectation μ V (f i) := by
  simp only [expectation, Finset.sum_mul]
  exact integral_finsetSum _ (fun i _ => integrable_weighted μ hV (hf i) (hfc i))
lemma divergence_adjoint {V g : E → ℝ} (e : ι → E) (W : ι → E → ℝ)
    (hV : ContDiff ℝ ∞ V) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (hg : ContDiff ℝ ∞ g) (hWc : ∀ i, HasCompactSupport (W i)) :
    expectation μ V (fun x => g x * divergence V e W x) =
      ∑ i, expectation μ V (fun x => D (e i) g x * W i x) := by
  have heq : (fun x => g x * divergence V e W x) =
      fun x => ∑ i, g x * adjoint V (e i) (W i) x := by
    funext x
    simp only [divergence, Finset.mul_sum]
  rw [heq, expectation_sum μ hV (fun i x => g x * adjoint V (e i) (W i) x)
    (fun i => hg.continuous.mul (smooth_adjoint hV (hW i) (e i)).continuous)
    (fun i => (compact_adjoint (V := V) (hWc i) (e i)).mul_left)]
  apply Finset.sum_congr rfl
  intro i _
  exact (integration_by_parts μ hV (hW i) hg (hWc i) (e i)).symm
theorem bochner {V : E → ℝ} (e : ι → E) (W : ι → E → ℝ)
    (hV : ContDiff ℝ ∞ V) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (hWc : ∀ i, HasCompactSupport (W i)) :
    expectation μ V (fun x => (divergence V e W x)^2) =
      (∑ j, ∑ i, expectation μ V (fun x =>
        D (e j) (D (e i) V) x * W i x * W j x)) +
      ∑ j, ∑ i, expectation μ V (fun x => D (e i) (W j) x * D (e j) (W i) x) := by
  have hstep (j : ι) :
      expectation μ V (fun x => D (e j) (divergence V e W) x * W j x) =
        (∑ i, expectation μ V (fun x => D (e j) (D (e i) V) x * W i x * W j x)) +
        ∑ i, expectation μ V (fun x => D (e i) (W j) x * D (e j) (W i) x) := by
    rw [D_divergence hV hW]
    simp_rw [Finset.sum_mul, add_mul]
    rw [expectation_sum μ hV _]
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [expectation_add μ hV]
      · congr 1
        have heq : (fun x => adjoint V (e i) (D (e j) (W i)) x * W j x) =
            fun x => W j x * adjoint V (e i) (D (e j) (W i)) x := by
          funext x; ring
        rw [heq]
        exact (integration_by_parts μ hV (smooth_D (hW i) (e j)) (hW j)
          (compact_D (hWc i) (e j)) (e i)).symm
      · exact (((smooth_D (smooth_D hV (e i)) (e j)).continuous.mul
          (hW i).continuous).mul (hW j).continuous)
      · exact (smooth_adjoint hV (smooth_D (hW i) (e j)) (e i)).continuous.mul
          (hW j).continuous
      · exact (hWc j).mul_left
      · exact (hWc j).mul_left
    · intro i
      exact ((((smooth_D (smooth_D hV (e i)) (e j)).continuous.mul
        (hW i).continuous).mul (hW j).continuous).add
        ((smooth_adjoint hV (smooth_D (hW i) (e j)) (e i)).continuous.mul
          (hW j).continuous))
    · intro i
      exact ((hWc j).mul_left).add ((hWc j).mul_left)
  simp_rw [pow_two]
  rw [divergence_adjoint μ e W hV hW (smooth_divergence hV hW) hWc]
  simp_rw [hstep]
  exact Finset.sum_add_distrib
end WeightedCalculus
namespace MomentCoordinates
open WeightedCalculus Matrix
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public abbrev Space (ι : Type*) := ι → ℝ
public def basis (i : ι) : Space ι := Pi.single i 1
public def pd (i : ι) (f : Space ι → ℝ) : Space ι → ℝ := D (basis i) f
public def grad (f : Space ι → ℝ) (x : Space ι) : Space ι := fun i => pd i f x
public def hess (f : Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ :=
  fun i j => pd j (pd i f) x
lemma basis_sum (v : Space ι) : ∑ i, v i • basis i = v := by
  ext j
  simp [basis, Finset.sum_apply, Pi.single_apply]
lemma linear_coordinates (L : Space ι →L[ℝ] ℝ) (v : Space ι) :
    L v = ∑ i, L (basis i) * v i := by
  conv_lhs => rw [← basis_sum v]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma pd_comp {f : Space ι → ℝ} {F : Space ι → Space ι}
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F) (j : ι) :
    pd j (f ∘ F) = fun x => ∑ i, pd i f (F x) *
      pd j (fun y => F y i) x := by
  funext x
  simp only [pd, D, fderiv_comp x (hf (F x)) (hF x),
    ContinuousLinearMap.comp_apply]
  rw [linear_coordinates]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_apply (hF x) i]
  rfl
lemma pd_coord (i j : ι) :
    pd j (fun x : Space ι => x i) = fun _ => if i = j then 1 else 0 := by
  funext x
  change fderiv ℝ (ContinuousLinearMap.proj i : Space ι →L[ℝ] ℝ) x (basis j) = _
  simp [basis, Pi.single_apply]
lemma smooth_pd {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (i : ι) :
    ContDiff ℝ ∞ (pd i f) := smooth_D hf (basis i)
lemma smooth_grad {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (grad f) := contDiff_pi.mpr (fun i => smooth_pd hf i)
lemma pd_comm {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (i j : ι) :
    pd i (pd j f) = pd j (pd i f) := D_comm hf _ _
lemma hess_symm {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space ι) (i j : ι) :
    hess f x i j = hess f x j i := congrFun (pd_comm hf j i) x
lemma pd_comp_grad {f φ : Space ι → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (a : ι) :
    pd a (f ∘ grad φ) = fun z => ∑ i, hess φ z a i * pd i f (grad φ z) := by
  rw [pd_comp (hf.differentiable (by simp)) ((smooth_grad hφ).differentiable (by simp))]
  funext z
  apply Finset.sum_congr rfl
  intro i _
  change pd i f (grad φ z) * hess φ z i a = _
  rw [hess_symm hφ z i a]
  ring
public def pullA (φ f : Space ι → ℝ) : Space ι → ℝ := fun z =>
  (∑ i, grad φ z i * pd i f (grad φ z)) -
  ∑ i, ∑ j, hess φ z i j * hess f (grad φ z) i j
public def P (φ f : Space ι → ℝ) (a k : ι) : Space ι → ℝ := fun z =>
  ∑ i, hess φ z a i * hess f (grad φ z) i k
public def W (φ f : Space ι → ℝ) (a : ι) : Space ι → ℝ :=
  divergence φ basis (P φ f a)
lemma pd_sum (g : ι → Space ι → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (a : ι) :
    pd a (fun z => ∑ i, g i z) = fun z => ∑ i, pd a (g i) z :=
  D_sum g (fun i => (hg i).differentiable (by simp)) (basis a)
lemma pd_sub {g k : Space ι → ℝ} (hg : ContDiff ℝ ∞ g)
    (hk : ContDiff ℝ ∞ k) (a : ι) :
    pd a (fun z => g z - k z) = fun z => pd a g z - pd a k z :=
  D_sub (hg.differentiable (by simp)) (hk.differentiable (by simp)) (basis a)
lemma pullA_divergence {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) :
    pullA φ f = divergence φ basis (fun i => pd i f ∘ grad φ) := by
  funext z
  simp only [pullA, divergence, adjoint, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change grad φ z i * pd i f (grad φ z) - ∑ j, hess φ z i j * hess f (grad φ z) i j =
    pd i φ z * pd i f (grad φ z) - pd i (pd i f ∘ grad φ) z
  rw [pd_comp_grad (smooth_pd hf i) hφ i]
  rfl
lemma smooth_pullA {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pullA φ f) := by
  rw [pullA_divergence hφ hf]
  exact smooth_divergence hφ (fun i => (smooth_pd hf i).comp (smooth_grad hφ))
lemma P_pd {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (a i : ι) :
    P φ f a i = pd a (pd i f ∘ grad φ) := by
  rw [pd_comp_grad (smooth_pd hf i) hφ a]
  funext z
  apply Finset.sum_congr rfl
  intro j _
  change hess φ z a j * hess f (grad φ z) j i =
    hess φ z a j * hess f (grad φ z) i j
  rw [hess_symm hf _ j i]
lemma smooth_P {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (a i : ι) : ContDiff ℝ ∞ (P φ f a i) := by
  rw [P_pd hφ hf]
  exact smooth_pd ((smooth_pd hf i).comp (smooth_grad hφ)) a
lemma smooth_W {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (a : ι) : ContDiff ℝ ∞ (W φ f a) :=
  smooth_divergence hφ (smooth_P hφ hf a)
theorem W_gradient {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (a : ι) :
    W φ f a = pd a (fun z => pullA φ f z - f (grad φ z)) := by
  change W φ f a = pd a (fun z => pullA φ f z - (f ∘ grad φ) z)
  rw [pd_sub (smooth_pullA hφ hf) (hf.comp (smooth_grad hφ))]
  have hder := D_divergence (e := basis) hφ
    (fun i => (smooth_pd hf i).comp (smooth_grad hφ)) (basis a)
  have hA : pd a (pullA φ f) = fun z => ∑ i,
      (hess φ z i a * pd i f (grad φ z) +
        adjoint φ (basis i) (pd a (pd i f ∘ grad φ)) z) := by
    rw [pullA_divergence hφ hf]
    exact hder
  rw [hA, pd_comp_grad hf hφ a]
  funext z
  simp only [W, divergence, Finset.sum_add_distrib]
  have hc : (∑ i, hess φ z i a * pd i f (grad φ z)) =
      ∑ i, hess φ z a i * pd i f (grad φ z) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hess_symm hφ z i a]
  rw [hc]
  simp_rw [← P_pd hφ hf]
  ring
lemma W_derivative_symm {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (a b : ι) :
    pd b (W φ f a) = pd a (W φ f b) := by
  simp_rw [W_gradient hφ hf]
  exact pd_comm ((smooth_pullA hφ hf).sub (hf.comp (smooth_grad hφ))) b a
lemma compact_pulled_pd {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) (i : ι) :
    HasCompactSupport (pd i f ∘ grad φ) := by
  rw [← hΦ]
  exact (compact_D hfc (basis i)).comp_homeomorph Φ
lemma compact_P {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) (a i : ι) :
    HasCompactSupport (P φ f a i) := by
  rw [P_pd hφ hf]
  exact compact_D (compact_pulled_pd hfc Φ hΦ i) (basis a)
lemma compact_W {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) (a : ι) :
    HasCompactSupport (W φ f a) :=
  compact_divergence (compact_P hφ hf hfc Φ hΦ a)
lemma compact_pullA {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    HasCompactSupport (pullA φ f) := by
  rw [pullA_divergence hφ hf]
  exact compact_divergence (compact_pulled_pd hfc Φ hΦ)
theorem hessian_identity (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
    {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (Φ : Space ι ≃ₜ Space ι)
    (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    expectation μ φ (fun z => pullA φ f z * (pullA φ f z - f (grad φ z))) =
      ∑ a, ∑ k, expectation μ φ (fun z => P φ f k a z * P φ f a k z) := by
  let g : Space ι → ℝ := fun z => pullA φ f z - f (grad φ z)
  have hg : ContDiff ℝ ∞ g := (smooth_pullA hφ hf).sub (hf.comp (smooth_grad hφ))
  calc
    _ = expectation μ φ (fun z => g z *
        divergence φ basis (fun i => pd i f ∘ grad φ) z) := by
      congr 1
      funext z
      rw [← pullA_divergence hφ hf]
      dsimp [g]
      ring
    _ = ∑ a, expectation μ φ (fun z => pd a g z * pd a f (grad φ z)) :=
      divergence_adjoint μ basis _ hφ
        (fun i => (smooth_pd hf i).comp (smooth_grad hφ)) hg
        (compact_pulled_pd hfc Φ hΦ)
    _ = ∑ a, expectation μ φ (fun z => pd a f (grad φ z) * W φ f a z) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      funext z
      rw [W_gradient hφ hf]
      change pd a g z * pd a f (grad φ z) = pd a f (grad φ z) * pd a g z
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      change expectation μ φ (fun z => (pd a f ∘ grad φ) z *
        divergence φ basis (P φ f a) z) = _
      rw [divergence_adjoint μ basis _ hφ (smooth_P hφ hf a)
        ((smooth_pd hf a).comp (smooth_grad hφ)) (compact_P hφ hf hfc Φ hΦ a)]
      apply Finset.sum_congr rfl
      intro k _
      rw [P_pd hφ hf k a]
      rfl
public def B (φ f : Space ι → ℝ) (a l : ι) : Space ι → ℝ := fun z =>
  ∑ k, P φ f a k z * hess φ z k l
public def R (φ f : Space ι → ℝ) (a l : ι) : Space ι → ℝ :=
  divergence φ basis (fun k => pd l (P φ f a k))
lemma B_eq_matrix (φ f : Space ι → ℝ) (z : Space ι) :
    (fun a l => B φ f a l z) = hess φ z * hess f (grad φ z) * hess φ z := by
  ext a l
  rfl
lemma hess_transpose {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (z : Space ι) :
    (hess f z)ᵀ = hess f z := by
  ext i j
  exact hess_symm hf z j i
lemma B_symm {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (z : Space ι) (a l : ι) :
    B φ f a l z = B φ f l a z := by
  have ht : (hess φ z * hess f (grad φ z) * hess φ z)ᵀ =
      hess φ z * hess f (grad φ z) * hess φ z := by
    simp only [Matrix.transpose_mul, hess_transpose hφ, hess_transpose hf, Matrix.mul_assoc]
  have heq := congrFun (congrFun ht l) a
  exact heq
lemma W_derivative {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (a l : ι) :
    pd l (W φ f a) = fun z => B φ f a l z + R φ f a l z := by
  change D (basis l) (divergence φ basis (P φ f a)) = _
  rw [D_divergence hφ (smooth_P hφ hf a)]
  funext z
  simp only [B, R, divergence, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change hess φ z k l * P φ f a k z = P φ f a k z * hess φ z k l
  ring
lemma R_symm {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (z : Space ι) (a l : ι) :
    R φ f a l z = R φ f l a z := by
  have hw := congrFun (W_derivative_symm hφ hf a l) z
  rw [W_derivative hφ hf a l, W_derivative hφ hf l a] at hw
  dsimp at hw
  rw [B_symm hφ hf z a l] at hw
  linarith
end MomentCoordinates
end
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace MomentDifferential
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def detMultilinear : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
  { (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap with
    cont := continuous_id.matrix_det }
lemma detMultilinear_apply (A : Matrix ι ι ℝ) : detMultilinear A = A.det := rfl
lemma smooth_det : ContDiff ℝ ∞ (fun A : Matrix ι ι ℝ => A.det) :=
  (detMultilinear (ι := ι)).contDiff
lemma det_updateRow_eq (A : Matrix ι ι ℝ) (i : ι) (v : ι → ℝ) :
    (A.updateRow i v).det = ∑ j, A.adjugate j i * v j := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec Aᵀ v) i
  simpa only [Matrix.cramer_apply, Matrix.updateCol_transpose,
    Matrix.det_transpose, ← Matrix.adjugate_transpose, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply] using h
lemma det_linearDeriv (A B : Matrix ι ι ℝ) :
    detMultilinear.linearDeriv A B = (A.adjugate * B).trace := by
  change detMultilinear.linearDeriv (fun i j => A i j) (fun i j => B i j) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, (A.updateRow i (B i)).det) = _
  simp_rw [det_updateRow_eq]
  rw [Finset.sum_comm]
  rfl
theorem fderiv_det_apply (A B : Matrix ι ι ℝ) :
    fderiv ℝ (fun A : Matrix ι ι ℝ => A.det) A B = (A.adjugate * B).trace := by
  change fderiv ℝ (detMultilinear (ι := ι)) A B = _
  rw [(detMultilinear.hasFDerivAt A).fderiv]
  exact det_linearDeriv A B
lemma smooth_matrix_det {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) :
    ContDiff ℝ ∞ (fun z => (A z).det) :=
  smooth_det.comp (contDiff_pi.mpr (fun i => contDiff_pi.mpr (hA i)))
lemma smooth_adjugate_entry {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) (i j : ι) :
    ContDiff ℝ ∞ (fun z => (A z).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  apply smooth_matrix_det
  intro k l
  by_cases h : j = k
  · subst k
    simp only [Matrix.updateRow_apply, ite_true]
    exact contDiff_const
  · simpa only [Matrix.updateRow_apply, if_neg (Ne.symm h)] using hA k l
lemma smooth_inverse_entry {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j))
    (hne : ∀ z, (A z).det ≠ 0) (i j : ι) :
    ContDiff ℝ ∞ (fun z => (A z)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((smooth_matrix_det hA).inv hne).mul (smooth_adjugate_entry hA i j)
public def md (v : E) (A : E → Matrix ι ι ℝ) (z : E) : Matrix ι ι ℝ :=
  fun i j => fderiv ℝ (fun z => A z i j) z v
omit [DecidableEq ι] in
lemma md_mul {A B : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j))
    (hB : ∀ i j, ContDiff ℝ ∞ (fun z => B z i j)) (v z : E) :
    md v (fun z => A z * B z) z = md v A z * B z + A z * md v B z := by
  ext i j
  simp only [md, Matrix.mul_apply, Matrix.add_apply]
  rw [fderiv_fun_sum (A := fun k z => A z i k * B z k j) (fun k _ => ((hA i k).differentiable (by simp) z).mul
    ((hB k j).differentiable (by simp) z))]
  simp only [_root_.sum_apply, fderiv_fun_mul ((hA _ _).differentiable (by simp) z)
    ((hB _ _).differentiable (by simp) z), _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring
omit [Fintype ι] [DecidableEq ι] in
lemma md_const (v z : E) (A : Matrix ι ι ℝ) : md v (fun _ : E => A) z = 0 := by
  ext i j
  simp [md]
theorem md_inverse {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j))
    (hne : ∀ z, (A z).det ≠ 0) (v z : E) :
    md v (fun z => (A z)⁻¹) z = -(A z)⁻¹ * md v A z * (A z)⁻¹ := by
  have hAA : (fun z => A z * (A z)⁻¹) = fun _ => (1 : Matrix ι ι ℝ) := by
    funext z
    exact Matrix.mul_nonsing_inv (A z) (isUnit_iff_ne_zero.mpr (hne z))
  have hd := md_mul hA (smooth_inverse_entry hA hne) v z
  rw [hAA, md_const] at hd
  have hm := congrArg (fun B => (A z)⁻¹ * B) hd
  rw [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (A z) (isUnit_iff_ne_zero.mpr (hne z)), Matrix.one_mul] at hm
  have he := eq_neg_of_add_eq_zero_right hm.symm
  simpa only [Matrix.neg_mul, Matrix.mul_assoc] using he
omit [DecidableEq ι] in
lemma fderiv_matrix_apply {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) (v z : E) :
    fderiv ℝ A z v = md v A z := by
  have hd : ∀ i, Differentiable ℝ (fun z j => A z i j) := fun i =>
    (contDiff_pi.mpr (hA i)).differentiable (by simp)
  change fderiv ℝ (fun z i j => A z i j) z v = _
  rw [fderiv_pi (fun i => hd i z)]
  ext i j
  change fderiv ℝ (fun z j => A z i j) z v j = _
  rw [fderiv_pi (fun j => (hA i j).differentiable (by simp) z)]
  rfl
theorem fderiv_logdet {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j))
    (hne : ∀ z, (A z).det ≠ 0) (v z : E) :
    fderiv ℝ (fun z => Real.log (A z).det) z v =
      ((A z)⁻¹ * md v A z).trace := by
  have hAd : Differentiable ℝ A :=
    (contDiff_pi.mpr (fun i => contDiff_pi.mpr (hA i))).differentiable (by simp)
  rw [((smooth_matrix_det hA).differentiable (by simp) z).hasFDerivAt.log (hne z) |>.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  have hc := fderiv_comp z (smooth_det.differentiable (by simp) (A z)) (hAd z)
  change (A z).det⁻¹ * fderiv ℝ ((fun A : Matrix ι ι ℝ => A.det) ∘ A) z v = _
  rw [hc, ContinuousLinearMap.comp_apply]
  erw [fderiv_det_apply (A z) (fderiv ℝ A z v)]
  rw [fderiv_matrix_apply hA]
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
end MomentDifferential
namespace MomentEquation
open WeightedCalculus MomentCoordinates MomentDifferential
open scoped ContDiff Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma smooth_hess {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : ι) :
    ContDiff ℝ ∞ (fun z => hess φ z i j) := smooth_pd (smooth_pd hφ i) j
lemma pd_add {f g : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : ι) : pd i (fun z => f z + g z) = fun z => pd i f z + pd i g z :=
  D_add (hf.differentiable (by simp)) (hg.differentiable (by simp)) _
lemma pd_mul {f g : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : ι) : pd i (fun z => f z * g z) = fun z => pd i f z * g z + f z * pd i g z :=
  D_mul (hf.differentiable (by simp)) (hg.differentiable (by simp)) _
public def C (φ : Space ι → ℝ) (i : ι) : Space ι → Matrix ι ι ℝ :=
  md (basis i) (hess φ)
lemma C_apply (φ : Space ι → ℝ) (i : ι) (z : Space ι) (a b : ι) :
    C φ i z a b = pd i (fun z => hess φ z a b) z := rfl
lemma smooth_C {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (i a b : ι) :
    ContDiff ℝ ∞ (fun z => C φ i z a b) := smooth_pd (smooth_hess hφ a b) i
lemma C_symm_last {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : ι)
    (z : Space ι) (a b : ι) : C φ i z a b = C φ i z b a := by
  simp only [C_apply]
  congr 1
  funext y
  exact hess_symm hφ y a b
lemma C_symm_first {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : ι)
    (z : Space ι) (a b : ι) : C φ i z a b = C φ a z i b := by
  change pd i (pd b (pd a φ)) z = pd a (pd b (pd i φ)) z
  rw [pd_comm (smooth_pd hφ a) i b, pd_comm (smooth_pd hφ i) a b,
    pd_comm hφ i a]
lemma pd_trace {A : Space ι → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) (i : ι) :
    pd i (fun z => (A z).trace) = fun z => (md (basis i) A z).trace := by
  change pd i (fun z => ∑ j, A z j j) = _
  rw [pd_sum _ (fun j => hA j j)]
  rfl
lemma pd_logdet {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hne : ∀ z, (hess φ z).det ≠ 0) (i : ι) :
    pd i (fun z => Real.log (hess φ z).det) =
      fun z => ((hess φ z)⁻¹ * C φ i z).trace := by
  funext z
  exact fderiv_logdet (smooth_hess hφ) hne (basis i) z
theorem first_moment {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {k : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + k - φ z)
    (i : ι) (z : Space ι) :
    (∑ j, hess φ z i j * pd j V (grad φ z)) =
      grad φ z i + ((hess φ z)⁻¹ * C φ i z).trace := by
  have hf : (fun z => Real.log (hess φ z).det) =
      (fun z => (V ∘ grad φ) z + k - φ z) := funext heq
  have hd := congrArg (fun f => pd i f z) hf
  rw [pd_logdet hφ hne, pd_sub ((hV.comp (smooth_grad hφ)).add contDiff_const) hφ,
    pd_add (hV.comp (smooth_grad hφ)) contDiff_const, pd_comp_grad hV hφ i] at hd
  simp only [pd, D, fderiv_const_apply, _root_.zero_apply, add_zero] at hd
  change _ = pd i φ z + _
  dsimp only [pd, D]
  linarith
omit [DecidableEq ι] in
lemma smooth_matrix_product {A B : Space ι → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j))
    (hB : ∀ i j, ContDiff ℝ ∞ (fun z => B z i j)) (i j : ι) :
    ContDiff ℝ ∞ (fun z => (A z * B z) i j) :=
  smooth_sum _ (fun k => (hA i k).mul (hB k j))
omit [DecidableEq ι] in
lemma trace_cyclic_four (A B C D : Matrix ι ι ℝ) :
    (A * B * C * D).trace = (C * D * A * B).trace := by
  rw [Matrix.mul_assoc A B C, Matrix.mul_assoc A (B*C) D,
    Matrix.trace_mul_comm A (B*C*D)]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm B (C * (D*A))]
  simp only [Matrix.mul_assoc]
theorem pd_jacobian_term {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hne : ∀ z, (hess φ z).det ≠ 0) (i j : ι) :
    pd j (fun z => ((hess φ z)⁻¹ * C φ i z).trace) = fun z =>
      ((hess φ z)⁻¹ * md (basis j) (C φ i) z).trace -
        ((hess φ z)⁻¹ * C φ i z * (hess φ z)⁻¹ * C φ j z).trace := by
  rw [pd_trace (smooth_matrix_product (smooth_inverse_entry (smooth_hess hφ) hne)
      (smooth_C hφ i)) j]
  funext z
  rw [md_mul (smooth_inverse_entry (smooth_hess hφ) hne) (smooth_C hφ i),
    md_inverse (smooth_hess hφ) hne]
  change (-((hess φ z)⁻¹) * C φ j z * (hess φ z)⁻¹ * C φ i z +
    (hess φ z)⁻¹ * md (basis j) (C φ i) z).trace = _
  simp only [Matrix.trace_add, Matrix.neg_mul, Matrix.trace_neg]
  rw [trace_cyclic_four (hess φ z)⁻¹ (C φ j z) (hess φ z)⁻¹ (C φ i z)]
  ring
lemma pd_hess_gradient {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (i j : ι) :
    pd j (fun z => ∑ k, hess φ z i k * pd k V (grad φ z)) = fun z =>
      (∑ k, C φ j z i k * pd k V (grad φ z)) +
        (hess φ z * hess V (grad φ z) * hess φ z) i j := by
  erw [pd_sum _ (fun k => (smooth_hess hφ i k).mul
    ((smooth_pd hV k).comp (smooth_grad hφ)))]
  simp_rw [pd_mul (smooth_hess hφ i _) ((smooth_pd hV _).comp (smooth_grad hφ)),
    pd_comp_grad (smooth_pd hV _) hφ]
  funext z
  simp only [Finset.sum_add_distrib]
  congr 1
  change (∑ k, hess φ z i k * ∑ l, hess φ z j l * hess V (grad φ z) k l) = _
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hess_symm hφ z j k]
  ring
theorem twice_moment_raw {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {k : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + k - φ z)
    (i j : ι) (z : Space ι) :
    (hess φ z * hess V (grad φ z) * hess φ z) i j = hess φ z i j +
      ((hess φ z)⁻¹ * md (basis j) (C φ i) z).trace -
      ((hess φ z)⁻¹ * C φ i z * (hess φ z)⁻¹ * C φ j z).trace -
      ∑ l, C φ j z i l * pd l V (grad φ z) := by
  have he : (fun z => ∑ l, hess φ z i l * pd l V (grad φ z)) =
      (fun z => grad φ z i + ((hess φ z)⁻¹ * C φ i z).trace) :=
    funext (first_moment hφ hV hne heq i)
  have hd := congrArg (fun f => pd j f z) he
  have hs : ContDiff ℝ ∞ (fun z => ((hess φ z)⁻¹ * C φ i z).trace) :=
    smooth_sum _ (fun l => smooth_matrix_product
      (smooth_inverse_entry (smooth_hess hφ) hne) (smooth_C hφ i) l l)
  change pd j (fun z => ∑ l, hess φ z i l * pd l V (grad φ z)) z =
    pd j (fun z => pd i φ z + ((hess φ z)⁻¹ * C φ i z).trace) z at hd
  rw [pd_hess_gradient hφ hV i j, pd_add (smooth_pd hφ i) hs,
    pd_jacobian_term hφ hne i j] at hd
  change _ + _ = hess φ z i j + (_ - _) at hd
  linarith
lemma hess_transpose {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Space ι) :
    (hess φ z)ᵀ = hess φ z := by
  ext i j
  exact hess_symm hφ z j i
lemma inverse_transpose {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Space ι) :
    ((hess φ z)⁻¹)ᵀ = (hess φ z)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hess_transpose hφ]
lemma inverse_symm {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Space ι) (i j : ι) :
    (hess φ z)⁻¹ i j = (hess φ z)⁻¹ j i := by
  exact congrArg (fun M : Matrix ι ι ℝ => M j i) (inverse_transpose hφ z)
omit [DecidableEq ι] in
lemma cubic_div_contract (M : Matrix ι ι ℝ) (C : ι → Matrix ι ι ℝ)
    (hC : ∀ d a b, C d a b = C b a d) (k : ι) :
    (∑ d, (M * C d * M) d k) = ∑ b, (M * C b).trace * M b k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro a _
  rw [hC d a b]
theorem inverse_divergence {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hne : ∀ z, (hess φ z).det ≠ 0) (k : ι) (z : Space ι) :
    (∑ d, pd d (fun y => (hess φ y)⁻¹ d k) z) =
      -∑ b, ((hess φ z)⁻¹ * C φ b z).trace * (hess φ z)⁻¹ b k := by
  have hd (d : ι) : pd d (fun y => (hess φ y)⁻¹ d k) z =
      -((hess φ z)⁻¹ * C φ d z * (hess φ z)⁻¹) d k := by
    have hm := congrArg (fun M : Matrix ι ι ℝ => M d k)
      (md_inverse (smooth_hess hφ) hne (basis d) z)
    simpa only [md, C, pd, D, Matrix.neg_mul, Matrix.neg_apply] using hm
  simp_rw [hd, Finset.sum_neg_distrib]
  congr 1
  apply cubic_div_contract
  intro d a b
  rw [C_symm_last hφ d z a b, C_symm_first hφ d z b a,
    C_symm_last hφ b z d a]
theorem inverse_first_moment {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {k : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + k - φ z)
    (a : ι) (z : Space ι) :
    pd a V (grad φ z) = ∑ d,
      (grad φ z d + ((hess φ z)⁻¹ * C φ d z).trace) * (hess φ z)⁻¹ d a := by
  have hv : hess φ z *ᵥ grad V (grad φ z) =
      fun d => grad φ z d + ((hess φ z)⁻¹ * C φ d z).trace := by
    ext d
    exact first_moment hφ hV hne heq d z
  have hm := congrArg (fun v => ((hess φ z)⁻¹ *ᵥ v) a) hv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (hne z)), Matrix.one_mulVec] at hm
  change grad V (grad φ z) a = _
  rw [hm]
  apply Finset.sum_congr rfl
  intro d _
  change (hess φ z)⁻¹ a d * (grad φ z d + ((hess φ z)⁻¹ * C φ d z).trace) = _
  erw [inverse_symm hφ z a d]
  ring
theorem weighted_inverse_divergence {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {k : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + k - φ z)
    (a : ι) (z : Space ι) :
    (∑ d, (pd d (fun y => (hess φ y)⁻¹ d a) z - grad φ z d * (hess φ z)⁻¹ d a)) =
      -pd a V (grad φ z) := by
  rw [Finset.sum_sub_distrib, inverse_divergence hφ hne a z,
    inverse_first_moment hφ hV hne heq a z]
  simp only [add_mul, Finset.sum_add_distrib]
  ring
lemma pd_C_swap {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j k d : ι) :
    pd j (fun z => C φ i z k d) = pd d (fun z => C φ i z j k) := by
  change pd j (pd i (pd d (pd k φ))) = pd d (pd i (pd k (pd j φ)))
  rw [pd_comm (smooth_pd (smooth_pd hφ k) d) j i,
    pd_comm (smooth_pd hφ k) j d,
    pd_comm (smooth_pd (smooth_pd hφ k) j) i d,
    pd_comm hφ j k]
lemma trace_fourth {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : ι) (z : Space ι) :
    ((hess φ z)⁻¹ * md (basis j) (C φ i) z).trace =
      ∑ d, ∑ k, (hess φ z)⁻¹ d k * pd d (fun z => C φ i z j k) z := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  change (hess φ z)⁻¹ d k * pd j (fun z => C φ i z k d) z = _
  rw [pd_C_swap hφ i j k d]
theorem divergence_cubic {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {k : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + k - φ z)
    (i j : ι) (z : Space ι) :
    (∑ d, (pd d (fun y => ∑ a, (hess φ y)⁻¹ d a * C φ i y j a) z -
      grad φ z d * ∑ a, (hess φ z)⁻¹ d a * C φ i z j a)) =
    ((hess φ z)⁻¹ * md (basis j) (C φ i) z).trace -
      ∑ a, C φ j z i a * pd a V (grad φ z) := by
  have hsM := smooth_inverse_entry (smooth_hess hφ) hne
  have hd (d : ι) : pd d (fun y => ∑ a, (hess φ y)⁻¹ d a * C φ i y j a) z =
      ∑ a, (pd d (fun y => (hess φ y)⁻¹ d a) z * C φ i z j a +
        (hess φ z)⁻¹ d a * pd d (fun y => C φ i y j a) z) := by
    rw [pd_sum _ (fun a => (hsM d a).mul (smooth_C hφ i j a))]
    apply Finset.sum_congr rfl
    intro a _
    exact congrFun (pd_mul (hsM d a) (smooth_C hφ i j a) d) z
  simp_rw [hd]
  rw [trace_fourth hφ i j z]
  have halg : (∑ d, ((∑ a, (pd d (fun y => (hess φ y)⁻¹ d a) z * C φ i z j a +
        (hess φ z)⁻¹ d a * pd d (fun y => C φ i y j a) z)) -
      grad φ z d * ∑ a, (hess φ z)⁻¹ d a * C φ i z j a)) =
      (∑ d, ∑ a, (hess φ z)⁻¹ d a * pd d (fun y => C φ i y j a) z) +
      ∑ a, (∑ d, (pd d (fun y => (hess φ y)⁻¹ d a) z -
        grad φ z d * (hess φ z)⁻¹ d a)) * C φ i z j a := by
    simp only [Finset.mul_sum, Finset.sum_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun d a => pd d (fun y => (hess φ y)⁻¹ d a) z * C φ i z j a)]
    have hc : (∑ d, ∑ a, grad φ z d * ((hess φ z)⁻¹ d a * C φ i z j a)) =
        ∑ a, ∑ d, grad φ z d * (hess φ z)⁻¹ d a * C φ i z j a := by
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hc]
    ring
  rw [halg]
  simp_rw [weighted_inverse_divergence hφ hV hne heq]
  have hr : (∑ a, -pd a V (grad φ z) * C φ i z j a) =
      -(∑ a, C φ j z i a * pd a V (grad φ z)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [C_symm_first hφ i z j a]
    ring
  rw [hr]
  ring
theorem twice_moment {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {k : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + k - φ z)
    (i j : ι) (z : Space ι) :
    (hess φ z * hess V (grad φ z) * hess φ z - hess φ z) i j =
      (∑ d, (pd d (fun y => ∑ a, (hess φ y)⁻¹ d a * C φ i y j a) z -
        grad φ z d * ∑ a, (hess φ z)⁻¹ d a * C φ i z j a)) -
      ((hess φ z)⁻¹ * C φ i z * (hess φ z)⁻¹ * C φ j z).trace := by
  rw [divergence_cubic hφ hV hne heq, Matrix.sub_apply,
    twice_moment_raw hφ hV hne heq i j z]
  ring
end MomentEquation
namespace TargetCoordinates
open WeightedCalculus MomentCoordinates MomentDifferential MomentEquation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def target (Φ : Space ι ≃ₜ Space ι) (g : Space ι → ℝ) : Space ι → ℝ := g ∘ Φ.symm
lemma target_pull {φ : Space ι → ℝ} (Φ : Space ι ≃ₜ Space ι)
    (hΦ : (Φ : Space ι → Space ι) = grad φ) (g : Space ι → ℝ) :
    target Φ g ∘ grad φ = g := by
  rw [← hΦ]
  funext z
  exact congrArg g (Φ.symm_apply_apply z)
lemma target_apply {φ : Space ι → ℝ} (Φ : Space ι ≃ₜ Space ι)
    (hΦ : (Φ : Space ι → Space ι) = grad φ) (g : Space ι → ℝ) (z : Space ι) :
    target Φ g (grad φ z) = g z := congrFun (target_pull Φ hΦ g) z
omit [DecidableEq ι] in
lemma smooth_target {Φ : Space ι ≃ₜ Space ι}
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) {g : Space ι → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (target Φ g) := hg.comp hInv
lemma target_chain {φ g : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (Φ : Space ι ≃ₜ Space ι)
    (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i : ι) (z : Space ι) :
    pd i g z = ∑ j, hess φ z i j * pd j (target Φ g) (grad φ z) := by
  have he := congrFun (pd_comp_grad (smooth_target hInv hg) hφ i) z
  rw [target_pull Φ hΦ] at he
  exact he
lemma pd_target {φ g : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (hne : ∀ z, (hess φ z).det ≠ 0)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i : ι) (z : Space ι) :
    pd i (target Φ g) (grad φ z) = ∑ j, (hess φ z)⁻¹ i j * pd j g z := by
  have he : grad g z = hess φ z *ᵥ grad (target Φ g) (grad φ z) := by
    ext k
    exact target_chain hφ hg Φ hΦ hInv k z
  change grad (target Φ g) (grad φ z) i = ((hess φ z)⁻¹ *ᵥ grad g z) i
  rw [he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hne z)),
    Matrix.one_mulVec]
lemma stein {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hV : ContDiff ℝ ∞ V)
    (hne : ∀ z, (hess φ z).det ≠ 0) {c : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + c - φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i : ι) (z : Space ι) :
    divergence V basis (fun j => target Φ (fun y => hess φ y i j)) (grad φ z) = grad φ z i := by
  change (∑ j, (pd j V (grad φ z) * target Φ (fun y => hess φ y i j) (grad φ z) -
    pd j (target Φ (fun y => hess φ y i j)) (grad φ z))) = _
  simp_rw [target_apply Φ hΦ, pd_target hφ (smooth_hess hφ _ _) hne Φ hΦ hInv]
  rw [Finset.sum_sub_distrib]
  have ht : (∑ j, ∑ k, (hess φ z)⁻¹ j k * pd k (fun y => hess φ y i j) z) =
      ((hess φ z)⁻¹ * C φ i z).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    change (hess φ z)⁻¹ j k * C φ k z i j = (hess φ z)⁻¹ j k * C φ i z k j
    rw [C_symm_first hφ k z i j]
  rw [ht]
  have hm := first_moment hφ hV hne heq i z
  have hs : (∑ j, pd j V (grad φ z) * hess φ z i j) =
      ∑ j, hess φ z i j * pd j V (grad φ z) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs, hm]
  ring
lemma divergence_product {V : Space ι → ℝ} (P : ι → Space ι → ℝ)
    (T : ι → ι → Space ι → ℝ) (hP : ∀ k, ContDiff ℝ ∞ (P k))
    (hT : ∀ k j, ContDiff ℝ ∞ (T k j)) :
    divergence V basis (fun j z => ∑ k, P k z * T k j z) = fun z =>
      (∑ k, P k z * divergence V basis (T k) z) -
      ∑ k, ∑ j, pd j (P k) z * T k j z := by
  funext z
  change (∑ j, (pd j V z * ∑ k, P k z * T k j z -
    pd j (fun y => ∑ k, P k y * T k j y) z)) = _
  simp_rw [pd_sum _ (fun k => (hP k).mul (hT k _))]
  simp_rw [pd_mul (hP _) (hT _ _)]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    divergence, adjoint]
  rw [Finset.sum_comm (f := fun j k => pd j V z * (P k z * T k j z)),
    Finset.sum_comm (f := fun j k => pd j (P k) z * T k j z),
    Finset.sum_comm (f := fun j k => P k z * pd j (T k j) z)]
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
  have he : (∑ k, ∑ j, pd j V z * P k z * T k j z) =
      ∑ k, ∑ j, P k z * D (basis j) V z * T k j z := by
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    change pd j V z * P k z * T k j z = P k z * pd j V z * T k j z
    ring
  rw [he]
  change _ - (_ + _) = _ - _ - _
  dsimp only [pd]
  ring
lemma row_adjoint {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hV : ContDiff ℝ ∞ V)
    (hne : ∀ z, (hess φ z).det ≠ 0) {c : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + c - φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (P : ι → Space ι → ℝ) (hP : ∀ k, ContDiff ℝ ∞ (P k)) (z : Space ι) :
    divergence V basis (fun j => target Φ (fun y => ∑ k, P k y * hess φ y k j))
      (grad φ z) = divergence φ basis P z := by
  have he : (fun j => target Φ (fun y => ∑ k, P k y * hess φ y k j)) =
      fun j x => ∑ k, target Φ (P k) x * target Φ (fun y => hess φ y k j) x := rfl
  rw [he, divergence_product _ _ (fun k => smooth_target hInv (hP k))
    (fun k j => smooth_target hInv (smooth_hess hφ k j))]
  simp_rw [target_apply Φ hΦ, stein hφ hV hne heq Φ hΦ hInv]
  have hc (k : ι) : (∑ j, pd j (target Φ (P k)) (grad φ z) * hess φ z k j) = pd k (P k) z := by
    rw [target_chain hφ (hP k) Φ hΦ hInv k z]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hc]
  change _ = ∑ k, (pd k φ z * P k z - pd k (P k) z)
  rw [Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change P k z * pd k φ z = pd k φ z * P k z
  ring
public def sourceMeasure (μ : Measure (Space ι)) (φ : Space ι → ℝ) : Measure (Space ι) :=
  μ.withDensity (fun z => ENNReal.ofReal (weight φ z))
public def targetMeasure (μ : Measure (Space ι)) (V : Space ι → ℝ) (Z : ℝ) : Measure (Space ι) :=
  μ.withDensity (fun x => ENNReal.ofReal (weight V x / Z))
public def normalizedE (μ : Measure (Space ι)) (V : Space ι → ℝ) (Z : ℝ) (F : Space ι → ℝ) : ℝ :=
  expectation μ V F / Z
variable (μ : Measure (Space ι))
omit [DecidableEq ι] in
lemma source_integral {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (F : Space ι → ℝ) :
    (∫ z, F z ∂sourceMeasure μ φ) = expectation μ φ F := by
  rw [sourceMeasure, integral_withDensity_eq_integral_toReal_smul
    ((smooth_weight hφ).continuous.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul, expectation]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (show 0 ≤ weight φ z from le_of_lt (Real.exp_pos _))]
  ring
omit [DecidableEq ι] in
lemma target_integral {V : Space ι → ℝ} (hV : ContDiff ℝ ∞ V) {Z : ℝ} (hZ : 0 < Z)
    (F : Space ι → ℝ) : (∫ x, F x ∂targetMeasure μ V Z) = normalizedE μ V Z F := by
  rw [targetMeasure, integral_withDensity_eq_integral_toReal_smul
    (((smooth_weight hV).continuous.div_const Z).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  change (∫ x, (ENNReal.ofReal (weight V x / Z)).toReal • F x ∂μ) = _
  have hw (x : Space ι) : 0 ≤ weight V x / Z := div_nonneg (le_of_lt (Real.exp_pos _)) hZ.le
  simp only [ENNReal.toReal_ofReal (hw _), smul_eq_mul]
  have he : (fun x => weight V x / Z * F x) = fun x => (F x * weight V x) / Z := by
    funext x
    ring
  rw [he, integral_div]
  rfl
lemma expectation_transport {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) {Z : ℝ} (hZ : 0 < Z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hmap : Measure.map (grad φ) (sourceMeasure μ φ) = targetMeasure μ V Z)
    (F : Space ι → ℝ) : expectation μ φ (F ∘ grad φ) = normalizedE μ V Z F := by
  rw [← source_integral μ hφ, ← target_integral μ hV hZ, ← hmap, ← hΦ]
  exact (Φ.measurableEmbedding.integral_map F).symm
lemma target_expectation {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) {Z : ℝ} (hZ : 0 < Z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hmap : Measure.map (grad φ) (sourceMeasure μ φ) = targetMeasure μ V Z)
    (F : Space ι → ℝ) : expectation μ φ F = normalizedE μ V Z (target Φ F) := by
  rw [← expectation_transport μ hφ hV hZ Φ hΦ hmap, target_pull Φ hΦ]
end TargetCoordinates
namespace MomentOperator
open WeightedCalculus MomentCoordinates MomentDifferential MomentEquation TargetCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def tau (Φ : Space ι ≃ₜ Space ι) (φ : Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ :=
  hess φ (Φ.symm x)
public def A (Φ : Space ι ≃ₜ Space ι) (φ f : Space ι → ℝ) : Space ι → ℝ := fun x =>
  (∑ i, x i * pd i f x) - ∑ i, ∑ j, tau Φ φ x i j * hess f x i j
public def flux (Φ : Space ι ≃ₜ Space ι) (φ f : Space ι → ℝ) (i : ι) : Space ι → ℝ := fun x =>
  ∑ j, tau Φ φ x i j * pd j f x
lemma A_pull {φ f : Space ι → ℝ}
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    A Φ φ f ∘ grad φ = pullA φ f := by
  funext z
  have he : Φ.symm (grad φ z) = z := by rw [← hΦ]; exact Φ.symm_apply_apply z
  simp only [Function.comp_apply, A, tau, he, pullA]
lemma A_target {φ f : Space ι → ℝ}
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    A Φ φ f = target Φ (pullA φ f) := by
  funext x
  obtain ⟨z,rfl⟩ := Φ.surjective x
  rw [hΦ, target_apply Φ hΦ]
  exact congrFun (A_pull Φ hΦ) z
lemma smooth_A {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (Φ : Space ι ≃ₜ Space ι)
    (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) : ContDiff ℝ ∞ (A Φ φ f) := by
  rw [A_target Φ hΦ]
  exact smooth_target hInv (smooth_pullA hφ hf)
lemma compact_A {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    HasCompactSupport (A Φ φ f) := by
  rw [A_target Φ hΦ]
  exact (compact_pullA hφ hf hfc Φ hΦ).comp_homeomorph Φ.symm
lemma A_divergence {φ V f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) {c : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + c - φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) :
    divergence V basis (flux Φ φ f) = A Φ φ f := by
  have he : flux Φ φ f = fun j => target Φ (fun z => ∑ k, pd k f (grad φ z) * hess φ z k j) := by
    funext j x
    change (∑ k, hess φ (Φ.symm x) j k * pd k f x) =
      ∑ k, pd k f (grad φ (Φ.symm x)) * hess φ (Φ.symm x) k j
    have hcancel : grad φ (Φ.symm x) = x := by rw [← hΦ]; exact Φ.apply_symm_apply x
    rw [hcancel]
    apply Finset.sum_congr rfl
    intro k _
    rw [hess_symm hφ _ j k]
    ring
  rw [he]
  funext x
  obtain ⟨z,rfl⟩ := Φ.surjective x
  rw [hΦ, row_adjoint hφ hV hne heq Φ hΦ hInv
    (fun k z => pd k f (grad φ z)) (fun k => (smooth_pd hf k).comp (smooth_grad hφ)) z]
  change divergence φ basis (fun k => pd k f ∘ grad φ) z = _
  rw [← pullA_divergence hφ hf]
  exact (congrFun (A_pull Φ hΦ) z).symm
lemma W_flux {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (Φ : Space ι ≃ₜ Space ι)
    (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (a : ι) :
    target Φ (W φ f a) = flux Φ φ (A Φ φ f - f) a := by
  funext x
  obtain ⟨z,rfl⟩ := Φ.surjective x
  rw [hΦ, target_apply Φ hΦ]
  have he : pullA φ f - f ∘ grad φ = (A Φ φ f - f) ∘ grad φ := by
    rw [← A_pull Φ hΦ]
    rfl
  rw [W_gradient hφ hf a]
  change pd a (pullA φ f - f ∘ grad φ) z = _
  rw [he]
  change pd a ((fun x => A Φ φ f x - f x) ∘ grad φ) z = _
  rw [pd_comp_grad ((smooth_A hφ hf Φ hΦ hInv).sub hf) hφ]
  change (∑ j, hess φ z a j * pd j (A Φ φ f - f) (grad φ z)) =
    ∑ j, hess φ (Φ.symm (grad φ z)) a j * pd j (A Φ φ f - f) (grad φ z)
  have hc : Φ.symm (grad φ z) = z := by rw [← hΦ]; exact Φ.symm_apply_apply z
  rw [hc]
lemma double_divergence {φ V f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) {c : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + c - φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) :
    divergence V basis (fun a => target Φ (W φ f a)) = A Φ φ (A Φ φ f - f) := by
  simp_rw [W_flux hφ hf Φ hΦ hInv]
  exact A_divergence hφ hV ((smooth_A hφ hf Φ hΦ hInv).sub hf) hne heq Φ hΦ hInv
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
lemma hessian_identity_target {φ V f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {Z : ℝ} (hZ : 0 < Z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hmap : Measure.map (grad φ) (sourceMeasure μ φ) = targetMeasure μ V Z) :
    normalizedE μ V Z (fun x => (A Φ φ f x) * (A Φ φ f x - f x)) =
      normalizedE μ V Z (fun x => ∑ a, ∑ k,
        (tau Φ φ x * hess f x) k a * (tau Φ φ x * hess f x) a k) := by
  have ht := MomentCoordinates.hessian_identity μ hφ hf hfc Φ hΦ
  have hleft : (fun z => pullA φ f z * (pullA φ f z - f (grad φ z))) =
      (fun x => A Φ φ f x * (A Φ φ f x - f x)) ∘ grad φ := by
    rw [← A_pull Φ hΦ]
    rfl
  rw [hleft, expectation_transport μ hφ hV hZ Φ hΦ hmap] at ht
  have hs : expectation μ φ (fun z => ∑ a, ∑ k, P φ f k a z * P φ f a k z) =
      ∑ a, ∑ k, expectation μ φ (fun z => P φ f k a z * P φ f a k z) := by
    rw [expectation_sum μ hφ _ (fun a => (smooth_sum _ (fun k =>
      (smooth_P hφ hf k a).mul (smooth_P hφ hf a k))).continuous)
      (fun a => compact_sum _ (fun k => (compact_P hφ hf hfc Φ hΦ k a).mul_right))]
    apply Finset.sum_congr rfl
    intro a _
    exact expectation_sum μ hφ _ (fun k => ((smooth_P hφ hf k a).mul (smooth_P hφ hf a k)).continuous)
      (fun k => (compact_P hφ hf hfc Φ hΦ k a).mul_right)
  rw [← hs] at ht
  have hr : (fun z => ∑ a, ∑ k, P φ f k a z * P φ f a k z) =
      (fun x => ∑ a, ∑ k, (tau Φ φ x * hess f x) k a * (tau Φ φ x * hess f x) a k) ∘ grad φ := by
    funext z
    have hc : Φ.symm (grad φ z) = z := by rw [← hΦ]; exact Φ.symm_apply_apply z
    simp only [Function.comp_apply, tau, hc, Matrix.mul_apply, P]
  rw [hr, expectation_transport μ hφ hV hZ Φ hΦ hmap] at ht
  exact ht
end MomentOperator
namespace MomentMatrix
open Matrix
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma trace_mul_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hQ]
  change 0 ≤ (Qᴴ * Q * B).trace
  rw [← Matrix.trace_mul_cycle Q B Qᴴ]
  exact (hB.mul_mul_conjTranspose_same Q).trace_nonneg
lemma trace_conjugate_nonneg {A H : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hH : Hᵀ = H) : 0 ≤ (A * H * A * H).trace := by
  have hc : (H * A * H).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hH] using
      hA.conjTranspose_mul_mul_same H
  simpa only [Matrix.mul_assoc] using trace_mul_nonneg hA hc
lemma trace_energy_nonneg {M H B : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hH : H.PosSemidef) (hB : Bᵀ = B) : 0 ≤ (M * B * H * B).trace := by
  have hc : (B * H * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hB] using
      hH.conjTranspose_mul_mul_same B
  simpa only [Matrix.mul_assoc] using trace_mul_nonneg hM hc
lemma quadratic_cs (a b c : ℝ) (h : ∀ t : ℝ, 0 ≤ c - 2 * t * b + t^2 * a) :
    b^2 ≤ a * c := by
  have hd := discrim_le_zero (a := a) (b := -2 * b) (c := c) (fun t => by
    have ht := h t
    nlinarith)
  dsimp [discrim] at hd
  nlinarith
lemma trace_energy_quadratic (M T H B : Matrix ι ι ℝ)
    (hMT : M * T = 1) (hTM : T * M = 1) (t : ℝ) :
    (M * (B - t • T) * H * (B - t • T)).trace =
      (M * B * H * B).trace - 2 * t * (B * H).trace +
      t^2 * (T * H).trace := by
  have hc₁ : (M * B * H * T).trace = (B * H).trace := by
    rw [Matrix.trace_mul_cycle (M * B) H T, ← Matrix.mul_assoc T M B,
      hTM, Matrix.one_mul]
  have hc₂ : (M * T * H * B).trace = (B * H).trace := by
    rw [hMT, Matrix.one_mul, Matrix.trace_mul_comm H B]
  have hc₃ : (M * T * H * T).trace = (T * H).trace := by
    rw [hMT, Matrix.one_mul, Matrix.trace_mul_comm H T]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hc₁, hc₂, hc₃]
  ring
theorem trace_cs {M T H B : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hH : H.PosSemidef) (hT : Tᵀ = T) (hB : Bᵀ = B)
    (hMT : M * T = 1) (hTM : T * M = 1) :
    (B * H).trace ^ 2 ≤ (T * H).trace * (M * B * H * B).trace := by
  apply quadratic_cs
  intro t
  rw [← trace_energy_quadratic M T H B hMT hTM t]
  apply trace_energy_nonneg hM hH
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, hB, hT]
omit [DecidableEq ι] in
lemma form_symm {H : Matrix ι ι ℝ} (hH : Hᵀ = H) (v w : ι → ℝ) :
    v ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ (H *ᵥ v) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hH, dotProduct_comm]
omit [DecidableEq ι] in
lemma form_nonneg {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ (H *ᵥ v) := by
  simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg v
omit [DecidableEq ι] in
lemma form_quadratic {H : Matrix ι ι ℝ} (hH : Hᵀ = H)
    (v w : ι → ℝ) (t : ℝ) :
    (w - t • v) ⬝ᵥ (H *ᵥ (w - t • v)) =
      w ⬝ᵥ (H *ᵥ w) - 2 * t * (v ⬝ᵥ (H *ᵥ w)) + t^2 * (v ⬝ᵥ (H *ᵥ v)) := by
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
    sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [form_symm hH w v]
  ring
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
lemma integral_quadratic_cs {a b c : X → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (h : ∀ t x, 0 ≤ c x - 2 * t * b x + t^2 * a x) :
    (∫ x, b x ∂μ)^2 ≤ (∫ x, a x ∂μ) * (∫ x, c x ∂μ) := by
  apply quadratic_cs
  intro t
  have ht : 0 ≤ ∫ x, c x - 2 * t * b x + t^2 * a x ∂μ :=
    integral_nonneg (fun x => h t x)
  rw [integral_add (f := fun x => c x - 2*t*b x) (g := fun x => t^2*a x)
      (hc.sub (hb.const_mul (2*t))) (ha.const_mul (t^2)),
    integral_sub (f := c) (g := fun x => 2*t*b x) hc (hb.const_mul (2*t)),
    integral_const_mul, integral_const_mul] at ht
  exact ht
theorem integral_trace_cs {M T H B : X → Matrix ι ι ℝ}
    (hM : ∀ x, (M x).PosSemidef) (hH : ∀ x, (H x).PosSemidef)
    (hT : ∀ x, (T x)ᵀ = T x) (hB : ∀ x, (B x)ᵀ = B x)
    (hMT : ∀ x, M x * T x = 1) (hTM : ∀ x, T x * M x = 1)
    (hi₁ : Integrable (fun x => (T x * H x).trace) μ)
    (hi₂ : Integrable (fun x => (B x * H x).trace) μ)
    (hi₃ : Integrable (fun x => (M x * B x * H x * B x).trace) μ) :
    (∫ x, (B x * H x).trace ∂μ)^2 ≤
      (∫ x, (T x * H x).trace ∂μ) * (∫ x, (M x * B x * H x * B x).trace ∂μ) := by
  apply integral_quadratic_cs μ hi₁ hi₂ hi₃
  intro t x
  rw [← trace_energy_quadratic (M x) (T x) (H x) (B x) (hMT x) (hTM x) t]
  apply trace_energy_nonneg (hM x) (hH x)
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, hB x, hT x]
omit [DecidableEq ι] in
theorem integral_form_cs {H : X → Matrix ι ι ℝ} {v w : X → ι → ℝ}
    (hH : ∀ x, (H x).PosSemidef)
    (hi₁ : Integrable (fun x => v x ⬝ᵥ (H x *ᵥ v x)) μ)
    (hi₂ : Integrable (fun x => v x ⬝ᵥ (H x *ᵥ w x)) μ)
    (hi₃ : Integrable (fun x => w x ⬝ᵥ (H x *ᵥ w x)) μ) :
    (∫ x, v x ⬝ᵥ (H x *ᵥ w x) ∂μ)^2 ≤
      (∫ x, v x ⬝ᵥ (H x *ᵥ v x) ∂μ) * (∫ x, w x ⬝ᵥ (H x *ᵥ w x) ∂μ) := by
  apply integral_quadratic_cs μ hi₁ hi₂ hi₃
  intro t x
  have hs : (H x)ᵀ = H x := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hH x).isHermitian.eq
  rw [← form_quadratic hs (v x) (w x) t]
  exact form_nonneg (hH x) _
end MomentMatrix
namespace DensityEnergy
open MeasureTheory Matrix WeightedCalculus
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public abbrev Space (ι : Type*) := ι → ℝ
public def e (i : ι) : Space ι := Pi.single i 1
public def grad (f : Space ι → ℝ) (x : Space ι) : ι → ℝ := fun i => D (e i) f x
public def gamma (τ : Space ι → Matrix ι ι ℝ) (f g : Space ι → ℝ) (x : Space ι) : ℝ :=
  grad f x ⬝ᵥ (τ x *ᵥ grad g x)
public def A (τ : Space ι → Matrix ι ι ℝ) (f : Space ι → ℝ) (x : Space ι) : ℝ :=
  (∑ i, x i * D (e i) f x) - ∑ i, ∑ j, τ x i j * D (e i) (D (e j) f) x
lemma grad_mul {f g : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    grad (fun x => f x*g x) = fun x => g x • grad f x + f x • grad g x := by
  funext x i
  simpa only [grad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (g x)] using
    congrFun (D_mul (hf.differentiable (by simp)) (hg.differentiable (by simp)) (e i)) x
lemma gamma_symm {τ : Space ι → Matrix ι ι ℝ} (hτ : ∀ x, (τ x)ᵀ = τ x)
    (f g : Space ι → ℝ) (x : Space ι) : gamma τ f g x = gamma τ g f x :=
  MomentMatrix.form_symm (hτ x) _ _
lemma gamma_nonneg {τ : Space ι → Matrix ι ι ℝ} (hτ : ∀ x, (τ x).PosSemidef)
    (f : Space ι → ℝ) (x : Space ι) : 0 ≤ gamma τ f f x :=
  MomentMatrix.form_nonneg (hτ x) _
lemma smooth_gamma {τ : Space ι → Matrix ι ι ℝ}
    (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j))
    {f g : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (gamma τ f g) := by
  unfold gamma grad dotProduct Matrix.mulVec
  apply ContDiff.sum; intro i _
  apply (smooth_D hf _).mul
  apply ContDiff.sum; intro j _
  exact (hτ i j).mul (smooth_D hg _)
lemma compact_gamma_left {τ : Space ι → Matrix ι ι ℝ} {f g : Space ι → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (gamma τ f g) := by
  unfold gamma grad dotProduct Matrix.mulVec
  exact compact_sum _ (fun i => (compact_D hf (e i)).mul_right)
lemma gamma_mul_left {τ : Space ι → Matrix ι ι ℝ} {f g h : Space ι → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space ι) :
    gamma τ (fun x => f x*g x) h x =
      g x*gamma τ f h x + f x*gamma τ g h x := by
  unfold gamma
  rw [grad_mul hf hg]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
lemma gamma_cutoff_square {τ : Space ι → Matrix ι ι ℝ} {η w : Space ι → ℝ}
    (hη : ContDiff ℝ ∞ η) (hw : ContDiff ℝ ∞ w) (x : Space ι) :
    gamma τ (fun x => η x^2*w x) w x =
      η x^2*gamma τ w w x + 2*η x*w x*gamma τ η w x := by
  simp only [pow_two]
  rw [gamma_mul_left (hη.mul hη) hw, gamma_mul_left hη hη]
  ring
lemma cutoff_young {τ : Space ι → Matrix ι ι ℝ} (hτ : ∀ x, (τ x).PosSemidef)
    (η w : Space ι → ℝ) (x : Space ι) :
    -2*η x*w x*gamma τ η w x ≤
      (1/2)*η x^2*gamma τ w w x + 2*w x^2*gamma τ η η x := by
  have hp := MomentMatrix.form_nonneg (hτ x)
    (η x • grad w x + (2*w x) • grad η x)
  have hs : (τ x)ᵀ = τ x := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hτ x).isHermitian.eq
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at hp
  rw [MomentMatrix.form_symm hs (grad w x) (grad η x)] at hp
  change _ ≤ (1/2)*η x^2*(grad w x ⬝ᵥ (τ x *ᵥ grad w x)) +
    2*w x^2*(grad η x ⬝ᵥ (τ x *ᵥ grad η x))
  unfold gamma
  nlinarith
theorem caccioppoli (μ : Measure (Space ι)) [IsFiniteMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j))
    (htp : ∀ x, (τ x).PosSemidef)
    {η w : Space ι → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hw : ContDiff ℝ ∞ w) (hiw : Integrable (fun x => w x^2) μ)
    (hzero : (∫ x, gamma τ (fun x => η x^2*w x) w x ∂μ) = 0)
    {c : ℝ} (hbound : ∀ x, gamma τ η η x ≤ c) :
    (∫ x, η x^2*gamma τ w w x ∂μ) ≤ 4*c*(∫ x, w x^2 ∂μ) := by
  have hcη : HasCompactSupport (fun x => η x^2) := by
    rw [show (fun x => η x^2) = η*η by ext x; simp only [Pi.mul_apply, pow_two]]
    exact hηc.mul_right
  have hc₂ : HasCompactSupport (fun x => 2*η x) := hηc.mul_left
  have hi₁ : Integrable (fun x => η x^2*gamma τ w w x) μ :=
    ((hη.pow 2).mul (smooth_gamma hts hw hw)).continuous.integrable_of_hasCompactSupport
      hcη.mul_right
  have hi₂ : Integrable (fun x => 2*η x*w x*gamma τ η w x) μ :=
    (((contDiff_const.mul hη).mul hw).mul (smooth_gamma hts hη hw)).continuous.integrable_of_hasCompactSupport
      hc₂.mul_right.mul_right
  have hi₃ : Integrable (fun x => w x^2*gamma τ η η x) μ :=
    ((hw.pow 2).mul (smooth_gamma hts hη hη)).continuous.integrable_of_hasCompactSupport
      (compact_gamma_left hηc).mul_left
  have het : (∫ x, η x^2*gamma τ w w x ∂μ) =
      -(∫ x, 2*η x*w x*gamma τ η w x ∂μ) := by
    simp_rw [gamma_cutoff_square hη hw] at hzero
    rw [integral_add hi₁ hi₂] at hzero
    linarith
  have hh := integral_mono hi₂.neg ((hi₁.const_mul (1/2)).add (hi₃.const_mul 2))
    (fun x => by simpa only [Pi.neg_apply, Pi.add_apply, neg_mul, mul_assoc] using cutoff_young htp η w x)
  simp only [Pi.neg_apply, Pi.add_apply] at hh
  rw [integral_neg, integral_add (hi₁.const_mul (1/2)) (hi₃.const_mul 2),
    integral_const_mul, integral_const_mul, ← het] at hh
  have hb := integral_mono hi₃ (hiw.const_mul c) (fun x => by
    simpa only [mul_comm c] using mul_le_mul_of_nonneg_left (hbound x) (sq_nonneg (w x)))
  rw [integral_const_mul] at hb
  nlinarith
end DensityEnergy
end
open scoped ContDiff Topology
noncomputable section
namespace SmoothCutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance dualNorm : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance dualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
public def base : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
public def cutoff (r : ℝ) (x : E) : ℝ := (base (E:=E) : E → ℝ) (r⁻¹ • x)
lemma base_smooth : ContDiff ℝ ∞ (base (E:=E) : E → ℝ) := (base (E:=E)).contDiff
lemma smooth (r : ℝ) : ContDiff ℝ ∞ (cutoff (E:=E) r) :=
  base_smooth.comp (contDiff_const.smul contDiff_id)
lemma nonneg (r : ℝ) (x : E) : 0 ≤ cutoff r x := (base (E:=E)).nonneg
lemma le_one (r : ℝ) (x : E) : cutoff r x ≤ 1 := (base (E:=E)).le_one
lemma even (r : ℝ) : Function.Even (cutoff (E:=E) r) := by
  intro x
  simpa only [cutoff, smul_neg] using (base (E:=E)).neg (r⁻¹ • x)
lemma eq_one {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ ≤ r) : cutoff r x = 1 := by
  apply (base (E:=E)).one_of_mem_closedBall
  change dist (r⁻¹ • x) 0 ≤ (1:ℝ)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  exact (inv_mul_le_iff₀ hr).mpr (by simpa using hx)
lemma eq_zero {r : ℝ} (hr : 0 < r) {x : E} (hx : 2*r ≤ ‖x‖) : cutoff r x = 0 := by
  apply (base (E:=E)).zero_of_le_dist
  change (2:ℝ) ≤ dist (r⁻¹ • x) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  exact (le_inv_mul_iff₀ hr).mpr (by nlinarith)
lemma compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (cutoff (E:=E) r) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:E) (2*r))
  intro x hx
  apply eq_zero hr
  have : 2*r < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact this.le
lemma first (r : ℝ) (x : E) : fderiv ℝ (cutoff r) x =
    r⁻¹ • fderiv ℝ (base (E:=E) : E → ℝ) (r⁻¹ • x) := by
  have hb := base_smooth.differentiable (by simp) (r⁻¹ • x)
  have hs : HasFDerivAt (fun y : E => r⁻¹ • y) (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul r⁻¹
  have hc := hb.hasFDerivAt.comp x hs
  rw [show cutoff r = (base (E:=E) : E → ℝ) ∘ (fun y : E => r⁻¹ • y) from rfl, hc.fderiv]
  ext v
  simp
lemma second (r : ℝ) (x : E) : fderiv ℝ (fderiv ℝ (cutoff r)) x =
    (r⁻¹)^2 • fderiv ℝ (fderiv ℝ (base (E:=E) : E → ℝ)) (r⁻¹ • x) := by
  have he : fderiv ℝ (cutoff (E:=E) r) =
      fun y => r⁻¹ • fderiv ℝ (base (E:=E) : E → ℝ) (r⁻¹ • y) := funext (first r)
  rw [he]
  have hb := (base_smooth.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (r⁻¹ • x)
  have hs : HasFDerivAt (fun y : E => r⁻¹ • y) (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul r⁻¹
  have hc := (hb.hasFDerivAt.comp x hs).const_smul r⁻¹
  calc
    _ = r⁻¹ • (fderiv ℝ (fderiv ℝ (base (E:=E) : E → ℝ)) (r⁻¹ • x)).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ E) := hc.fderiv
    _ = _ := by
      ext v w
      simp [pow_two, mul_assoc]
lemma base_first_bound : ∃ C : ℝ, ∀ x : E,
    ‖fderiv ℝ (base (E:=E) : E → ℝ) x‖ ≤ C := by
  have h : Continuous (fderiv ℝ (base (E:=E) : E → ℝ)) :=
    ((base_smooth (E:=E)).fderiv_right (m:=∞) (by simp)).continuous
  exact ((base (E:=E)).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous h
lemma base_second_bound : ∃ C : ℝ, ∀ x : E,
    ‖fderiv ℝ (fderiv ℝ (base (E:=E) : E → ℝ)) x‖ ≤ C := by
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ (base (E:=E) : E → ℝ)) :=
    (base_smooth (E:=E)).fderiv_right (m:=∞) (by simp)
  have h₂ : Continuous (fderiv ℝ (fderiv ℝ (base (E:=E) : E → ℝ))) :=
    h₁.continuous_fderiv (by simp)
  exact (((base (E:=E)).hasCompactSupport.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous h₂
lemma derivative_bounds : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ x : E,
    ‖fderiv ℝ (cutoff r) x‖ ≤ C/r ∧
    ‖fderiv ℝ (fderiv ℝ (cutoff r)) x‖ ≤ C/r^2 := by
  obtain ⟨C₁,hC₁⟩ := base_first_bound (E:=E)
  obtain ⟨C₂,hC₂⟩ := base_second_bound (E:=E)
  let C := max (max C₁ C₂) 1
  have hCC₁ : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ 1)
  have hCC₂ : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ 1)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r hr x
  have h₁ : ‖fderiv ℝ (base (E:=E) : E → ℝ) (r⁻¹ • x)‖ ≤ C := (hC₁ _).trans hCC₁
  have h₂ : ‖fderiv ℝ (fderiv ℝ (base (E:=E) : E → ℝ)) (r⁻¹ • x)‖ ≤ C := (hC₂ _).trans hCC₂
  constructor
  · rw [first, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hr.le)
  · rw [second]
    apply (ContinuousLinearMap.opNorm_smul_le ((r⁻¹)^2)
      (fderiv ℝ (fderiv ℝ (base (E:=E) : E → ℝ)) (r⁻¹ • x))).trans
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_eq_mul_inv, ← inv_pow]
    simpa only [mul_comm C] using mul_le_mul_of_nonneg_left h₂ (sq_nonneg (r⁻¹))
lemma eventually_one {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r) :
    cutoff r =ᶠ[𝓝 x] (fun _ => 1) := by
  filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hx] with y hy
  exact eq_one hr hy.le
lemma first_zero_inside {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r) :
    fderiv ℝ (cutoff r) x = 0 := by
  rw [(eventually_one hr hx).fderiv_eq]
  exact fderiv_const_apply (1:ℝ)
lemma second_zero_inside {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r) :
    fderiv ℝ (fderiv ℝ (cutoff r)) x = 0 := by
  have he : fderiv ℝ (cutoff r) =ᶠ[𝓝 x] (fun _ => (0:E →L[ℝ] ℝ)) := by
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hx] with y hy
    exact first_zero_inside hr hy
  rw [he.fderiv_eq]
  exact fderiv_const_apply _
end SmoothCutoff
namespace DensityEnergy
open MeasureTheory Matrix WeightedCalculus Filter
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
lemma D_eventuallyEq {f g : Space ι → ℝ} {x : Space ι}
    (h : f =ᶠ[𝓝 x] g) (v : Space ι) : D v f =ᶠ[𝓝 x] D v g := by
  filter_upwards [h.fderiv (𝕜:=ℝ)] with y hy
  exact congrArg (fun L : Space ι →L[ℝ] ℝ => L v) hy
lemma A_congr {τ : Space ι → Matrix ι ι ℝ} {f g : Space ι → ℝ} {x : Space ι}
    (h : f =ᶠ[𝓝 x] g) : A τ f x = A τ g x := by
  unfold A
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    rw [(D_eventuallyEq h (e i)).eq_of_nhds]
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [(D_eventuallyEq (D_eventuallyEq h (e j)) (e i)).eq_of_nhds]
lemma grad_congr {f g : Space ι → ℝ} {x : Space ι}
    (h : f =ᶠ[𝓝 x] g) : grad f x = grad g x := by
  funext i
  exact (D_eventuallyEq h (e i)).eq_of_nhds
lemma grad_zero_of_not_tsupport {f : Space ι → ℝ} {x : Space ι}
    (hx : x ∉ tsupport f) : grad f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [grad_congr he]
  funext i
  simp [grad, D]
lemma extend_integration (μ : Measure (Space ι))
    {τ : Space ι → Matrix ι ι ℝ}
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    {f h : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ := by
  obtain ⟨R,hR⟩ := hhc.isBounded.subset_closedBall (0:Space ι)
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let f' : Space ι → ℝ := fun x => SmoothCutoff.cutoff r x*f x
  have hs : ContDiff ℝ ∞ f' := (SmoothCutoff.smooth r).mul hf
  have hc : HasCompactSupport f' := (SmoothCutoff.compact hr).mul_right
  have he (x : Space ι) (hx : x ∈ tsupport h) : f' =ᶠ[𝓝 x] f := by
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hxr : ‖x‖ < r := by dsimp [r]; have := le_max_left R 0; linarith
    filter_upwards [SmoothCutoff.eventually_one hr hxr] with y hy
    change SmoothCutoff.cutoff r y*f y = f y
    rw [hy, one_mul]
  have hl : (fun x => h x*A τ f' x) = fun x => h x*A τ f x := by
    funext x
    by_cases hx : x ∈ tsupport h
    · rw [A_congr (he x hx)]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hg : gamma τ h f' = gamma τ h f := by
    funext x
    by_cases hx : x ∈ tsupport h
    · unfold gamma; rw [grad_congr (he x hx)]
    · unfold gamma; rw [grad_zero_of_not_tsupport hx]; simp
  have hh' := hibp f' h hs hh hc hhc
  simpa only [hl, hg] using hh'
lemma harmonic_test (μ : Measure (Space ι))
    {τ : Space ι → Matrix ι ι ℝ}
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    {η w : Space ι → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hw : ContDiff ℝ ∞ w) (hAw : A τ w = 0) :
    (∫ x, gamma τ (fun x => η x^2*w x) w x ∂μ) = 0 := by
  have hcη : HasCompactSupport (fun x => η x^2) := by
    rw [show (fun x => η x^2) = η*η by ext x; simp only [Pi.mul_apply, pow_two]]
    exact hηc.mul_right
  rw [← extend_integration μ hibp hw ((hη.pow 2).mul hw) hcη.mul_right]
  simp only [hAw, Pi.zero_apply, mul_zero, integral_zero]
lemma grad_le (f : Space ι → ℝ) (x : Space ι) (i : ι) :
    |grad f x i| ≤ ‖fderiv ℝ f x‖ := by
  have hh := (fderiv ℝ f x).le_opNorm (e i)
  simpa only [e, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs, grad, D] using hh
lemma gamma_upper {τ : Space ι → Matrix ι ι ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ) - τ x).PosSemidef)
    (f : Space ι → ℝ) (x : Space ι) :
    gamma τ f f x ≤ Λ * (Fintype.card ι : ℝ) * ‖fderiv ℝ f x‖^2 := by
  have hh := MomentMatrix.form_nonneg (hupper x) (grad f x)
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hh
  have hs : grad f x ⬝ᵥ grad f x ≤ (Fintype.card ι : ℝ) * ‖fderiv ℝ f x‖^2 := by
    calc
      _ = ∑ i, (grad f x i)^2 := by simp only [dotProduct, pow_two]
      _ ≤ ∑ _ : ι, ‖fderiv ℝ f x‖^2 := by
        apply Finset.sum_le_sum; intro i _
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (grad_le f x i)
      _ = _ := by simp
  have hm := mul_le_mul_of_nonneg_left hs hΛ
  unfold gamma
  nlinarith
lemma cutoff_gamma_bound {τ : Space ι → Matrix ι ι ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ) - τ x).PosSemidef) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (r : ℝ), 0 < r → ∀ x : Space ι,
      gamma τ (SmoothCutoff.cutoff r) (SmoothCutoff.cutoff r) x ≤ D/r^2 := by
  obtain ⟨C,hC,hCb⟩ := SmoothCutoff.derivative_bounds (E:=Space ι)
  refine ⟨Λ*(Fintype.card ι : ℝ)*C^2, by positivity, ?_⟩
  intro r hr x
  calc
    _ ≤ Λ*(Fintype.card ι : ℝ)*‖fderiv ℝ (SmoothCutoff.cutoff r) x‖^2 := gamma_upper hΛ hupper _ _
    _ ≤ Λ*(Fintype.card ι : ℝ)*(C/r)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hCb r hr x).1 2) (by positivity)
    _ = _ := by rw [div_pow, mul_div_assoc]
end DensityEnergy
namespace SmoothCutoff
open Filter MeasureTheory
open scoped ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
public def seq (k : ℕ) : E → ℝ := cutoff ((k:ℝ)+1)
lemma seq_smooth (k : ℕ) : ContDiff ℝ ∞ (seq (E:=E) k) := smooth _
lemma seq_compact (k : ℕ) : HasCompactSupport (seq (E:=E) k) := compact (by positivity)
lemma seq_nonneg (k : ℕ) (x : E) : 0 ≤ seq k x := nonneg _ _
lemma seq_le_one (k : ℕ) (x : E) : seq k x ≤ 1 := le_one _ _
lemma seq_eventually (x : E) : ∀ᶠ k : ℕ in atTop,
    seq k x = 1 ∧ fderiv ℝ (seq k) x = 0 ∧ fderiv ℝ (fderiv ℝ (seq k)) x = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  apply eventually_atTop.mpr
  refine ⟨N,fun k hk => ?_⟩
  have hx : ‖x‖ < (k:ℝ)+1 := by
    have hn : (N:ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  exact ⟨eq_one (by positivity) hx.le, first_zero_inside (by positivity) hx,
    second_zero_inside (by positivity) hx⟩
lemma seq_derivative_bounds : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : E,
    ‖fderiv ℝ (seq k) x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (seq k)) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := derivative_bounds (E:=E)
  refine ⟨C,hC,fun k x => ?_⟩
  have hk : (1:ℝ) ≤ (k:ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) k; linarith
  have hh := h ((k:ℝ)+1) (by positivity) x
  constructor
  · exact hh.1.trans ((div_le_self hC.le hk))
  · exact hh.2.trans (div_le_self hC.le (by nlinarith))
end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma integrable_of_cutoff_bound (μ : Measure E) [IsFiniteMeasure μ]
    {F : E → ℝ} (hF : Continuous F) (hFn : ∀ x, 0 ≤ F x) (p : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k : ℕ, (∫ x, (seq k x)^p*F x ∂μ) ≤ C)
    (hi : ∀ k : ℕ, Integrable (fun x => (seq k x)^p*F x) μ) :
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ C := by
  have hff (k : ℕ) : Continuous (fun x => ENNReal.ofReal ((seq k x)^p*F x)) :=
    ENNReal.continuous_ofReal.comp (((seq_smooth k).continuous.pow p).mul hF)
  have hn (k : ℕ) (x : E) : 0 ≤ (seq k x)^p*F x := mul_nonneg (pow_nonneg (seq_nonneg k x) p) (hFn x)
  have hl (x : E) : liminf (fun k => ENNReal.ofReal ((seq k x)^p*F x)) atTop = ENNReal.ofReal (F x) := by
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [seq_eventually x] with k hk
    simp only [hk.1, one_pow, one_mul]
  have hb : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, liminf (fun k => ENNReal.ofReal ((seq k x)^p*F x)) atTop ∂μ := by simp only [hl]
      _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal ((seq k x)^p*F x) ∂μ) atTop :=
        lintegral_liminf_le (fun k => (hff k).measurable)
      _ ≤ ENNReal.ofReal C := by
        apply liminf_le_of_frequently_le (hu_le := isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
        apply Frequently.of_forall
        intro k
        rw [← ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all μ (hn k))]
        exact ENNReal.ofReal_le_ofReal (hbound k)
  have hf : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ hFn)).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hf, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all μ hFn)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hb
end SmoothCutoff
namespace DensityEnergy
open MeasureTheory Matrix WeightedCalculus Filter
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma energy_estimate (μ : Measure (Space ι)) [IsFiniteMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (htp : ∀ x, (τ x).PosSemidef)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    {η w : Space ι → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hw : ContDiff ℝ ∞ w) (hiw : Integrable (fun x => w x^2) μ)
    {c : ℝ} (hbound : ∀ x, gamma τ η η x ≤ c) :
    (∫ x, η x^2*gamma τ w w x ∂μ) ≤
      2*(∫ x, η x^2*w x*A τ w x ∂μ) + 4*c*(∫ x, w x^2 ∂μ) := by
  have hcη : HasCompactSupport (fun x => η x^2) := by
    rw [show (fun x => η x^2) = η*η by ext x; simp only [Pi.mul_apply, pow_two]]
    exact hηc.mul_right
  have hc₂ : HasCompactSupport (fun x => 2*η x) := hηc.mul_left
  have hi₁ : Integrable (fun x => η x^2*gamma τ w w x) μ :=
    ((hη.pow 2).mul (smooth_gamma hts hw hw)).continuous.integrable_of_hasCompactSupport hcη.mul_right
  have hi₂ : Integrable (fun x => 2*η x*w x*gamma τ η w x) μ :=
    (((contDiff_const.mul hη).mul hw).mul (smooth_gamma hts hη hw)).continuous.integrable_of_hasCompactSupport
      hc₂.mul_right.mul_right
  have hi₃ : Integrable (fun x => w x^2*gamma τ η η x) μ :=
    ((hw.pow 2).mul (smooth_gamma hts hη hη)).continuous.integrable_of_hasCompactSupport
      (compact_gamma_left hηc).mul_left
  have het := extend_integration μ hibp hw ((hη.pow 2).mul hw) hcη.mul_right
  simp_rw [gamma_cutoff_square hη hw] at het
  rw [integral_add hi₁ hi₂] at het
  have hh := integral_mono hi₂.neg ((hi₁.const_mul (1/2)).add (hi₃.const_mul 2))
    (fun x => by simpa only [Pi.neg_apply, Pi.add_apply, neg_mul, mul_assoc] using cutoff_young htp η w x)
  simp only [Pi.neg_apply, Pi.add_apply] at hh
  rw [integral_neg, integral_add (hi₁.const_mul (1/2)) (hi₃.const_mul 2),
    integral_const_mul, integral_const_mul] at hh
  have hb := integral_mono hi₃ (hiw.const_mul c) (fun x => by
    simpa only [mul_comm c] using mul_le_mul_of_nonneg_left (hbound x) (sq_nonneg (w x)))
  rw [integral_const_mul] at hb
  nlinarith
lemma eigen_energy_integrable (μ : Measure (Space ι)) [IsFiniteMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (htp : ∀ x, (τ x).PosSemidef)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ)-τ x).PosSemidef)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    {v : Space ι → ℝ} (hv : ContDiff ℝ ∞ v) (hiv : Integrable (fun x => v x^2) μ)
    (hAv : A τ v = v) : Integrable (gamma τ v v) μ := by
  obtain ⟨D,hD,hDb⟩ := cutoff_gamma_bound hΛ hupper
  have hb (k : ℕ) (x : Space ι) : gamma τ (SmoothCutoff.seq k) (SmoothCutoff.seq k) x ≤ D := by
    apply (hDb _ (by positivity) x).trans
    exact div_le_self hD (by have := Nat.cast_nonneg (α:=ℝ) k; nlinarith)
  let C := (2+4*D)*(∫ x, v x^2 ∂μ)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have hi (k : ℕ) : Integrable (fun x => (SmoothCutoff.seq k x)^2*gamma τ v v x) μ := by
    have hcη : HasCompactSupport (fun x : Space ι => (SmoothCutoff.seq k x)^2) := by
      rw [show (fun x : Space ι => (SmoothCutoff.seq k x)^2) = SmoothCutoff.seq k*SmoothCutoff.seq k by
        ext x; simp only [Pi.mul_apply,pow_two]]
      exact (SmoothCutoff.seq_compact k).mul_right
    exact (((SmoothCutoff.seq_smooth k).pow 2).mul (smooth_gamma hts hv hv)).continuous.integrable_of_hasCompactSupport
      hcη.mul_right
  apply (SmoothCutoff.integrable_of_cutoff_bound μ (smooth_gamma hts hv hv).continuous
    (gamma_nonneg htp v) 2 hC (fun k => ?_) hi).1
  have hh := energy_estimate μ hts htp hibp (SmoothCutoff.seq_smooth k) (SmoothCutoff.seq_compact k) hv hiv (hb k)
  have he : (fun x => (SmoothCutoff.seq k x)^2*v x*A τ v x) = fun x => (SmoothCutoff.seq k x)^2*v x^2 := by
    rw [hAv]; ext x; ring
  rw [he] at hh
  have hk (x : Space ι) : (SmoothCutoff.seq k x)^2*v x^2 ≤ v x^2 := by
    have hη := pow_le_pow_left₀ (SmoothCutoff.seq_nonneg k x) (SmoothCutoff.seq_le_one k x) 2
    simpa only [one_pow,one_mul] using mul_le_mul_of_nonneg_right hη (sq_nonneg (v x))
  have hir : Integrable (fun x => (SmoothCutoff.seq k x)^2*v x^2) μ := by
    apply hiv.mono' (((SmoothCutoff.seq_smooth k).pow 2).mul (hv.pow 2)).continuous.aestronglyMeasurable
    exact ae_of_all μ (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hk x)
  have hl := integral_mono hir hiv hk
  dsimp [C]
  nlinarith
lemma DD_mul {f g : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : ι) : D (e i) (D (e j) (fun x => f x*g x)) = fun x =>
      g x*D (e i) (D (e j) f) x + f x*D (e i) (D (e j) g) x +
      D (e i) f x*D (e j) g x + D (e j) f x*D (e i) g x := by
  rw [D_mul (hf.differentiable (by simp)) (hg.differentiable (by simp)),
    D_add (((smooth_D hf _).mul hg).differentiable (by simp))
      ((hf.mul (smooth_D hg _)).differentiable (by simp)),
    D_mul ((smooth_D hf _).differentiable (by simp)) (hg.differentiable (by simp)),
    D_mul (hf.differentiable (by simp)) ((smooth_D hg _).differentiable (by simp))]
  funext x; ring
lemma gamma_sum (τ : Space ι → Matrix ι ι ℝ) (f g : Space ι → ℝ) (x : Space ι) :
    gamma τ f g x = ∑ i, ∑ j, τ x i j * D (e i) f x * D (e j) g x := by
  simp only [gamma, grad, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring
lemma A_mul {τ : Space ι → Matrix ι ι ℝ} (hτ : ∀ x, (τ x)ᵀ = τ x)
    {f g : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space ι) :
    A τ (fun x => f x*g x) x = f x*A τ g x + g x*A τ f x - 2*gamma τ f g x := by
  have hsym := gamma_symm hτ g f x
  rw [gamma_sum, gamma_sum] at hsym
  conv_lhs =>
    unfold A
    simp only [DD_mul hf hg]
    simp only [D_mul (hf.differentiable (by simp)) (hg.differentiable (by simp))]
  have hd : (∑ i, x i * (D (e i) f x*g x+f x*D (e i) g x)) =
      g x*(∑ i, x i*D (e i) f x) + f x*(∑ i, x i*D (e i) g x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hd]
  have hh : (∑ i, ∑ j, τ x i j *
      (g x*D (e i) (D (e j) f) x + f x*D (e i) (D (e j) g) x +
        D (e i) f x*D (e j) g x + D (e j) f x*D (e i) g x)) =
      g x*(∑ i, ∑ j, τ x i j*D (e i) (D (e j) f) x) +
      f x*(∑ i, ∑ j, τ x i j*D (e i) (D (e j) g) x) +
      (∑ i, ∑ j, τ x i j*D (e i) f x*D (e j) g x) +
      (∑ i, ∑ j, τ x i j*D (e i) g x*D (e j) f x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hh, hsym]
  simp only [A, gamma_sum]
  ring
lemma gamma_pow_left {τ : Space ι → Matrix ι ι ℝ} {f g : Space ι → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : Space ι) :
    gamma τ (fun x => f x^(n+1)) g x = (n+1 : ℝ)*f x^n*gamma τ f g x := by
  induction n with
  | zero => simp only [zero_add, pow_one, Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul]
  | succ n ih =>
    simp only [pow_succ (f _) (n+1)]
    rw [gamma_mul_left (hf.pow _) hf, ih]
    push_cast
    ring
lemma A_pow_succ {τ : Space ι → Matrix ι ι ℝ} (hτ : ∀ x, (τ x)ᵀ = τ x)
    {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : Space ι) :
    A τ (fun x => f x^(n+2)) x =
      (n+2 : ℝ)*f x^(n+1)*A τ f x - (n+2 : ℝ)*(n+1)*f x^n*gamma τ f f x := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_zero]
    simp only [pow_two]
    rw [A_mul hτ hf hf]
    ring
  | succ n ih =>
    simp only [show n+1+2 = n+2+1 by omega, pow_succ (f _) (n+2)]
    rw [A_mul hτ (hf.pow _) hf, ih, gamma_pow_left hf (n+1)]
    push_cast
    simp only [pow_succ]
    ring
lemma smooth_A {τ : Space ι → Matrix ι ι ℝ}
    (ht : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j))
    {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (A τ f) := by
  apply ContDiff.sub
  · apply ContDiff.sum; intro i _
    exact (contDiff_apply ℝ ℝ i).mul (smooth_D hf _)
  · apply ContDiff.sum; intro i _
    apply ContDiff.sum; intro j _
    exact (ht i j).mul (smooth_D (smooth_D hf _) _)
lemma compact_A {τ : Space ι → Matrix ι ι ℝ} {f : Space ι → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (A τ f) :=
  (compact_sum _ (fun i => (compact_D hf (e i)).mul_left)).sub
    (compact_sum _ (fun i => compact_sum _ (fun j => ((compact_D (compact_D hf (e j)) (e i))).mul_left)))
lemma entries_bound {T : Matrix ι ι ℝ} (hT : T.PosSemidef) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hc : (Λ • (1 : Matrix ι ι ℝ)-T).PosSemidef) (i j : ι) : |T i j| ≤ Λ := by
  have hd (k : ι) : T k k ≤ Λ := by
    have hh := hc.diag_nonneg (i:=k)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hh
    linarith
  have hs : Tᵀ = T := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.isHermitian.eq
  have hsq : (T i j)^2 ≤ T i i*T j j := by
    apply MomentMatrix.quadratic_cs
    intro t
    have hh := MomentMatrix.form_nonneg hT (e j-t • e i)
    rw [MomentMatrix.form_quadratic hs] at hh
    simpa [e, Matrix.mulVec, dotProduct, Pi.single_apply] using hh
  have hle := mul_le_mul (hd i) (hd j) (hT.diag_nonneg (i:=j)) hΛ
  apply (sq_le_sq₀ (abs_nonneg _) hΛ).mp
  rw [sq_abs]
  nlinarith
lemma second_coordinate {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space ι) (i j : ι) :
    D (e i) (D (e j) f) x = fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
  have hd := (hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  change fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i) = _
  simp only [fderiv_clm_apply (hd x) (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
lemma second_coordinate_bound {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space ι) (i j : ι) :
    |D (e i) (D (e j) f) x| ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [second_coordinate hf x i j, ← Real.norm_eq_abs]
  have h₁ := (fderiv ℝ (fderiv ℝ f) x (e i)).le_opNorm (e j)
  have h₂ := (fderiv ℝ (fderiv ℝ f) x).le_opNorm (e i)
  simp only [e, Pi.norm_single, norm_one, mul_one] at h₁ h₂
  exact h₁.trans h₂
lemma A_bound {τ : Space ι → Matrix ι ι ℝ} (ht : ∀ x, (τ x).PosSemidef)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hc : ∀ x, (Λ • (1 : Matrix ι ι ℝ)-τ x).PosSemidef)
    {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space ι) :
    |A τ f x| ≤ (Fintype.card ι : ℝ)*‖x‖*‖fderiv ℝ f x‖ +
      (Fintype.card ι : ℝ)^2*Λ*‖fderiv ℝ (fderiv ℝ f) x‖ := by
  unfold A
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ι, ‖x‖*‖fderiv ℝ f x‖ := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul]
        exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)
          (grad_le f x i) (abs_nonneg _) (norm_nonneg _)
      _ = _ := by simp [mul_assoc]
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ι, ∑ _ : ι, Λ*‖fderiv ℝ (fderiv ℝ f) x‖ := by
        apply Finset.sum_le_sum; intro i _
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum; intro j _
        rw [abs_mul]
        exact mul_le_mul (entries_bound (ht x) hΛ (hc x) i j)
          (second_coordinate_bound hf x i j) (abs_nonneg _) hΛ
      _ = _ := by simp [pow_two, mul_assoc]
lemma cutoff_A_bound {τ : Space ι → Matrix ι ι ℝ} (ht : ∀ x, (τ x).PosSemidef)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hc : ∀ x, (Λ • (1 : Matrix ι ι ℝ)-τ x).PosSemidef) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r → ∀ x : Space ι,
      |A τ (SmoothCutoff.cutoff r) x| ≤ K := by
  obtain ⟨C,hC,hCb⟩ := SmoothCutoff.derivative_bounds (E:=Space ι)
  refine ⟨2*(Fintype.card ι : ℝ)*C+(Fintype.card ι : ℝ)^2*Λ*C,by positivity,?_⟩
  intro r hr x
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  by_cases hx : ‖x‖ ≤ 2*r
  · apply (A_bound ht hΛ hc (SmoothCutoff.smooth r) x).trans
    have hh := hCb r hrp x
    have h₁ : ‖x‖*‖fderiv ℝ (SmoothCutoff.cutoff r) x‖ ≤ 2*C := by
      calc
        _ ≤ (2*r)*(C/r) := mul_le_mul hx hh.1 (norm_nonneg _) (by positivity)
        _ = 2*C := by field_simp
    have h₂ : ‖fderiv ℝ (fderiv ℝ (SmoothCutoff.cutoff r)) x‖ ≤ C :=
      hh.2.trans (div_le_self hC.le (by nlinarith))
    nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (Fintype.card ι : ℝ)^2*Λ)]
  · have he : SmoothCutoff.cutoff r =ᶠ[𝓝 x] (0:Space ι → ℝ) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds (not_le.mp hx)] with y hy
      exact SmoothCutoff.eq_zero hrp hy.le
    rw [A_congr he]
    have hz (i : ι) : D (e i) (0:Space ι → ℝ) = 0 := by funext y; simp [D]
    simpa only [A, hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_self, abs_zero] using (show (0:ℝ) ≤ 2*(Fintype.card ι : ℝ)*C+(Fintype.card ι : ℝ)^2*Λ*C from by positivity)
lemma gamma_cs {τ : Space ι → Matrix ι ι ℝ} (ht : ∀ x, (τ x).PosSemidef)
    (f g : Space ι → ℝ) (x : Space ι) :
    (gamma τ f g x)^2 ≤ gamma τ f f x*gamma τ g g x := by
  apply MomentMatrix.quadratic_cs
  intro t
  have hs : (τ x)ᵀ = τ x := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (ht x).isHermitian.eq
  have hh := MomentMatrix.form_nonneg (ht x) (grad g x-t • grad f x)
  rw [MomentMatrix.form_quadratic hs] at hh
  exact hh
lemma eigen_cutoff_square_bound {τ : Space ι → Matrix ι ι ℝ} (ht : ∀ x, (τ x).PosSemidef)
    {η v : Space ι → ℝ} (hη : ContDiff ℝ ∞ η) (hv : ContDiff ℝ ∞ v)
    (hAv : A τ v = v) {D K : ℝ} (_hD : 0 ≤ D) (hK : 0 ≤ K)
    (hηn : ∀ x, 0 ≤ η x) (hηl : ∀ x, η x ≤ 1)
    (hηA : ∀ x, |A τ η x| ≤ K) (hηΓ : ∀ x, gamma τ η η x ≤ D) (x : Space ι) :
    (A τ (fun x => η x*v x) x)^2 ≤
      (4+4*K^2)*v x^2+8*D*gamma τ v v x := by
  have hs (y : Space ι) : (τ y)ᵀ = τ y := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (ht y).isHermitian.eq
  rw [A_mul hs hη hv, hAv]
  have he : (η x)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (hηn x) (hηl x) 2
  have ha : (A τ η x)^2 ≤ K^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).mpr (hηA x)
  have hΓ := (gamma_cs ht η v x).trans (mul_le_mul_of_nonneg_right (hηΓ x) (gamma_nonneg ht v x))
  have hy : (η x+A τ η x)^2 ≤ 2+2*K^2 := by nlinarith [sq_nonneg (η x-A τ η x)]
  have hm := mul_le_mul_of_nonneg_right hy (sq_nonneg (v x))
  nlinarith [sq_nonneg ((η x+A τ η x)*v x+2*gamma τ η v x),
    mul_nonneg _hD (gamma_nonneg ht v x)]
omit [DecidableEq ι] in
lemma cutoff_product_eventually (v : Space ι → ℝ) (x : Space ι) :
    ∀ᶠ k : ℕ in atTop, (fun y => SmoothCutoff.seq k y*v y) =ᶠ[𝓝 x] v := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  apply eventually_atTop.mpr
  refine ⟨N,fun k hk => ?_⟩
  have hx : ‖x‖ < (k:ℝ)+1 := by
    have hn : (N:ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  filter_upwards [SmoothCutoff.eventually_one (by positivity) hx] with y hy
  change SmoothCutoff.cutoff ((k:ℝ)+1) y*v y = v y
  rw [hy,one_mul]
lemma eigen_graph_integrals (μ : Measure (Space ι)) [IsFiniteMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (htp : ∀ x, (τ x).PosSemidef)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ)-τ x).PosSemidef)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    {v : Space ι → ℝ} (hv : ContDiff ℝ ∞ v) (hiv : Integrable (fun x => v x^2) μ)
    (hAv : A τ v = v) :
    Tendsto (fun k : ℕ => ∫ x, (A τ (fun y => SmoothCutoff.seq k y*v y) x)^2 ∂μ)
      atTop (𝓝 (∫ x, v x^2 ∂μ)) ∧
    Tendsto (fun k : ℕ => ∫ x, (SmoothCutoff.seq k x*v x)*A τ (fun y => SmoothCutoff.seq k y*v y) x ∂μ)
      atTop (𝓝 (∫ x, v x^2 ∂μ)) := by
  have hiΓ := eigen_energy_integrable μ hts htp hΛ hupper hibp hv hiv hAv
  obtain ⟨D,hD,hDb⟩ := cutoff_gamma_bound hΛ hupper
  obtain ⟨K,hK,hKb⟩ := cutoff_A_bound htp hΛ hupper
  let f (k : ℕ) : Space ι → ℝ := fun x => SmoothCutoff.seq k x*v x
  have hf (k : ℕ) : ContDiff ℝ ∞ (f k) := (SmoothCutoff.seq_smooth k).mul hv
  have hbΓ (k : ℕ) (x : Space ι) : gamma τ (SmoothCutoff.seq k) (SmoothCutoff.seq k) x ≤ D := by
    apply (hDb _ (by positivity) x).trans
    exact div_le_self hD (by have := Nat.cast_nonneg (α:=ℝ) k; nlinarith)
  have hbA (k : ℕ) (x : Space ι) : |A τ (SmoothCutoff.seq k) x| ≤ K :=
    hKb _ (by have := Nat.cast_nonneg (α:=ℝ) k; linarith) x
  let B : Space ι → ℝ := fun x => (4+4*K^2)*v x^2+8*D*gamma τ v v x
  have hiB : Integrable B μ := (hiv.const_mul _).add (hiΓ.const_mul _)
  have hb (k : ℕ) (x : Space ι) : (A τ (f k) x)^2 ≤ B x :=
    eigen_cutoff_square_bound htp (SmoothCutoff.seq_smooth k) hv hAv hD hK
      (SmoothCutoff.seq_nonneg k) (SmoothCutoff.seq_le_one k) (hbA k) (hbΓ k) x
  have hfb (k : ℕ) (x : Space ι) : (f k x)^2 ≤ v x^2 := by
    have hη := pow_le_pow_left₀ (SmoothCutoff.seq_nonneg k x) (SmoothCutoff.seq_le_one k x) 2
    dsimp [f]
    simpa only [mul_pow,one_pow,one_mul] using mul_le_mul_of_nonneg_right hη (sq_nonneg (v x))
  have hev (x : Space ι) : ∀ᶠ k : ℕ in atTop, f k x = v x ∧ A τ (f k) x = v x := by
    filter_upwards [cutoff_product_eventually v x] with k hk
    exact ⟨hk.eq_of_nhds, by rw [A_congr hk,hAv]⟩
  constructor
  · apply tendsto_integral_of_dominated_convergence B
    · intro k; exact ((smooth_A hts (hf k)).pow 2).continuous.aestronglyMeasurable
    · exact hiB
    · intro k; exact ae_of_all μ (fun x => by
        change ‖(A τ (f k) x)^2‖ ≤ B x
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (A τ (f k) x))]
        exact hb k x)
    · apply ae_of_all; intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hev x] with k hk
      rw [hk.2]
  · apply tendsto_integral_of_dominated_convergence (fun x => v x^2+B x)
    · intro k; exact ((hf k).mul (smooth_A hts (hf k))).continuous.aestronglyMeasurable
    · exact hiv.add hiB
    · intro k; apply ae_of_all; intro x
      rw [Real.norm_eq_abs,abs_mul]
      have hcross := sq_nonneg (|f k x|-|A τ (f k) x|)
      have hnon := sq_nonneg (A τ (f k) x)
      have hb' := hb k x
      have hf' := hfb k x
      nlinarith [sq_abs (f k x),sq_abs (A τ (f k) x)]
    · apply ae_of_all; intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hev x] with k hk
      change v x^2 = f k x*A τ (f k) x
      rw [hk.1,hk.2,pow_two]
omit [DecidableEq ι] in
lemma cutoff_eventually_dominate (m : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ x : Space ι, (SmoothCutoff.seq m x)^2 ≤ (SmoothCutoff.seq k x)^2 := by
  apply eventually_atTop.mpr
  refine ⟨2*m+1, fun k hk x => ?_⟩
  by_cases hx : 2*((m:ℝ)+1) ≤ ‖x‖
  · rw [show SmoothCutoff.seq m x = 0 from SmoothCutoff.eq_zero (by positivity) hx]
    simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (SmoothCutoff.seq k x)
  · have hxr : ‖x‖ ≤ (k:ℝ)+1 := by
      have hn : ((2*m+1 : ℕ):ℝ) ≤ k := Nat.cast_le.mpr hk
      push_cast at hn
      linarith [not_le.mp hx]
    rw [show SmoothCutoff.seq k x = 1 from SmoothCutoff.eq_one (by positivity) hxr]
    exact pow_le_pow_left₀ (SmoothCutoff.seq_nonneg m x) (SmoothCutoff.seq_le_one m x) 2
lemma harmonic_energy_zero (μ : Measure (Space ι)) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j))
    (htp : ∀ x, (τ x).PosSemidef) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ) - τ x).PosSemidef)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    {w : Space ι → ℝ} (hw : ContDiff ℝ ∞ w)
    (hiw : Integrable (fun x => w x^2) μ) (hAw : A τ w = 0) :
    ∀ x, gamma τ w w x = 0 := by
  let η := SmoothCutoff.seq (E:=Space ι)
  have hs (k : ℕ) := SmoothCutoff.seq_smooth (E:=Space ι) k
  have hc (k : ℕ) := SmoothCutoff.seq_compact (E:=Space ι) k
  obtain ⟨D,hD,hDb⟩ := cutoff_gamma_bound hΛ hupper
  have hi (k : ℕ) : Integrable (fun x => η k x^2*gamma τ w w x) μ := by
    have hcη : HasCompactSupport (fun x => η k x^2) := by
      rw [show (fun x => η k x^2) = η k*η k by ext x; simp only [Pi.mul_apply, pow_two]]
      exact (hc k).mul_right
    exact (((hs k).pow 2).mul (smooth_gamma hts hw hw)).continuous.integrable_of_hasCompactSupport hcη.mul_right
  have hb (k : ℕ) : (∫ x, η k x^2*gamma τ w w x ∂μ) ≤
      4*(D/((k:ℝ)+1)^2)*(∫ x, w x^2 ∂μ) :=
    caccioppoli μ hts htp (hs k) (hc k) hw hiw
      (harmonic_test μ hibp (hs k) (hc k) hw hAw) (hDb _ (by positivity))
  have ht : Tendsto (fun k : ℕ => 4*(D/((k:ℝ)+1)^2)*(∫ x, w x^2 ∂μ)) atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2
    convert ((hh.const_mul D).const_mul 4).mul_const (∫ x, w x^2 ∂μ) using 1 <;>
      simp [div_eq_mul_inv]
  have hz (m : ℕ) : (∫ x, η m x^2*gamma τ w w x ∂μ) = 0 := by
    apply le_antisymm
    · apply ge_of_tendsto ht
      filter_upwards [cutoff_eventually_dominate (ι:=ι) m] with k hk
      exact (integral_mono (hi m) (hi k) (fun x =>
        mul_le_mul_of_nonneg_right (hk x) (gamma_nonneg htp w x))).trans (hb k)
    · exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (gamma_nonneg htp w x))
  have he (m : ℕ) : (fun x => η m x^2*gamma τ w w x) = 0 := by
    have hae : (fun x => η m x^2*gamma τ w w x) =ᶠ[ae μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (sq_nonneg _) (gamma_nonneg htp w x)) (hi m)).mp (hz m)
    exact ((((hs m).pow 2).mul (smooth_gamma hts hw hw)).continuous.ae_eq_iff_eq μ continuous_const).mp hae
  intro x
  obtain ⟨m,hm⟩ := exists_nat_gt ‖x‖
  have hη : η m x = 1 := SmoothCutoff.eq_one (by positivity) (by linarith)
  have hh := congrFun (he m) x
  simpa only [hη, one_pow, one_mul, Pi.zero_apply] using hh
lemma fderiv_zero_of_grad_zero {w : Space ι → ℝ} {x : Space ι}
    (h : grad w x = 0) : fderiv ℝ w x = 0 := by
  ext v
  have hv : v = ∑ i, v i • e i := by
    funext j
    simp [e, Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  have hh (i : ι) : fderiv ℝ w x (e i) = 0 := congrFun h i
  simp only [hh, mul_zero, Finset.sum_const_zero, _root_.zero_apply]
theorem harmonic_constant (μ : Measure (Space ι)) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j))
    (htp : ∀ x, (τ x).PosDef) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ) - τ x).PosSemidef)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    {w : Space ι → ℝ} (hw : ContDiff ℝ ∞ w)
    (hiw : Integrable (fun x => w x^2) μ) (hAw : A τ w = 0) :
    ∀ x y, w x = w y := by
  have he := harmonic_energy_zero μ hts (fun x => (htp x).posSemidef) hΛ hupper hibp hw hiw hAw
  have hg (x : Space ι) : grad w x = 0 := by
    by_contra hn
    have hp := (htp x).dotProduct_mulVec_pos hn
    have hz := he x
    unfold gamma at hz
    simp only [star_trivial, hz, lt_self_iff_false] at hp
  have hd (x : Space ι) : fderiv ℝ w x = 0 := fderiv_zero_of_grad_zero (hg x)
  exact is_const_of_fderiv_eq_zero (hw.differentiable (by simp)) hd
end DensityEnergy
namespace MomentMatrix
open Matrix
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma trace_conjugate_eq_zero {A H : Matrix ι ι ℝ} (hA : A.PosDef)
    (hH : Hᵀ = H) (hz : (A*H*A*H).trace = 0) : H = 0 := by
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  have hu : IsUnit S.det := by
    have hh : IsUnit (Sᴴ.det*S.det) := by
      rw [← Matrix.det_mul]
      change IsUnit (star S*S).det
      rw [← hS]
      exact (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    exact isUnit_of_mul_isUnit_right hh
  have hstar : Hᴴ = H := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  have hc : (S*H*Sᴴ)ᴴ = S*H*Sᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hstar,Matrix.mul_assoc]
  have he : ((S*H*Sᴴ)ᴴ*(S*H*Sᴴ)).trace = (A*H*A*H).trace := by
    rw [hc,hS]
    change ((S*H*Sᴴ)*(S*H*Sᴴ)).trace = (Sᴴ*S*H*(Sᴴ*S)*H).trace
    calc
      _ = (S*(H*Sᴴ*S*H)*Sᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Sᴴ*S*(H*Sᴴ*S*H)).trace := Matrix.trace_mul_cycle _ _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hz' : S*H*Sᴴ = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (he.trans hz)
  have hv : IsUnit Sᴴ.det := by simpa only [Matrix.det_conjTranspose,star_trivial] using hu
  have hh : H*Sᴴ = 0 := by
    have hh := congrArg (fun M : Matrix ι ι ℝ => S⁻¹*M) hz'
    simpa only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul S hu,Matrix.one_mul,
      Matrix.mul_zero] using hh
  have hh' := congrArg (fun M : Matrix ι ι ℝ => M*(Sᴴ)⁻¹) hh
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv Sᴴ hv,Matrix.mul_one,
    Matrix.zero_mul] using hh'
end MomentMatrix
end
namespace DensityLimit
open Filter MeasureTheory
open scoped Topology
lemma zero_of_local_limit {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [Measure.IsOpenPosMeasure μ]
    {F : E → ℝ} {f : ℕ → E → ℝ} (hF : Continuous F)
    (hf : ∀ k, Continuous (f k)) (hFn : ∀ x, 0 ≤ F x)
    (hfn : ∀ k x, 0 ≤ f k x) (hi : ∀ k, Integrable (f k) μ)
    (he : ∀ x, ∀ᶠ k in atTop, f k x = F x)
    (ht : Tendsto (fun k => ∫ x, f k x ∂μ) atTop (𝓝 0)) : F = 0 := by
  have hl (x : E) : liminf (fun k => ENNReal.ofReal (f k x)) atTop = ENNReal.ofReal (F x) := by
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [he x] with k hk
    rw [hk]
  have hl' : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (f k x) ∂μ) atTop (𝓝 0) := by
    have ht' : Tendsto (fun k => ENNReal.ofReal (∫ x, f k x ∂μ)) atTop
        (𝓝 (ENNReal.ofReal 0)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa only [ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all μ (hfn _)),
      ENNReal.ofReal_zero] using ht'
  have hb : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ = ∫⁻ x, liminf (fun k => ENNReal.ofReal (f k x)) atTop ∂μ := by simp only [hl]
      _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (f k x) ∂μ) atTop :=
        lintegral_liminf_le (fun k => (ENNReal.continuous_ofReal.comp (hf k)).measurable)
      _ = 0 := hl'.liminf_eq
  have hae := (lintegral_eq_zero_iff' (ENNReal.continuous_ofReal.comp hF).aemeasurable).mp hb
  have hae' : F =ᵐ[μ] 0 := by
    filter_upwards [hae] with x hx
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hFn x)
  exact (hF.ae_eq_iff_eq μ continuous_const).mp hae'
end DensityLimit
noncomputable section
namespace DensityEnergy
open MeasureTheory Matrix WeightedCalculus Filter
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def henergy (τ : Space ι → Matrix ι ι ℝ) (f : Space ι → ℝ) (x : Space ι) : ℝ :=
  (τ x*MomentCoordinates.hess f x*τ x*MomentCoordinates.hess f x).trace
lemma henergy_nonneg {τ : Space ι → Matrix ι ι ℝ} (ht : ∀ x, (τ x).PosSemidef)
    {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space ι) : 0 ≤ henergy τ f x := by
  apply MomentMatrix.trace_conjugate_nonneg (ht x)
  ext i j
  exact MomentCoordinates.hess_symm hf x j i
lemma smooth_henergy {τ : Space ι → Matrix ι ι ℝ}
    (ht : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j))
    {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (henergy τ f) := by
  unfold henergy Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  apply ContDiff.sum; intro i _
  apply ContDiff.sum; intro j _
  apply ContDiff.mul
  · apply ContDiff.sum; intro k _
    apply ContDiff.mul
    · apply ContDiff.sum; intro l _
      exact (ht i l).mul (MomentCoordinates.smooth_pd (MomentCoordinates.smooth_pd hf l) k)
    · exact ht k j
  · exact MomentCoordinates.smooth_pd (MomentCoordinates.smooth_pd hf j) i
lemma compact_henergy {τ : Space ι → Matrix ι ι ℝ}
    {f : Space ι → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (henergy τ f) := by
  unfold henergy Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  apply compact_sum; intro i
  apply compact_sum; intro j
  exact (compact_D (compact_D hf _) _).mul_left
lemma hess_congr {f g : Space ι → ℝ} {x : Space ι} (h : f =ᶠ[𝓝 x] g) :
    MomentCoordinates.hess f x = MomentCoordinates.hess g x := by
  ext i j
  exact (D_eventuallyEq (D_eventuallyEq h (e i)) (e j)).eq_of_nhds
lemma eigen_hessian_zero (μ : Measure (Space ι)) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (htp : ∀ x, (τ x).PosDef)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ)-τ x).PosSemidef)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    (hidentity : ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, henergy τ f x ∂μ) = (∫ x, (A τ f x)^2 ∂μ)-(∫ x, f x*A τ f x ∂μ))
    {v : Space ι → ℝ} (hv : ContDiff ℝ ∞ v)
    (hiv : Integrable (fun x => v x^2) μ) (hAv : A τ v = v) :
    ∀ x, MomentCoordinates.hess v x = 0 := by
  let f (k : ℕ) : Space ι → ℝ := fun x => SmoothCutoff.seq k x*v x
  have hs (k : ℕ) : ContDiff ℝ ∞ (f k) := (SmoothCutoff.seq_smooth k).mul hv
  have hc (k : ℕ) : HasCompactSupport (f k) := (SmoothCutoff.seq_compact k).mul_right
  have hi (k : ℕ) : Integrable (henergy τ (f k)) μ :=
    (smooth_henergy hts (hs k)).continuous.integrable_of_hasCompactSupport (compact_henergy (hc k))
  obtain ⟨h1,h2⟩ := eigen_graph_integrals μ hts (fun x => (htp x).posSemidef) hΛ hupper hibp hv hiv hAv
  have ht : Tendsto (fun k => ∫ x, henergy τ (f k) x ∂μ) atTop (𝓝 0) := by
    simp only [hidentity _ (hs _) (hc _)]
    simpa only [sub_self] using h1.sub h2
  have he : henergy τ v = 0 := by
    apply DensityLimit.zero_of_local_limit μ (smooth_henergy hts hv).continuous
      (fun k => (smooth_henergy hts (hs k)).continuous)
      (henergy_nonneg (fun x => (htp x).posSemidef) hv)
      (fun k => henergy_nonneg (fun x => (htp x).posSemidef) (hs k)) hi _ ht
    intro x
    filter_upwards [cutoff_product_eventually v x] with k hk
    unfold henergy
    rw [hess_congr hk]
  intro x
  apply MomentMatrix.trace_conjugate_eq_zero (htp x)
  · ext i j; exact MomentCoordinates.hess_symm hv x j i
  · exact congrFun he x
theorem eigen_linear (μ : Measure (Space ι)) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (htp : ∀ x, (τ x).PosDef)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ)-τ x).PosSemidef)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    (hidentity : ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, henergy τ f x ∂μ) = (∫ x, (A τ f x)^2 ∂μ)-(∫ x, f x*A τ f x ∂μ))
    {v : Space ι → ℝ} (hv : ContDiff ℝ ∞ v)
    (hiv : Integrable (fun x => v x^2) μ) (hAv : A τ v = v) :
    ∃ b : ι → ℝ, ∀ x, v x = ∑ i, x i*b i := by
  have hh := eigen_hessian_zero μ hts htp hΛ hupper hibp hidentity hv hiv hAv
  have hg (i : ι) (x : Space ι) : D (e i) v x = D (e i) v 0 := by
    apply is_const_of_fderiv_eq_zero ((smooth_D hv (e i)).differentiable (by simp))
    intro y
    apply fderiv_zero_of_grad_zero
    funext j
    exact congrArg (fun M : Matrix ι ι ℝ => M i j) (hh y)
  refine ⟨fun i => D (e i) v 0, fun x => ?_⟩
  have hAx := congrFun hAv x
  have hz (i j : ι) : D (e i) (D (e j) v) x = 0 :=
    congrArg (fun M : Matrix ι ι ℝ => M j i) (hh x)
  simpa only [A,hz,mul_zero,Finset.sum_const_zero,sub_zero,hg] using hAx.symm
omit [Fintype ι] [DecidableEq ι] in
lemma compact_pow_succ {f : Space ι → ℝ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (fun x => f x^(n+1)) := by
  have hh : HasCompactSupport (fun x => f x^n*f x) := hf.mul_left
  simpa only [pow_succ] using hh
lemma kernel_cutoff_pointwise {τ : Space ι → Matrix ι ι ℝ} (htp : ∀ x, (τ x).PosSemidef)
    {η g : Space ι → ℝ} (hη : ContDiff ℝ ∞ η) (hg : ContDiff ℝ ∞ g)
    {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hηn : ∀ x, 0 ≤ η x) (hηl : ∀ x, η x ≤ 1)
    (hηA : ∀ x, |A τ η x| ≤ K) (hηΓ : ∀ x, gamma τ η η x ≤ D) (x : Space ι) :
    η x^4*(A τ g x)^2 ≤
      2*(A τ g x*(A τ (fun y => η y^4*g y) x-η x^4*g x)) +
      2*(1+4*K+12*D)^2*g x^2+128*D*η x^2*gamma τ g g x := by
  have ht (y : Space ι) : (τ y)ᵀ = τ y := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (htp y).isHermitian.eq
  have hnΓ := gamma_nonneg htp η x
  have hgΓ := gamma_nonneg htp g x
  have hη2 : η x^2 ≤ 1 := by simpa using pow_le_pow_left₀ (hηn x) (hηl x) 2
  have hηA' : |η x*A τ η x| ≤ K := by
    rw [abs_mul,abs_of_nonneg (hηn x)]
    exact (mul_le_mul_of_nonneg_left (hηA x) (hηn x)).trans (by nlinarith [hηl x])
  have he := abs_le.mp hηA'
  have hq : |4*η x*A τ η x-12*gamma τ η η x-η x^2| ≤ 1+4*K+12*D := by
    rw [abs_le]
    constructor <;> nlinarith [hηΓ x,sq_nonneg (η x)]
  have hq2 : (4*η x*A τ η x-12*gamma τ η η x-η x^2)^2 ≤ (1+4*K+12*D)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hq
  have hqg := mul_le_mul_of_nonneg_right hq2 (sq_nonneg (g x))
  have hΓ := (gamma_cs htp η g x).trans (mul_le_mul_of_nonneg_right (hηΓ x) hgΓ)
  have hΓη := mul_le_mul_of_nonneg_left hΓ (sq_nonneg (η x))
  rw [A_mul ht (hη.pow 4) hg, A_pow_succ ht hη 2, gamma_pow_left hη 3]
  norm_num
  nlinarith [sq_nonneg (η x^2*A τ g x/2+g x*(4*η x*A τ η x-12*gamma τ η η x-η x^2)),
    sq_nonneg (η x^2*A τ g x/2-8*η x*gamma τ η g x)]
lemma kernel_A_square_integrable (μ : Measure (Space ι)) [IsFiniteMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (htp : ∀ x, (τ x).PosSemidef)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ)-τ x).PosSemidef)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    {g : Space ι → ℝ} (hg : ContDiff ℝ ∞ g) (hig : Integrable (fun x => g x^2) μ)
    (hweak : ∀ h : Space ι → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      (∫ x, A τ g x*(A τ h x-h x) ∂μ) = 0) :
    Integrable (fun x => (A τ g x)^2) μ := by
  obtain ⟨D,hD,hDb⟩ := cutoff_gamma_bound hΛ hupper
  obtain ⟨K,hK,hKb⟩ := cutoff_A_bound htp hΛ hupper
  let v := A τ g
  have hv : ContDiff ℝ ∞ v := smooth_A hts hg
  let η (k : ℕ) : Space ι → ℝ := SmoothCutoff.seq k
  have hs (k : ℕ) : ContDiff ℝ ∞ (η k) := SmoothCutoff.seq_smooth k
  have hc (k : ℕ) : HasCompactSupport (η k) := SmoothCutoff.seq_compact k
  have hbΓ (k : ℕ) (x : Space ι) : gamma τ (η k) (η k) x ≤ D := by
    apply (hDb _ (by positivity) x).trans
    exact div_le_self hD (by have := Nat.cast_nonneg (α:=ℝ) k; nlinarith)
  have hbA (k : ℕ) (x : Space ι) : |A τ (η k) x| ≤ K :=
    hKb _ (by have := Nat.cast_nonneg (α:=ℝ) k; linarith) x
  let G := ∫ x, g x^2 ∂μ
  let X (k : ℕ) := ∫ x, (η k x)^4*(v x)^2 ∂μ
  let Y (k : ℕ) := ∫ x, (η k x)^2*gamma τ g g x ∂μ
  let c := 256*(D+1)
  let a := 1+4*K+12*D
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : 1 ≤ c-128*D := by dsimp [c]; linarith
  have hG : 0 ≤ G := integral_nonneg (fun x => sq_nonneg (g x))
  have hiX (k : ℕ) : Integrable (fun x => η k x^4*v x^2) μ :=
    (((hs k).pow 4).mul (hv.pow 2)).continuous.integrable_of_hasCompactSupport
      (compact_pow_succ (hc k) _).mul_right
  have hiY (k : ℕ) : Integrable (fun x => η k x^2*gamma τ g g x) μ :=
    (((hs k).pow 2).mul (smooth_gamma hts hg hg)).continuous.integrable_of_hasCompactSupport
      (compact_pow_succ (hc k) _).mul_right
  have hiT (k : ℕ) : Integrable (fun x => η k x^2*g x*v x) μ :=
    ((((hs k).pow 2).mul hg).mul hv).continuous.integrable_of_hasCompactSupport
      ((compact_pow_succ (hc k) _).mul_right).mul_right
  have hx (k : ℕ) : X k ≤ 2*a^2*G+128*D*Y k := by
    let q : Space ι → ℝ := fun x => η k x^4*g x
    have hqs : ContDiff ℝ ∞ q := ((hs k).pow 4).mul hg
    have hqc : HasCompactSupport q := (compact_pow_succ (hc k) _).mul_right
    have hiJ : Integrable (fun x => v x*(A τ q x-q x)) μ :=
      (hv.mul ((smooth_A hts hqs).sub hqs)).continuous.integrable_of_hasCompactSupport
        ((compact_A hqc).sub hqc).mul_left
    have hh := integral_mono (hiX k)
      (((hiJ.const_mul 2).add (hig.const_mul (2*a^2))).add ((hiY k).const_mul (128*D)))
      (fun x => by
        simpa only [Pi.add_apply,mul_assoc] using kernel_cutoff_pointwise htp (hs k) hg hD hK
          (SmoothCutoff.seq_nonneg k) (SmoothCutoff.seq_le_one k) (hbA k) (hbΓ k) x)
    simp only [Pi.add_apply] at hh
    change X k ≤ (∫ x, (2*(v x*(A τ q x-q x))+(2*a^2)*(g x^2)) + (128*D)*(η k x^2*gamma τ g g x) ∂μ) at hh
    have hadd₁ := integral_add ((hiJ.const_mul 2).add (hig.const_mul (2*a^2))) ((hiY k).const_mul (128*D))
    have hadd₂ := integral_add (hiJ.const_mul 2) (hig.const_mul (2*a^2))
    simp only [Pi.add_apply] at hadd₁
    rw [hadd₁,hadd₂,integral_const_mul,integral_const_mul,integral_const_mul] at hh
    have hw : (∫ x, v x*(A τ q x-q x) ∂μ) = 0 := hweak q hqs hqc
    simpa only [hw,mul_zero,zero_add] using hh
  have hy (k : ℕ) : c*Y k ≤ X k+(c^2+4*c*D)*G := by
    have he := energy_estimate μ hts htp hibp (hs k) (hc k) hg hig (hbΓ k)
    have he' := mul_le_mul_of_nonneg_left he hc0
    have hyoung := integral_mono ((hiT k).const_mul (2*c))
      ((hiX k).add (hig.const_mul (c^2))) (fun x => by
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (η k x^2*v x-c*g x)])
    simp only [Pi.add_apply] at hyoung
    rw [integral_add (hiX k) (hig.const_mul (c^2))] at hyoung
    simp only [integral_const_mul] at hyoung
    change c*Y k ≤ _
    dsimp [Y,X,G] at *
    nlinarith
  let C := (2*c*a^2+128*D*(c^2+4*c*D))*G
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (k : ℕ) : X k ≤ C := by
    have hX : 0 ≤ X k := integral_nonneg (fun x => mul_nonneg (pow_nonneg (SmoothCutoff.seq_nonneg k x) 4) (sq_nonneg _))
    have hx' := mul_le_mul_of_nonneg_left (hx k) hc0
    have hy' := mul_le_mul_of_nonneg_left (hy k) (by positivity : 0 ≤ 128*D)
    have hcX := mul_le_mul_of_nonneg_right hc1 hX
    dsimp [C]
    nlinarith
  exact (SmoothCutoff.integrable_of_cutoff_bound μ (hv.pow 2).continuous
    (fun x => sq_nonneg (v x)) 4 hC hbound hiX).1
lemma A_zero_of_not_tsupport {τ : Space ι → Matrix ι ι ℝ} {f : Space ι → ℝ} {x : Space ι}
    (hx : x ∉ tsupport f) : A τ f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [A_congr he]
  have hz (i : ι) : D (e i) (fun _ : Space ι => (0 : ℝ)) = 0 := by
    ext y; simp [D]
  have hz' (i : ι) : D (e i) (0 : Space ι → ℝ) = 0 := hz i
  simp only [A,hz,hz',Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero]
lemma local_symmetry (μ : Measure (Space ι))
    {τ : Space ι → Matrix ι ι ℝ} (ht : ∀ x, (τ x)ᵀ = τ x)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    {f g : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) :
    (∫ x, g x*A τ f x ∂μ) = ∫ x, f x*A τ g x ∂μ := by
  obtain ⟨R,hR⟩ := hfc.isBounded.subset_closedBall (0:Space ι)
  let r : ℝ := max R 0+1
  have hr : 0 < r := by dsimp [r]; positivity
  let g' : Space ι → ℝ := fun x => SmoothCutoff.cutoff r x*g x
  have hs : ContDiff ℝ ∞ g' := (SmoothCutoff.smooth r).mul hg
  have hc : HasCompactSupport g' := (SmoothCutoff.compact hr).mul_right
  have he (x : Space ι) (hx : x ∈ tsupport f) : g' =ᶠ[𝓝 x] g := by
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hR hx
    have hxr : ‖x‖ < r := by dsimp [r]; have := le_max_left R 0; linarith
    filter_upwards [SmoothCutoff.eventually_one hr hxr] with y hy
    change SmoothCutoff.cutoff r y*g y = g y
    rw [hy,one_mul]
  have hleft : (fun x => g' x*A τ f x) = fun x => g x*A τ f x := by
    ext x
    by_cases hx : x ∈ tsupport f
    · rw [(he x hx).eq_of_nhds]
    · rw [A_zero_of_not_tsupport hx,mul_zero,mul_zero]
  have hright : gamma τ g' f = gamma τ g f := by
    ext x
    by_cases hx : x ∈ tsupport f
    · unfold gamma; rw [grad_congr (he x hx)]
    · unfold gamma; rw [grad_zero_of_not_tsupport hx]
      simp only [Matrix.mulVec_zero,dotProduct_zero]
  rw [← hleft,hibp f g' hf hs hfc hc,hright,extend_integration μ hibp hg hf hfc]
  congr 1
  ext x
  exact gamma_symm ht g f x
lemma weak_kernel_of_eigen (μ : Measure (Space ι)) [IsFiniteMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (ht : ∀ x, (τ x)ᵀ = τ x)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    {v : Space ι → ℝ} (hv : ContDiff ℝ ∞ v) (hAv : A τ v = v)
    {h : Space ι → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    (∫ x, v x*(A τ h x-h x) ∂μ) = 0 := by
  have hi1 : Integrable (fun x => v x*A τ h x) μ :=
    (hv.mul (smooth_A hts hh)).continuous.integrable_of_hasCompactSupport (compact_A hc).mul_left
  have hi2 : Integrable (fun x => v x*h x) μ :=
    (hv.mul hh).continuous.integrable_of_hasCompactSupport hc.mul_left
  simp_rw [mul_sub]
  rw [integral_sub hi1 hi2,local_symmetry μ ht hibp hh hv hc,hAv]
  simp only [mul_comm,sub_self]
lemma A_sub {τ : Space ι → Matrix ι ι ℝ} {f g : Space ι → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : A τ (f-g) = A τ f-A τ g := by
  have hd (i : ι) : D (e i) (f-g) = D (e i) f-D (e i) g :=
    D_sub (hf.differentiable (by simp)) (hg.differentiable (by simp)) _
  have hdd (i j : ι) : D (e i) (D (e j) f-D (e j) g) = D (e i) (D (e j) f)-D (e i) (D (e j) g) := by
    exact D_sub ((smooth_D hf _).differentiable (by simp)) ((smooth_D hg _).differentiable (by simp)) _
  ext x
  simp only [A,hdd,hd,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring
theorem smooth_kernel_affine (μ : Measure (Space ι)) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (htp : ∀ x, (τ x).PosDef)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ)-τ x).PosSemidef)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    (hidentity : ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, henergy τ f x ∂μ) = (∫ x, (A τ f x)^2 ∂μ)-(∫ x, f x*A τ f x ∂μ))
    {g : Space ι → ℝ} (hg : ContDiff ℝ ∞ g) (hig : Integrable (fun x => g x^2) μ)
    (hP : A τ (A τ g-g) = 0) :
    ∃ c : ℝ, ∃ b : ι → ℝ, ∀ x, g x = c+∑ i, x i*b i := by
  let v := A τ g
  have hv : ContDiff ℝ ∞ v := smooth_A hts hg
  have hAv : A τ v = v := by
    rw [A_sub hv hg,sub_eq_zero] at hP
    exact hP
  have ht (x : Space ι) : (τ x)ᵀ = τ x := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (htp x).isHermitian.eq
  have hiv : Integrable (fun x => v x^2) μ :=
    kernel_A_square_integrable μ hts (fun x => (htp x).posSemidef) hΛ hupper hibp hg hig
      (fun h hh hc => weak_kernel_of_eigen μ hts ht hibp hv hAv hh hc)
  let w := g-v
  have hw : ContDiff ℝ ∞ w := hg.sub hv
  have hiw : Integrable (fun x => w x^2) μ := by
    apply ((hig.const_mul 2).add (hiv.const_mul 2)).mono' (hw.pow 2).continuous.aestronglyMeasurable
    apply ae_of_all; intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (w x))]
    change (g x-v x)^2 ≤ 2*g x^2+2*v x^2
    nlinarith [sq_nonneg (g x+v x)]
  have hAw : A τ w = 0 := by rw [A_sub hg hv,hAv]; exact sub_self _
  have hc := harmonic_constant μ hts htp hΛ hupper hibp hw hiw hAw
  obtain ⟨b,hb⟩ := eigen_linear μ hts htp hΛ hupper hibp hidentity hv hiv hAv
  refine ⟨w 0,b,fun x => ?_⟩
  have hwx := hc x 0
  change g x-v x = w 0 at hwx
  rw [← hb x]
  linarith
theorem smooth_even_kernel_constant (μ : Measure (Space ι)) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {τ : Space ι → Matrix ι ι ℝ}
    (hts : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (htp : ∀ x, (τ x).PosDef)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hupper : ∀ x, (Λ • (1 : Matrix ι ι ℝ)-τ x).PosSemidef)
    (hibp : ∀ f h : Space ι → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport h →
      (∫ x, h x*A τ f x ∂μ) = ∫ x, gamma τ h f x ∂μ)
    (hidentity : ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, henergy τ f x ∂μ) = (∫ x, (A τ f x)^2 ∂μ)-(∫ x, f x*A τ f x ∂μ))
    {g : Space ι → ℝ} (hg : ContDiff ℝ ∞ g) (hig : Integrable (fun x => g x^2) μ)
    (hP : A τ (A τ g-g) = 0) (heven : Function.Even g) :
    ∀ x, g x = g 0 := by
  obtain ⟨c,b,hb⟩ := smooth_kernel_affine μ hts htp hΛ hupper hibp hidentity hg hig hP
  have h0 : g 0 = c := by simpa using hb 0
  intro x
  have h1 := hb x
  have h2 := hb (-x)
  rw [heven] at h2
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib] at h2
  rw [h0]
  linarith
end DensityEnergy
namespace MomentKernel
section
open MeasureTheory Matrix WeightedCalculus MomentCoordinates TargetCoordinates
open scoped ContDiff
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma A_eq_density {φ f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f)
    (Φ : Space ι ≃ₜ Space ι) :
    MomentOperator.A Φ φ f = DensityEnergy.A (MomentOperator.tau Φ φ) f := by
  ext x
  unfold MomentOperator.A DensityEnergy.A
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hess_symm hf x i j]
  rfl
lemma smooth_tau {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (Φ : Space ι ≃ₜ Space ι) (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i j : ι) :
    ContDiff ℝ ∞ (fun x => MomentOperator.tau Φ φ x i j) := (MomentEquation.smooth_hess hφ i j).comp hInv
lemma smooth_flux {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (Φ : Space ι ≃ₜ Space ι) (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i : ι) :
    ContDiff ℝ ∞ (MomentOperator.flux Φ φ f i) :=
  smooth_sum _ (fun j => (smooth_tau hφ Φ hInv i j).mul (smooth_pd hf j))
lemma compact_flux {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (i : ι) : HasCompactSupport (MomentOperator.flux Φ φ f i) :=
  compact_sum _ (fun j => (compact_D hfc (basis j)).mul_left)
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
lemma integration_formula {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {c Z : ℝ} (hZ : 0 < Z)
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    {f h : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hfc : HasCompactSupport f) :
    (∫ x, h x*DensityEnergy.A (MomentOperator.tau Φ φ) f x ∂targetMeasure μ V Z) =
      ∫ x, DensityEnergy.gamma (MomentOperator.tau Φ φ) h f x ∂targetMeasure μ V Z := by
  rw [target_integral μ hV hZ, target_integral μ hV hZ]
  unfold normalizedE
  congr 1
  rw [← A_eq_density hf Φ, ← MomentOperator.A_divergence hφ hV hf hne heq Φ hΦ hInv,
    divergence_adjoint μ basis _ hV (smooth_flux hφ hf Φ hInv) hh (compact_flux hfc Φ)]
  have he : DensityEnergy.gamma (MomentOperator.tau Φ φ) h f =
      fun x => ∑ i, D (basis i) h x*MomentOperator.flux Φ φ f i x := rfl
  rw [he, expectation_sum μ hV _ (fun i => ((smooth_D hh _).mul (smooth_flux hφ hf Φ hInv i)).continuous)
    (fun i => (compact_flux hfc Φ i).mul_left)]
lemma henergy_eq {φ f : Space ι → ℝ} (Φ : Space ι ≃ₜ Space ι) (x : Space ι) :
    DensityEnergy.henergy (MomentOperator.tau Φ φ) f x =
      ∑ a, ∑ k, (MomentOperator.tau Φ φ x*hess f x) k a *
        (MomentOperator.tau Φ φ x*hess f x) a k := by
  unfold DensityEnergy.henergy
  rw [Matrix.mul_assoc (MomentOperator.tau Φ φ x*hess f x)]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  ring
lemma hessian_identity {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) {Z : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (targetMeasure μ V Z)]
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmap : Measure.map (grad φ) (sourceMeasure μ φ) = targetMeasure μ V Z)
    {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x, DensityEnergy.henergy (MomentOperator.tau Φ φ) f x ∂targetMeasure μ V Z) =
      (∫ x, (DensityEnergy.A (MomentOperator.tau Φ φ) f x)^2 ∂targetMeasure μ V Z)-
        (∫ x, f x*DensityEnergy.A (MomentOperator.tau Φ φ) f x ∂targetMeasure μ V Z) := by
  have hid := MomentOperator.hessian_identity_target μ hφ hV hf hfc hZ Φ hΦ hmap
  rw [← target_integral μ hV hZ, ← target_integral μ hV hZ] at hid
  rw [A_eq_density hf Φ] at hid
  have ha := DensityEnergy.smooth_A (smooth_tau hφ Φ hInv) hf
  have hc := DensityEnergy.compact_A (τ:=MomentOperator.tau Φ φ) hfc
  have hi₁ : Integrable (fun x => (DensityEnergy.A (MomentOperator.tau Φ φ) f x)^2) (targetMeasure μ V Z) :=
    (ha.pow 2).continuous.integrable_of_hasCompactSupport (DensityEnergy.compact_pow_succ hc 1)
  have hi₂ : Integrable (fun x => f x*DensityEnergy.A (MomentOperator.tau Φ φ) f x) (targetMeasure μ V Z) :=
    (hf.mul ha).continuous.integrable_of_hasCompactSupport hfc.mul_right
  have he : (fun x => DensityEnergy.A (MomentOperator.tau Φ φ) f x *
      (DensityEnergy.A (MomentOperator.tau Φ φ) f x-f x)) =
      fun x => (DensityEnergy.A (MomentOperator.tau Φ φ) f x)^2-f x*DensityEnergy.A (MomentOperator.tau Φ φ) f x := by
    ext x; ring
  rw [he,integral_sub hi₁ hi₂] at hid
  simpa only [henergy_eq] using hid.symm
theorem smooth_kernel_affine {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hpos : ∀ z, (hess φ z).PosDef) {c Z Λ : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (targetMeasure μ V Z)] [Measure.IsOpenPosMeasure (targetMeasure μ V Z)]
    (hΛ : 0 ≤ Λ) (hupper : ∀ z, (Λ • (1 : Matrix ι ι ℝ)-hess φ z).PosSemidef)
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmap : Measure.map (grad φ) (sourceMeasure μ φ) = targetMeasure μ V Z)
    {g : Space ι → ℝ} (hg : ContDiff ℝ ∞ g)
    (hig : Integrable (fun x => g x^2) (targetMeasure μ V Z))
    (hP : DensityEnergy.A (MomentOperator.tau Φ φ)
      (DensityEnergy.A (MomentOperator.tau Φ φ) g-g) = 0) :
    ∃ a : ℝ, ∃ b : ι → ℝ, ∀ x, g x = a+∑ i, x i*b i := by
  apply DensityEnergy.smooth_kernel_affine (targetMeasure μ V Z) (smooth_tau hφ Φ hInv)
    (fun x => hpos (Φ.symm x)) hΛ (fun x => hupper (Φ.symm x))
    (fun _ _ hf hh hc _ => integration_formula μ hφ hV (fun z => (hpos z).det_pos.ne') hZ heq Φ hΦ hInv hf hh hc)
    (fun _ hf hc => hessian_identity μ hφ hV hZ Φ hΦ hInv hmap hf hc) hg hig hP
end
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
omit [DecidableEq ι] in
theorem integration_by_parts_rightcompact {V f g : Space ι → ℝ} (hV : ContDiff ℝ ∞ V)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (v : Space ι) :
    expectation μ V (fun x => D v g x * f x) =
      expectation μ V (fun x => g x * adjoint V v f x) := by
  let fw : Space ι → ℝ := fun x => f x * weight V x
  have hfw : ContDiff ℝ ∞ fw := hf.mul (smooth_weight hV)
  have hi₁ : Integrable (fun x => D v fw x * g x) μ :=
    ((smooth_D hfw v).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hgc.mul_left
  have hi₂ : Integrable (fun x => fw x * D v g x) μ :=
    (hfw.continuous.mul (smooth_D hg v).continuous).integrable_of_hasCompactSupport
      (compact_D hgc v).mul_left
  have hi₃ : Integrable (fun x => fw x * g x) μ :=
    (hfw.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₃
    (fun x _ => hfw.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)
  calc
    _ = ∫ x, fw x * D v g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [expectation, fw]
      ring
    _ = -∫ x, D v fw x * g x ∂μ := hp
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [fw] at *
      rw [D_mul (hf.differentiable (by simp))
        ((smooth_weight hV).differentiable (by simp)), D_weight hV v]
      dsimp [adjoint]
      ring
lemma integration_formula_rightcompact {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {c Z : ℝ} (hZ : 0 < Z)
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    {f h : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    (∫ x, h x*DensityEnergy.A (MomentOperator.tau Φ φ) f x ∂targetMeasure μ V Z) =
      ∫ x, DensityEnergy.gamma (MomentOperator.tau Φ φ) h f x ∂targetMeasure μ V Z := by
  rw [target_integral μ hV hZ, target_integral μ hV hZ]
  unfold normalizedE
  congr 1
  rw [← A_eq_density hf Φ, ← MomentOperator.A_divergence hφ hV hf hne heq Φ hΦ hInv]
  have he : (fun x => h x * divergence V basis (MomentOperator.flux Φ φ f) x) =
      fun x => ∑ i, h x * adjoint V (basis i) (MomentOperator.flux Φ φ f i) x := by
    ext x; simp only [divergence, Finset.mul_sum]
  have hg : DensityEnergy.gamma (MomentOperator.tau Φ φ) h f =
      fun x => ∑ i, D (basis i) h x*MomentOperator.flux Φ φ f i x := rfl
  rw [he, hg, expectation_sum μ hV _
    (fun i => (hh.mul (smooth_adjoint hV (smooth_flux hφ hf Φ hInv i) _)).continuous)
    (fun _ => hhc.mul_right), expectation_sum μ hV _
    (fun i => ((smooth_D hh _).mul (smooth_flux hφ hf Φ hInv i)).continuous)
    (fun i => (compact_D hhc (basis i)).mul_right)]
  apply Finset.sum_congr rfl
  intro i _
  exact (integration_by_parts_rightcompact μ hV (smooth_flux hφ hf Φ hInv i) hh hhc (basis i)).symm
lemma A_selfadjoint_onecompact {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {c Z : ℝ} (hZ : 0 < Z)
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    {f g : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) :
    (∫ x, g x*DensityEnergy.A (MomentOperator.tau Φ φ) f x ∂targetMeasure μ V Z) =
      ∫ x, f x*DensityEnergy.A (MomentOperator.tau Φ φ) g x ∂targetMeasure μ V Z := by
  rw [integration_formula μ hφ hV hne hZ heq Φ hΦ hInv hf hg hfc,
    integration_formula_rightcompact μ hφ hV hne hZ heq Φ hΦ hInv hg hf hfc]
  congr 1; ext x
  exact DensityEnergy.gamma_symm (fun x => MomentEquation.hess_transpose hφ (Φ.symm x)) g f x
lemma P_selfadjoint_onecompact {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {c Z : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (targetMeasure μ V Z)]
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    {f g : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) :
    (∫ x, g x*DensityEnergy.A (MomentOperator.tau Φ φ)
      (DensityEnergy.A (MomentOperator.tau Φ φ) f-f) x ∂targetMeasure μ V Z) =
      ∫ x, f x*DensityEnergy.A (MomentOperator.tau Φ φ)
        (DensityEnergy.A (MomentOperator.tau Φ φ) g-g) x ∂targetMeasure μ V Z := by
  let A := DensityEnergy.A (MomentOperator.tau Φ φ)
  have hs := smooth_tau hφ Φ hInv
  have hAf := DensityEnergy.smooth_A hs hf
  have hAg := DensityEnergy.smooth_A hs hg
  have hAfC := DensityEnergy.compact_A (τ:=MomentOperator.tau Φ φ) hfc
  have hi₁ : Integrable (fun x => A f x*A g x) (targetMeasure μ V Z) :=
    (hAf.mul hAg).continuous.integrable_of_hasCompactSupport hAfC.mul_right
  have hi₂ : Integrable (fun x => f x*A g x) (targetMeasure μ V Z) :=
    (hf.mul hAg).continuous.integrable_of_hasCompactSupport hfc.mul_right
  have hi₃ : Integrable (fun x => f x*A (A g) x) (targetMeasure μ V Z) :=
    (hf.mul (DensityEnergy.smooth_A hs hAg)).continuous.integrable_of_hasCompactSupport hfc.mul_right
  have hadj := A_selfadjoint_onecompact μ hφ hV hne hZ heq Φ hΦ hInv
    (f := A f-f) (g := g) (hAf.sub hf) hg (hAfC.sub hfc)
  change (∫ x, g x*A (A f-f) x ∂targetMeasure μ V Z) = _ at hadj
  rw [hadj]
  change (∫ x, (A f x-f x)*A g x ∂targetMeasure μ V Z) =
    ∫ x, f x*A (A g-g) x ∂targetMeasure μ V Z
  simp_rw [sub_mul]
  rw [integral_sub hi₁ hi₂]
  have ha := A_selfadjoint_onecompact μ hφ hV hne hZ heq Φ hΦ hInv hf hAg hfc
  simp only [mul_comm (A f _)]
  change (∫ x, A g x*A f x ∂targetMeasure μ V Z)-_ = _
  rw [ha]
  change _ = ∫ x, f x * DensityEnergy.A (MomentOperator.tau Φ φ)
    (DensityEnergy.A (MomentOperator.tau Φ φ) g - g) x ∂targetMeasure μ V Z
  rw [DensityEnergy.A_sub hAg hg]
  simp only [Pi.sub_apply, mul_sub]
  exact (integral_sub hi₃ hi₂).symm
lemma smooth_weak_kernel_equation {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {c Z : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (targetMeasure μ V Z)] [Measure.IsOpenPosMeasure (targetMeasure μ V Z)]
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    {g : Space ι → ℝ} (hg : ContDiff ℝ ∞ g)
    (hweak : ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, g x*DensityEnergy.A (MomentOperator.tau Φ φ)
        (DensityEnergy.A (MomentOperator.tau Φ φ) f-f) x ∂targetMeasure μ V Z) = 0) :
    DensityEnergy.A (MomentOperator.tau Φ φ)
      (DensityEnergy.A (MomentOperator.tau Φ φ) g-g) = 0 := by
  have hs := smooth_tau hφ Φ hInv
  have hPg := DensityEnergy.smooth_A hs ((DensityEnergy.smooth_A hs hg).sub hg)
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := targetMeasure μ V Z) hPg.continuous.locallyIntegrable
    (fun f hf hc => ?_)
  · exact MeasureTheory.Measure.eq_of_ae_eq hae hPg.continuous continuous_zero
  · change (∫ x, f x*DensityEnergy.A (MomentOperator.tau Φ φ)
      (DensityEnergy.A (MomentOperator.tau Φ φ) g-g) x ∂targetMeasure μ V Z) = 0
    rw [← P_selfadjoint_onecompact μ hφ hV hne hZ heq Φ hΦ hInv hf hg hc]
    exact hweak f hf hc
end
open MeasureTheory Matrix WeightedCalculus MomentCoordinates TargetCoordinates
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma matrix_A_eq (τ : Space ι → Matrix ι ι ℝ) (f : Space ι → ℝ) :
    MatrixOperator.A τ f = DensityEnergy.A τ f := rfl
theorem weak_kernel_smooth {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hpos : ∀ z, (hess φ z).PosDef) {Z m : ℝ} (hZ : 0 < Z)
    (hVlower : ∀ x, m ≤ V x)
    (Φ : Space ι ≃ₜ Space ι) (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    {g : Space ι → ℝ} (hg : MemLp g 2 (targetMeasure volume V Z))
    (hweak : ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, g x*DensityEnergy.A (MomentOperator.tau Φ φ)
        (DensityEnergy.A (MomentOperator.tau Φ φ) f-f) x ∂targetMeasure volume V Z) = 0) :
    ∃ w : Space ι → ℝ, ContDiff ℝ ∞ w ∧ g =ᵐ[targetMeasure volume V Z] w := by
  let ρ : Space ι → ℝ := fun x => weight V x/Z
  have hρ : ContDiff ℝ ∞ ρ := (smooth_weight hV).div_const Z
  have hρp (x : Space ι) : 0 < ρ x := div_pos (Real.exp_pos _) hZ
  have hρC (x : Space ι) : ρ x ≤ Real.exp (-m)/Z := by
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hVlower x))) hZ.le
  have hw : ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, MatrixOperator.A (MomentOperator.tau Φ φ)
        (MatrixOperator.A (MomentOperator.tau Φ φ) f-f) x*g x ∂
          WeightedRegularity.densityMeasure volume ρ)=0 := by
    intro f hf hc
    have hμ : WeightedRegularity.densityMeasure volume ρ = targetMeasure volume V Z := rfl
    rw [hμ,matrix_A_eq,matrix_A_eq]
    change (∫ x, DensityEnergy.A (MomentOperator.tau Φ φ)
      (DensityEnergy.A (MomentOperator.tau Φ φ) f-f) x*g x ∂targetMeasure volume V Z)=0
    simpa only [mul_comm] using hweak f hf hc
  exact MatrixOperator.smooth_of_weighted_weak_square (ι:=ι)
    (MomentOperator.tau Φ φ) (smooth_tau hφ Φ hInv) (fun x => hpos (Φ.symm x))
    ρ hρ hρp hρC g hg hw
theorem weak_kernel_affine {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hpos : ∀ z, (hess φ z).PosDef) {c Z Λ m : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (targetMeasure volume V Z)] [Measure.IsOpenPosMeasure (targetMeasure volume V Z)]
    (hVlower : ∀ x, m ≤ V x)
    (hΛ : 0 ≤ Λ) (hupper : ∀ z, (Λ • (1 : Matrix ι ι ℝ)-hess φ z).PosSemidef)
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmap : Measure.map (grad φ) (sourceMeasure volume φ) = targetMeasure volume V Z)
    {g : Space ι → ℝ} (hg : MemLp g 2 (targetMeasure volume V Z))
    (hweak : ∀ f : Space ι → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, g x*DensityEnergy.A (MomentOperator.tau Φ φ)
        (DensityEnergy.A (MomentOperator.tau Φ φ) f-f) x ∂targetMeasure volume V Z) = 0) :
    ∃ a : ℝ, ∃ b : ι → ℝ, g =ᵐ[targetMeasure volume V Z] (fun x => a+∑ i, x i*b i) := by
  obtain ⟨w,hws,hwe⟩ := weak_kernel_smooth (ι:=ι) hφ hV hpos hZ hVlower Φ hInv hg hweak
  have hwe : g =ᵐ[targetMeasure volume V Z] w := hwe
  have hwLp : MemLp w 2 (targetMeasure volume V Z) := (memLp_congr_ae hwe).mp hg
  have hP := smooth_weak_kernel_equation (ι:=ι) (φ:=φ) (V:=V) (Z:=Z) (c:=c) (g:=w) volume hφ hV (fun z => (hpos z).det_pos.ne') hZ
    heq Φ hΦ hInv hws (by
      intro f hf hc
      calc
        _ = ∫ x, g x*DensityEnergy.A (MomentOperator.tau Φ φ)
          (DensityEnergy.A (MomentOperator.tau Φ φ) f-f) x ∂targetMeasure volume V Z := by
            apply integral_congr_ae
            filter_upwards [hwe] with x hx
            rw [hx]
        _ = 0 := hweak f hf hc)
  obtain ⟨a,b,hab⟩ := smooth_kernel_affine (ι:=ι) (φ:=φ) (V:=V) (Z:=Z) (Λ:=Λ) (c:=c) (g:=w) volume hφ hV hpos hZ hΛ hupper heq Φ hΦ hInv hmap
    hws hwLp.integrable_sq hP
  refine ⟨a,b,?_⟩
  filter_upwards [hwe] with x hx
  exact hx.trans (hab x)
end MomentKernel
namespace RealSmoothOperator
open MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma derivative_add (vs : List E) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    derivative vs (f+g) = derivative vs f+derivative vs g := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (fun x => fderiv ℝ (derivative vs (f+g)) x v) = _
    rw [ih]
    ext x
    simp only [Pi.add_apply,derivative,
      fderiv_add ((derivative_smooth vs hf).differentiable (by simp) x)
        ((derivative_smooth vs hg).differentiable (by simp) x),_root_.add_apply]
lemma derivative_smul (vs : List E) (a : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) : derivative vs (a • f) = a • derivative vs f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (fun x => fderiv ℝ (derivative vs (a • f)) x v) = _
    rw [ih]
    ext x
    have hh := (((derivative_smooth vs hf).differentiable (by simp) x).hasFDerivAt.const_smul a).fderiv
    change fderiv ℝ (a • derivative vs f) x v = a * fderiv ℝ (derivative vs f) x v
    rw [show fderiv ℝ (a • derivative vs f) x = a • fderiv ℝ (derivative vs f) x from hh]
    rfl
lemma operator_add (ts : List (Term E)) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    operator ts (f+g) = operator ts f+operator ts g := by
  induction ts with
  | nil => ext x; simp [operator]
  | cons t ts ih =>
    ext x
    change t.1 x*derivative t.2 (f+g) x+operator ts (f+g) x = _
    rw [derivative_add t.2 hf hg,ih]
    change t.1 x*(derivative t.2 f x+derivative t.2 g x)+
      (operator ts f x+operator ts g x) =
      (t.1 x*derivative t.2 f x+operator ts f x)+(t.1 x*derivative t.2 g x+operator ts g x)
    ring
lemma operator_smul (ts : List (Term E)) (a : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) : operator ts (a • f) = a • operator ts f := by
  induction ts with
  | nil => ext x; simp [operator]
  | cons t ts ih =>
    ext x
    change t.1 x*derivative t.2 (a • f) x+operator ts (a • f) x = _
    rw [derivative_smul t.2 a hf,ih]
    change t.1 x*(a*derivative t.2 f x)+a*operator ts f x =
      a*(t.1 x*derivative t.2 f x+operator ts f x)
    ring
public def tests : Submodule ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' a _f hf := ⟨hf.1.const_smul a,hf.2.smul_left⟩
lemma tests_smooth (f : tests (E:=E)) : ContDiff ℝ ∞ (f : E → ℝ) := f.property.1
lemma tests_compact (f : tests (E:=E)) : HasCompactSupport (f : E → ℝ) := f.property.2
public def operatorLinear (ts : List (Term E)) : tests (E:=E) →ₗ[ℝ] tests (E:=E) where
  toFun f := ⟨operator ts f,operator_smooth ts (tests_smooth f),operator_compact ts (tests_compact f)⟩
  map_add' f g := Subtype.ext (operator_add ts (tests_smooth f) (tests_smooth g))
  map_smul' a f := Subtype.ext (operator_smul ts a (tests_smooth f))
public def squareLinear (ts : List (Term E)) : tests (E:=E) →ₗ[ℝ] tests (E:=E) :=
  (operatorLinear ts).comp (operatorLinear ts-LinearMap.id)
@[simp] lemma squareLinear_coe (ts : List (Term E)) (f : tests (E:=E)) :
    ((squareLinear ts f : tests (E:=E)) : E → ℝ) = operator ts (operator ts f-f) := rfl
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
public def testsLp (f : tests (E:=E)) : Lp ℝ 2 μ :=
  ((tests_smooth f).continuous.memLp_of_hasCompactSupport (tests_compact f) (p:=2)).toLp f
lemma testsLp_coe (f : tests (E:=E)) : (testsLp μ f : E → ℝ) =ᵐ[μ] (f : E → ℝ) :=
  MemLp.coeFn_toLp _
public def testsLpLinear : tests (E:=E) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := testsLp μ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [testsLp_coe μ (f+g),testsLp_coe μ f,testsLp_coe μ g,Lp.coeFn_add (testsLp μ f) (testsLp μ g)] with x ha hf hg hh
    rw [ha,hh]
    change (f : E → ℝ) x+(g : E → ℝ) x=(testsLp μ f : E → ℝ) x+(testsLp μ g : E → ℝ) x
    rw [hf,hg]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [testsLp_coe μ (a • f),testsLp_coe μ f,Lp.coeFn_smul a (testsLp μ f)] with x ha hf hh
    change (testsLp μ (a • f) : E → ℝ) x=(a • testsLp μ f : Lp ℝ 2 μ) x
    rw [ha,hh]
    change a*(f : E → ℝ) x=a*(testsLp μ f : E → ℝ) x
    rw [hf]
public def squareLp (ts : List (Term E)) : tests (E:=E) →ₗ[ℝ] Lp ℝ 2 μ :=
  (testsLpLinear μ).comp (squareLinear ts)
public def squareRange (ts : List (Term E)) : Submodule ℝ (Lp ℝ 2 μ) := (squareLp μ ts).range
lemma squareLp_coe (ts : List (Term E)) (f : tests (E:=E)) :
    (squareLp μ ts f : E → ℝ) =ᵐ[μ] operator ts (operator ts f-f) := testsLp_coe μ _
lemma orthogonal_weak (ts : List (Term E)) {g : Lp ℝ 2 μ}
    (hg : g ∈ (squareRange μ ts)ᗮ) :
    ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, operator ts (operator ts f-f) x*g x ∂μ)=0 := by
  intro f hf hc
  have hh := hg (squareLp μ ts ⟨f,hf,hc⟩) ⟨⟨f,hf,hc⟩,rfl⟩
  rw [L2.inner_def] at hh
  calc
    _ = ∫ x, inner ℝ (squareLp μ ts ⟨f,hf,hc⟩ x) (g x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [squareLp_coe μ ts ⟨f,hf,hc⟩] with x hx
      rw [hx,real_inner_comm]
      rfl
    _ = 0 := hh
end RealSmoothOperator
namespace EvenClosure
open MeasureTheory
open scoped InnerProductSpace
variable {ι : Type*} [Fintype ι]
public abbrev Space (ι : Type*) := ι → ℝ
variable (μ : Measure (Space ι)) [IsFiniteMeasure μ]
lemma pair_affine_zero
    (hreflect : ∀ q : Space ι → ℝ, (∫ x, q (-x) ∂μ) = ∫ x, q x ∂μ)
    {F : Space ι → ℝ} (hF : MemLp F 2 μ) (hFe : ∀ x, F (-x) = F x)
    (hFc : (∫ x, F x ∂μ)=0) (a : ℝ) (b : ι → ℝ)
    (hg : MemLp (fun x : Space ι => a+∑ i, x i*b i) 2 μ) :
    (∫ x, F x*(a+∑ i, x i*b i) ∂μ)=0 := by
  let q : Space ι → ℝ := fun x => F x*(a+∑ i, x i*b i)
  have hqi : Integrable q μ := hF.integrable_mul hg
  have hFi : Integrable F μ := MemLp.integrable (by norm_num) hF
  have he (x : Space ι) : q (-x) = (2*a)*F x-q x := by
    dsimp [q]
    rw [hFe]
    simp only [neg_mul,Finset.sum_neg_distrib]
    ring
  have hi := hreflect q
  simp_rw [he] at hi
  rw [integral_sub (hFi.const_mul _) hqi,integral_const_mul,hFc,mul_zero] at hi
  change (∫ x, q x ∂μ)=0
  linarith
theorem mem_closure_of_affine_orthogonal
    (hreflect : ∀ q : Space ι → ℝ, (∫ x, q (-x) ∂μ) = ∫ x, q x ∂μ)
    (S : Submodule ℝ (Lp ℝ 2 μ))
    (hkernel : ∀ g : Lp ℝ 2 μ, g ∈ Sᗮ →
      ∃ a : ℝ, ∃ b : ι → ℝ, (g : Space ι → ℝ) =ᵐ[μ] (fun x => a+∑ i, x i*b i))
    {F : Space ι → ℝ} (hF : MemLp F 2 μ) (hFe : ∀ x, F (-x)=F x)
    (hFc : (∫ x, F x ∂μ)=0) :
    hF.toLp F ∈ closure (S : Set (Lp ℝ 2 μ)) := by
  change hF.toLp F ∈ S.topologicalClosure
  rw [← S.orthogonal_orthogonal_eq_closure]
  intro g hg
  obtain ⟨a,b,hab⟩ := hkernel g hg
  have hga : MemLp (fun x : Space ι => a+∑ i, x i*b i) 2 μ := (memLp_congr_ae hab).mp (Lp.memLp g)
  rw [L2.inner_def]
  calc
    _ = ∫ x, F x*(a+∑ i, x i*b i) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp,hab] with x hx hy
      rw [hx,hy]
      rfl
    _ = 0 := pair_affine_zero μ hreflect hF hFe hFc a b hga
end EvenClosure
namespace MomentKernel
open MeasureTheory Matrix WeightedCalculus MomentCoordinates TargetCoordinates
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
lemma target_integral_reflect {V : Space ι → ℝ} (hV : ContDiff ℝ ∞ V)
    (hVe : ∀ x, V (-x)=V x) {Z : ℝ} (hZ : 0 < Z) (q : Space ι → ℝ) :
    (∫ x, q (-x) ∂targetMeasure volume V Z) = ∫ x, q x ∂targetMeasure volume V Z := by
  apply WeightedRegularity.integral_reflect (E:=Space ι) volume
    (ρ:=fun x : Space ι => weight V x/Z)
    ((smooth_weight hV).div_const Z).continuous.measurable
    (fun x : Space ι => (div_pos (Real.exp_pos _) hZ).le) (f:=q)
  intro x
  dsimp [weight]
  rw [hVe]
theorem centered_even_mem_closure {φ V : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hVe : ∀ x, V (-x)=V x)
    (hpos : ∀ z, (hess φ z).PosDef) {c Z Λ m : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (targetMeasure volume V Z)] [Measure.IsOpenPosMeasure (targetMeasure volume V Z)]
    (hVlower : ∀ x, m ≤ V x)
    (hΛ : 0 ≤ Λ) (hupper : ∀ z, (Λ • (1 : Matrix ι ι ℝ)-hess φ z).PosSemidef)
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmap : Measure.map (grad φ) (sourceMeasure volume φ) = targetMeasure volume V Z)
    {F : Space ι → ℝ} (hF : MemLp F 2 (targetMeasure volume V Z))
    (hFe : ∀ x, F (-x)=F x) (hFc : (∫ x, F x ∂targetMeasure volume V Z)=0) :
    hF.toLp F ∈ closure ((RealSmoothOperator.squareRange (E:=Space ι) (targetMeasure volume V Z)
      (MatrixOperator.principal (MomentOperator.tau Φ φ) (smooth_tau hφ Φ hInv)++
        MatrixOperator.drift)) : Set (Lp ℝ 2 (targetMeasure volume V Z))) := by
  refine EvenClosure.mem_closure_of_affine_orthogonal (ι:=ι) (targetMeasure volume V Z)
    (S := RealSmoothOperator.squareRange (E:=Space ι) (targetMeasure volume V Z)
      (MatrixOperator.principal (MomentOperator.tau Φ φ) (smooth_tau hφ Φ hInv)++
        MatrixOperator.drift (ι:=ι))) ?_ ?_ hF hFe hFc
  · exact target_integral_reflect hV hVe hZ
  · intro g hg
    apply weak_kernel_affine (ι:=ι) (φ:=φ) (V:=V) (Z:=Z) (Λ:=Λ) (c:=c) (m:=m) (g:=g) hφ hV hpos hZ hVlower hΛ hupper heq Φ hΦ hInv hmap (Lp.memLp g)
    intro f hf hc
    have hw := RealSmoothOperator.orthogonal_weak (E:=Space ι) (targetMeasure volume V Z)
      (MatrixOperator.principal (MomentOperator.tau Φ φ) (smooth_tau hφ Φ hInv)++
        MatrixOperator.drift) hg f hf hc
    rw [MatrixOperator.operator_actual,MatrixOperator.operator_actual] at hw
    simpa only [matrix_A_eq,mul_comm] using hw
end MomentKernel
namespace SteinExtension
open MeasureTheory Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem extend (μ : Measure E) {b : E → ℝ} {v : E → E}
    (hb : Continuous b) (hv : Continuous v) {Λ : ℝ}
    (hbound : ∀ x, ‖v x‖ ≤ Λ)
    (hstein : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, b x * f x ∂μ) = ∫ x, fderiv ℝ f x (v x) ∂μ)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hi : Integrable f μ)
    (hib : Integrable (fun x => b x*f x) μ)
    (hid : Integrable (fun x => fderiv ℝ f x (v x)) μ) :
    (∫ x, b x*f x ∂μ) = ∫ x, fderiv ℝ f x (v x) ∂μ := by
  let η := SmoothCutoff.seq (E:=E)
  have hη (k : ℕ) := SmoothCutoff.seq_smooth (E:=E) k
  have hηc (k : ℕ) := SmoothCutoff.seq_compact (E:=E) k
  have hηnorm (k : ℕ) (x : E) : ‖η k x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (SmoothCutoff.seq_nonneg k x)]
    exact SmoothCutoff.seq_le_one k x
  obtain ⟨C,hC,hCbound⟩ := SmoothCutoff.seq_derivative_bounds (E:=E)
  have he (k : ℕ) (x : E) :
      fderiv ℝ (fun y => η k y*f y) x (v x) =
        η k x * fderiv ℝ f x (v x) + f x * fderiv ℝ (η k) x (v x) := by
    rw [fderiv_fun_mul ((hη k).differentiable (by simp) x) (hf.differentiable (by simp) x)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hleft : Tendsto (fun k => ∫ x, b x*(η k x*f x) ∂μ) atTop
      (𝓝 (∫ x, b x*f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖b x*f x‖)
      (fun k => (hb.mul ((hη k).continuous.mul hf.continuous)).aestronglyMeasurable)
      hib.norm
    · intro k
      exact Filter.Eventually.of_forall (fun x => by
        change ‖b x*(η k x*f x)‖ ≤ ‖b x*f x‖
        rw [show b x*(η k x*f x) = η k x*(b x*f x) by ring, norm_mul]
        exact (mul_le_mul_of_nonneg_right (hηnorm k x) (norm_nonneg _)).trans_eq (one_mul _))
    · exact Filter.Eventually.of_forall (fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [SmoothCutoff.seq_eventually x] with k hk
        change b x*f x = b x*(η k x*f x)
        rw [show η k x = 1 from hk.1, one_mul])
  have hright : Tendsto (fun k => ∫ x, fderiv ℝ (fun y => η k y*f y) x (v x) ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ f x (v x) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => ‖fderiv ℝ f x (v x)‖ + (C*Λ)*‖f x‖)
    · intro k
      exact (((((hη k).mul hf).fderiv_right (m:=∞) (by simp)).continuous).clm_apply hv).aestronglyMeasurable
    · exact hid.norm.add (hi.norm.const_mul _)
    · intro k
      exact Filter.Eventually.of_forall (fun x => by
        rw [he]
        calc
          _ ≤ ‖η k x * fderiv ℝ f x (v x)‖ + ‖f x * fderiv ℝ (η k) x (v x)‖ := norm_add_le _ _
          _ ≤ ‖fderiv ℝ f x (v x)‖ + (C*Λ)*‖f x‖ := by
            simp only [norm_mul]
            apply add_le_add
            · exact (mul_le_mul_of_nonneg_right (hηnorm k x) (norm_nonneg _)).trans_eq (one_mul _)
            · have hvd : ‖fderiv ℝ (η k) x (v x)‖ ≤ C*Λ :=
                ((fderiv ℝ (η k) x).le_opNorm _).trans
                  (mul_le_mul (hCbound k x).1 (hbound x) (norm_nonneg _) hC.le)
              simpa only [mul_comm (C*Λ)] using mul_le_mul_of_nonneg_left hvd (norm_nonneg (f x)))
    · exact Filter.Eventually.of_forall (fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [SmoothCutoff.seq_eventually x] with k hk
        rw [he]
        simp only [η, hk.1, hk.2.1, _root_.zero_apply, mul_zero, add_zero, one_mul])
  have hid' (k : ℕ) := hstein (fun y => η k y*f y) ((hη k).mul hf) (hηc k).mul_right
  exact tendsto_nhds_unique hleft (hright.congr (fun k => (hid' k).symm))
end SteinExtension
end
open Matrix
open scoped BigOperators Kronecker
noncomputable section
namespace MetricTensor
variable {ι : Type*} [Fintype ι]
public abbrev Idx (ι : Type*) := ι × ι × ι
public abbrev Tensor (ι : Type*) := Idx ι → ℝ
public def kernel (T : Matrix ι ι ℝ) : Matrix (Idx ι) (Idx ι) ℝ := T ⊗ₖ (T ⊗ₖ T)
public def pair (T : Matrix ι ι ℝ) (A B : Tensor ι) : ℝ := A ⬝ᵥ (kernel T *ᵥ B)
public def sq (T : Matrix ι ι ℝ) (A : Tensor ι) : ℝ := pair T A A
public def sw : Idx ι ≃ Idx ι where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv := by rintro ⟨i,j,k⟩; rfl
  right_inv := by rintro ⟨i,j,k⟩; rfl
public def cy : Idx ι ≃ Idx ι where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv := by rintro ⟨i,j,k⟩; rfl
  right_inv := by rintro ⟨i,j,k⟩; rfl
public def swap (A : Tensor ι) : Tensor ι := A ∘ sw
public def cycle (A : Tensor ι) : Tensor ι := A ∘ cy
public def sym (A : Tensor ι) : Tensor ι := (1/3 : ℝ) • (A + swap A + cycle A)
lemma pair_expand (T : Matrix ι ι ℝ) (A B : Tensor ι) :
    pair T A B = ∑ p, ∑ q, kernel T p q * A p * B q := by
  simp only [pair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 1
  ext p
  apply Finset.sum_congr rfl
  intro q _
  ring
omit [Fintype ι] in
lemma kernel_symm {T : Matrix ι ι ℝ} (hT : Tᵀ = T) : (kernel T)ᵀ = kernel T := by
  ext ⟨i,j,k⟩ ⟨a,b,c⟩
  have hs (a b : ι) : T a b = T b a := congrArg (fun M : Matrix ι ι ℝ => M b a) hT
  simp only [kernel, Matrix.transpose_apply, Matrix.kronecker_apply]
  rw [hs a i, hs b j, hs c k]
lemma pair_comm {T : Matrix ι ι ℝ} (hT : Tᵀ = T) (A B : Tensor ι) :
    pair T A B = pair T B A := by
  rw [pair_expand, pair_expand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have hs := congrArg (fun M : Matrix (Idx ι) (Idx ι) ℝ => M p q) (kernel_symm hT)
  change kernel T q p = kernel T p q at hs
  rw [hs]
  ring
lemma sq_nonneg {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (A : Tensor ι) : 0 ≤ sq T A := by
  have hp : (kernel T).PosSemidef := hT.kronecker (hT.kronecker hT)
  simpa only [sq, pair, star_trivial] using hp.dotProduct_mulVec_nonneg A
lemma pair_comp (T : Matrix ι ι ℝ) (e : Idx ι ≃ Idx ι)
    (he : ∀ p q, kernel T (e p) (e q) = kernel T p q) (A B : Tensor ι) :
    pair T (A ∘ e) (B ∘ e) = pair T A B := by
  simp only [pair_expand, Function.comp_apply]
  apply Fintype.sum_equiv e
  intro p
  apply Fintype.sum_equiv e
  intro q
  rw [he]
lemma pair_swap (T : Matrix ι ι ℝ) (A B : Tensor ι) :
    pair T (swap A) (swap B) = pair T A B := by
  apply pair_comp
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩
  simp only [sw, Equiv.coe_fn_mk, kernel, Matrix.kronecker_apply]
  ring
lemma pair_cycle (T : Matrix ι ι ℝ) (A B : Tensor ι) :
    pair T (cycle A) (cycle B) = pair T A B := by
  apply pair_comp
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩
  simp only [cy, Equiv.coe_fn_mk, kernel, Matrix.kronecker_apply]
  ring
lemma pair_add_left (T : Matrix ι ι ℝ) (A B C : Tensor ι) :
    pair T (A+B) C = pair T A C + pair T B C := by
  exact add_dotProduct _ _ _
lemma pair_add_right (T : Matrix ι ι ℝ) (A B C : Tensor ι) :
    pair T A (B+C) = pair T A B + pair T A C := by
  simp only [pair, Matrix.mulVec_add, dotProduct_add]
lemma pair_smul_left (T : Matrix ι ι ℝ) (r : ℝ) (A B : Tensor ι) :
    pair T (r • A) B = r * pair T A B := by
  simp only [pair, smul_dotProduct, smul_eq_mul]
lemma pair_smul_right (T : Matrix ι ι ℝ) (r : ℝ) (A B : Tensor ι) :
    pair T A (r • B) = r * pair T A B := by
  simp only [pair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
lemma sq_add {T : Matrix ι ι ℝ} (hT : Tᵀ = T) (A B : Tensor ι) :
    sq T (A+B) = sq T A + 2*pair T A B + sq T B := by
  unfold sq
  rw [pair_add_left, pair_add_right, pair_add_right, pair_comm hT B A]
  ring
lemma sq_sub {T : Matrix ι ι ℝ} (hT : Tᵀ = T) (A B : Tensor ι) :
    sq T (A-B) = sq T A - 2*pair T A B + sq T B := by
  have he : A-B = A + (-1 : ℝ) • B := by ext p; simp [sub_eq_add_neg]
  rw [he, sq_add hT, pair_smul_right]
  unfold sq
  rw [pair_smul_left, pair_smul_right]
  ring
lemma sq_smul (T : Matrix ι ι ℝ) (r : ℝ) (A : Tensor ι) :
    sq T (r • A) = r^2 * sq T A := by
  unfold sq
  rw [pair_smul_left, pair_smul_right]
  ring
omit [Fintype ι] in
lemma cycle_swap_of_last (A : Tensor ι) (hA : ∀ i j k, A (i,j,k) = A (i,k,j)) :
    cycle (swap A) = A := by
  ext ⟨i,j,k⟩
  exact hA i k j
omit [Fintype ι] in
lemma swap_cycle_of_last (A : Tensor ι) (hA : ∀ i j k, A (i,j,k) = A (i,k,j)) :
    swap (cycle A) = cycle A := by
  ext ⟨i,j,k⟩
  exact hA k j i
lemma pair_cyc_eq {T : Matrix ι ι ℝ} (hT : Tᵀ = T) (A : Tensor ι)
    (hA : ∀ i j k, A (i,j,k) = A (i,k,j)) :
    pair T A (cycle A) = pair T A (swap A) := by
  rw [← pair_cycle T A (swap A), cycle_swap_of_last A hA, pair_comm hT]
lemma pair_swap_cyc {T : Matrix ι ι ℝ} (hT : Tᵀ = T) (A : Tensor ι)
    (hA : ∀ i j k, A (i,j,k) = A (i,k,j)) :
    pair T (swap A) (cycle A) = pair T A (swap A) := by
  rw [← swap_cycle_of_last A hA, pair_swap, pair_cyc_eq hT A hA]
lemma sq_sym {T : Matrix ι ι ℝ} (hT : Tᵀ = T) (A : Tensor ι)
    (hA : ∀ i j k, A (i,j,k) = A (i,k,j)) :
    sq T (sym A) = (sq T A + 2*pair T A (swap A))/3 := by
  rw [sym, sq_smul, sq_add hT, sq_add hT, pair_add_left,
    pair_cyc_eq hT A hA, pair_swap_cyc hT A hA]
  have hs : sq T (swap A) = sq T A := pair_swap T A A
  have hc : sq T (cycle A) = sq T A := pair_cycle T A A
  rw [hs, hc]
  ring
lemma pair_sym {T : Matrix ι ι ℝ} (S A : Tensor ι)
    (hS₁ : swap S = S) (hS₂ : cycle S = S) :
    pair T S (sym A) = pair T S A := by
  have hs : pair T S (swap A) = pair T S A := by
    rw [← hS₁, pair_swap, hS₁]
  have hc : pair T S (cycle A) = pair T S A := by
    rw [← hS₂, pair_cycle, hS₂]
  rw [sym, pair_smul_right, pair_add_right, pair_add_right, hs, hc]
  ring
theorem tensor_squares {T : Matrix ι ι ℝ} (hT : Tᵀ = T) (S J : Tensor ι)
    (hS₁ : swap S = S) (hS₂ : cycle S = S)
    (hJ : ∀ i j k, J (i,j,k) = J (i,k,j)) :
    2*sq T S + 4*pair T S J + sq T J + pair T J (swap J) =
      2*sq T (S + sym J) + (1/6 : ℝ)*sq T (J - swap J) := by
  rw [sq_add hT, pair_sym S J hS₁ hS₂, sq_sym hT J hJ, sq_sub hT]
  have hs : sq T (swap J) = sq T J := pair_swap T J J
  rw [hs]
  ring
theorem remainder_nonneg {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (S J : Tensor ι)
    (hS₁ : swap S = S) (hS₂ : cycle S = S)
    (hJ : ∀ i j k, J (i,j,k) = J (i,k,j)) :
    0 ≤ 2*sq T S + 4*pair T S J + sq T J + pair T J (swap J) := by
  have hs : Tᵀ = T := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.isHermitian.eq
  rw [tensor_squares hs S J hS₁ hS₂ hJ]
  positivity [sq_nonneg hT (S + sym J), sq_nonneg hT (J - swap J)]
public def act (A B C : Matrix ι ι ℝ) (X : Tensor ι) : Tensor ι :=
  (A ⊗ₖ (B ⊗ₖ C)) *ᵥ X
lemma act_apply (A B C : Matrix ι ι ℝ) (X : Tensor ι) (i j k : ι) :
    act A B C X (i,j,k) = ∑ a, ∑ b, ∑ c, A i a * B j b * C k c * X (a,b,c) := by
  simp only [act, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring
lemma act_comp (A B C D E F : Matrix ι ι ℝ) (X : Tensor ι) :
    act A B C (act D E F X) = act (A*D) (B*E) (C*F) X := by
  unfold act
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
lemma act_dot (A B C : Matrix ι ι ℝ) (X Y : Tensor ι) :
    act A B C X ⬝ᵥ Y = X ⬝ᵥ act Aᵀ Bᵀ Cᵀ Y := by
  change ((A ⊗ₖ (B ⊗ₖ C)) *ᵥ X) ⬝ᵥ Y = _
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
    ← Matrix.mulVec_transpose]
  congr 2
lemma pair_act (T A B C D E F : Matrix ι ι ℝ) (X Y : Tensor ι) :
    pair T (act A B C X) (act D E F Y) =
      X ⬝ᵥ act (Aᵀ*T*D) (Bᵀ*T*E) (Cᵀ*T*F) Y := by
  change act A B C X ⬝ᵥ act T T T (act D E F Y) = _
  rw [act_dot, act_comp, act_comp]
lemma swap_act (A B C : Matrix ι ι ℝ) (X : Tensor ι) :
    swap (act A B C X) = act B A C (swap X) := by
  ext ⟨i,j,k⟩
  change act A B C X (j,i,k) = _
  rw [act_apply, act_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  change A j a * B i b * C k c * X (a,b,c) = B i b * A j a * C k c * X (a,b,c)
  ring
lemma act_last_symm (A B : Matrix ι ι ℝ) (X : Tensor ι)
    (hX : ∀ i j k, X (i,j,k) = X (i,k,j)) (i j k : ι) :
    act A B B X (i,j,k) = act A B B X (i,k,j) := by
  rw [act_apply, act_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [hX a c b]
  ring
lemma cycle_act (A B C : Matrix ι ι ℝ) (X : Tensor ι) :
    cycle (act A B C X) = act B C A (cycle X) := by
  ext ⟨i,j,k⟩
  change act A B C X (k,i,j) = _
  rw [act_apply, act_apply]
  have hr (f : ι → ι → ι → ℝ) :
      (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
  rw [hr]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  change A k a * B i b * C j c * X (a,b,c) = B i b * C j c * A k a * X (a,b,c)
  ring
lemma dot_swap (X Y : Tensor ι) : swap X ⬝ᵥ swap Y = X ⬝ᵥ Y :=
  comp_equiv_dotProduct_comp_equiv X Y sw
lemma dot_cycle (X Y : Tensor ι) : cycle X ⬝ᵥ cycle Y = X ⬝ᵥ Y :=
  comp_equiv_dotProduct_comp_equiv X Y cy
variable [DecidableEq ι]
lemma pair_J (T M h : Matrix ι ι ℝ) (hTM : T*M = 1) (S C : Tensor ι) :
    pair T S (act h M M C) = S ⬝ᵥ act (T*h) 1 1 C := by
  change S ⬝ᵥ act T T T (act h M M C) = _
  rw [act_comp, hTM]
lemma sq_J (T M h : Matrix ι ι ℝ) (hM : Mᵀ=M) (hh : hᵀ=h)
    (hMT : M*T=1) (C : Tensor ι) :
    sq T (act h M M C) = C ⬝ᵥ act (h*T*h) M M C := by
  unfold sq
  rw [pair_act, hh, hM, hMT, Matrix.one_mul]
lemma pair_J_swap (T M h : Matrix ι ι ℝ) (hM : Mᵀ=M) (hh : hᵀ=h)
    (hMT : M*T=1) (hTM : T*M=1) (C : Tensor ι) (hC : swap C=C) :
    pair T (act h M M C) (swap (act h M M C)) = C ⬝ᵥ act h h M C := by
  rw [swap_act, hC, pair_act, hh, hM, hMT, Matrix.one_mul,
    Matrix.mul_assoc h T M, hTM, Matrix.mul_one, Matrix.one_mul]
lemma act_one_one (A : Matrix ι ι ℝ) (X : Tensor ι) (i j k : ι) :
    act A 1 1 X (i,j,k) = ∑ a, A i a * X (a,j,k) := by
  simp [act_apply, Matrix.one_apply, mul_ite, ite_mul]
lemma dot_slot₂ (A : Matrix ι ι ℝ) (S C : Tensor ι) (hS : swap S=S) (hC : swap C=C) :
    S ⬝ᵥ act 1 A 1 C = S ⬝ᵥ act A 1 1 C := by
  rw [← dot_swap, hS, swap_act, hC]
lemma dot_slot₃ (A : Matrix ι ι ℝ) (S C : Tensor ι) (hS : cycle S=S) (hC : cycle C=C) :
    S ⬝ᵥ act 1 1 A C = S ⬝ᵥ act A 1 1 C := by
  rw [← dot_cycle, hS, cycle_act, hC, ← dot_cycle, hS, cycle_act, hC]
lemma invariant_cross (T M h : Matrix ι ι ℝ) (hT : Tᵀ=T) (hTM : T*M=1)
    (S C : Tensor ι) (hS : cycle S=S) (hC : cycle C=C) :
    (act 1 1 T S) ⬝ᵥ (act 1 1 h C + act T T 1 S) =
      sq T S + pair T S (act h M M C) := by
  rw [dotProduct_add, act_dot, act_dot, act_comp, act_comp]
  simp only [Matrix.transpose_one, hT, Matrix.one_mul, Matrix.mul_one]
  rw [dot_slot₃ (T*h) S C hS hC, pair_J T M h hTM]
  change _ + sq T S = _
  ring
lemma invariant_derivative (T M h : Matrix ι ι ℝ) (hT : Tᵀ=T)
    (hM : Mᵀ=M) (hh : hᵀ=h) (hTM : T*M=1) (hMT : M*T=1)
    (S C : Tensor ι) (hS : swap S=S) (hC : swap C=C) :
    (act 1 (h*T) T S + act (h*T) 1 T S + act h h 1 C) ⬝ᵥ act 1 1 M C =
      2*pair T S (act h M M C) + pair T (act h M M C) (swap (act h M M C)) := by
  rw [add_dotProduct, add_dotProduct, act_dot, act_dot, act_dot,
    act_comp, act_comp, act_comp]
  simp only [Matrix.transpose_one, Matrix.transpose_mul, hT, hh,
    Matrix.one_mul, Matrix.mul_one, hTM]
  rw [dot_slot₂ (T*h) S C hS hC, pair_J T M h hTM, pair_J_swap T M h hM hh hMT hTM C hC]
  ring
theorem invariant_remainder_nonneg (T M h : Matrix ι ι ℝ) (hT : T.PosSemidef)
    (hM : Mᵀ=M) (hh : hᵀ=h) (hTM : T*M=1) (hMT : M*T=1)
    (S C : Tensor ι) (hS₁ : swap S=S) (hS₂ : cycle S=S)
    (hC₁ : swap C=C) (hC₂ : cycle C=C)
    (hC₃ : ∀ i j k, C (i,j,k)=C (i,k,j)) :
    0 ≤ 2*((act 1 1 T S) ⬝ᵥ (act 1 1 h C + act T T 1 S)) +
      (act 1 (h*T) T S + act (h*T) 1 T S + act h h 1 C) ⬝ᵥ act 1 1 M C +
      C ⬝ᵥ act (h*T*h) M M C := by
  have ht : Tᵀ=T := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.isHermitian.eq
  rw [invariant_cross T M h ht hTM S C hS₂ hC₂,
    invariant_derivative T M h ht hM hh hTM hMT S C hS₁ hC₁,
    ← sq_J T M h hM hh hMT C]
  have hn := remainder_nonneg hT S (act h M M C) hS₁ hS₂ (act_last_symm h M C hC₃)
  linarith
end MetricTensor
namespace TensorEstimate
open WeightedCalculus MomentCoordinates MomentDifferential MomentEquation Matrix MetricTensor
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def cube (f : Space ι → ℝ) (z : Space ι) : Tensor ι :=
  fun p => C f p.2.2 z p.1 p.2.1
public def pulledH (φ f : Space ι → ℝ) : Space ι → Matrix ι ι ℝ := hess f ∘ grad φ
public def Q (φ f : Space ι → ℝ) (z : Space ι) : Matrix ι ι ℝ :=
  pulledH φ f z * hess φ z * pulledH φ f z
lemma cube_swap {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (z : Space ι) :
    swap (cube f z) = cube f z := by
  ext ⟨i,j,k⟩
  exact C_symm_last hf k z j i
lemma cube_cycle {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (z : Space ι) :
    cycle (cube f z) = cube f z := by
  ext ⟨i,j,k⟩
  change C f j z k i = C f k z i j
  rw [C_symm_first hf j z k i, C_symm_last hf k z j i]
lemma cube_last {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (z : Space ι) (i j k : ι) :
    cube f z (i,j,k) = cube f z (i,k,j) := by
  change C f k z i j = C f j z i k
  rw [C_symm_last hf k z i j, C_symm_first hf k z j i, C_symm_last hf j z k i]
lemma act₃_apply (A : Matrix ι ι ℝ) (X : Tensor ι) (i j k : ι) :
    act 1 1 A X (i,j,k) = ∑ c, A k c * X (i,j,c) := by
  simp [act_apply, Matrix.one_apply, mul_ite, ite_mul]
lemma act₁₃_apply (A B : Matrix ι ι ℝ) (X : Tensor ι) (i j k : ι) :
    act A 1 B X (i,j,k) = ∑ a, ∑ c, A i a * B k c * X (a,j,c) := by
  simp [act_apply, Matrix.one_apply, mul_ite, ite_mul]
lemma act₁₂_apply (A B : Matrix ι ι ℝ) (X : Tensor ι) (i j k : ι) :
    act A B 1 X (i,j,k) = ∑ a, ∑ b, A i a * B j b * X (a,b,k) := by
  simp [act_apply, Matrix.one_apply, mul_ite, ite_mul]
lemma act₂₃_apply (A B : Matrix ι ι ℝ) (X : Tensor ι) (i j k : ι) :
    act 1 A B X (i,j,k) = ∑ b, ∑ c, A j b * B k c * X (i,b,c) := by
  simp [act_apply, Matrix.one_apply, ite_mul]
lemma smooth_pulledH {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (i j : ι) :
    ContDiff ℝ ∞ (fun z => pulledH φ f z i j) :=
  (smooth_hess hf i j).comp (smooth_grad hφ)
lemma derivative_h {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (z : Space ι) :
    (fun p : Idx ι => pd p.2.2 (fun y => pulledH φ f y p.1 p.2.1) z) =
      act 1 1 (hess φ z) (cube f (grad φ z)) := by
  ext ⟨i,j,k⟩
  change pd k ((fun x => hess f x i j) ∘ grad φ) z = _
  rw [pd_comp_grad (smooth_hess hf i j) hφ k, act₃_apply]
  rfl
lemma derivative_P_swap {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (z : Space ι) :
    (fun p : Idx ι => pd p.2.1 (P φ f p.1 p.2.2) z) =
      act 1 1 (pulledH φ f z) (cube φ z) +
      act (hess φ z) (hess φ z) 1 (cube f (grad φ z)) := by
  ext ⟨a,l,k⟩
  change pd l (fun y => ∑ i, hess φ y a i * pulledH φ f y i k) z = _
  rw [pd_sum _ (fun i => (smooth_hess hφ a i).mul (smooth_pulledH hφ hf i k))]
  have hd (i : ι) := congrFun (pd_mul (smooth_hess hφ a i) (smooth_pulledH hφ hf i k) l) z
  simp_rw [hd]
  rw [Finset.sum_add_distrib]
  change _ = act 1 1 (pulledH φ f z) (cube φ z) (a,l,k) +
    act (hess φ z) (hess φ z) 1 (cube f (grad φ z)) (a,l,k)
  rw [act₃_apply, act₁₂_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change C φ l z a i * hess f (grad φ z) i k =
      hess f (grad φ z) k i * C φ i z a l
    rw [hess_symm hf _ i k, C_symm_last hφ l z a i,
      C_symm_first hφ l z i a, C_symm_last hφ i z l a]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    change hess φ z a i * pd l ((fun x => hess f x i k) ∘ grad φ) z = _
    rw [pd_comp_grad (smooth_hess hf i k) hφ l, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change hess φ z a i * (hess φ z l b * C f b (grad φ z) i k) =
      hess φ z a i * hess φ z l b * C f k (grad φ z) i b
    rw [C_symm_last hf b _ i k, C_symm_first hf b _ k i, C_symm_last hf k _ b i]
    ring
lemma smooth_Q {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (i j : ι) : ContDiff ℝ ∞ (fun z => Q φ f z i j) :=
  smooth_matrix_product (smooth_matrix_product (smooth_pulledH hφ hf) (smooth_hess hφ))
    (smooth_pulledH hφ hf) i j
lemma derivative_Q {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (z : Space ι) :
    (fun p : Idx ι => pd p.2.2 (fun y => Q φ f y p.1 p.2.1) z) =
      act 1 (pulledH φ f z * hess φ z) (hess φ z) (cube f (grad φ z)) +
      act (pulledH φ f z * hess φ z) 1 (hess φ z) (cube f (grad φ z)) +
      act (pulledH φ f z) (pulledH φ f z) 1 (cube φ z) := by
  ext ⟨i,j,d⟩
  have hd := md_mul
    (smooth_matrix_product (smooth_pulledH hφ hf) (smooth_hess hφ))
    (smooth_pulledH hφ hf) (basis d) z
  rw [md_mul (smooth_pulledH hφ hf) (smooth_hess hφ), Matrix.add_mul] at hd
  have hde (a b : ι) : md (basis d) (pulledH φ f) z a b =
      ∑ c, hess φ z d c * cube f (grad φ z) (a,b,c) := by
    have he := congrFun (derivative_h hφ hf z) (a,b,d)
    simpa only [act₃_apply, pd, D, md] using he
  have hc : md (basis d) (hess φ) z = C φ d z := rfl
  change md (basis d) (fun y => pulledH φ f y * hess φ y * pulledH φ f y) z i j = _
  rw [hd, Matrix.add_apply, Matrix.add_apply, hc]
  change _ = act 1 (pulledH φ f z * hess φ z) (hess φ z) (cube f (grad φ z)) (i,j,d) +
    act (pulledH φ f z * hess φ z) 1 (hess φ z) (cube f (grad φ z)) (i,j,d) +
    act (pulledH φ f z) (pulledH φ f z) 1 (cube φ z) (i,j,d)
  have he₁ : (md (basis d) (pulledH φ f) z * hess φ z * pulledH φ f z) i j =
      act 1 (pulledH φ f z * hess φ z) (hess φ z) (cube f (grad φ z)) (i,j,d) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, act₂₃_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [hde, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    have ht : (hess φ z * pulledH φ f z)ᵀ = pulledH φ f z * hess φ z := by
      rw [Matrix.transpose_mul, MomentCoordinates.hess_transpose hφ]
      change (hess f (grad φ z))ᵀ * hess φ z = _
      rw [MomentCoordinates.hess_transpose hf]
      rfl
    have he := congrArg (fun A : Matrix ι ι ℝ => A j a) ht
    change (hess φ z * pulledH φ f z) a j = (pulledH φ f z * hess φ z) j a at he
    rw [he]
    ring
  have he₂ : (pulledH φ f z * hess φ z * md (basis d) (pulledH φ f) z) i j =
      act (pulledH φ f z * hess φ z) 1 (hess φ z) (cube f (grad φ z)) (i,j,d) := by
    rw [Matrix.mul_apply, act₁₃_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [hde, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have he₃ : (pulledH φ f z * C φ d z * pulledH φ f z) i j =
      act (pulledH φ f z) (pulledH φ f z) 1 (cube φ z) (i,j,d) := by
    simp only [Matrix.mul_apply, Finset.sum_mul, act₁₂_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change hess f (grad φ z) i a * C φ d z a b * hess f (grad φ z) b j =
      hess f (grad φ z) i a * hess f (grad φ z) j b * C φ d z a b
    rw [hess_symm hf _ b j]
    ring
  rw [he₁, he₂, he₃]
  ring
public def slice (X : Tensor ι) (i : ι) : Matrix ι ι ℝ := fun a b => X (i,a,b)
omit [DecidableEq ι] in
lemma cubic_trace (Q M : Matrix ι ι ℝ) (hM : Mᵀ=M) (X : Tensor ι)
    (hX : ∀ i j k, X (i,j,k)=X (i,k,j)) :
    (∑ i, ∑ j, Q i j * (M * slice X i * M * slice X j).trace) =
      X ⬝ᵥ act Q M M X := by
  let e : (ι × ι × ι × ι × ι × ι) ≃ (ι × ι × ι × ι × ι × ι) :=
    { toFun := fun (i,j,k,b,l,a) => (i,a,l,j,k,b)
      invFun := fun (i,a,l,j,k,b) => (i,j,k,b,l,a)
      left_inv := by rintro ⟨i,j,k,b,l,a⟩; rfl
      right_inv := by rintro ⟨i,a,l,j,k,b⟩; rfl }
  have hs (a b : ι) : M a b = M b a := congrArg (fun N : Matrix ι ι ℝ => N b a) hM
  calc
    _ = ∑ p : ι × ι × ι × ι × ι × ι,
        (fun (i,j,k,b,l,a) => Q i j * (M k a * X (i,a,l) * M l b * X (j,b,k))) p := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul,
        Finset.mul_sum, Fintype.sum_prod_type, slice]
    _ = ∑ p : ι × ι × ι × ι × ι × ι,
        (fun (i,a,l,j,k,b) => X (i,a,l) * (Q i j * M a k * M l b * X (j,k,b))) p := by
      apply Fintype.sum_equiv e
      rintro ⟨i,j,k,b,l,a⟩
      dsimp [e]
      rw [hs k a, hX j b k]
      ring
    _ = _ := by
      simp only [dotProduct, Fintype.sum_prod_type, act_apply, Finset.mul_sum]
lemma cube_eq_C {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Space ι) (i j k : ι) :
    cube φ z (i,j,k) = C φ i z j k := by
  change C φ k z i j = C φ i z j k
  rw [C_symm_first hφ k z i j, C_symm_last hφ i z k j]
public def cross (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ∑ a, ∑ l, ∑ k, pd k (fun y => pulledH φ f y a l) z * pd l (P φ f a k) z
public def qder (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ∑ i, ∑ j, ∑ d, pd d (fun y => Q φ f y i j) z *
    ∑ k, (hess φ z)⁻¹ d k * C φ i z j k
public def cubic (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ∑ i, ∑ j, Q φ f z i j * ((hess φ z)⁻¹ * C φ i z * (hess φ z)⁻¹ * C φ j z).trace
lemma cross_eq {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (z : Space ι) :
    cross φ f z = (act 1 1 (hess φ z) (cube f (grad φ z))) ⬝ᵥ
      (act 1 1 (pulledH φ f z) (cube φ z) +
        act (hess φ z) (hess φ z) 1 (cube f (grad φ z))) := by
  rw [← derivative_h hφ hf z, ← derivative_P_swap hφ hf z]
  simp only [dotProduct, Fintype.sum_prod_type, cross]
lemma qder_eq {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (z : Space ι) :
    qder φ f z =
      (act 1 (pulledH φ f z * hess φ z) (hess φ z) (cube f (grad φ z)) +
       act (pulledH φ f z * hess φ z) 1 (hess φ z) (cube f (grad φ z)) +
       act (pulledH φ f z) (pulledH φ f z) 1 (cube φ z)) ⬝ᵥ
       act 1 1 (hess φ z)⁻¹ (cube φ z) := by
  rw [← derivative_Q hφ hf z]
  simp only [qder, dotProduct, Fintype.sum_prod_type, act₃_apply, cube_eq_C hφ]
lemma cubic_eq {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Space ι) :
    cubic φ f z = cube φ z ⬝ᵥ act (Q φ f z) (hess φ z)⁻¹ (hess φ z)⁻¹ (cube φ z) := by
  rw [← cubic_trace (Q φ f z) _ (inverse_transpose hφ z) _ (cube_last hφ z)]
  have hs (i : ι) : slice (cube φ z) i = C φ i z := by
    ext j k
    exact cube_eq_C hφ z i j k
  change (∑ i, ∑ j, Q φ f z i j *
    ((hess φ z)⁻¹ * C φ i z * (hess φ z)⁻¹ * C φ j z).trace) = _
  simp_rw [hs]
theorem pointwise_remainder {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ z, (hess φ z).PosDef) (z : Space ι) :
    0 ≤ 2*cross φ f z + qder φ f z + cubic φ f z := by
  rw [cross_eq hφ hf z, qder_eq hφ hf z, cubic_eq hφ z]
  apply invariant_remainder_nonneg _ _ _ (hpos z).posSemidef
    (inverse_transpose hφ z) (MomentCoordinates.hess_transpose hf (grad φ z))
  · exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt (hpos z).det_pos))
  · exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt (hpos z).det_pos))
  · exact cube_swap hf _
  · exact cube_cycle hf _
  · exact cube_swap hφ _
  · exact cube_cycle hφ _
  · exact cube_last hφ _
end TensorEstimate
namespace MomentTrace
open Matrix
variable {ι : Type*} [Fintype ι]
lemma cyclic_four (A B C D : Matrix ι ι ℝ) :
    (A*B*C*D).trace = (D*A*B*C).trace := by
  rw [Matrix.trace_mul_comm (A*B*C) D]
  simp only [Matrix.mul_assoc]
lemma expansion (M B R h : Matrix ι ι ℝ) (hrel : M*B*M=h) :
    ((B+R)*M*((B+R)*M)).trace =
      (M*B*M*B).trace + 2*(h*R).trace + (M*R*M*R).trace := by
  have h₁ : (B*M*B*M).trace = (M*B*M*B).trace := cyclic_four _ _ _ _
  have h₂ : (B*M*R*M).trace = (h*R).trace := by
    rw [cyclic_four, hrel]
  have h₃ : (R*M*B*M).trace = (h*R).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc, hrel]
  have h₄ : (R*M*R*M).trace = (M*R*M*R).trace := cyclic_four _ _ _ _
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc]
  rw [h₁, h₂, h₃, h₄]
  ring
variable [DecidableEq ι]
lemma inverse_sandwich (T M h : Matrix ι ι ℝ) (hMT : M*T=1) (hTM : T*M=1) :
    M*(T*h*T)*M=h := by
  simp only [Matrix.mul_assoc, hTM, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hMT, Matrix.one_mul]
lemma coefficient_identity (T M h H : Matrix ι ι ℝ) (hMT : M*T=1) :
    (M*(T*h*T)*H*(T*h*T)).trace = ((h*T*h)*(T*H*T)).trace := by
  calc
    _ = (h*(T*H*T)*(h*T)).trace := by
      simp only [← Matrix.mul_assoc, hMT, Matrix.one_mul]
    _ = _ := Matrix.trace_mul_cycle h (T*H*T) (h*T)
lemma base_identity (T M h : Matrix ι ι ℝ) (hMT : M*T=1) (hTM : T*M=1) :
    (M*(T*h*T)*M*(T*h*T)).trace = ((h*T*h)*T).trace := by
  rw [inverse_sandwich T M h hMT hTM]
  simp only [Matrix.mul_assoc]
omit [DecidableEq ι] in
lemma trace_contract_symm (Q L : Matrix ι ι ℝ) (hL : Lᵀ=L) :
    (Q*L).trace = ∑ i, ∑ j, Q i j * L i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he := congrArg (fun A : Matrix ι ι ℝ => A i j) hL
  change L j i = L i j at he
  rw [he]
lemma H_expansion (T M h H : Matrix ι ι ℝ) (hT : Tᵀ=T) (hH : Hᵀ=H)
    (hMT : M*T=1) (hTM : T*M=1) :
    (M*(T*h*T)*H*(T*h*T)).trace = (M*(T*h*T)*M*(T*h*T)).trace +
      ∑ i, ∑ j, (h*T*h) i j * (T*H*T-T) i j := by
  have hL : (T*H*T-T)ᵀ = T*H*T-T := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, hT, hH, Matrix.mul_assoc]
  rw [coefficient_identity T M h H hMT, base_identity T M h hMT hTM,
    ← trace_contract_symm (h*T*h) _ hL, Matrix.mul_sub, Matrix.trace_sub]
  ring
end MomentTrace
namespace IntegratedTensor
open WeightedCalculus MomentCoordinates MomentDifferential MomentEquation TensorEstimate Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma compact_pulledH {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) (i j : ι) :
    HasCompactSupport (fun z => pulledH φ f z i j) := by
  change HasCompactSupport ((pd j (pd i f)) ∘ grad φ)
  rw [← hΦ]
  exact (compact_D (compact_D hfc (basis i)) (basis j)).comp_homeomorph Φ
omit [DecidableEq ι] in
lemma compact_matrix_mul_left {A B : Space ι → Matrix ι ι ℝ}
    (hA : ∀ i j, HasCompactSupport (fun z => A z i j)) (i j : ι) :
    HasCompactSupport (fun z => (A z * B z) i j) :=
  compact_sum _ (fun k => (hA i k).mul_right)
omit [DecidableEq ι] in
lemma compact_matrix_mul_right {A B : Space ι → Matrix ι ι ℝ}
    (hB : ∀ i j, HasCompactSupport (fun z => B z i j)) (i j : ι) :
    HasCompactSupport (fun z => (A z * B z) i j) :=
  compact_sum _ (fun k => (hB k j).mul_left)
omit [DecidableEq ι] in
lemma smooth_matrix_trace {A : Space ι → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) :
    ContDiff ℝ ∞ (fun z => (A z).trace) := smooth_sum _ (fun i => hA i i)
omit [DecidableEq ι] in
lemma compact_matrix_trace {A : Space ι → Matrix ι ι ℝ}
    (hA : ∀ i j, HasCompactSupport (fun z => A z i j)) :
    HasCompactSupport (fun z => (A z).trace) := compact_sum _ (fun i => hA i i)
lemma compact_Q {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) (i j : ι) :
    HasCompactSupport (fun z => Q φ f z i j) :=
  compact_matrix_mul_right (compact_pulledH hfc Φ hΦ) i j
lemma smooth_R {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (a l : ι) : ContDiff ℝ ∞ (R φ f a l) :=
  smooth_divergence hφ (fun k => smooth_pd (smooth_P hφ hf a k) l)
lemma compact_R {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) (a l : ι) :
    HasCompactSupport (R φ f a l) :=
  compact_divergence (fun k => compact_D (compact_P hφ hf hfc Φ hΦ a k) (basis l))
lemma smooth_cross {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (cross φ f) :=
  smooth_sum _ (fun a => smooth_sum _ (fun l => smooth_sum _ (fun k =>
    (smooth_pd (smooth_pulledH hφ hf a l) k).mul (smooth_pd (smooth_P hφ hf a k) l))))
lemma compact_cross {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    HasCompactSupport (cross φ f) :=
  compact_sum _ (fun a => compact_sum _ (fun l => compact_sum _ (fun k =>
    (compact_D (compact_P hφ hf hfc Φ hΦ a k) (basis l)).mul_left)))
public def rmat (φ f : Space ι → ℝ) (z : Space ι) : Matrix ι ι ℝ := fun a l => R φ f a l z
public def bmat (φ f : Space ι → ℝ) (z : Space ι) : Matrix ι ι ℝ :=
  hess φ z * pulledH φ f z * hess φ z
public def base (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ((hess φ z)⁻¹ * bmat φ f z * (hess φ z)⁻¹ * bmat φ f z).trace
public def rterm (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ((hess φ z)⁻¹ * rmat φ f z * (hess φ z)⁻¹ * rmat φ f z).trace
public def mixed (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  (pulledH φ f z * rmat φ f z).trace
lemma rmat_symm {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (z : Space ι) : (rmat φ f z)ᵀ = rmat φ f z := by
  ext a l
  exact R_symm hφ hf z l a
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
lemma mixed_integral {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    expectation μ φ (mixed φ f) = expectation μ φ (cross φ f) := by
  have he : mixed φ f = fun z => ∑ a, ∑ l, pulledH φ f z a l * R φ f a l z := by
    funext z
    exact MomentTrace.trace_contract_symm _ _ (rmat_symm hφ hf z)
  rw [he]
  rw [expectation_sum μ hφ _
    (fun a => (smooth_sum _ (fun l => (smooth_pulledH hφ hf a l).mul (smooth_R hφ hf a l))).continuous)
    (fun a => compact_sum _ (fun l => (compact_R hφ hf hfc Φ hΦ a l).mul_left))]
  change _ = expectation μ φ (fun z => ∑ a, ∑ l, ∑ k,
    pd k (fun y => pulledH φ f y a l) z * pd l (P φ f a k) z)
  rw [expectation_sum μ hφ _
    (fun a => (smooth_sum _ (fun l => smooth_sum _ (fun k =>
      (smooth_pd (smooth_pulledH hφ hf a l) k).mul (smooth_pd (smooth_P hφ hf a k) l)))).continuous)
    (fun a => compact_sum _ (fun l => compact_sum _ (fun k =>
      (compact_D (compact_P hφ hf hfc Φ hΦ a k) (basis l)).mul_left)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [expectation_sum μ hφ _
    (fun l => ((smooth_pulledH hφ hf a l).mul (smooth_R hφ hf a l)).continuous)
    (fun l => (compact_R hφ hf hfc Φ hΦ a l).mul_left)]
  rw [expectation_sum μ hφ _
    (fun l => (smooth_sum _ (fun k =>
      (smooth_pd (smooth_pulledH hφ hf a l) k).mul (smooth_pd (smooth_P hφ hf a k) l))).continuous)
    (fun l => compact_sum _ (fun k =>
      (compact_D (compact_P hφ hf hfc Φ hΦ a k) (basis l)).mul_left))]
  apply Finset.sum_congr rfl
  intro l _
  rw [expectation_sum μ hφ _
    (fun k => ((smooth_pd (smooth_pulledH hφ hf a l) k).mul (smooth_pd (smooth_P hφ hf a k) l)).continuous)
    (fun k => (compact_D (compact_P hφ hf hfc Φ hΦ a k) (basis l)).mul_left)]
  exact divergence_adjoint μ basis _ hφ (fun k => smooth_pd (smooth_P hφ hf a k) l)
    (smooth_pulledH hφ hf a l)
    (fun k => compact_D (compact_P hφ hf hfc Φ hΦ a k) (basis l))
omit [DecidableEq ι] in
theorem integration_by_parts_rightcompact {V f g : Space ι → ℝ} (hV : ContDiff ℝ ∞ V)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (v : Space ι) :
    expectation μ V (fun x => D v g x * f x) =
      expectation μ V (fun x => g x * adjoint V v f x) := by
  let fw : Space ι → ℝ := fun x => f x * weight V x
  have hfw : ContDiff ℝ ∞ fw := hf.mul (smooth_weight hV)
  have hi₁ : Integrable (fun x => D v fw x * g x) μ :=
    ((smooth_D hfw v).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hgc.mul_left
  have hi₂ : Integrable (fun x => fw x * D v g x) μ :=
    (hfw.continuous.mul (smooth_D hg v).continuous).integrable_of_hasCompactSupport
      (compact_D hgc v).mul_left
  have hi₃ : Integrable (fun x => fw x * g x) μ :=
    (hfw.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₃
    (fun x _ => hfw.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)
  calc
    _ = ∫ x, fw x * D v g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [expectation, fw]
      ring
    _ = -∫ x, D v fw x * g x ∂μ := hp
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [fw] at *
      rw [D_mul (hf.differentiable (by simp))
        ((smooth_weight hV).differentiable (by simp)), D_weight hV v]
      dsimp [adjoint]
      ring
public def L (φ : Space ι → ℝ) (i j d : ι) (z : Space ι) : ℝ :=
  ∑ k, (hess φ z)⁻¹ d k * C φ i z j k
lemma smooth_L {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hne : ∀ z, (hess φ z).det ≠ 0) (i j d : ι) : ContDiff ℝ ∞ (L φ i j d) :=
  smooth_sum _ (fun k => (smooth_inverse_entry (smooth_hess hφ) hne d k).mul (smooth_C hφ i j k))
lemma smooth_qder {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) :
    ContDiff ℝ ∞ (qder φ f) :=
  smooth_sum _ (fun i => smooth_sum _ (fun j => smooth_sum _ (fun d =>
    (smooth_pd (smooth_Q hφ hf i j) d).mul (smooth_L hφ hne i j d))))
lemma compact_qder {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    HasCompactSupport (qder φ f) :=
  compact_sum _ (fun i => compact_sum _ (fun j => compact_sum _ (fun d =>
    (compact_D (compact_Q hfc Φ hΦ i j) (basis d)).mul_right)))
lemma smooth_cubic {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) :
    ContDiff ℝ ∞ (cubic φ f) := by
  have hM := smooth_inverse_entry (smooth_hess hφ) hne
  exact smooth_sum _ (fun i => smooth_sum _ (fun j =>
    (smooth_Q hφ hf i j).mul (smooth_matrix_trace
      (smooth_matrix_product (smooth_matrix_product (smooth_matrix_product hM
        (smooth_C hφ i)) hM) (smooth_C hφ j)))))
lemma compact_cubic {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    HasCompactSupport (cubic φ f) :=
  compact_sum _ (fun i => compact_sum _ (fun j => (compact_Q hfc Φ hΦ i j).mul_right))
public def divterm (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ∑ i, ∑ j, Q φ f z i j * divergence φ basis (L φ i j) z
lemma smooth_divterm {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) :
    ContDiff ℝ ∞ (divterm φ f) :=
  smooth_sum _ (fun i => smooth_sum _ (fun j => (smooth_Q hφ hf i j).mul
    (smooth_divergence hφ (smooth_L hφ hne i j))))
lemma compact_divterm {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    HasCompactSupport (divterm φ f) :=
  compact_sum _ (fun i => compact_sum _ (fun j => (compact_Q hfc Φ hΦ i j).mul_right))
lemma divterm_integral {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    expectation μ φ (divterm φ f) = expectation μ φ (qder φ f) := by
  have he : divterm φ f = fun z => ∑ i, ∑ j, ∑ d,
      Q φ f z i j * adjoint φ (basis d) (L φ i j d) z := by
    funext z
    simp only [divterm, divergence, Finset.mul_sum]
  rw [he]
  change _ = expectation μ φ (fun z => ∑ i, ∑ j, ∑ d,
    pd d (fun y => Q φ f y i j) z * L φ i j d z)
  have hl (i j d : ι) : ContDiff ℝ ∞ (fun z =>
      Q φ f z i j * adjoint φ (basis d) (L φ i j d) z) :=
    (smooth_Q hφ hf i j).mul (smooth_adjoint hφ (smooth_L hφ hne i j d) (basis d))
  have hr (i j d : ι) : ContDiff ℝ ∞ (fun z =>
      pd d (fun y => Q φ f y i j) z * L φ i j d z) :=
    (smooth_pd (smooth_Q hφ hf i j) d).mul (smooth_L hφ hne i j d)
  rw [expectation_sum μ hφ _ (fun i => (smooth_sum _ (fun j => smooth_sum _ (hl i j))).continuous)
    (fun i => compact_sum _ (fun j => compact_sum _ (fun _ => (compact_Q hfc Φ hΦ i j).mul_right)))]
  rw [expectation_sum μ hφ _ (fun i => (smooth_sum _ (fun j => smooth_sum _ (hr i j))).continuous)
    (fun i => compact_sum _ (fun j => compact_sum _ (fun d =>
      (compact_D (compact_Q hfc Φ hΦ i j) (basis d)).mul_right)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [expectation_sum μ hφ _ (fun j => (smooth_sum _ (hl i j)).continuous)
    (fun j => compact_sum _ (fun _ => (compact_Q hfc Φ hΦ i j).mul_right))]
  rw [expectation_sum μ hφ _ (fun j => (smooth_sum _ (hr i j)).continuous)
    (fun j => compact_sum _ (fun d => (compact_D (compact_Q hfc Φ hΦ i j) (basis d)).mul_right))]
  apply Finset.sum_congr rfl
  intro j _
  rw [expectation_sum μ hφ _ (fun d => (hl i j d).continuous)
    (fun _ => (compact_Q hfc Φ hΦ i j).mul_right)]
  rw [expectation_sum μ hφ _ (fun d => (hr i j d).continuous)
    (fun d => (compact_D (compact_Q hfc Φ hΦ i j) (basis d)).mul_right)]
  apply Finset.sum_congr rfl
  intro d _
  exact (integration_by_parts_rightcompact μ hφ (smooth_L hφ hne i j d)
    (smooth_Q hφ hf i j) (compact_Q hfc Φ hΦ i j) (basis d)).symm
lemma smooth_bmat {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (i j : ι) : ContDiff ℝ ∞ (fun z => bmat φ f z i j) :=
  smooth_matrix_product (smooth_matrix_product (smooth_hess hφ) (smooth_pulledH hφ hf))
    (smooth_hess hφ) i j
lemma compact_bmat {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) (i j : ι) :
    HasCompactSupport (fun z => bmat φ f z i j) :=
  compact_matrix_mul_left (compact_matrix_mul_right (compact_pulledH hfc Φ hΦ)) i j
lemma smooth_base {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) : ContDiff ℝ ∞ (base φ f) := by
  have hM := smooth_inverse_entry (smooth_hess hφ) hne
  exact smooth_matrix_trace (smooth_matrix_product
    (smooth_matrix_product (smooth_matrix_product hM (smooth_bmat hφ hf)) hM) (smooth_bmat hφ hf))
lemma compact_base {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    HasCompactSupport (base φ f) :=
  compact_matrix_trace (compact_matrix_mul_right (compact_bmat hfc Φ hΦ))
lemma smooth_rterm {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) : ContDiff ℝ ∞ (rterm φ f) := by
  have hM := smooth_inverse_entry (smooth_hess hφ) hne
  exact smooth_matrix_trace (smooth_matrix_product
    (smooth_matrix_product (smooth_matrix_product hM (smooth_R hφ hf)) hM) (smooth_R hφ hf))
lemma compact_rterm {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    HasCompactSupport (rterm φ f) :=
  compact_matrix_trace (compact_matrix_mul_right (compact_R hφ hf hfc Φ hΦ))
lemma smooth_mixed {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (mixed φ f) :=
  smooth_matrix_trace (smooth_matrix_product (smooth_pulledH hφ hf) (smooth_R hφ hf))
lemma compact_mixed {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    HasCompactSupport (mixed φ f) :=
  compact_matrix_trace (compact_matrix_mul_left (compact_pulledH hfc Φ hΦ))
public def jacW (φ f : Space ι → ℝ) (z : Space ι) : Matrix ι ι ℝ :=
  fun a l => pd l (W φ f a) z
public def traceL (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  (jacW φ f z * (hess φ z)⁻¹ * (jacW φ f z * (hess φ z)⁻¹)).trace
public def traceH (φ V f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ((hess φ z)⁻¹ * bmat φ f z * hess V (grad φ z) * bmat φ f z).trace
lemma traceL_expansion {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) (z : Space ι) :
    traceL φ f z = base φ f z + 2*mixed φ f z + rterm φ f z := by
  have he : jacW φ f z = bmat φ f z + rmat φ f z := by
    ext a l
    change pd l (W φ f a) z = _
    rw [W_derivative hφ hf a l]
    rfl
  have hrel : (hess φ z)⁻¹ * bmat φ f z * (hess φ z)⁻¹ = pulledH φ f z :=
    MomentTrace.inverse_sandwich _ _ _
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hne z)))
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hne z)))
  unfold traceL
  rw [he, MomentTrace.expansion _ _ _ _ hrel]
  rfl
lemma traceH_expansion {φ V f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hne : ∀ z, (hess φ z).det ≠ 0) {c : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + c - φ z) (z : Space ι) :
    traceH φ V f z = base φ f z - divterm φ f z - cubic φ f z := by
  have ht (i j : ι) : (hess φ z * hess V (grad φ z) * hess φ z - hess φ z) i j =
      -divergence φ basis (L φ i j) z -
      ((hess φ z)⁻¹ * C φ i z * (hess φ z)⁻¹ * C φ j z).trace := by
    rw [twice_moment hφ hV hne heq]
    congr 1
    change (∑ d, (pd d (L φ i j d) z - pd d φ z * L φ i j d z)) =
      -(∑ d, (pd d φ z * L φ i j d z - pd d (L φ i j d) z))
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  unfold traceH bmat
  rw [MomentTrace.H_expansion _ _ _ _ (MomentCoordinates.hess_transpose hφ z)
    (MomentCoordinates.hess_transpose hV (grad φ z))
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hne z)))
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hne z)))]
  simp only [ht, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  change base φ f z + (-divterm φ f z - cubic φ f z) = _
  ring
lemma rterm_nonneg {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ z, (hess φ z).PosDef) (z : Space ι) :
    0 ≤ rterm φ f z :=
  MomentMatrix.trace_conjugate_nonneg (hpos z).inv.posSemidef (rmat_symm hφ hf z)
omit [DecidableEq ι] [Fintype ι] [Measure.IsAddHaarMeasure μ] in
lemma expectation_const_mul (V F : Space ι → ℝ) (a : ℝ) :
    expectation μ V (fun z => a*F z) = a * expectation μ V F := by
  simp only [expectation, mul_assoc, integral_const_mul]
omit [DecidableEq ι] in
lemma expectation_sub {V F G : Space ι → ℝ} (hV : ContDiff ℝ ∞ V)
    (hF : Continuous F) (hG : Continuous G) (hFc : HasCompactSupport F) (hGc : HasCompactSupport G) :
    expectation μ V (fun z => F z-G z) = expectation μ V F - expectation μ V G := by
  simp only [expectation, sub_mul]
  exact integral_sub (integrable_weighted μ hV hF hFc) (integrable_weighted μ hV hG hGc)
omit [DecidableEq ι] [Fintype ι] [Measure.IsAddHaarMeasure μ] in
lemma expectation_nonneg {V F : Space ι → ℝ} (hF : ∀ z, 0 ≤ F z) :
    0 ≤ expectation μ V F :=
  integral_nonneg (fun z => mul_nonneg (hF z) (le_of_lt (Real.exp_pos _)))
theorem tensor_estimate {φ V f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hpos : ∀ z, (hess φ z).PosDef) {c : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + c - φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    expectation μ φ (traceH φ V f) ≤ expectation μ φ (traceL φ f) := by
  have hne (z : Space ι) := ne_of_gt (hpos z).det_pos
  have sbase := (smooth_base hφ hf hne).continuous
  have cbase := compact_base hfc Φ hΦ
  have smixed := (smooth_mixed hφ hf).continuous
  have cmixed := compact_mixed hfc Φ hΦ
  have sr := (smooth_rterm hφ hf hne).continuous
  have cr := compact_rterm hφ hf hfc Φ hΦ
  have sd := (smooth_divterm hφ hf hne).continuous
  have cd := compact_divterm hfc Φ hΦ
  have sc := (smooth_cubic hφ hf hne).continuous
  have cc := compact_cubic hfc Φ hΦ
  have sx := (smooth_cross hφ hf).continuous
  have cx := compact_cross hφ hf hfc Φ hΦ
  have sq := (smooth_qder hφ hf hne).continuous
  have cq := compact_qder hfc Φ hΦ
  have hleft : expectation μ φ (traceL φ f) = expectation μ φ (base φ f) +
      2*expectation μ φ (cross φ f) + expectation μ φ (rterm φ f) := by
    have he : traceL φ f = fun z => base φ f z + 2*mixed φ f z + rterm φ f z :=
      funext (traceL_expansion hφ hf hne)
    rw [he, expectation_add μ hφ (f := fun z => base φ f z + 2*mixed φ f z) (g := rterm φ f) (sbase.add (continuous_const.mul smixed)) sr
      (cbase.add cmixed.mul_left) cr,
      expectation_add μ hφ (f := base φ f) (g := fun z => 2*mixed φ f z) sbase (continuous_const.mul smixed) cbase cmixed.mul_left,
      expectation_const_mul, mixed_integral μ hφ hf hfc Φ hΦ]
  have hright : expectation μ φ (traceH φ V f) = expectation μ φ (base φ f) -
      expectation μ φ (qder φ f) - expectation μ φ (cubic φ f) := by
    have he : traceH φ V f = fun z => base φ f z - divterm φ f z - cubic φ f z :=
      funext (traceH_expansion hφ hV hne heq)
    rw [he, expectation_sub μ hφ (F := fun z => base φ f z-divterm φ f z) (G := cubic φ f) (sbase.sub sd) sc (cbase.sub cd) cc,
      expectation_sub μ hφ sbase sd cbase cd, divterm_integral μ hφ hf hne hfc Φ hΦ]
  have hr := expectation_nonneg μ (V := φ) (rterm_nonneg hφ hf hpos)
  have hp := expectation_nonneg μ (V := φ) (TensorEstimate.pointwise_remainder hφ hf hpos)
  rw [expectation_add μ hφ (f := fun z => 2*cross φ f z+qder φ f z) (g := cubic φ f) ((continuous_const.mul sx).add sq) sc
      (cx.mul_left.add cq) cc,
    expectation_add μ hφ (f := fun z => 2*cross φ f z) (g := qder φ f) (continuous_const.mul sx) sq cx.mul_left cq,
    expectation_const_mul] at hp
  rw [hleft, hright]
  linarith
end IntegratedTensor
namespace FullTensor
open WeightedCalculus MomentCoordinates MomentDifferential MomentEquation IntegratedTensor TargetCoordinates Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def wField (Φ : Space ι ≃ₜ Space ι) (φ f : Space ι → ℝ) (a : ι) : Space ι → ℝ :=
  target Φ (W φ f a)
public def bField (Φ : Space ι ≃ₜ Space ι) (φ f : Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ :=
  bmat φ f (Φ.symm x)
public def mField (Φ : Space ι ≃ₜ Space ι) (φ : Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ :=
  (hess φ (Φ.symm x))⁻¹
public def jacobian (Y : ι → Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ := fun a l => pd l (Y a) x
public def squareTrace (Y : ι → Space ι → ℝ) (x : Space ι) : ℝ :=
  (jacobian Y x * jacobian Y x).trace
public def hEnergy (Φ : Space ι ≃ₜ Space ι) (φ V f : Space ι → ℝ) (x : Space ι) : ℝ :=
  (mField Φ φ x * bField Φ φ f x * hess V x * bField Φ φ f x).trace
public def wEnergy (V : Space ι → ℝ) (Y : ι → Space ι → ℝ) (x : Space ι) : ℝ :=
  ∑ j, ∑ i, hess V x i j * Y i x * Y j x
lemma jacobian_pull {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (z : Space ι) :
    jacobian (wField Φ φ f) (grad φ z) = jacW φ f z * (hess φ z)⁻¹ := by
  ext a l
  change pd l (target Φ (W φ f a)) (grad φ z) = _
  rw [pd_target hφ (smooth_W hφ hf a) hne Φ hΦ hInv]
  change (∑ k, (hess φ z)⁻¹ l k * pd k (W φ f a) z) =
    ∑ k, pd k (W φ f a) z * (hess φ z)⁻¹ k l
  apply Finset.sum_congr rfl
  intro k _
  rw [inverse_symm hφ z l k]
  ring
lemma squareTrace_pull {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) :
    squareTrace (wField Φ φ f) ∘ grad φ = traceL φ f := by
  funext z
  change (jacobian (wField Φ φ f) (grad φ z) * jacobian (wField Φ φ f) (grad φ z)).trace = _
  rw [jacobian_pull hφ hf hne Φ hΦ hInv]
  rfl
lemma hEnergy_pull {φ V f : Space ι → ℝ}
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) :
    hEnergy Φ φ V f ∘ grad φ = traceH φ V f := by
  funext z
  have he : Φ.symm (grad φ z) = z := by rw [← hΦ]; exact Φ.symm_apply_apply z
  simp only [Function.comp_apply, hEnergy, mField, bField, he, traceH]
lemma wField_divergence {φ V f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) {c : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + c - φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (a : ι) :
    divergence V basis (fun j x => bField Φ φ f x a j) = wField Φ φ f a := by
  funext x
  obtain ⟨z, rfl⟩ := Φ.surjective x
  rw [hΦ]
  have hr := row_adjoint hφ hV hne heq Φ hΦ hInv (P φ f a) (smooth_P hφ hf a) z
  change divergence V basis (fun j => target Φ (fun y => ∑ k, P φ f a k y * hess φ y k j))
    (grad φ z) = target Φ (W φ f a) (grad φ z)
  rw [hr, target_apply Φ hΦ]
  rfl
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
lemma bochner_trace {V : Space ι → ℝ} (hV : ContDiff ℝ ∞ V)
    (Y : ι → Space ι → ℝ) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hYc : ∀ i, HasCompactSupport (Y i)) :
    expectation μ V (fun x => (divergence V basis Y x)^2) =
      expectation μ V (wEnergy V Y) + expectation μ V (squareTrace Y) := by
  have h₁ : expectation μ V (wEnergy V Y) =
      ∑ j, ∑ i, expectation μ V (fun x => hess V x i j * Y i x * Y j x) := by
    unfold wEnergy
    rw [expectation_sum μ hV _ (fun j =>
      (smooth_sum _ (fun i => ((smooth_hess hV i j).mul (hY i)).mul (hY j))).continuous)
      (fun j => compact_sum _ (fun _ => (hYc j).mul_left))]
    apply Finset.sum_congr rfl
    intro j _
    exact expectation_sum μ hV _
      (fun i => (((smooth_hess hV i j).mul (hY i)).mul (hY j)).continuous)
      (fun _ => (hYc j).mul_left)
  have h₂ : expectation μ V (squareTrace Y) =
      ∑ j, ∑ i, expectation μ V (fun x => pd i (Y j) x * pd j (Y i) x) := by
    have he : squareTrace Y = fun x => ∑ j, ∑ i, pd i (Y j) x * pd j (Y i) x := rfl
    rw [he, expectation_sum μ hV _ (fun j =>
      (smooth_sum _ (fun i => (smooth_pd (hY j) i).mul (smooth_pd (hY i) j))).continuous)
      (fun j => compact_sum _ (fun i => (compact_D (hYc j) (basis i)).mul_right))]
    apply Finset.sum_congr rfl
    intro j _
    exact expectation_sum μ hV _
      (fun i => ((smooth_pd (hY j) i).mul (smooth_pd (hY i) j)).continuous)
      (fun i => (compact_D (hYc j) (basis i)).mul_right)
  rw [h₁, h₂]
  exact bochner μ basis Y hV hY hYc
theorem tensor_energy {φ V f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hpos : ∀ z, (hess φ z).PosDef) {c Z : ℝ} (hZ : 0 < Z)
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z) + c - φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmap : Measure.map (grad φ) (sourceMeasure μ φ) = targetMeasure μ V Z) :
    normalizedE μ V Z (hEnergy Φ φ V f) ≤ normalizedE μ V Z (squareTrace (wField Φ φ f)) ∧
    normalizedE μ V Z (hEnergy Φ φ V f) + normalizedE μ V Z (wEnergy V (wField Φ φ f)) ≤
      normalizedE μ V Z (fun x => (divergence V basis (wField Φ φ f) x)^2) := by
  have ht := IntegratedTensor.tensor_estimate μ hφ hV hf hfc hpos heq Φ hΦ
  have hne (z : Space ι) := ne_of_gt (hpos z).det_pos
  rw [← hEnergy_pull (V := V) (f := f) Φ hΦ,
    ← squareTrace_pull hφ hf hne Φ hΦ hInv,
    expectation_transport μ hφ hV hZ Φ hΦ hmap,
    expectation_transport μ hφ hV hZ Φ hΦ hmap] at ht
  refine ⟨ht, ?_⟩
  have hs (i : ι) : ContDiff ℝ ∞ (wField Φ φ f i) := smooth_target hInv (smooth_W hφ hf i)
  have hc (i : ι) : HasCompactSupport (wField Φ φ f i) :=
    (compact_W hφ hf hfc Φ hΦ i).comp_homeomorph Φ.symm
  have hb := bochner_trace μ hV (wField Φ φ f) hs hc
  have hb' : normalizedE μ V Z (fun x => (divergence V basis (wField Φ φ f) x)^2) =
      normalizedE μ V Z (wEnergy V (wField Φ φ f)) +
      normalizedE μ V Z (squareTrace (wField Φ φ f)) := by
    unfold normalizedE
    rw [hb, add_div]
  rw [hb']
  linarith
end FullTensor
namespace DualEnergy
open MeasureTheory WeightedCalculus MomentCoordinates MomentDifferential MomentEquation
  IntegratedTensor TargetCoordinates FullTensor MomentMatrix TensorEstimate
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
lemma integral_divergence {V g : Space ι → ℝ} (hV : ContDiff ℝ ∞ V)
    {Z : ℝ} (hZ : 0 < Z) (Y : ι → Space ι → ℝ)
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hYc : ∀ i, HasCompactSupport (Y i))
    (hg : ContDiff ℝ ∞ g) :
    (∫ x, g x * divergence V basis Y x ∂targetMeasure μ V Z) =
      ∑ i, ∫ x, pd i g x * Y i x ∂targetMeasure μ V Z := by
  simp only [target_integral μ hV hZ, normalizedE]
  rw [divergence_adjoint μ basis Y hV hY hg hYc, Finset.sum_div]
  rfl
lemma smooth_bField {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (Φ : Space ι ≃ₜ Space ι)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i j : ι) :
    ContDiff ℝ ∞ (fun x => bField Φ φ f x i j) :=
  (smooth_bmat hφ hf i j).comp hInv
lemma compact_bField {φ f : Space ι → ℝ} (hfc : HasCompactSupport f)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ) (i j : ι) :
    HasCompactSupport (fun x => bField Φ φ f x i j) :=
  (compact_bmat hfc Φ hΦ i j).comp_homeomorph Φ.symm
lemma smooth_mField {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hpos : ∀ z, (hess φ z).PosDef) (Φ : Space ι ≃ₜ Space ι)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i j : ι) :
    ContDiff ℝ ∞ (fun x => mField Φ φ x i j) :=
  (smooth_inverse_entry (smooth_hess hφ) (fun z => ne_of_gt (hpos z).det_pos) i j).comp hInv
lemma bField_symm {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (Φ : Space ι ≃ₜ Space ι) (x : Space ι) :
    (bField Φ φ f x)ᵀ = bField Φ φ f x := by
  unfold bField bmat pulledH
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, Function.comp_apply]
  rw [MomentEquation.hess_transpose hφ, MomentEquation.hess_transpose hf]
lemma pairings {φ V f ψ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hψ : ContDiff ℝ ∞ ψ) (hne : ∀ z, (hess φ z).det ≠ 0) {c Z : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (targetMeasure μ V Z)]
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) :
    (∫ x, ψ x * divergence V basis (wField Φ φ f) x ∂targetMeasure μ V Z) =
      (∫ x, ∑ i, pd i ψ x*wField Φ φ f i x ∂targetMeasure μ V Z) ∧
    (∫ x, ψ x * divergence V basis (wField Φ φ f) x ∂targetMeasure μ V Z) =
      ∫ x, (bField Φ φ f x * hess ψ x).trace ∂targetMeasure μ V Z := by
  have hW i : ContDiff ℝ ∞ (wField Φ φ f i) := smooth_target hInv (smooth_W hφ hf i)
  have hWc i : HasCompactSupport (wField Φ φ f i) :=
    (compact_W hφ hf hfc Φ hΦ i).comp_homeomorph Φ.symm
  have hi i : Integrable (fun x => pd i ψ x*wField Φ φ f i x) (targetMeasure μ V Z) :=
    ((smooth_D hψ (basis i)).mul (hW i)).continuous.integrable_of_hasCompactSupport (hWc i).mul_left
  have he := integral_divergence μ hV hZ (wField Φ φ f) hW hWc hψ
  refine ⟨he.trans (integral_finsetSum _ (fun i _ => hi i)).symm, ?_⟩
  rw [he]
  have hr (i : ι) :
      (∫ x, pd i ψ x*wField Φ φ f i x ∂targetMeasure μ V Z) =
        ∑ j, ∫ x, hess ψ x i j*bField Φ φ f x i j ∂targetMeasure μ V Z := by
    rw [← wField_divergence hφ hV hf hne heq Φ hΦ hInv i]
    exact integral_divergence μ hV hZ _ (smooth_bField hφ hf Φ hInv i)
      (compact_bField hfc Φ hΦ i) (smooth_D hψ (basis i))
  simp_rw [hr]
  have hij (i j : ι) : Integrable (fun x => hess ψ x i j*bField Φ φ f x i j) (targetMeasure μ V Z) :=
    ((smooth_hess hψ i j).mul (smooth_bField hφ hf Φ hInv i j)).continuous.integrable_of_hasCompactSupport
      (compact_bField hfc Φ hΦ i j).mul_left
  have hti : (fun x => (bField Φ φ f x*hess ψ x).trace) =
      fun x => ∑ i, ∑ j, hess ψ x i j*bField Φ φ f x i j := by
    funext x
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hess_symm hψ x j i]
    ring
  rw [hti,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hij i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_finsetSum _ (fun j _ => hij i j)).symm
end
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
public def tau (Φ : Space ι ≃ₜ Space ι) (φ : Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ := hess φ (Φ.symm x)
omit [Measure.IsAddHaarMeasure μ] in
lemma trace_pair_integrable {φ V f ψ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hψ : ContDiff ℝ ∞ ψ) {Z : ℝ}
    [IsFiniteMeasure (targetMeasure μ V Z)]
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) :
    Integrable (fun x => (bField Φ φ f x*hess ψ x).trace) (targetMeasure μ V Z) := by
  apply (smooth_matrix_trace (smooth_matrix_product (smooth_bField hφ hf Φ hInv) (smooth_hess hψ))).continuous.integrable_of_hasCompactSupport
  exact compact_matrix_trace (compact_matrix_mul_left (compact_bField hfc Φ hΦ))
omit [Measure.IsAddHaarMeasure μ] in
lemma first_energy_integrable {φ V f ψ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hψ : ContDiff ℝ ∞ ψ)
    (hpos : ∀ z, (hess φ z).PosDef) {Z : ℝ} [IsFiniteMeasure (targetMeasure μ V Z)]
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) :
    Integrable (hEnergy Φ φ ψ f) (targetMeasure μ V Z) := by
  apply (smooth_matrix_trace (smooth_matrix_product (smooth_matrix_product
    (smooth_matrix_product (smooth_mField hφ hpos Φ hInv) (smooth_bField hφ hf Φ hInv))
    (smooth_hess hψ)) (smooth_bField hφ hf Φ hInv))).continuous.integrable_of_hasCompactSupport
  exact compact_matrix_trace (compact_matrix_mul_right (compact_bField hfc Φ hΦ))
omit [Measure.IsAddHaarMeasure μ] in
lemma second_energy_integrable {φ V f ψ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hψ : ContDiff ℝ ∞ ψ)
    {Z : ℝ} [IsFiniteMeasure (targetMeasure μ V Z)]
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) :
    Integrable (wEnergy ψ (wField Φ φ f)) (targetMeasure μ V Z) := by
  apply (smooth_sum _ (fun j => smooth_sum _ (fun i =>
    ((smooth_hess hψ i j).mul (smooth_target hInv (smooth_W hφ hf i))).mul
      (smooth_target hInv (smooth_W hφ hf j))))).continuous.integrable_of_hasCompactSupport
  exact compact_sum _ (fun j => compact_sum _ (fun _ =>
    ((compact_W hφ hf hfc Φ hΦ j).comp_homeomorph Φ.symm).mul_left))
lemma first_cs {φ V f ψ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ z, (hess φ z).PosDef)
    (hψpos : ∀ x, (hess ψ x).PosSemidef) {c Z : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (targetMeasure μ V Z)]
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmi : Integrable (fun x => (tau Φ φ x*hess ψ x).trace) (targetMeasure μ V Z)) :
    (∫ x, ψ x*divergence V basis (wField Φ φ f) x ∂targetMeasure μ V Z)^2 ≤
      (∫ x, (tau Φ φ x*hess ψ x).trace ∂targetMeasure μ V Z) *
        (∫ x, hEnergy Φ φ ψ f x ∂targetMeasure μ V Z) := by
  rw [(pairings μ hφ hV hf hfc hψ (fun z => ne_of_gt (hpos z).det_pos) hZ heq Φ hΦ hInv).2]
  apply integral_trace_cs (targetMeasure μ V Z) (M:=mField Φ φ) (T:=tau Φ φ)
    (H:=hess ψ) (B:=bField Φ φ f)
    (fun x => (hpos (Φ.symm x)).inv.posSemidef) hψpos
    (fun x => MomentEquation.hess_transpose hφ (Φ.symm x)) (bField_symm hφ hf Φ)
  · intro x
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt (hpos (Φ.symm x)).det_pos))
  · intro x
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt (hpos (Φ.symm x)).det_pos))
  · exact hmi
  · exact trace_pair_integrable μ hφ hf hfc hψ Φ hΦ hInv
  · exact first_energy_integrable μ hφ hf hfc hψ hpos Φ hΦ hInv
lemma wEnergy_form (ψ : Space ι → ℝ) (Y : ι → Space ι → ℝ) (x : Space ι) :
    (fun i => Y i x) ⬝ᵥ (hess ψ x *ᵥ (fun i => Y i x)) = wEnergy ψ Y x := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, wEnergy]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma second_cs {φ V f ψ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ z, (hess φ z).PosDef)
    (hψpos : ∀ x, (hess ψ x).PosSemidef) {c Z q : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (targetMeasure μ V Z)]
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hiψ : Integrable ψ (targetMeasure μ V Z))
    (hEuler : ∀ x, (∑ i, x i*pd i ψ x) = q*ψ x)
    (hHessEuler : ∀ x i, (∑ j, hess ψ x i j*x j) = (q-1)*pd i ψ x) :
    (q-1)^2*(∫ x, ψ x*divergence V basis (wField Φ φ f) x ∂targetMeasure μ V Z)^2 ≤
      ((q-1)*q*(∫ x, ψ x ∂targetMeasure μ V Z)) *
        (∫ x, wEnergy ψ (wField Φ φ f) x ∂targetMeasure μ V Z) := by
  have h₁ (x : Space ι) : x ⬝ᵥ (hess ψ x *ᵥ x) = ((q-1)*q)*ψ x := by
    change (∑ i, x i*(∑ j, hess ψ x i j*x j)) = _
    simp_rw [hHessEuler]
    rw [show (∑ i, x i*((q-1)*pd i ψ x)) = (q-1)*(∑ i, x i*pd i ψ x) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring, hEuler]
    ring
  have h₂ (x : Space ι) : x ⬝ᵥ (hess ψ x *ᵥ (fun i => wField Φ φ f i x)) =
      (q-1)*(∑ i, pd i ψ x*wField Φ φ f i x) := by
    rw [form_symm (MomentEquation.hess_transpose hψ x)]
    change (∑ i, wField Φ φ f i x*(∑ j, hess ψ x i j*x j)) = _
    simp_rw [hHessEuler]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hg : Integrable (fun x => ∑ i, pd i ψ x*wField Φ φ f i x) (targetMeasure μ V Z) := by
    apply integrable_finsetSum
    intro i _
    exact ((smooth_pd hψ i).mul (smooth_target hInv (smooth_W hφ hf i))).continuous.integrable_of_hasCompactSupport
      ((compact_W hφ hf hfc Φ hΦ i).comp_homeomorph Φ.symm).mul_left
  have hc := integral_form_cs (targetMeasure μ V Z) (v:=fun x => x)
    (w:=fun x i => wField Φ φ f i x) hψpos
    (by simpa only [h₁] using hiψ.const_mul ((q-1)*q))
    (by simpa only [h₂] using hg.const_mul (q-1))
    (by simpa only [wEnergy_form] using second_energy_integrable μ hφ hf hfc hψ Φ hΦ hInv)
  simp_rw [h₁,h₂,wEnergy_form,integral_const_mul] at hc
  rw [← (pairings μ hφ hV hf hfc hψ (fun z => ne_of_gt (hpos z).det_pos) hZ heq Φ hΦ hInv).1] at hc
  simpa only [mul_pow] using hc
end
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
lemma entries_bound {T : Matrix ι ι ℝ} (hT : T.PosSemidef) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hc : (Λ • (1 : Matrix ι ι ℝ)-T).PosSemidef) (i j : ι) : |T i j| ≤ Λ := by
  have hd (k : ι) : T k k ≤ Λ := by
    have hh := hc.diag_nonneg (i:=k)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hh
    linarith
  have hs : Tᵀ = T := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.isHermitian.eq
  have hsq : (T i j)^2 ≤ T i i*T j j := by
    apply MomentMatrix.quadratic_cs
    intro t
    have hh := MomentMatrix.form_nonneg hT (basis j-t • basis i)
    rw [MomentMatrix.form_quadratic hs] at hh
    simpa [basis, Matrix.mulVec, dotProduct, Pi.single_apply] using hh
  have hle := mul_le_mul (hd i) (hd j) (hT.diag_nonneg (i:=j)) hΛ
  apply (sq_le_sq₀ (abs_nonneg _) hΛ).mp
  rw [sq_abs]
  nlinarith
lemma smooth_tau {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (Φ : Space ι ≃ₜ Space ι) (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i j : ι) :
    ContDiff ℝ ∞ (fun x => tau Φ φ x i j) := (smooth_hess hφ i j).comp hInv
lemma fderiv_tau_row (Φ : Space ι ≃ₜ Space ι) (φ g : Space ι → ℝ) (i : ι) (x : Space ι) :
    fderiv ℝ g x (fun j => tau Φ φ x i j) = ∑ j, pd j g x*tau Φ φ x i j :=
  linear_coordinates _ _
lemma compact_stein {φ V g : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hne : ∀ z, (hess φ z).det ≠ 0) {c Z : ℝ} (hZ : 0 < Z)
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i : ι) :
    (∫ x, x i*g x ∂targetMeasure μ V Z) =
      ∫ x, fderiv ℝ g x (fun j => tau Φ φ x i j) ∂targetMeasure μ V Z := by
  have hdiv (x : Space ι) : divergence V basis (fun j y => tau Φ φ y i j) x = x i := by
    obtain ⟨z,rfl⟩ := Φ.surjective x
    rw [hΦ]
    exact stein hφ hV hne heq Φ hΦ hInv i z
  have hid : expectation μ V (fun x => x i*g x) =
      expectation μ V (fun x => fderiv ℝ g x (fun j => tau Φ φ x i j)) := by
    simp_rw [fderiv_tau_row]
    rw [expectation_sum μ hV _ (fun j => ((smooth_pd hg j).mul (smooth_tau hφ Φ hInv i j)).continuous)
      (fun j => (compact_D hgc (basis j)).mul_right)]
    have he (j : ι) : expectation μ V (fun x => pd j g x*tau Φ φ x i j) =
        expectation μ V (fun x => g x*adjoint V (basis j) (fun y => tau Φ φ y i j) x) :=
      integration_by_parts_rightcompact μ hV (smooth_tau hφ Φ hInv i j) hg hgc (basis j)
    have heSum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => he j)
    rw [heSum]
    rw [← expectation_sum μ hV _ (fun j => (hg.mul (smooth_adjoint hV (smooth_tau hφ Φ hInv i j) (basis j))).continuous)
      (fun _ => hgc.mul_right)]
    congr 1
    funext x
    rw [← Finset.mul_sum]
    change x i*g x = g x*divergence V basis (fun j y => tau Φ φ y i j) x
    rw [hdiv]
    ring
  simp only [target_integral μ hV hZ, normalizedE, hid]
omit [Measure.IsAddHaarMeasure μ] in
lemma tau_hessian_integrable {φ V ψ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hpos : ∀ z, (hess φ z).PosDef) {Z Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hupper : ∀ z, (Λ • (1 : Matrix ι ι ℝ)-hess φ z).PosSemidef)
    (Φ : Space ι ≃ₜ Space ι) (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hi : ∀ i j, Integrable (fun x => hess ψ x i j) (targetMeasure μ V Z)) (i j : ι) :
    Integrable (fun x => tau Φ φ x i j*hess ψ x i j) (targetMeasure μ V Z) := by
  apply (hi i j).bdd_mul (smooth_tau hφ Φ hInv i j).continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs]
    exact entries_bound (hpos (Φ.symm x)).posSemidef hΛ (hupper (Φ.symm x)) i j)
lemma homogeneous_trace_moment {φ V ψ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hψ : ContDiff ℝ ∞ ψ)
    (hpos : ∀ z, (hess φ z).PosDef) {c Z q Λ : ℝ} (hZ : 0 < Z) (hΛ : 0 ≤ Λ)
    (hupper : ∀ z, (Λ • (1 : Matrix ι ι ℝ)-hess φ z).PosSemidef)
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hiD : ∀ i, Integrable (pd i ψ) (targetMeasure μ V Z))
    (hiXD : ∀ i, Integrable (fun x => x i*pd i ψ x) (targetMeasure μ V Z))
    (hiH : ∀ i j, Integrable (fun x => hess ψ x i j) (targetMeasure μ V Z))
    (hEuler : ∀ x, (∑ i, x i*pd i ψ x) = q*ψ x) :
    Integrable (fun x => (tau Φ φ x*hess ψ x).trace) (targetMeasure μ V Z) ∧
    (∫ x, (tau Φ φ x*hess ψ x).trace ∂targetMeasure μ V Z) = q*(∫ x, ψ x ∂targetMeasure μ V Z) := by
  have hi (i j : ι) := tau_hessian_integrable μ hφ hpos hΛ hupper Φ hInv hiH i j
  have htr (x : Space ι) : (tau Φ φ x*hess ψ x).trace = ∑ i, ∑ j, tau Φ φ x i j*hess ψ x i j := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hess_symm hψ x j i]
  have hd (i : ι) : (fun x => fderiv ℝ (pd i ψ) x (fun j => tau Φ φ x i j)) =
      fun x => ∑ j, tau Φ φ x i j*hess ψ x i j := by
    funext x
    rw [fderiv_tau_row]
    apply Finset.sum_congr rfl
    intro j _
    change pd j (pd i ψ) x*tau Φ φ x i j = tau Φ φ x i j*pd j (pd i ψ) x
    ring
  have hs (i : ι) : (∫ x, x i*pd i ψ x ∂targetMeasure μ V Z) =
      ∫ x, ∑ j, tau Φ φ x i j*hess ψ x i j ∂targetMeasure μ V Z := by
    rw [← hd]
    apply SteinExtension.extend (targetMeasure μ V Z) (continuous_apply i)
      (continuous_pi (fun j => (smooth_tau hφ Φ hInv i j).continuous))
    · intro x
      apply (pi_norm_le_iff_of_nonneg hΛ).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact entries_bound (hpos (Φ.symm x)).posSemidef hΛ (hupper (Φ.symm x)) i j
    · intro g hg hgc
      exact compact_stein μ hφ hV hg hgc (fun z => ne_of_gt (hpos z).det_pos) hZ heq Φ hΦ hInv i
    · exact smooth_pd hψ i
    · exact hiD i
    · exact hiXD i
    · rw [hd]
      exact integrable_finsetSum _ (fun j _ => hi i j)
  refine ⟨?_, ?_⟩
  · simp_rw [htr]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))
  · simp_rw [htr]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    simp_rw [← hs]
    rw [← integral_finsetSum _ (fun i _ => hiXD i)]
    simp_rw [hEuler,integral_const_mul]
end
variable {ι : Type*} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
omit [DecidableEq ι] in
lemma trace_energy_subsum (M B H : Matrix ι ι ℝ) (Hs : κ → Matrix ι ι ℝ) :
    (M*B*(H-∑ i, Hs i)*B).trace = (M*B*H*B).trace-∑ i, (M*B*Hs i*B).trace := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sub, Matrix.trace_sum]
omit [DecidableEq ι] in
lemma form_subsum (v : ι → ℝ) (H : Matrix ι ι ℝ) (Hs : κ → Matrix ι ι ℝ) :
    v ⬝ᵥ ((H-∑ i, Hs i)*ᵥ v) = v ⬝ᵥ (H*ᵥ v)-∑ i, v ⬝ᵥ (Hs i*ᵥ v) := by
  simp only [Matrix.sub_mulVec, Matrix.sum_mulVec, dotProduct_sub, dotProduct_sum]
lemma discard_energy {φ V f : Space ι → ℝ} (ψ : κ → Space ι → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hpos : ∀ z, (hess φ z).PosDef)
    (hrem : ∀ x, (hess V x-∑ i, hess (ψ i) x).PosSemidef) {c Z : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (targetMeasure μ V Z)]
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmap : Measure.map (grad φ) (sourceMeasure μ φ) = targetMeasure μ V Z) :
    (∑ i, ((∫ x, hEnergy Φ φ (ψ i) f x ∂targetMeasure μ V Z)+
      (∫ x, wEnergy (ψ i) (wField Φ φ f) x ∂targetMeasure μ V Z))) ≤
      ∫ x, (divergence V basis (wField Φ φ f) x)^2 ∂targetMeasure μ V Z := by
  have he₁ (i : κ) := first_energy_integrable μ hφ hf hfc (hψ i) hpos Φ hΦ hInv (V:=V) (Z:=Z)
  have he₂ (i : κ) := second_energy_integrable μ hφ hf hfc (hψ i) Φ hΦ hInv (V:=V) (Z:=Z)
  have heV₁ := first_energy_integrable μ hφ hf hfc hV hpos Φ hΦ hInv (V:=V) (Z:=Z)
  have heV₂ := second_energy_integrable μ hφ hf hfc hV Φ hΦ hInv (V:=V) (Z:=Z)
  have hp₁ (x : Space ι) : (∑ i, hEnergy Φ φ (ψ i) f x) ≤ hEnergy Φ φ V f x := by
    have hp := trace_energy_nonneg ((hpos (Φ.symm x)).inv.posSemidef) (hrem x) (bField_symm hφ hf Φ x)
    rw [trace_energy_subsum] at hp
    exact sub_nonneg.mp hp
  have hp₂ (x : Space ι) : (∑ i, wEnergy (ψ i) (wField Φ φ f) x) ≤ wEnergy V (wField Φ φ f) x := by
    have hp := form_nonneg (hrem x) (fun j => wField Φ φ f j x)
    rw [form_subsum] at hp
    simp_rw [wEnergy_form] at hp
    exact sub_nonneg.mp hp
  have h₁ := integral_mono (integrable_finsetSum _ (fun i _ => he₁ i)) heV₁ hp₁
  have h₂ := integral_mono (integrable_finsetSum _ (fun i _ => he₂ i)) heV₂ hp₂
  rw [integral_finsetSum _ (fun i _ => he₁ i)] at h₁
  rw [integral_finsetSum _ (fun i _ => he₂ i)] at h₂
  have ht := (tensor_energy μ hφ hV hf hfc hpos hZ heq Φ hΦ hInv hmap).2
  simp_rw [← target_integral μ hV hZ] at ht
  rw [Finset.sum_add_distrib]
  linarith
end DualEnergy
namespace SoftSlab
section
open WeightedCalculus MomentCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def linear (p : ι → ℝ) : Space ι →L[ℝ] ℝ :=
  ∑ i, p i • ContinuousLinearMap.proj i
omit [DecidableEq ι] in
lemma linear_apply (p x : ι → ℝ) : linear p x = ∑ i, p i * x i := by
  simp [linear]
lemma linear_basis (p : ι → ℝ) (i : ι) : linear p (basis i) = p i := by
  simp [linear_apply, basis, Pi.single_apply]
public def summand (p : ι → ℝ) (h : ℝ) (q : ℕ) : Space ι → ℝ := fun x =>
  (linear p x / h)^q
omit [DecidableEq ι] in
omit [DecidableEq ι] in
lemma summand_eq (p : ι → ℝ) (h : ℝ) (q : ℕ) (x : Space ι) :
    summand p h q x = ((∑ i, p i * x i) / h)^q := by rw [summand, linear_apply]
omit [DecidableEq ι] in
lemma smooth_summand (p : ι → ℝ) (h : ℝ) (q : ℕ) : ContDiff ℝ ∞ (summand p h q) :=
  ((linear p).contDiff.div_const h).pow q
lemma pd_summand (p : ι → ℝ) (h : ℝ) (q : ℕ) (i : ι) :
    pd i (summand p h q) = fun x => (q : ℝ) * (linear p x / h)^(q-1) * (p i / h) := by
  funext x
  have hd : HasFDerivAt (summand p h q)
      (((q : ℝ) * (linear p x / h)^(q-1)) • (h⁻¹ • linear p)) x := by
    unfold summand
    simpa only [div_eq_mul_inv, nsmul_eq_mul] using (((linear p).hasFDerivAt (x := x)).mul_const h⁻¹).pow q
  change fderiv ℝ (summand p h q) x (basis i) = _
  rw [hd.fderiv]
  simp [linear_basis, smul_eq_mul, div_eq_mul_inv, mul_comm]
lemma hess_summand (p : ι → ℝ) (h : ℝ) (q : ℕ) (x : Space ι) (i j : ι) :
    hess (summand p h (q+2)) x i j =
      ((q+2 : ℕ) : ℝ) * ((q+1 : ℕ) : ℝ) * (linear p x / h)^q * (p i/h) * (p j/h) := by
  change pd j (pd i (summand p h (q+2))) x = _
  rw [pd_summand]
  simp only [show q+2-1=q+1 by omega]
  have hbase : HasFDerivAt (fun y => (linear p y / h)^(q+1))
      ((((q+1 : ℕ) : ℝ) * (linear p x / h)^q) • (h⁻¹ • linear p)) x := by
    simpa only [div_eq_mul_inv, Nat.add_sub_cancel, nsmul_eq_mul] using
      (((linear p).hasFDerivAt (x := x)).mul_const h⁻¹).pow (q+1)
  have hd := hbase.const_mul (((q+2 : ℕ) : ℝ))
  have hd' := hd.mul_const (p i / h)
  change fderiv ℝ (fun y => ((q+2 : ℕ) : ℝ) * (linear p y / h)^(q+1) * (p i / h)) x (basis j) = _
  rw [hd'.fderiv]
  simp [linear_basis, smul_eq_mul, div_eq_mul_inv]
  ring
omit [DecidableEq ι] in
lemma summand_even {q : ℕ} (hq : Even q) (p : ι → ℝ) (h : ℝ) :
    Function.Even (summand p h q) := by
  intro x
  simp only [summand, map_neg, neg_div, hq.neg_pow]
omit [DecidableEq ι] in
lemma summand_nonneg {q : ℕ} (hq : Even q) (p : ι → ℝ) (h : ℝ) (x : Space ι) :
    0 ≤ summand p h q x := hq.pow_nonneg _
lemma hess_summand_posSemidef {q : ℕ} (hq : Even q) (p : ι → ℝ) (h : ℝ) (x : Space ι) :
    (hess (summand p h (q+2)) x).PosSemidef := by
  let c : ℝ := ((q+2 : ℕ) : ℝ) * ((q+1 : ℕ) : ℝ) * (linear p x / h)^q
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hq.pow_nonneg _)
  have he : hess (summand p h (q+2)) x = c • Matrix.vecMulVec (fun i => p i/h) (fun i => p i/h) := by
    ext i j
    rw [hess_summand]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, c]
    ring
  rw [he]
  apply Matrix.PosSemidef.smul _ hc
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (fun i => p i/h)
lemma euler_summand (p : ι → ℝ) (h : ℝ) (q : ℕ) (x : Space ι) :
    (∑ i, x i * pd i (summand p h (q+1)) x) = ((q+1 : ℕ) : ℝ) * summand p h (q+1) x := by
  simp only [pd_summand, Nat.add_sub_cancel, summand]
  have he : (∑ i, x i * (((q+1 : ℕ) : ℝ) * (linear p x / h)^q * (p i/h))) =
      (((q+1 : ℕ) : ℝ) * (linear p x / h)^q) * (linear p x / h) := by
    rw [linear_apply, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, pow_succ]
  ring
lemma hessian_euler (p : ι → ℝ) (h : ℝ) (q : ℕ) (x : Space ι) (i : ι) :
    (∑ j, hess (summand p h (q+2)) x i j * x j) =
      ((q+1 : ℕ) : ℝ) * pd i (summand p h (q+2)) x := by
  simp only [hess_summand, pd_summand, show q+2-1=q+1 by omega]
  have he : (∑ j, (((q+2 : ℕ) : ℝ) * ((q+1 : ℕ) : ℝ) * (linear p x / h)^q *
      (p i/h) * (p j/h)) * x j) =
      (((q+2 : ℕ) : ℝ) * ((q+1 : ℕ) : ℝ) * (linear p x / h)^q * (p i/h)) * (linear p x / h) := by
    rw [linear_apply, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, pow_succ]
  ring
end
open MeasureTheory WeightedCalculus MomentCoordinates
open scoped BigOperators ContDiff
variable {ι : Type*} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
public def potential (ε : ℝ) (p : κ → ι → ℝ) (h : κ → ℝ) (q : ℕ) (x : Space ι) : ℝ :=
  ε/2*(∑ j, x j^2) + ∑ i, summand (p i) (h i) q x
omit [DecidableEq ι] in
lemma smooth_potential (ε : ℝ) (p : κ → ι → ℝ) (h : κ → ℝ) (q : ℕ) :
    ContDiff ℝ ∞ (potential ε p h q) := by
  apply ContDiff.add
  · exact contDiff_const.mul (ContDiff.sum (fun j _ => (contDiff_apply ℝ ℝ j).pow 2))
  · exact ContDiff.sum (fun i _ => smooth_summand (p i) (h i) q)
omit [DecidableEq ι] in
lemma potential_even {q : ℕ} (hq : Even q) (ε : ℝ) (p : κ → ι → ℝ) (h : κ → ℝ) :
    Function.Even (potential ε p h q) := by
  intro x
  simp only [potential, Pi.neg_apply, neg_sq]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => summand_even hq (p i) (h i) x)
omit [DecidableEq ι] in
lemma potential_lower {q : ℕ} (hq : Even q) (ε : ℝ) (p : κ → ι → ℝ) (h : κ → ℝ) (x : Space ι) :
    ε/2*(∑ j, x j^2) ≤ potential ε p h q x := by
  unfold potential
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => summand_nonneg hq (p i) (h i) x))
lemma pd_quadratic (ε : ℝ) (i : ι) :
    pd i (fun x : Space ι => ε/2*(∑ j, x j^2)) = fun x => ε*x i := by
  funext x
  have hj (j : ι) : HasFDerivAt (fun x : Space ι => x j^2)
      ((2*x j) • (ContinuousLinearMap.proj j : Space ι →L[ℝ] ℝ)) x := by
    simpa using
      ((ContinuousLinearMap.proj j : Space ι →L[ℝ] ℝ).hasFDerivAt (x:=x) |>.pow 2)
  have hd := (HasFDerivAt.sum (u:=Finset.univ) (fun j _ => hj j)).const_mul (ε/2)
  have hd' : HasFDerivAt (fun x : Space ι => ε/2*(∑ j, x j^2))
      ((ε/2) • ∑ j, (2*x j) • (ContinuousLinearMap.proj j : Space ι →L[ℝ] ℝ)) x := by
    simpa only [Finset.sum_apply] using hd
  change fderiv ℝ (fun x : Space ι => ε/2*(∑ j, x j^2)) x (basis i) = _
  rw [hd'.fderiv]
  simp [basis, Pi.single_apply]
  ring
lemma hess_quadratic (ε : ℝ) (x : Space ι) :
    hess (fun x : Space ι => ε/2*(∑ j, x j^2)) x = ε • (1 : Matrix ι ι ℝ) := by
  ext i j
  change pd j (pd i (fun x : Space ι => ε/2*(∑ k, x k^2))) x = _
  rw [pd_quadratic]
  change fderiv ℝ (ε • (ContinuousLinearMap.proj i : Space ι →L[ℝ] ℝ)) x (basis j) = _
  rw [ContinuousLinearMap.fderiv]
  simp [basis, Pi.single_apply, Matrix.one_apply]
lemma hess_add {f g : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space ι) :
    hess (fun y => f y+g y) x = hess f x+hess g x := by
  ext i j
  change D (basis j) (D (basis i) (fun y => f y+g y)) x = _
  rw [D_add (hf.differentiable (by simp)) (hg.differentiable (by simp)),
    D_add ((smooth_D hf _).differentiable (by simp)) ((smooth_D hg _).differentiable (by simp))]
  rfl
lemma hess_sum (f : κ → Space ι → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : Space ι) :
    hess (fun y => ∑ i, f i y) x = ∑ i, hess (f i) x := by
  ext j k
  change D (basis k) (D (basis j) (fun y => ∑ i, f i y)) x = _
  rw [D_sum _ (fun i => (hf i).differentiable (by simp)),
    D_sum _ (fun i => (smooth_D (hf i) _).differentiable (by simp))]
  simp only [Matrix.sum_apply]
  rfl
lemma hess_potential (ε : ℝ) (p : κ → ι → ℝ) (h : κ → ℝ) (q : ℕ) (x : Space ι) :
    hess (potential ε p h q) x = ε • (1 : Matrix ι ι ℝ) + ∑ i, hess (summand (p i) (h i) q) x := by
  unfold potential
  rw [hess_add, hess_quadratic, hess_sum]
  · exact fun i => smooth_summand (p i) (h i) q
  · exact contDiff_const.mul (ContDiff.sum (fun j _ => (contDiff_apply ℝ ℝ j).pow 2))
  · exact ContDiff.sum (fun i _ => smooth_summand (p i) (h i) q)
lemma potential_strongly_convex {q : ℕ} (hq : Even q) (ε : ℝ) (p : κ → ι → ℝ)
    (h : κ → ℝ) (x : Space ι) :
    (hess (potential ε p h (q+2)) x-ε • (1 : Matrix ι ι ℝ)).PosSemidef := by
  rw [hess_potential, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ (fun i _ => hess_summand_posSemidef hq (p i) (h i) x)
end SoftSlab
end
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace GaussianPolynomial
section
variable {ι : Type*} [Fintype ι]
lemma gaussian_product (b : ℝ) (x : ι → ℝ) :
    Real.exp (-b * ∑ i, x i ^ 2) = ∏ i, Real.exp (-b * x i ^ 2) := by
  rw [Finset.mul_sum, Real.exp_sum]
lemma monomial_integrable {b : ℝ} (hb : 0 < b) (d : ι → ℕ) :
    Integrable (fun x : ι → ℝ => (∏ i, x i ^ d i) * Real.exp (-b * ∑ i, x i^2)) := by
  have hi (i : ι) : Integrable (fun x : ℝ => x ^ d i * Real.exp (-b * x^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq hb (by have := Nat.cast_nonneg (α := ℝ) (d i); linarith : (-1:ℝ) < (d i : ℝ))
  have hp := Integrable.fintype_prod hi
  have he : (fun x : ι → ℝ => (∏ i, x i ^ d i) * Real.exp (-b * ∑ i, x i^2)) =
      (fun x : ι → ℝ => ∏ i, x i ^ d i * Real.exp (-b * x i^2)) := by
    funext x
    rw [gaussian_product, Finset.prod_mul_distrib]
  rw [he]
  exact hp
lemma polynomial_integrable {b : ℝ} (hb : 0 < b) (P : MvPolynomial ι ℝ) :
    Integrable (fun x : ι → ℝ => MvPolynomial.eval x P * Real.exp (-b * ∑ i, x i^2)) := by
  have hi : Integrable (fun x : ι → ℝ => ∑ d ∈ P.support,
      P.coeff d * ((∏ i, x i ^ d i) * Real.exp (-b * ∑ i, x i^2))) := by
    exact integrable_finsetSum _ (fun d _ => (monomial_integrable hb d).const_mul _)
  convert hi using 1
  funext x
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring
lemma dominated_polynomial {V : (ι → ℝ) → ℝ} (hV : Continuous V)
    {b c : ℝ} (hb : 0 < b) (hlower : ∀ x, b * (∑ i, x i^2) - c ≤ V x)
    (P : MvPolynomial ι ℝ) :
    Integrable (fun x : ι → ℝ => MvPolynomial.eval x P * Real.exp (-V x)) := by
  have hmaj := (polynomial_integrable hb P).norm.const_mul (Real.exp c)
  apply hmaj.mono' (((MvPolynomial.continuous_eval P).mul (Real.continuous_exp.comp hV.neg)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  change ‖MvPolynomial.eval x P * Real.exp (-V x)‖ ≤
    Real.exp c * ‖MvPolynomial.eval x P * Real.exp (-b * ∑ i, x i^2)‖
  simp only [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-V x) ≤ Real.exp c * Real.exp (-b * ∑ i, x i^2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hlower x]
  calc
    _ ≤ ‖MvPolynomial.eval x P‖ * (Real.exp c * Real.exp (-b * ∑ i, x i^2)) :=
      mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ = _ := by ring
lemma partition_integrable {V : (ι → ℝ) → ℝ} (hV : Continuous V)
    {b c : ℝ} (hb : 0 < b) (hlower : ∀ x, b * (∑ i, x i^2) - c ≤ V x) :
    Integrable (fun x => Real.exp (-V x)) := by
  simpa using dominated_polynomial hV hb hlower (1 : MvPolynomial ι ℝ)
end
open MeasureTheory
variable {ι : Type*} [Fintype ι]
lemma normalized_polynomial {V : (ι → ℝ) → ℝ} (hV : Continuous V)
    {b c Z : ℝ} (hb : 0 < b) (hZ : 0 < Z)
    (hlower : ∀ x, b * (∑ i, x i^2) - c ≤ V x) (P : MvPolynomial ι ℝ) :
    Integrable (fun x => MvPolynomial.eval x P)
      (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)/Z))) := by
  have hm : Measurable (fun x : ι → ℝ => ENNReal.ofReal (Real.exp (-V x)/Z)) :=
    ((Real.continuous_exp.comp hV.neg).div_const Z).measurable.ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul' (μ:=volume) hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  have he (x : ι → ℝ) : (ENNReal.ofReal (Real.exp (-V x)/Z)).toReal • MvPolynomial.eval x P =
      (MvPolynomial.eval x P*Real.exp (-V x))/Z := by
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), smul_eq_mul]
    ring
  simp_rw [he]
  exact (dominated_polynomial hV hb hlower P).div_const Z
lemma partition_pos {V : (ι → ℝ) → ℝ} (hV : Continuous V)
    {b c : ℝ} (hb : 0 < b) (hlower : ∀ x, b * (∑ i, x i^2) - c ≤ V x) :
    0 < ∫ x, Real.exp (-V x) :=
  integral_exp_pos (partition_integrable hV hb hlower)
lemma normalized_probability {V : (ι → ℝ) → ℝ} (hV : Continuous V)
    {b c : ℝ} (hb : 0 < b) (hlower : ∀ x, b * (∑ i, x i^2) - c ≤ V x) :
    IsProbabilityMeasure (volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-V x)/(∫ y, Real.exp (-V y))))) := by
  have hZ := partition_pos hV hb hlower
  apply isProbabilityMeasure_iff.mpr
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · simp only [integral_div, div_self (ne_of_gt hZ), ENNReal.ofReal_one]
  · exact (partition_integrable hV hb hlower).div_const _
  · exact Filter.Eventually.of_forall (fun x => div_nonneg (Real.exp_pos _).le hZ.le)
end GaussianPolynomial
namespace SoftSlab
open MeasureTheory WeightedCalculus MomentCoordinates
open scoped BigOperators ContDiff
variable {ι : Type*} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
public abbrev law (ε : ℝ) (p : κ → ι → ℝ) (h : κ → ℝ) (q : ℕ) : Measure (Space ι) :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-potential ε p h q x)/
    (∫ y, Real.exp (-potential ε p h q y))))
public def linearPolynomial (p : ι → ℝ) (h : ℝ) : MvPolynomial ι ℝ :=
  (∑ j, MvPolynomial.C (p j)*MvPolynomial.X j)*MvPolynomial.C h⁻¹
omit [DecidableEq ι] in
lemma eval_linearPolynomial (p : ι → ℝ) (h : ℝ) (x : Space ι) :
    MvPolynomial.eval x (linearPolynomial p h) = linear p x/h := by
  simp [linearPolynomial, linear_apply, map_sum, div_eq_mul_inv]
omit [DecidableEq ι] in
lemma potential_partition_pos {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) : 0 < ∫ x, Real.exp (-potential ε p h q x) :=
  GaussianPolynomial.partition_pos (c:=0) (smooth_potential ε p h q).continuous (half_pos hε)
    (by intro x; simpa using potential_lower hq ε p h x)
omit [DecidableEq ι] in
lemma potential_probability {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) : IsProbabilityMeasure (law ε p h q) :=
  GaussianPolynomial.normalized_probability (c:=0) (smooth_potential ε p h q).continuous (half_pos hε)
    (by intro x; simpa using potential_lower hq ε p h x)
omit [DecidableEq ι] in
lemma polynomial_moment {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) (P : MvPolynomial ι ℝ) :
    Integrable (fun x => MvPolynomial.eval x P) (law ε p h q) :=
  GaussianPolynomial.normalized_polynomial (c:=0) (smooth_potential ε p h q).continuous (half_pos hε)
    (potential_partition_pos hq hε p h) (by intro x; simpa using potential_lower hq ε p h x) P
omit [DecidableEq ι] in
lemma integrable_summand {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) (v : ι → ℝ) (r : ℝ) (m : ℕ) :
    Integrable (summand v r m) (law ε p h q) := by
  change Integrable (fun x => (linear v x/r)^m) _
  simpa only [map_pow, eval_linearPolynomial] using
    polynomial_moment hq hε p h ((linearPolynomial v r)^m)
lemma integrable_pd_summand {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) (v : ι → ℝ) (r : ℝ) (m : ℕ) (j : ι) :
    Integrable (pd j (summand v r m)) (law ε p h q) := by
  rw [pd_summand]
  exact ((integrable_summand hq hε p h v r (m-1)).const_mul (m:ℝ)).mul_const (v j/r)
lemma integrable_x_pd_summand {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) (v : ι → ℝ) (r : ℝ) (m : ℕ) (j : ι) :
    Integrable (fun x => x j*pd j (summand v r m) x) (law ε p h q) := by
  let P : MvPolynomial ι ℝ := MvPolynomial.X j *
    (MvPolynomial.C (m:ℝ)*(linearPolynomial v r)^(m-1)*MvPolynomial.C (v j/r))
  have he (x : Space ι) : MvPolynomial.eval x P = x j*pd j (summand v r m) x := by
    rw [pd_summand]
    simp only [P, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, eval_linearPolynomial]
  have hi := polynomial_moment hq hε p h P
  simpa only [he] using hi
lemma integrable_hess_summand {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) (v : ι → ℝ) (r : ℝ) (m : ℕ) (j k : ι) :
    Integrable (fun x => hess (summand v r (m+2)) x j k) (law ε p h q) := by
  simp_rw [hess_summand]
  exact (((integrable_summand hq hε p h v r m).const_mul
    (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ))).mul_const (v j/r)).mul_const (v k/r)
lemma mean_summand_pos {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) {v : ι → ℝ} (hv : v ≠ 0) {r : ℝ} (hr : r ≠ 0)
    {m : ℕ} (hm : Even m) : 0 < ∫ x, summand v r m x ∂law ε p h q := by
  have hZ := potential_partition_pos hq hε p h
  have hV := (smooth_potential ε p h q).continuous
  have hi : Integrable (fun x => summand v r m x*Real.exp (-potential ε p h q x)) := by
    simpa only [map_pow, eval_linearPolynomial, summand] using
      GaussianPolynomial.dominated_polynomial (c:=0) hV (half_pos hε)
        (by intro x; simpa using potential_lower hq ε p h x) ((linearPolynomial v r)^m)
  have hp : 0 < ∫ x, summand v r m x*Real.exp (-potential ε p h q x) := by
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv (funext hc)
    apply integral_pos_of_integrable_nonneg_nonzero
      ((smooth_summand v r m).continuous.mul (Real.continuous_exp.comp hV.neg)) hi
      (fun x => mul_nonneg (summand_nonneg hm v r x) (Real.exp_pos _).le) (x:=basis j)
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (by simpa only [linear_basis] using hj) hr))
      (Real.exp_ne_zero _)
  change 0 < ∫ x, summand v r m x ∂volume.withDensity _
  have hmeas : Measurable (fun x : Space ι => ENNReal.ofReal (Real.exp (-potential ε p h q x)/
      (∫ y, Real.exp (-potential ε p h q y)))) :=
    ((Real.continuous_exp.comp hV.neg).div_const _).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he (x : Space ι) : (ENNReal.ofReal (Real.exp (-potential ε p h q x)/
      (∫ y, Real.exp (-potential ε p h q y)))).toReal • summand v r m x =
      (summand v r m x*Real.exp (-potential ε p h q x))/(∫ y, Real.exp (-potential ε p h q y)) := by
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), smul_eq_mul]
    ring
  simp_rw [he]
  rw [integral_div]
  exact div_pos hp hZ
end SoftSlab
end
open scoped BigOperators InnerProductSpace Topology
noncomputable section
namespace VarianceDuality
variable {ι : Type*} [Fintype ι]
lemma quadratic_cs (a b c : ℝ) (h : ∀ t : ℝ, 0 ≤ c - 2*t*b + t^2*a) :
    b^2 ≤ a*c := by
  have hd := discrim_le_zero (a := a) (b := -2*b) (c := c) (fun t => by
    have ht := h t
    nlinarith)
  dsimp [discrim] at hd
  nlinarith
lemma weighted_coefficient_cs (a b d : ι → ℝ) (ha : ∀ i, 0 < a i) :
    (∑ i, b i * d i)^2 ≤ (∑ i, b i^2 * a i) * (∑ i, d i^2 / a i) := by
  apply quadratic_cs
  intro t
  calc
    _ = ∑ i, (d i - t * a i * b i)^2 / a i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [ne_of_gt (ha i)]
      ring
    _ ≥ 0 := Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (ha i).le)
theorem combine_energies (q E : ℝ) (a d e₁ e₂ : ι → ℝ)
    (hq : 1 < q) (ha : ∀ i, 0 < a i)
    (h₁ : ∀ i, d i ^ 2 ≤ (q * a i) * e₁ i)
    (h₂ : ∀ i, (q-1)^2 * d i^2 ≤ ((q-1) * (q*a i)) * e₂ i)
    (hE : ∑ i, (e₁ i + e₂ i) ≤ E) :
    ∑ i, d i^2 / a i ≤ E := by
  apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hE
  have hq0 : 0 < q := by linarith
  have hm : 0 < q*a i := mul_pos hq0 (ha i)
  have hqm : 0 < q-1 := by linarith
  have he₁ : d i^2 / (q*a i) ≤ e₁ i := (div_le_iff₀ hm).mpr (by nlinarith [h₁ i])
  have he₂ : (q-1)*d i^2 / (q*a i) ≤ e₂ i := by
    apply (div_le_iff₀ hm).mpr
    have hh := h₂ i
    have ht : (q-1)*((q-1)*d i^2) ≤ (q-1)*((q*a i)*e₂ i) := by nlinarith [hh]
    exact le_of_mul_le_mul_left (by simpa only [mul_comm (e₂ i) (q * a i)] using ht) hqm
  calc
    d i^2 / a i = d i^2 / (q*a i) + (q-1)*d i^2 / (q*a i) := by
      field_simp
      ring
    _ ≤ e₁ i + e₂ i := add_le_add he₁ he₂
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem extend_dual_bound (a : ι → ℝ) (ψ : ι → E) (S : Set E)
    (hS : ∀ u ∈ S, ∑ i, ⟪u, ψ i⟫_ℝ ^ 2 / a i ≤ ‖u‖^2)
    {u : E} (hu : u ∈ closure S) :
    ∑ i, ⟪u, ψ i⟫_ℝ ^ 2 / a i ≤ ‖u‖^2 := by
  have hc : IsClosed {u : E | ∑ i, ⟪u, ψ i⟫_ℝ ^ 2 / a i ≤ ‖u‖^2} := by
    apply isClosed_le
    · exact continuous_finsetSum _ (fun i _ =>
        ((continuous_id.inner continuous_const).pow 2).div_const (a i))
    · exact continuous_norm.pow 2
  exact hc.closure_subset_iff.mpr hS hu
theorem variance_from_dense_tests (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ψ : ι → E) (S : Set E) (hSdense : Dense S)
    (hS : ∀ u ∈ S, ∑ i, ⟪u, ψ i⟫_ℝ ^ 2 / a i ≤ ‖u‖^2)
    (b : ι → ℝ) :
    ‖∑ i, b i • ψ i‖^2 ≤ ∑ i, b i^2 * a i := by
  let u : E := ∑ i, b i • ψ i
  have hdu := extend_dual_bound a ψ S hS (hSdense u)
  have hpair : (∑ i, b i * ⟪u, ψ i⟫_ℝ) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change (∑ i, b i * ⟪u, ψ i⟫_ℝ) = ⟪u, ∑ i, b i • ψ i⟫_ℝ
    simp only [inner_sum, inner_smul_right]
  have hc := weighted_coefficient_cs a b (fun i => ⟪u, ψ i⟫_ℝ) ha
  rw [hpair] at hc
  have hnon : 0 ≤ ∑ i, b i^2 * a i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (ha i).le)
  have hh := mul_le_mul_of_nonneg_left hdu hnon
  change ‖u‖^2 ≤ _
  by_cases hu : ‖u‖^2 = 0
  · simpa only [hu] using hnon
  · have hp : 0 < ‖u‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu)
    nlinarith
end VarianceDuality
namespace DualEnergy
open MeasureTheory Matrix WeightedCalculus MomentCoordinates MomentDifferential MomentEquation
  IntegratedTensor TargetCoordinates FullTensor MomentMatrix TensorEstimate
open scoped BigOperators ContDiff
variable {ι : Type*} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]
lemma compact_dual_generic {φ V f : Space ι → ℝ} (ψ : κ → Space ι → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hpos : ∀ z, (hess φ z).PosDef) (hψpos : ∀ i x, (hess (ψ i) x).PosSemidef)
    {c Z q : ℝ} (hZ : 0 < Z) [IsFiniteMeasure (targetMeasure μ V Z)] (hq : 1 < q)
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmap : Measure.map (grad φ) (sourceMeasure μ φ) = targetMeasure μ V Z)
    (hiψ : ∀ i, Integrable (ψ i) (targetMeasure μ V Z))
    (hmean : ∀ i, 0 < ∫ x, ψ i x ∂targetMeasure μ V Z)
    (hEuler : ∀ i x, (∑ j, x j*pd j (ψ i) x) = q*ψ i x)
    (hHessEuler : ∀ i x j, (∑ k, hess (ψ i) x j k*x k) = (q-1)*pd j (ψ i) x)
    (hmi : ∀ i, Integrable (fun x => (tau Φ φ x*hess (ψ i) x).trace) (targetMeasure μ V Z))
    (hm : ∀ i, (∫ x, (tau Φ φ x*hess (ψ i) x).trace ∂targetMeasure μ V Z) =
      q*(∫ x, ψ i x ∂targetMeasure μ V Z))
    (hrem : ∀ x, (hess V x-∑ i, hess (ψ i) x).PosSemidef) :
    (∑ i, (∫ x, ψ i x*divergence V basis (wField Φ φ f) x ∂targetMeasure μ V Z)^2 /
      (∫ x, ψ i x ∂targetMeasure μ V Z)) ≤
      ∫ x, (divergence V basis (wField Φ φ f) x)^2 ∂targetMeasure μ V Z := by
  apply VarianceDuality.combine_energies
    (e₁:=fun i => ∫ x, hEnergy Φ φ (ψ i) f x ∂targetMeasure μ V Z)
    (e₂:=fun i => ∫ x, wEnergy (ψ i) (wField Φ φ f) x ∂targetMeasure μ V Z) q
  · exact hq
  · exact hmean
  · intro i
    have hc := first_cs μ hφ hV hf hfc (hψ i) hpos (hψpos i) hZ heq Φ hΦ hInv (hmi i)
    rw [hm i] at hc
    exact hc
  · intro i
    have hc := second_cs μ hφ hV hf hfc (hψ i) hpos (hψpos i) hZ heq Φ hΦ hInv
      (hiψ i) (hEuler i) (hHessEuler i)
    simpa only [mul_assoc] using hc
  · exact discard_energy μ ψ hφ hV hf hfc hψ hpos hrem hZ heq Φ hΦ hInv hmap
end DualEnergy
namespace MomentSlab
open MeasureTheory WeightedCalculus MomentCoordinates MomentDifferential MomentEquation
  IntegratedTensor TargetCoordinates FullTensor MomentMatrix TensorEstimate DualEnergy SoftSlab
open scoped BigOperators ContDiff
variable {ι : Type*} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
theorem summand_trace_moment {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ)
    {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hpos : ∀ z, (hess φ z).PosDef)
    (hupper : ∀ z, ((4/ε) • (1 : Matrix ι ι ℝ)-hess φ z).PosSemidef)
    (heq : ∀ z, Real.log (hess φ z).det = potential ε p h (q+2) (grad φ z)+
      Real.log (∫ x, Real.exp (-potential ε p h (q+2) x))-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i : κ) :
    Integrable (fun x => (tau Φ φ x*hess (summand (p i) (h i) (q+2)) x).trace) (law ε p h (q+2)) ∧
      (∫ x, (tau Φ φ x*hess (summand (p i) (h i) (q+2)) x).trace ∂law ε p h (q+2)) =
        ((q+2:ℕ):ℝ)*(∫ x, summand (p i) (h i) (q+2) x ∂law ε p h (q+2)) := by
  have hqe : Even (q+2) := hq.add even_two
  let : IsProbabilityMeasure (law ε p h (q+2)) := potential_probability hqe hε p h
  apply homogeneous_trace_moment volume hφ (smooth_potential ε p h (q+2))
    (smooth_summand (p i) (h i) (q+2)) hpos (potential_partition_pos hqe hε p h)
    (div_nonneg (by norm_num) hε.le) hupper heq Φ hΦ hInv
  · exact fun j => integrable_pd_summand hqe hε p h (p i) (h i) (q+2) j
  · exact fun j => integrable_x_pd_summand hqe hε p h (p i) (h i) (q+2) j
  · exact fun j k => integrable_hess_summand hqe hε p h (p i) (h i) q j k
  · exact euler_summand (p i) (h i) (q+1)
theorem compact_dual_bound {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) (hp : ∀ i, p i ≠ 0) (hh : ∀ i, 0 < h i)
    {φ f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hpos : ∀ z, (hess φ z).PosDef)
    (hupper : ∀ z, ((4/ε) • (1 : Matrix ι ι ℝ)-hess φ z).PosSemidef)
    (heq : ∀ z, Real.log (hess φ z).det = potential ε p h (q+2) (grad φ z)+
      Real.log (∫ x, Real.exp (-potential ε p h (q+2) x))-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmap : Measure.map (grad φ) (sourceMeasure volume φ) = law ε p h (q+2)) :
    (∑ i, (∫ x, summand (p i) (h i) (q+2) x *
        divergence (potential ε p h (q+2)) basis (wField Φ φ f) x ∂law ε p h (q+2))^2 /
      (∫ x, summand (p i) (h i) (q+2) x ∂law ε p h (q+2))) ≤
      ∫ x, (divergence (potential ε p h (q+2)) basis (wField Φ φ f) x)^2 ∂law ε p h (q+2) := by
  let V := potential ε p h (q+2)
  let Z := ∫ x, Real.exp (-V x)
  let ψ (i : κ) := summand (p i) (h i) (q+2)
  have hqe : Even (q+2) := hq.add even_two
  have hV : ContDiff ℝ ∞ V := smooth_potential ε p h (q+2)
  have hZ : 0 < Z := potential_partition_pos hqe hε p h
  have hψ (i : κ) : ContDiff ℝ ∞ (ψ i) := smooth_summand (p i) (h i) (q+2)
  have hψpos (i : κ) (x : Space ι) : (hess (ψ i) x).PosSemidef := hess_summand_posSemidef hq (p i) (h i) x
  let : IsProbabilityMeasure (targetMeasure volume V Z) := potential_probability hqe hε p h
  have hhom (i : κ) (x : Space ι) : (∑ j, x j*pd j (ψ i) x) = ((q+2:ℕ):ℝ)*ψ i x :=
    euler_summand (p i) (h i) (q+1) x
  have hhom₂ (i : κ) (x : Space ι) (j : ι) :
      (∑ k, hess (ψ i) x j k*x k) = (((q+2:ℕ):ℝ)-1)*pd j (ψ i) x :=
    by
      have he : (((q+2:ℕ):ℝ)-1) = ((q+1:ℕ):ℝ) := by push_cast; ring
      rw [he]
      exact hessian_euler (p i) (h i) q x j
  have hm (i : κ) := summand_trace_moment hq hε p h hφ hpos hupper heq Φ hΦ hInv i
  apply compact_dual_generic (q := ((q+2 : ℕ) : ℝ)) (φ := φ) (V := V) (f := f)
    (Z := Z) (c := Real.log Z) volume ψ hφ hV hf hfc hψ hpos hψpos hZ
    (by exact_mod_cast (show 1 < q+2 by omega)) heq Φ hΦ hInv hmap
  · exact fun i => integrable_summand hqe hε p h (p i) (h i) (q+2)
  · exact fun i => mean_summand_pos hqe hε p h (hp i) (ne_of_gt (hh i)) hqe
  · exact hhom
  · exact hhom₂
  · exact fun i => (hm i).1
  · exact fun i => (hm i).2
  · intro x
    change (hess (potential ε p h (q+2)) x-∑ i, hess (ψ i) x).PosSemidef
    rw [hess_potential]
    change (ε • (1 : Matrix ι ι ℝ)+(∑ i, hess (ψ i) x)-(∑ i, hess (ψ i) x)).PosSemidef
    rw [add_sub_cancel_right]
    exact Matrix.PosSemidef.one.smul hε.le
end MomentSlab
namespace LpVariance
open MeasureTheory
open scoped InnerProductSpace
variable {X : Type*} {ι : Type*} [MeasurableSpace X] [Fintype ι]
variable (μ : Measure X)
lemma lp_inner (f g : Lp ℝ 2 μ) : inner ℝ f g = ∫ x, f x*g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [real_inner_comm]
  rfl
lemma lp_norm_sq (f : Lp ℝ 2 μ) : ‖f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,lp_inner]
  simp only [sq]
lemma toLp_inner {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x*g x ∂μ := by
  rw [lp_inner]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]
lemma toLp_norm_sq {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,toLp_inner]
  simp only [sq]
theorem integral_dual_extend (a : ι → ℝ) (ψ : ι → X → ℝ) (hψ : ∀ i, MemLp (ψ i) 2 μ)
    (S : Set (Lp ℝ 2 μ))
    (hS : ∀ u ∈ S, (∑ i, (∫ x, u x*ψ i x ∂μ)^2/a i) ≤ ∫ x, (u x)^2 ∂μ)
    {F : X → ℝ} (hF : MemLp F 2 μ) (hclosure : hF.toLp F ∈ closure S) :
    (∑ i, (∫ x, F x*ψ i x ∂μ)^2/a i) ≤ ∫ x, (F x)^2 ∂μ := by
  have hd := VarianceDuality.extend_dual_bound a (fun i => (hψ i).toLp (ψ i)) S (by
    intro u hu
    have hi (i : ι) : inner ℝ u ((hψ i).toLp (ψ i)) = ∫ x, u x*ψ i x ∂μ := by
      rw [lp_inner]
      apply integral_congr_ae
      filter_upwards [(hψ i).coeFn_toLp] with x hx
      rw [hx]
    simp_rw [hi,lp_norm_sq]
    exact hS u hu) hclosure
  simpa only [toLp_inner,toLp_norm_sq] using hd
variable [IsProbabilityMeasure μ]
public def sumPotential (ψ : ι → X → ℝ) (b : ι → ℝ) (x : X) : ℝ := ∑ i, b i*ψ i x
public def centered (f : X → ℝ) (x : X) : ℝ := f x-∫ y, f y ∂μ
omit [IsProbabilityMeasure μ] in
lemma sum_memLp (ψ : ι → X → ℝ) (hψ : ∀ i, MemLp (ψ i) 2 μ) (b : ι → ℝ) :
    MemLp (sumPotential ψ b) 2 μ := by
  apply memLp_finsetSum
  intro i _
  exact (hψ i).const_mul (b i)
lemma centered_memLp {f : X → ℝ} (hf : MemLp f 2 μ) : MemLp (centered μ f) 2 μ :=
  hf.sub (memLp_const _)
lemma centered_integral {f : X → ℝ} (hf : Integrable f μ) : (∫ x, centered μ f x ∂μ)=0 := by
  change (∫ x, f x-(∫ y, f y ∂μ) ∂μ)=0
  rw [integral_sub hf (integrable_const _),integral_const]
  simp
lemma centered_sq {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (centered μ f x)^2 ∂μ) = (∫ x, (f x)^2 ∂μ)-(∫ x, f x ∂μ)^2 := by
  have hfi : Integrable f μ := MemLp.integrable (by norm_num) hf
  have he (x : X) : (centered μ f x)^2 = (f x)^2-(2*(∫ y, f y ∂μ))*f x+(∫ y, f y ∂μ)^2 := by
    dsimp [centered]
    ring
  simp_rw [he]
  rw [integral_add (f:=fun x => (f x)^2-(2*(∫ y, f y ∂μ))*f x)
      (g:=fun _ => (∫ y, f y ∂μ)^2)
      (hf.integrable_sq.sub (hfi.const_mul _)) (integrable_const _),
    integral_sub hf.integrable_sq (hfi.const_mul _),integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  ring
lemma centered_pair_sum (ψ : ι → X → ℝ) (hψ : ∀ i, MemLp (ψ i) 2 μ) (b : ι → ℝ) :
    (∑ i, b i*(∫ x, centered μ (sumPotential ψ b) x*ψ i x ∂μ)) =
      ∫ x, (centered μ (sumPotential ψ b) x)^2 ∂μ := by
  let F := sumPotential ψ b
  have hF : MemLp F 2 μ := sum_memLp μ ψ hψ b
  have hC := centered_memLp μ hF
  have hCi : Integrable (centered μ F) μ := MemLp.integrable (by norm_num) hC
  have hpair : (∫ x, centered μ F x*F x ∂μ) = ∫ x, (centered μ F x)^2 ∂μ := by
    have he (x : X) : centered μ F x*F x = (centered μ F x)^2 + (∫ y, F y ∂μ)*centered μ F x := by
      dsimp [centered]
      ring
    simp_rw [he]
    rw [integral_add hC.integrable_sq (hCi.const_mul _),integral_const_mul,
      centered_integral μ (MemLp.integrable (by norm_num) hF)]
    ring
  rw [← hpair]
  change _ = ∫ x, centered μ F x*(∑ i, b i*ψ i x) ∂μ
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => by
    simpa only [Pi.mul_apply,mul_left_comm] using (hC.integrable_mul (hψ i)).const_mul (b i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring
theorem variance_of_centered_dual (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ψ : ι → X → ℝ) (hψ : ∀ i, MemLp (ψ i) 2 μ) (b : ι → ℝ)
    (hd : (∑ i, (∫ x, centered μ (sumPotential ψ b) x*ψ i x ∂μ)^2/a i) ≤
      ∫ x, (centered μ (sumPotential ψ b) x)^2 ∂μ) :
    (∫ x, (sumPotential ψ b x)^2 ∂μ)-(∫ x, sumPotential ψ b x ∂μ)^2 ≤ ∑ i, b i^2*a i := by
  let d (i : ι) := ∫ x, centered μ (sumPotential ψ b) x*ψ i x ∂μ
  let v := ∫ x, (centered μ (sumPotential ψ b) x)^2 ∂μ
  have hv : 0 ≤ v := integral_nonneg (fun x => sq_nonneg _)
  have hpair : (∑ i, b i*d i)=v := centered_pair_sum μ ψ hψ b
  have hc := VarianceDuality.weighted_coefficient_cs a b d ha
  rw [hpair] at hc
  have hnon : 0 ≤ ∑ i, b i^2*a i := Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (ha i).le)
  have hm := mul_le_mul_of_nonneg_left hd hnon
  have hvbound : v ≤ ∑ i, b i^2*a i := by
    by_cases hv0 : v=0
    · simpa [hv0] using hnon
    · have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      change v^2 ≤ _ at hc
      change _ ≤ (∑ i, b i^2*a i)*v at hm
      nlinarith
  rw [← centered_sq μ (sum_memLp μ ψ hψ b)]
  exact hvbound
end LpVariance
namespace PositiveDensity
open MeasureTheory
variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
lemma isOpenPos (μ : Measure E) [Measure.IsOpenPosMeasure μ] {ρ : E → ℝ}
    (hm : Measurable ρ) (hp : ∀ x, 0 < ρ x) :
    Measure.IsOpenPosMeasure (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) := by
  have hac : μ ≪ μ.withDensity (fun x => ENNReal.ofReal (ρ x)) :=
    withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp hm).aemeasurable
      (Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  constructor
  intro U hU hne hz
  exact hU.measure_ne_zero μ hne (hac hz)
end PositiveDensity
namespace SoftSlab
open MeasureTheory WeightedCalculus MomentCoordinates TargetCoordinates
open scoped ContDiff
variable {ι : Type*} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
omit [DecidableEq ι] in
lemma summand_memLp {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) (v : ι → ℝ) (r : ℝ) (m : ℕ) :
    MemLp (summand v r m) 2 (law ε p h q) := by
  rw [memLp_two_iff_integrable_sq ((smooth_summand v r m).continuous.aestronglyMeasurable)]
  have hi := integrable_summand hq hε p h v r (m*2)
  change Integrable (fun x => (linear v x/r)^(m*2)) _ at hi
  simpa only [summand,pow_mul] using hi
omit [DecidableEq ι] in
lemma potential_nonneg {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 ≤ ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) (x : Space ι) : 0 ≤ potential ε p h q x := by
  apply le_trans _ (potential_lower hq ε p h x)
  exact mul_nonneg (div_nonneg hε (by norm_num)) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
omit [DecidableEq ι] in
lemma law_openPos {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) : Measure.IsOpenPosMeasure (law ε p h q) := by
  apply PositiveDensity.isOpenPos volume
  · exact ((smooth_weight (smooth_potential ε p h q)).div_const _).continuous.measurable
  · exact fun x => div_pos (Real.exp_pos _) (potential_partition_pos hq hε p h)
end SoftSlab
namespace MomentSlab
open MeasureTheory WeightedCalculus MomentCoordinates TargetCoordinates SoftSlab FullTensor
open scoped ContDiff
variable {ι : Type*} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
lemma square_double_divergence {φ V f : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hne : ∀ z, (hess φ z).det ≠ 0) {c : ℝ}
    (heq : ∀ z, Real.log (hess φ z).det = V (grad φ z)+c-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) :
    RealSmoothOperator.operator (MatrixOperator.principal (MomentOperator.tau Φ φ)
      (MomentKernel.smooth_tau hφ Φ hInv)++MatrixOperator.drift)
      (RealSmoothOperator.operator (MatrixOperator.principal (MomentOperator.tau Φ φ)
        (MomentKernel.smooth_tau hφ Φ hInv)++MatrixOperator.drift) f-f) =
      divergence V basis (wField Φ φ f) := by
  rw [MatrixOperator.operator_actual,MatrixOperator.operator_actual,
    MomentKernel.matrix_A_eq,MomentKernel.matrix_A_eq,← MomentKernel.A_eq_density (φ:=φ) hf Φ]
  change DensityEnergy.A (MomentOperator.tau Φ φ) (fun x => MomentOperator.A Φ φ f x-f x) = _
  rw [← MomentKernel.A_eq_density (φ:=φ) ((MomentOperator.smooth_A hφ hf Φ hΦ hInv).sub hf) Φ]
  exact (MomentOperator.double_divergence hφ hV hf hne heq Φ hΦ hInv).symm
lemma range_dual_bound {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) (hp : ∀ i, p i ≠ 0) (hh : ∀ i, 0 < h i)
    {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ z, (hess φ z).PosDef)
    (hupper : ∀ z, ((4/ε) • (1 : Matrix ι ι ℝ)-hess φ z).PosSemidef)
    (heq : ∀ z, Real.log (hess φ z).det = potential ε p h (q+2) (grad φ z)+
      Real.log (∫ x, Real.exp (-potential ε p h (q+2) x))-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmap : Measure.map (grad φ) (sourceMeasure volume φ) = law ε p h (q+2))
    [IsFiniteMeasureOnCompacts (law ε p h (q+2))]
    (u : Lp ℝ 2 (law ε p h (q+2)))
    (hu : u ∈ RealSmoothOperator.squareRange (E:=Space ι) (law ε p h (q+2))
      (MatrixOperator.principal (MomentOperator.tau Φ φ) (MomentKernel.smooth_tau hφ Φ hInv)++
        MatrixOperator.drift)) :
    (∑ i, (∫ x, u x*summand (p i) (h i) (q+2) x ∂law ε p h (q+2))^2 /
      (∫ x, summand (p i) (h i) (q+2) x ∂law ε p h (q+2))) ≤
      ∫ x, (u x)^2 ∂law ε p h (q+2) := by
  obtain ⟨f,rfl⟩ := hu
  have hae := RealSmoothOperator.squareLp_coe (E:=Space ι) (law ε p h (q+2))
    (MatrixOperator.principal (MomentOperator.tau Φ φ) (MomentKernel.smooth_tau hφ Φ hInv)++
        MatrixOperator.drift) f
  rw [square_double_divergence hφ (smooth_potential ε p h (q+2))
    (RealSmoothOperator.tests_smooth f) (fun z => (hpos z).det_pos.ne') heq Φ hΦ hInv] at hae
  have hd := compact_dual_bound hq hε p h hp hh hφ (RealSmoothOperator.tests_smooth f)
    (RealSmoothOperator.tests_compact f) hpos hupper heq Φ hΦ hInv hmap
  convert hd using 1
  · apply Finset.sum_congr rfl
    intro i _
    congr 2
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx,mul_comm]
  · apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
theorem variance_from_moment {q : ℕ} (hq : Even q) {ε : ℝ} (hε : 0 < ε)
    (p : κ → ι → ℝ) (h : κ → ℝ) (hp : ∀ i, p i ≠ 0) (hh : ∀ i, 0 < h i)
    {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ z, (hess φ z).PosDef)
    (hupper : ∀ z, ((4/ε) • (1 : Matrix ι ι ℝ)-hess φ z).PosSemidef)
    (heq : ∀ z, Real.log (hess φ z).det = potential ε p h (q+2) (grad φ z)+
      Real.log (∫ x, Real.exp (-potential ε p h (q+2) x))-φ z)
    (Φ : Space ι ≃ₜ Space ι) (hΦ : (Φ : Space ι → Space ι) = grad φ)
    (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι))
    (hmap : Measure.map (grad φ) (sourceMeasure volume φ) = law ε p h (q+2)) (b : κ → ℝ) :
    (∫ x, (∑ i, b i*summand (p i) (h i) (q+2) x)^2 ∂law ε p h (q+2))-
      (∫ x, ∑ i, b i*summand (p i) (h i) (q+2) x ∂law ε p h (q+2))^2 ≤
      ∑ i, b i^2*(∫ x, summand (p i) (h i) (q+2) x ∂law ε p h (q+2)) := by
  let V := potential ε p h (q+2)
  let Z := ∫ x, Real.exp (-V x)
  let μ := law ε p h (q+2)
  let ψ (i : κ) := summand (p i) (h i) (q+2)
  have hqe := hq.add even_two
  let : IsProbabilityMeasure μ := potential_probability hqe hε p h
  let : Measure.IsOpenPosMeasure μ := law_openPos hqe hε p h
  let : IsProbabilityMeasure (targetMeasure volume V Z) := potential_probability hqe hε p h
  let : Measure.IsOpenPosMeasure (targetMeasure volume V Z) := law_openPos hqe hε p h
  have hψ (i : κ) : MemLp (ψ i) 2 μ := summand_memLp hqe hε p h (p i) (h i) (q+2)
  let F := LpVariance.centered μ (LpVariance.sumPotential ψ b)
  have hF : MemLp F 2 μ := LpVariance.centered_memLp μ (LpVariance.sum_memLp μ ψ hψ b)
  have hFe : ∀ x, F (-x)=F x := by
    intro x
    change (∑ i, b i*ψ i (-x)) - _ = (∑ i, b i*ψ i x) - _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show ψ i (-x)=ψ i x from summand_even hqe (p i) (h i) x]
  have hFc : (∫ x, F x ∂μ)=0 :=
    LpVariance.centered_integral μ (MemLp.integrable (by norm_num) (LpVariance.sum_memLp μ ψ hψ b))
  have hclosure := MomentKernel.centered_even_mem_closure (ι:=ι) (φ:=φ) (V:=V) (Z:=Z)
    (Λ:=4/ε) (m:=0) hφ (smooth_potential ε p h (q+2)) (potential_even hqe ε p h)
    hpos (potential_partition_pos hqe hε p h) (potential_nonneg hqe hε.le p h)
    (div_nonneg (by norm_num) hε.le) hupper heq Φ hΦ hInv hmap hF hFe hFc
  apply LpVariance.variance_of_centered_dual μ (fun i => ∫ x, ψ i x ∂μ)
    (fun i => mean_summand_pos hqe hε p h (hp i) (ne_of_gt (hh i)) hqe) ψ hψ b
  apply LpVariance.integral_dual_extend μ (fun i => ∫ x, ψ i x ∂μ) ψ hψ
    ((RealSmoothOperator.squareRange (E:=Space ι) μ (MatrixOperator.principal (MomentOperator.tau Φ φ)
      (MomentKernel.smooth_tau hφ Φ hInv)++MatrixOperator.drift)) : Set (Lp ℝ 2 μ))
    (fun u hu => range_dual_bound hq hε p h hp hh hφ hpos hupper heq Φ hΦ hInv hmap u hu) hF
  exact hclosure
end MomentSlab
end
end

end OAI


namespace OAI.LogBrunnMinkowski
public def _lbmMilestone_3 : Prop := ∀ (k : ℕ), 3 ≤ k + 3
end OAI.LogBrunnMinkowski

namespace OMA.R_mo_222316_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := OAI.LogBrunnMinkowski._lbmMilestone_3

def H2 : Prop := OAI.LogBrunnMinkowski._lbmMilestone_3 → OAI.LogBrunnMinkowski._scalarB2Target

theorem main : H1 → H2 → OMA.R_mo_222316_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_mo_222316_R1_H2_R1_H1_R1_H2_R1_H2_R1
