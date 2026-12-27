import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set Filter
open scoped ENNReal ProbabilityTheory

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2

noncomputable section

theorem intBounded {P : Type} [MeasurableSpace P] (μ : Measure P)
    [IsFiniteMeasure μ] {f : P → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ p, |f p| ≤ K) : Integrable f μ :=
  (integrable_const K).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hK p)

theorem absMeanLe {P : Type} [MeasurableSpace P] (μ : Measure P)
    [IsProbabilityMeasure μ] {f : P → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ p, |f p| ≤ K) : |∫ p, f p ∂μ| ≤ K := by
  calc
    _ ≤ ∫ p, |f p| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : P, K ∂μ := integral_mono (intBounded μ hf hK).abs (integrable_const _) hK
    _ = K := by simp

theorem energyEq {P : Type} [MeasurableSpace P] (μ : Measure P)
    [IsFiniteMeasure μ] {u v : P → ℝ} (hu : Measurable u) (hv : Measurable v)
    {K : ℝ} (hKu : ∀ p, |u p| ≤ K) (hKv : ∀ p, |v p| ≤ K)
    (hSq : (∫ p, u p ^ 2 ∂μ) = ∫ p, v p ^ 2 ∂μ)
    (hMix : (∫ p, u p * v p ∂μ) = ∫ p, v p ^ 2 ∂μ) :
    u =ᵐ[μ] v := by
  have hb (p : P) : |u p - v p| ≤ K + K := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add (hKu p) (by simpa using hKv p))
  have hm (f g : P → ℝ) (hf : ∀ p, |f p| ≤ K) (hg : ∀ p, |g p| ≤ K) (p : P) :
      |f p * g p| ≤ K * K :=
    (abs_mul _ _).trans_le (mul_le_mul (hf p) (hg p) (abs_nonneg _) ((abs_nonneg _).trans (hf p)))
  have hU := intBounded μ (hu.mul hu) (hm u u hKu hKu)
  have hV := intBounded μ (hv.mul hv) (hm v v hKv hKv)
  have hUV := intBounded μ (hu.mul hv) (hm u v hKu hKv)
  have hI : Integrable (fun p => (u p - v p) ^ 2) μ := by
    apply intBounded μ ((hu.sub hv).pow_const 2)
    intro p
    rw [pow_two, abs_mul]
    exact mul_le_mul (hb p) (hb p) (abs_nonneg _) ((abs_nonneg _).trans (hb p))
  have he : (∫ p, (u p - v p) ^ 2 ∂μ) = 0 := by
    have hPoly : (fun p => (u p - v p) ^ 2) =
        fun p => (u p * u p - 2 * (u p * v p)) + v p * v p := by
      funext p
      ring
    rw [hPoly]
    have hAdd := integral_add (hU.sub (hUV.const_mul 2)) hV
    have hSub := integral_sub hU (hUV.const_mul 2)
    simp only [Pi.sub_apply, Pi.mul_apply, integral_const_mul] at hAdd hSub
    rw [hAdd, hSub]
    simp only [pow_two] at hSq hMix
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (u p - v p)) hI).mp he]
    with p hp
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)

theorem haarLeft {A : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [IsTopologicalGroup A] {μ ξ : Measure A}
    [ξ.IsHaarMeasure] (h : μ ≪ ξ) (h' : ξ ≪ μ) (a : A) :
    Measure.QuasiMeasurePreserving (fun b : A => a * b) μ μ := by
  have ha := measurePreserving_mul_left ξ a
  refine ⟨ha.measurable, ?_⟩
  have hh := h.map ha.measurable
  rw [ha.map_eq] at hh
  exact hh.trans h'

theorem jointHaarLeft {L R : Type} [Group L] [Group R] [TopologicalSpace L]
    [TopologicalSpace R] [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    [IsTopologicalGroup L] [IsTopologicalGroup R] [SecondCountableTopology L]
    [SecondCountableTopology R] [LocallyCompactSpace L] [LocallyCompactSpace R]
    {μ ξ : Measure L} {ν ζ : Measure R} [ξ.IsHaarMeasure] [ζ.IsHaarMeasure]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : μ ≪ ξ) (hm' : ξ ≪ μ) (hn : ν ≪ ζ) (hn' : ζ ≪ ν) (a : L × R) :
    Measure.QuasiMeasurePreserving (fun b : L × R => a * b) (μ.prod ν) (μ.prod ν) := by
  have hL := haarLeft hm hm' a.1
  have hR := haarLeft hn hn' a.2
  refine ⟨hL.measurable.prodMap hR.measurable, ?_⟩
  change (μ.prod ν).map (Prod.map (a.1 * ·) (a.2 * ·)) ≪ μ.prod ν
  rw [← Measure.map_prod_map _ _ hL.measurable hR.measurable]
  exact hL.absolutelyContinuous.prod hR.absolutelyContinuous

theorem invariantEverywhere {A Y C : Type} [Group A] [MeasurableSpace A]
    [MeasurableSpace Y] [MulAction A Y] {μ : Measure A} [IsProbabilityMeasure μ]
    {η : Measure Y} {f : Y → C}
    (hLeft : ∀ a : A, Measure.QuasiMeasurePreserving (fun b : A => a * b) μ μ)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η)
    (h : ∀ᵐ a ∂μ, ∀ᵐ y ∂η, f (a • y) = f y) :
    ∀ a : A, ∀ᵐ y ∂η, f (a • y) = f y := by
  intro a
  obtain ⟨b, hb, hab⟩ := (h.and ((hLeft a).ae h)).exists
  have hh : ∀ᵐ y ∂η, f (a • (b • y)) = f (b • y) := by
    filter_upwards [hb, hab] with y hby haby
    exact (by simpa only [mul_smul] using haby : f (a • (b • y)) = f y).trans hby.symm
  have h' := (hNS b⁻¹).ae hh
  change ∀ᵐ y ∂η, f (a • (b • (b⁻¹ • y))) = f (b • (b⁻¹ • y)) at h'
  simpa only [smul_inv_smul] using h'

theorem integralPreserving {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
    {μ : Measure P} {ν : Measure Q} {f : P → Q} (h : MeasurePreserving f μ ν)
    {g : Q → ℝ} (hg : Measurable g) :
    (∫ p, g (f p) ∂μ) = ∫ q, g q ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

theorem absSubBound (u v : ℝ) : |u - v| ≤ |u| + |v| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)

-- Stationarity forces the bounded density to have zero squared change.
theorem stationaryUnique {A Y : Type} [Group A] [MeasurableSpace A]
    [MeasurableSpace Y] [MulAction A Y] [MeasurableSMul₂ A Y]
    (μ : Measure A) [IsProbabilityMeasure μ] (β : ProbabilityMeasure Y)
    (η : Measure Y) [IsProbabilityMeasure η]
    (hLeft : ∀ a : A, Measure.QuasiMeasurePreserving (fun b : A => a * b) μ μ)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) (β : Measure Y) (β : Measure Y))
    (hReflect : ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ y, |f y| ≤ K) → ∀ K : ℝ,
      (∀ a : A, |∫ y, f (a • y) ∂(β : Measure Y)| ≤ K) →
      ∀ᵐ y ∂(β : Measure Y), |f y| ≤ K)
    (hηβ : η ≪ (β : Measure Y))
    (hβ : (μ.prod (β : Measure Y)).map (fun p : A × Y => p.1 • p.2) = β)
    (hη : (μ.prod η).map (fun p : A × Y => p.1 • p.2) = η) :
    η = β := by
  let βY : Measure Y := β
  let mix := βY + η
  let act : A × Y → Y := fun p => p.1 • p.2
  have hact : Measurable act := measurable_smul
  have hMixStat : (μ.prod mix).map act = mix := by
    dsimp only [mix]
    rw [Measure.prod_add, Measure.map_add _ _ hact, hβ, hη]
  have hle : βY ≤ mix := Measure.le_add_right le_rfl
  have hBaseToMix := Measure.absolutelyContinuous_of_le hle
  have hMixToBase : mix ≪ βY := Measure.AbsolutelyContinuous.add_left_iff.mpr ⟨Measure.AbsolutelyContinuous.rfl, hηβ⟩
  let r : Y → ℝ≥0∞ := βY.rnDeriv mix
  let g : Y → ℝ := fun y => min (r y).toReal 1
  have hg : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
  have hg₀ (y : Y) : 0 ≤ g y := le_min ENNReal.toReal_nonneg zero_le_one
  have hg₁ (y : Y) : |g y| ≤ 1 := (abs_of_nonneg (hg₀ y)).trans_le (min_le_right _ _)
  have hgr : g =ᵐ[mix] fun y => (r y).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hle] with y hy
    exact min_eq_left (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy)
  have hA : MeasurePreserving act (μ.prod mix) mix := ⟨hact, hMixStat⟩
  have hS : MeasurePreserving (Prod.snd : A × Y → Y) (μ.prod mix) mix :=
    measurePreserving_snd
  have hAβ : MeasurePreserving act (μ.prod βY) βY := ⟨hact, hβ⟩
  have hintegral (f : Y → ℝ) :
      (∫ y, g y * f y ∂mix) = ∫ y, f y ∂βY := by
    rw [integral_congr_ae (hgr.mono (fun y hy => congrArg (fun x => x * f y) hy))]
    exact integral_toReal_rnDeriv_mul hBaseToMix
  have hProd :
      (∫ p : A × Y, g p.2 * g (act p) ∂μ.prod mix) =
        ∫ p : A × Y, g (act p) ∂μ.prod βY := by
    have H : μ.prod βY = (μ.prod mix).withDensity (r ∘ Prod.snd) := by
      rw [← Measure.withDensity_rnDeriv_eq _ _ hBaseToMix, prod_withDensity_right (Measure.measurable_rnDeriv _ _)]
      rfl
    conv_rhs =>
      rw [H, integral_withDensity_eq_integral_toReal_smul
        ((Measure.measurable_rnDeriv _ _).comp measurable_snd)
        (hS.quasiMeasurePreserving.ae (Measure.rnDeriv_lt_top βY mix))]
    apply integral_congr_ae
    filter_upwards [hS.quasiMeasurePreserving.ae hgr] with p hp
    simp only [Function.comp_apply, smul_eq_mul]
    rw [hp]
  have hi : (∫ p : A × Y, g p.2 * g (act p) ∂μ.prod mix) =
        ∫ p : A × Y, g (act p) ^ 2 ∂μ.prod mix := by
    rw [hProd, integralPreserving hAβ hg, ← hintegral g]
    simpa only [pow_two, Pi.mul_apply] using (integralPreserving hA (hg.mul hg)).symm
  have hAE := energyEq (μ.prod mix) (hg.comp measurable_snd) (hg.comp hact)
    (fun p => hg₁ p.2) (fun p => hg₁ (act p))
    ((integralPreserving hS (hg.pow_const 2)).trans
      (integralPreserving hA (hg.pow_const 2)).symm) hi
  have hG : ∀ a : A, ∀ᵐ y ∂βY, g (a • y) = g y :=
    invariantEverywhere hLeft hNS ((Measure.ae_ae_of_ae_prod hAE.symm).mono
      fun _ h => hBaseToMix.ae_le h)
  let c : ℝ := ∫ y, g y ∂βY
  have hcAE : g =ᵐ[βY] fun _ => c := by
    have h := hReflect (fun y => g y - c) (hg.sub measurable_const)
      ⟨1 + |c|, fun y => (absSubBound _ _).trans (add_le_add_left (hg₁ y) _)⟩ 0
      (fun a => by
        have hshift : (fun y => g (a • y) - c) =ᵐ[βY] fun y => g y - c :=
          (hG a).mono fun y hy => congrArg (· - c) hy
        rw [integral_congr_ae hshift, integral_sub (intBounded βY hg hg₁) (integrable_const c)]
        simp [c, βY])
    exact h.mono fun y hy => sub_eq_zero.mp (abs_nonpos_iff.mp hy)
  have hcMix : g =ᵐ[mix] fun _ => c := hMixToBase.ae_le hcAE
  have hβeq : βY = ENNReal.ofReal c • mix := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hBaseToMix, ← withDensity_const]
    apply withDensity_congr_ae
    filter_upwards [hgr, hcMix, Measure.rnDeriv_lt_top βY mix] with y hy hy' hy''
    rw [← hy', hy, ENNReal.ofReal_toReal hy''.ne]
  have hc : ENNReal.ofReal c = (2 : ℝ≥0∞)⁻¹ := by
    have H := congrArg (fun m : Measure Y => m univ) hβeq
    simp [mix, βY] at H
    apply ENNReal.eq_inv_of_mul_eq_one_left
    rw [mul_two]
    exact H.symm
  have hsum : βY + βY = βY + η := by
    calc
      βY + βY = (2 : ℝ≥0∞) • βY := by rw [two_smul]
      _ = βY + η := by
        nth_rw 1 [hβeq]
        rw [hc, smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_smul]
  exact le_antisymm (Measure.le_of_add_le_add_left hsum.ge)
    (Measure.le_of_add_le_add_left hsum.le)

def step {B A Y : Type} [MeasurableSpace B] [MeasurableSpace Y] [SMul A Y]
    (i : B → A) (μ : Measure B) (η : Measure Y) : Measure Y :=
  (μ.prod η).map (fun p : B × Y => i p.1 • p.2)

theorem stepMeasurable {B A Y : Type} [MeasurableSpace B] [MeasurableSpace A]
    [MeasurableSpace Y] [SMul A Y] [MeasurableSMul₂ A Y] {i : B → A} (hi : Measurable i) :
    Measurable (fun p : B × Y => i p.1 • p.2) :=
  (hi.comp measurable_fst).smul measurable_snd

theorem stepProb {B A Y : Type} [MeasurableSpace B] [MeasurableSpace A]
    [MeasurableSpace Y] [SMul A Y] [MeasurableSMul₂ A Y] {i : B → A} (hi : Measurable i)
    (μ : Measure B) (η : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    IsProbabilityMeasure (step i μ η) :=
  Measure.isProbabilityMeasure_map (stepMeasurable hi).aemeasurable

theorem stepAC {B A Y : Type} [MeasurableSpace B] [MeasurableSpace A]
    [MeasurableSpace Y] [SMul A Y] [MeasurableSMul₂ A Y] {i : B → A} (hi : Measurable i)
    (μ : Measure B) (β : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure β]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) β β) :
    step i μ β ≪ β := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_
  rw [step, Measure.map_apply (stepMeasurable hi) hs, Measure.prod_apply (hs.preimage (stepMeasurable hi))]
  refine (lintegral_congr_ae (Eventually.of_forall fun b => ?_)).trans (lintegral_zero)
  change β ((i b • ·) ⁻¹' s) = 0
  rw [← Measure.map_apply (hNS (i b)).measurable hs]
  exact (hNS (i b)).absolutelyContinuous hzero

theorem stepComp {B D A Y : Type} [Group A] [MeasurableSpace B] [MeasurableSpace D]
    [MeasurableSpace A] [MeasurableSpace Y] [MulAction A Y] [MeasurableSMul₂ A Y]
    {i : B → A} {j : D → A} (hi : Measurable i) (hj : Measurable j)
    (μ : Measure B) (ν : Measure D) (η : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η] :
    step i μ (step j ν η) = step (fun p : B × D => i p.1 * j p.2) (μ.prod ν) η := by
  let fj : D × Y → Y := fun p => j p.1 • p.2
  have hfj : Measurable fj := stepMeasurable hj
  have hProd : μ.prod ((ν.prod η).map fj) =
      (μ.prod (ν.prod η)).map (Prod.map id fj) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ (ν.prod η) measurable_id hfj
  change (μ.prod ((ν.prod η).map fj)).map (fun p : B × Y => i p.1 • p.2) = _
  rw [hProd, Measure.map_map (stepMeasurable hi) (measurable_id.prodMap hfj)]
  have hassoc := measurePreserving_prodAssoc μ ν η
  rw [← hassoc.map_eq, Measure.map_map ((stepMeasurable hi).comp (measurable_id.prodMap hfj))
    hassoc.measurable]
  change ((μ.prod ν).prod η).map _ = ((μ.prod ν).prod η).map _
  apply congrArg (fun f => ((μ.prod ν).prod η).map f)
  funext p
  exact (mul_smul (i p.1.1) (j p.1.2) p.2).symm

theorem stepComm {B D A Y : Type} [Group A] [MeasurableSpace B] [MeasurableSpace D]
    [MeasurableSpace A] [MeasurableSpace Y] [MulAction A Y] [MeasurableSMul₂ A Y]
    {i : B → A} {j : D → A} (hi : Measurable i) (hj : Measurable j)
    (μ : Measure B) (ν : Measure D) (η : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hc : ∀ b d, Commute (i b) (j d)) :
    step i μ (step j ν η) = step j ν (step i μ η) := by
  rw [stepComp hi hj, stepComp hj hi]
  let f : (D × B) × Y → Y := fun p => (j p.1.1 * i p.1.2) • p.2
  have hf : Measurable f := by
    have hEq : f = fun p => j p.1.1 • (i p.1.2 • p.2) := by
      funext p
      exact mul_smul _ _ _
    rw [hEq]
    exact (hj.comp measurable_fst.fst).smul ((hi.comp measurable_fst.snd).smul measurable_snd)
  let e : (B × D) × Y → (D × B) × Y := Prod.map Prod.swap id
  have he : Measurable e := measurable_swap.prodMap measurable_id
  have hmap : ((μ.prod ν).prod η).map e = (ν.prod μ).prod η := by
    rw [show e = Prod.map Prod.swap id from rfl, ← Measure.map_prod_map _ _ measurable_swap measurable_id,
      Measure.measurePreserving_swap.map_eq, Measure.map_id]
  change _ = ((ν.prod μ).prod η).map f
  rw [← hmap, Measure.map_map hf he]
  change ((μ.prod ν).prod η).map _ = ((μ.prod ν).prod η).map _
  apply congrArg (fun f => ((μ.prod ν).prod η).map f)
  funext p
  exact congrArg (· • p.2) (hc p.1.1 p.1.2).eq

theorem marginalStationarity {L R Y : Type} [Group L] [Group R]
    [MeasurableSpace L] [MeasurableSpace R] [MeasurableSpace Y]
    [MulAction (L × R) Y] [MeasurableSMul₂ (L × R) Y]
    (μ : Measure L) (ν : Measure R) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (β : ProbabilityMeasure Y)
    (hLeft : ∀ a : L × R, Measure.QuasiMeasurePreserving (fun b : L × R => a * b)
      (μ.prod ν) (μ.prod ν))
    (hNS : ∀ a : L × R, Measure.QuasiMeasurePreserving (a • ·) (β : Measure Y) (β : Measure Y))
    (hReflect : ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ y, |f y| ≤ K) → ∀ K : ℝ,
      (∀ a : L × R, |∫ y, f (a • y) ∂(β : Measure Y)| ≤ K) →
      ∀ᵐ y ∂(β : Measure Y), |f y| ≤ K)
    (hStat : step id (μ.prod ν) (β : Measure Y) = β) :
    step (fun l : L => (l, (1 : R))) μ (β : Measure Y) = β ∧
      step (fun r : R => ((1 : L), r)) ν (β : Measure Y) = β := by
  let i : L → L × R := fun l => (l, 1)
  let j : R → L × R := fun r => (1, r)
  have hi : Measurable i := measurable_id.prodMk measurable_const
  have hj : Measurable j := measurable_const.prodMk measurable_id
  have hComm (l : L) (r : R) : Commute (i l) (j r) := by
    change (l * 1, 1 * r) = (1 * l, r * 1)
    simp
  have hEq (η : Measure Y) [IsFiniteMeasure η] :
      step i μ (step j ν η) = step id (μ.prod ν) η := by
    rw [stepComp hi hj]
    congr 1
    funext p
    simp [i, j]
  let ηL := step i μ (β : Measure Y)
  let ηR := step j ν (β : Measure Y)
  letI : IsProbabilityMeasure ηL := stepProb hi μ (β : Measure Y)
  letI : IsProbabilityMeasure ηR := stepProb hj ν (β : Measure Y)
  have hL : step id (μ.prod ν) ηL = ηL := by
    rw [← hEq ηL]
    change step i μ (step j ν (step i μ (β : Measure Y))) = ηL
    rw [← stepComm hi hj _ _ _ hComm, hEq, hStat]
  have hR : step id (μ.prod ν) ηR = ηR := by
    rw [← hEq ηR, stepComm hi hj _ _ _ hComm]
    change step j ν (step i μ (step j ν (β : Measure Y))) = ηR
    rw [hEq, hStat]
  exact ⟨stationaryUnique _ β ηL hLeft hNS hReflect (stepAC hi μ _ hNS) hStat hL,
    stationaryUnique _ β ηR hLeft hNS hReflect (stepAC hj ν _ hNS) hStat hR⟩

theorem qmpPair {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    {β : Measure Y} {ρ : Measure X} [IsProbabilityMeasure β] [IsProbabilityMeasure ρ]
    {f : Y → Y} {g : X → X} (hf : Measure.QuasiMeasurePreserving f β β)
    (hg : MeasurePreserving g ρ ρ) :
    Measure.QuasiMeasurePreserving (Prod.map f g) (β.prod ρ) (β.prod ρ) := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hg.map_eq]
  exact hf.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl

theorem ergConst {R X : Type} [Group R] [MulAction R X] [MeasurableSpace X]
    (ρ : Measure X) [ErgodicSMul R X ρ] {g : X → ℝ}
    (hg : Measurable g) (hi : ∀ r : R, ∀ᵐ x ∂ρ, g (r • x) = g x) :
    ∃ c : ℝ, g =ᵐ[ρ] fun _ => c := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro s hs
  have h := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := R) (μ := ρ)
    (hg hs) fun r => (hi r).mono fun x hx => by
      change (g (r • x) ∈ s) = (g x ∈ s)
      rw [hx]
  exact eventuallyConst_set.mp h

theorem measurableMean {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    (ρ : Measure X) [SFinite ρ] {f : Y × X → ℝ} (hf : Measurable f) :
    Measurable (fun y => ∫ x, f (y, x) ∂ρ) :=
  hf.stronglyMeasurable.integral_prod_right'.measurable

-- Average over the boundary before applying ergodicity to the slice.
theorem averagedSlice {R A Y X : Type} [Group R] [Group A]
    [MeasurableSpace R] [MeasurableInv R] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace X]
    [MulAction A Y] [MulAction A X] [MeasurableSMul₂ A Y] [MeasurableSMul₂ A X]
    (j : R →* A) (hj : Measurable j) (ν : Measure R) [IsProbabilityMeasure ν]
    (β : Measure Y) (ρ : Measure X) [IsProbabilityMeasure β] [IsProbabilityMeasure ρ]
    [SMulInvariantMeasure A X ρ]
    (hErg : letI : MulAction R X := MulAction.compHom X j; ErgodicSMul R X ρ)
    (hLeft : ∀ r : R, Measure.QuasiMeasurePreserving (fun t : R => r * t) ν ν)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) β β)
    (hStat : step j ν β = β)
    {f : Y × X → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ p, |f p| ≤ K)
    (hinv : ∀ r, ∀ᵐ p ∂β.prod ρ, f (j r • p) = f p)
    (b : A) (hb : ∀ r, Commute b (j r)) :
    ∃ c : ℝ, (fun x => ∫ y, f (b • y, x) ∂β) =ᵐ[ρ] fun _ => c := by
  let g : X → ℝ := fun x => ∫ y, f (b • y, x) ∂β
  have hg : Measurable g :=
    measurableMean β (hf.comp (((measurable_const_smul b).comp measurable_snd).prodMk measurable_fst))
  have hKg (x : X) : |g x| ≤ K :=
    absMeanLe β (hf.comp ((measurable_const_smul b).prodMk measurable_const)) fun y => hK (b • y, x)
  let τ : R × X → X := fun p => (j p.1)⁻¹ • p.2
  have hτ : Measurable τ := by
    have heq : τ = fun p => j p.1⁻¹ • p.2 := by
      funext p
      rw [map_inv]
    rw [heq]
    exact ((hj.comp measurable_inv).comp measurable_fst).smul measurable_snd
  let u : R × X → ℝ := g ∘ τ
  let v : R × X → ℝ := g ∘ Prod.snd
  have hu : Measurable u := hg.comp hτ
  have hv : Measurable v := hg.comp measurable_snd
  have hsquare : (∫ p, u p ^ 2 ∂ν.prod ρ) = ∫ p, v p ^ 2 ∂ν.prod ρ := by
    rw [integral_prod _ (intBounded _ (hu.pow_const 2) (K := K * K) (fun p => by
      rw [pow_two, abs_mul]
      exact mul_le_mul (hKg (τ p)) (hKg (τ p)) (abs_nonneg _) ((abs_nonneg _).trans (hKg (τ p))))),
      integral_prod _ (intBounded _ (hv.pow_const 2) (K := K * K) (fun p => by
        rw [pow_two, abs_mul]
        exact mul_le_mul (hKg p.2) (hKg p.2) (abs_nonneg _) ((abs_nonneg _).trans (hKg p.2))))]
    apply integral_congr_ae (Eventually.of_forall fun r => ?_)
    exact integralPreserving (measurePreserving_smul (j r)⁻¹ ρ) (hg.pow_const 2)
  let F : R × X → ℝ := fun p => ∫ y, f (b • (j p.1 • y), p.2) ∂β
  have hF : Measurable F := by
    exact measurableMean β (hf.comp
      (((measurable_const_smul b).comp (((hj.comp measurable_fst.fst).smul measurable_snd))).prodMk
        measurable_fst.snd))
  have hKF (p : R × X) : |F p| ≤ K :=
    absMeanLe β (hf.comp (((measurable_const_smul b).comp (measurable_const_smul (j p.1))).prodMk
      measurable_const)) fun _ => hK _
  have hFu : F =ᵐ[ν.prod ρ] u := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hF hu)).mpr
    refine Eventually.of_forall fun r => ?_
    have he := (qmpPair (hNS b) (measurePreserving_smul (j r)⁻¹ ρ)).ae (hinv r)
    have hfr : ∀ᵐ p ∂β.prod ρ,
        f (b • (j r • p.1), p.2) = f (b • p.1, (j r)⁻¹ • p.2) := by
      filter_upwards [he] with p hp
      change f (j r • (b • p.1), j r • ((j r)⁻¹ • p.2)) =
        f (b • p.1, (j r)⁻¹ • p.2) at hp
      rwa [smul_inv_smul, ← mul_smul, ← (hb r).eq, mul_smul] at hp
    have hSet : MeasurableSet {p : Y × X |
        f (b • (j r • p.1), p.2) = f (b • p.1, (j r)⁻¹ • p.2)} :=
      measurableSet_eq_fun
        (hf.comp ((((measurable_const_smul b).comp (measurable_const_smul (j r))).comp measurable_fst).prodMk
          measurable_snd))
        (hf.comp (((measurable_const_smul b).comp measurable_fst).prodMk
          ((measurable_const_smul (j r)⁻¹).comp measurable_snd)))
    exact ((Measure.ae_ae_comm hSet).mp (Measure.ae_ae_of_ae_prod hfr)).mono
      fun x hx => integral_congr_ae hx
  have hmean (x : X) : (∫ r, F (r, x) ∂ν) = g x := by
    let k : Y → ℝ := fun y => f (b • y, x)
    have hk : Measurable k := hf.comp ((measurable_const_smul b).prodMk measurable_const)
    have hm : MeasurePreserving (fun p : R × Y => j p.1 • p.2) (ν.prod β) β :=
      ⟨stepMeasurable hj, hStat⟩
    rw [← integral_prod (fun p : R × Y => k (j p.1 • p.2))
      (intBounded _ (hk.comp hm.measurable) (fun _ => hK _))]
    exact integralPreserving hm hk
  have hmix : (∫ p, u p * v p ∂ν.prod ρ) = ∫ p, v p ^ 2 ∂ν.prod ρ := by
    rw [integral_congr_ae (hFu.symm.mono fun p hp => congrArg (· * v p) hp)]
    have hmul (a b : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K) :
        |a * b| ≤ K * K :=
      (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    have hInt : Integrable (fun p => F p * v p) (ν.prod ρ) :=
      intBounded _ (hF.mul hv) (fun p => hmul _ _ (hKF p) (hKg p.2))
    have hIntV : Integrable (fun p => v p ^ 2) (ν.prod ρ) :=
      intBounded _ (hv.pow_const 2) (fun p => by
        rw [pow_two]
        exact hmul _ _ (hKg p.2) (hKg p.2))
    rw [integral_prod_symm _ hInt, integral_prod_symm _ hIntV]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (∫ r, F (r, x) * g x ∂ν) = ∫ _ : R, g x ^ 2 ∂ν
    rw [integral_mul_const, hmean]
    simp [pow_two]
  have hinvInv := Measure.ae_ae_of_ae_prod
    (energyEq _ hu hv (fun _ => hKg _) (fun _ => hKg _) hsquare hmix)
  have hinvPos : ∀ᵐ r ∂ν, ∀ᵐ x ∂ρ, g (j r • x) = g x := by
    filter_upwards [hinvInv] with r hr
    have hh := (measurePreserving_smul (j r) ρ).quasiMeasurePreserving.ae hr
    change ∀ᵐ x ∂ρ, g ((j r)⁻¹ • (j r • x)) = g (j r • x) at hh
    exact hh.mono fun x hx => by simpa only [inv_smul_smul] using hx.symm
  letI : MulAction R X := MulAction.compHom X j
  letI : ErgodicSMul R X ρ := hErg
  exact ergConst ρ hg (invariantEverywhere hLeft
    (fun r => (measurePreserving_smul (j r) ρ).quasiMeasurePreserving) hinvPos)

theorem shiftedSlice {R A Y X : Type} [Group R] [Group A]
    [MeasurableSpace R] [MeasurableInv R] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace X]
    [MulAction A Y] [MulAction A X] [MeasurableSMul₂ A Y] [MeasurableSMul₂ A X]
    (j : R →* A) (hj : Measurable j) (ν : Measure R) [IsProbabilityMeasure ν]
    (β : Measure Y) (ρ : Measure X) [IsProbabilityMeasure β] [IsProbabilityMeasure ρ]
    [SMulInvariantMeasure A X ρ]
    (hErg : letI : MulAction R X := MulAction.compHom X j; ErgodicSMul R X ρ)
    (hLeft : ∀ r : R, Measure.QuasiMeasurePreserving (fun t : R => r * t) ν ν)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) β β)
    (hStat : step j ν β = β)
    (hSplit : ∀ a : A, ∃ (r : R) (b : A), a = j r * b ∧ ∀ t, Commute b (j t))
    {f : Y × X → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ p, |f p| ≤ K)
    (hinv : ∀ r, ∀ᵐ p ∂β.prod ρ, f (j r • p) = f p) (a : A) :
    ∃ c : ℝ, (fun x => ∫ y, f (a • y, x) ∂β) =ᵐ[ρ] fun _ => c := by
  obtain ⟨r, b, rfl, hb⟩ := hSplit a
  obtain ⟨c, hc⟩ := averagedSlice j hj ν β ρ hErg hLeft hNS hStat hf hK hinv b hb
  refine ⟨c, ?_⟩
  have he := (qmpPair (hNS b) (measurePreserving_smul (j r)⁻¹ ρ)).ae (hinv r)
  have hfr : ∀ᵐ p ∂β.prod ρ,
       f ((j r * b) • p.1, p.2) = f (b • p.1, (j r)⁻¹ • p.2) := by
    filter_upwards [he] with p hp
    change f (j r • (b • p.1), j r • ((j r)⁻¹ • p.2)) =
      f (b • p.1, (j r)⁻¹ • p.2) at hp
    simpa only [smul_inv_smul, mul_smul] using hp
  have hSet : MeasurableSet {p : Y × X |
      f ((j r * b) • p.1, p.2) = f (b • p.1, (j r)⁻¹ • p.2)} :=
    measurableSet_eq_fun
      (hf.comp (((measurable_const_smul (j r * b)).comp measurable_fst).prodMk measurable_snd))
      (hf.comp (((measurable_const_smul b).comp measurable_fst).prodMk
        ((measurable_const_smul (j r)⁻¹).comp measurable_snd)))
  have hAE := (Measure.ae_ae_comm hSet).mp (Measure.ae_ae_of_ae_prod hfr)
  filter_upwards [hAE, (measurePreserving_smul (j r)⁻¹ ρ).quasiMeasurePreserving.ae hc]
    with x hx hx'
  exact (integral_congr_ae hx).trans hx'

theorem descentReal {A X Y : Type} [Group A] [MeasurableSpace Y] [MeasurableSpace X]
    [MulAction A Y] [MeasurableSpace A] [MeasurableSMul₂ A Y]
    (β : Measure Y) (ρ : Measure X) [IsProbabilityMeasure β] [IsProbabilityMeasure ρ]
    (hReflect : ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ y, |f y| ≤ K) → ∀ K : ℝ,
      (∀ a : A, |∫ y, f (a • y) ∂β| ≤ K) →
      ∀ᵐ y ∂β, |f y| ≤ K)
    {f : Y × X → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ p, 0 ≤ f p ∧ f p ≤ K)
    (hAvg : ∀ a : A, ∃ c : ℝ, (fun x => ∫ y, f (a • y, x) ∂β) =ᵐ[ρ] fun _ => c) :
    ∀ᵐ p ∂β.prod ρ, f p = ∫ x, f (p.1, x) ∂ρ := by
  let m : Y → ℝ := fun y => ∫ x, f (y, x) ∂ρ
  have hm : Measurable m := measurableMean ρ hf
  have hKm (y : Y) : |m y| ≤ K :=
    absMeanLe ρ (hf.comp measurable_prodMk_left) fun x => by
      change |f (y, x)| ≤ K
      rw [abs_of_nonneg (hK (y, x)).1]
      exact (hK (y, x)).2
  have hm₀ (y : Y) : 0 ≤ m y := integral_nonneg fun x => (hK (y, x)).1
  have hSlice (s : Set X) :
      ∀ᵐ y ∂β, (∫ x in s, f (y, x) ∂ρ) = ρ.real s * m y := by
    let d : Y → ℝ := fun y => (∫ x in s, f (y, x) ∂ρ) - ρ.real s * m y
    have hd : Measurable d :=
      (measurableMean (ρ.restrict s) hf).sub (measurable_const.mul hm)
    have hds (y : Y) : |∫ x in s, f (y, x) ∂ρ| ≤ K := by
      rw [abs_of_nonneg (integral_nonneg fun x => (hK (y, x)).1)]
      refine (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x => (hK (y, x)).1)
        (intBounded _ (hf.comp measurable_prodMk_left) (K := K) (fun x => ?_))).trans
        ((le_abs_self _).trans (hKm y))
      simpa [abs_of_nonneg (hK (y, x)).1] using (hK (y, x)).2
    have hbound (y : Y) : |d y| ≤ K + |ρ.real s| * K :=
      (absSubBound _ _).trans (add_le_add (hds y) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hKm y) (abs_nonneg _)))
    have hT (a : A) : (∫ y, d (a • y) ∂β) = 0 := by
      obtain ⟨c, hc⟩ := hAvg a
      let F : Y × X → ℝ := fun p => f (a • p.1, p.2)
      have hF : Measurable F :=
        hf.comp (((measurable_const_smul a).comp measurable_fst).prodMk measurable_snd)
      have hKF (p : Y × X) : |F p| ≤ K := by
        simpa [F, abs_of_nonneg (hK (a • p.1, p.2)).1] using (hK (a • p.1, p.2)).2
      have hSwap (ξ : Measure X) [IsFiniteMeasure ξ] :
          (∫ y, ∫ x, F (y, x) ∂ξ ∂β) = ∫ x, ∫ y, F (y, x) ∂β ∂ξ :=
        integral_integral_swap (intBounded _ hF hKF)
      change (∫ y, (∫ x in s, F (y, x) ∂ρ) - ρ.real s * m (a • y) ∂β) = 0
      have hIs : Integrable (fun y => ∫ x in s, F (y, x) ∂ρ) β :=
        intBounded _ (measurableMean _ hF) (fun y => hds (a • y))
      have hIm : Integrable (fun y => m (a • y)) β :=
        intBounded _ (hm.comp (measurable_const_smul a)) (fun y => hKm (a • y))
      rw [integral_sub hIs (hIm.const_mul (ρ.real s)), integral_const_mul]
      change (∫ y, ∫ x in s, F (y, x) ∂ρ ∂β) -
        ρ.real s * (∫ y, ∫ x, F (y, x) ∂ρ ∂β) = 0
      rw [hSwap (ρ.restrict s), hSwap ρ, integral_congr_ae (ae_restrict_of_ae hc),
        integral_congr_ae hc, setIntegral_const, smul_eq_mul]
      simp
    exact (hReflect d hd ⟨_, hbound⟩ 0 (fun a => by simp [hT a])).mono
      fun y hy => sub_eq_zero.mp (abs_nonpos_iff.mp hy)
  let F : Y × X → ℝ≥0∞ := fun p => ENNReal.ofReal (f p)
  let M : Y × X → ℝ≥0∞ := fun p => ENNReal.ofReal (m p.1)
  have hF : Measurable F := hf.ennreal_ofReal
  have hM : Measurable M := (hm.comp measurable_fst).ennreal_ofReal
  letI : IsFiniteMeasure ((β.prod ρ).withDensity F) := by
    apply isFiniteMeasure_withDensity
    apply ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal K) _) _)
    · exact fun p => ENNReal.ofReal_le_ofReal (hK p).2
    · simp
  -- The slice identities give equality on measurable rectangles.
  have hEq : (β.prod ρ).withDensity F = (β.prod ρ).withDensity M := by
    apply Measure.ext_prod
    intro t s ht hs
    rw [withDensity_apply _ (ht.prod hs), withDensity_apply _ (ht.prod hs),
      ← Measure.prod_restrict]
    have hFirst : Integrable f ((β.restrict t).prod (ρ.restrict s)) :=
      intBounded _ hf (fun p => by simpa [abs_of_nonneg (hK p).1] using (hK p).2)
    have hSecond : Integrable (fun p : Y × X => m p.1) ((β.restrict t).prod (ρ.restrict s)) :=
      intBounded _ (hm.comp measurable_fst) fun p => hKm p.1
    change (∫⁻ p, ENNReal.ofReal (f p) ∂(β.restrict t).prod (ρ.restrict s)) =
      ∫⁻ p, ENNReal.ofReal (m p.1) ∂(β.restrict t).prod (ρ.restrict s)
    rw [← ofReal_integral_eq_lintegral_ofReal hFirst (Eventually.of_forall fun p => (hK p).1),
      ← ofReal_integral_eq_lintegral_ofReal hSecond (Eventually.of_forall fun p => hm₀ p.1),
      integral_prod _ hFirst, integral_prod _ hSecond]
    apply congrArg ENNReal.ofReal
    exact integral_congr_ae ((ae_restrict_of_ae (hSlice s)).mono fun y hy => by
      change (∫ x in s, f (y, x) ∂ρ) = ∫ _ in s, m y ∂ρ
      rw [hy, setIntegral_const, smul_eq_mul])
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hF.aemeasurable hM.aemeasurable).mp hEq]
    with p hp
  exact (ENNReal.ofReal_eq_ofReal_iff (hK p).1 (hm₀ p.1)).mp hp

theorem descent {R A Y X C : Type} [Group R] [Group A]
    [MeasurableSpace R] [MeasurableInv R] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace C] [StandardBorelSpace C]
    [MulAction A Y] [MulAction A X] [MeasurableSMul₂ A Y] [MeasurableSMul₂ A X]
    (j : R →* A) (hj : Measurable j) (ν : Measure R) [IsProbabilityMeasure ν]
    (β : Measure Y) (ρ : Measure X) [IsProbabilityMeasure β] [IsProbabilityMeasure ρ]
    [SMulInvariantMeasure A X ρ]
    (hErg : letI : MulAction R X := MulAction.compHom X j; ErgodicSMul R X ρ)
    (hLeft : ∀ r : R, Measure.QuasiMeasurePreserving (fun t : R => r * t) ν ν)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) β β)
    (hStat : step j ν β = β)
    (hSplit : ∀ a : A, ∃ (r : R) (b : A), a = j r * b ∧ ∀ t, Commute b (j t))
    (hReflect : ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ y, |f y| ≤ K) → ∀ K : ℝ,
      (∀ a : A, |∫ y, f (a • y) ∂β| ≤ K) →
      ∀ᵐ y ∂β, |f y| ≤ K)
    {f : Y × X → C} (hf : Measurable f)
    (hinv : ∀ r, ∀ᵐ p ∂β.prod ρ, f (j r • p) = f p) :
    ∃ c : Y → C, Measurable c ∧ (fun p : Y × X => c p.1) =ᵐ[β.prod ρ] f := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real C
  let g : Y × X → ℝ := fun p => Real.arctan (e (f p)) + Real.pi / 2
  have hg : Measurable g :=
    (Real.continuous_arctan.measurable.comp (he.measurable.comp hf)).add measurable_const
  have hKg (p : Y × X) : 0 ≤ g p ∧ g p ≤ Real.pi := by
    dsimp [g]
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan (e (f p))]
    · linarith [Real.arctan_lt_pi_div_two (e (f p))]
  have hInvG (r : R) : ∀ᵐ p ∂β.prod ρ, g (j r • p) = g p :=
    (hinv r).mono fun _ hp => congrArg (fun z => Real.arctan (e z) + Real.pi / 2) hp
  have hAE := descentReal β ρ hReflect hg hKg
    (shiftedSlice j hj ν β ρ hErg hLeft hNS hStat hSplit hg
      (fun p => by rw [abs_of_nonneg (hKg p).1]; exact (hKg p).2) hInvG)
  let m : Y → ℝ := fun y => ∫ x, g (y, x) ∂ρ
  have hm : Measurable m := measurableMean ρ hg
  have hSet : MeasurableSet {p : Y × X | g p = m p.1} :=
    measurableSet_eq_fun hg (hm.comp measurable_fst)
  obtain ⟨x₀, hx₀⟩ := ((Measure.ae_ae_comm hSet).mp (Measure.ae_ae_of_ae_prod hAE)).exists
  refine ⟨fun y => f (y, x₀), hf.comp measurable_prodMk_right, ?_⟩
  filter_upwards [hAE, (measurePreserving_fst (μ := β) (ν := ρ)).quasiMeasurePreserving.ae hx₀]
    with p hp hp'
  exact he.injective (Real.arctan_injective (add_right_cancel (hp'.trans hp.symm)))

end

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro L R X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ β hρ hErg μ ν hμ hν hNS hModel hStat
  letI : SMulInvariantMeasure (L × R) X (ρ : Measure X) := hρ
  obtain ⟨ξ, hξ, hμξ, hξμ⟩ := hμ
  obtain ⟨ζ, hζ, hνζ, hζν⟩ := hν
  letI := hξ
  letI := hζ
  have hLeft := jointHaarLeft hμξ hξμ hνζ hζν
  obtain ⟨hL, hR⟩ := marginalStationarity (μ : Measure L) (ν : Measure R) β hLeft hNS
    hModel.2.2 hStat
  refine ⟨hL, hR, ?_⟩
  intro C _ _ f hf hinv
  rcases hinv with hinv | hinv
  · exact descent (MonoidHom.inr L R) (measurable_const.prodMk measurable_id) (ν : Measure R)
      (β : Measure Y) (ρ : Measure X) hErg.2 (haarLeft hνζ hζν) hNS hR
      (fun a => ⟨a.2, (a.1, 1), by ext <;> simp, fun r => by
        show (a.1 * 1, 1 * r) = (1 * a.1, r * 1)
        simp⟩) hModel.2.2 hf hinv
  · exact descent (MonoidHom.inl L R) (measurable_id.prodMk measurable_const) (μ : Measure L)
      (β : Measure Y) (ρ : Measure X) hErg.1 (haarLeft hμξ hξμ) hNS hL
      (fun a => ⟨a.1, (1, a.2), by ext <;> simp, fun l => by
        show (1 * l, a.2 * 1) = (l * 1, 1 * a.2)
        simp⟩) hModel.2.2 hf hinv
