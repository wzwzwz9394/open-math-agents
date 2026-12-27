import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1


open MeasureTheory Set Filter

-- A stationary coupling with a conditional mean identity is supported
-- on equality. Truncated affine tests avoid a second moment assumption.
theorem ae_eq_of_same_law_of_setIntegral_preimage {Ω : Type} [MeasurableSpace Ω]
    (τ : Measure Ω) [IsFiniteMeasure τ] {u v : Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hui : Integrable u τ) (hvi : Integrable v τ)
    (hlaw : τ.map u = τ.map v)
    (hcond : ∀ s : Set ℝ, MeasurableSet s →
      (∫ z in v ⁻¹' s, u z ∂τ) = ∫ z in v ⁻¹' s, v z ∂τ) :
    u =ᵐ[τ] v := by
  have hCut (q : ℚ) : ∀ᵐ z ∂τ,
      max (u z - (q : ℝ)) 0 = (v ⁻¹' Ioi (q : ℝ)).indicator (fun w => u w - q) z := by
    let c : ℝ := q
    let S := v ⁻¹' Ioi c
    have hS : MeasurableSet S := hv measurableSet_Ioi
    let g : ℝ → ℝ := fun x => max (x - c) 0
    have hg : Measurable g := (measurable_id.sub measurable_const).max measurable_const
    have hgu : Integrable (g ∘ u) τ :=
      (hui.sub (integrable_const c)).mono (hg.comp hu).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          change ‖max (u z - c) 0‖ ≤ ‖u z - c‖
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (le_abs_self _) (abs_nonneg _))
    have hgmap : (∫ z, (g ∘ u) z ∂τ) = ∫ z, (g ∘ v) z ∂τ := by
      change (∫ z, g (u z) ∂τ) = ∫ z, g (v z) ∂τ
      rw [← integral_map hu.aemeasurable hg.aestronglyMeasurable, hlaw,
        integral_map hv.aemeasurable hg.aestronglyMeasurable]
    have heq : g ∘ v = S.indicator (fun z => v z - c) := by
      funext z
      by_cases hz : z ∈ S
      · have hz' : c < v z := hz
        simp only [Function.comp_apply, g, indicator_of_mem hz, max_eq_left (sub_nonneg.mpr hz'.le)]
      · have hz' : ¬c < v z := hz
        simp only [Function.comp_apply, g, indicator_of_notMem hz,
          max_eq_right (sub_nonpos.mpr (le_of_not_gt hz'))]
    have hEval : (∫ z, S.indicator (fun w => u w - c) z ∂τ) = ∫ z, (g ∘ u) z ∂τ := by
      rw [hgmap, heq, integral_indicator hS, integral_indicator hS,
        integral_sub hui.integrableOn (integrable_const c).integrableOn,
        integral_sub hvi.integrableOn (integrable_const c).integrableOn, hcond _ measurableSet_Ioi]
    let err : Ω → ℝ := fun z => (g ∘ u) z - S.indicator (fun w => u w - c) z
    have herr : Integrable err τ := hgu.sub ((hui.sub (integrable_const c)).indicator hS)
    have herr0 : 0 ≤ err := by
      intro z
      by_cases hz : z ∈ S
      · exact sub_nonneg.mpr (by simp only [Function.comp_apply, indicator_of_mem hz, g, le_max_left])
      · exact sub_nonneg.mpr (by simp only [Function.comp_apply, indicator_of_notMem hz, g, le_max_right])
    have hZero : ∫ z, err z ∂τ = 0 := by
      exact (integral_sub hgu ((hui.sub (integrable_const c)).indicator hS)).trans
        (sub_eq_zero.mpr hEval.symm)
    have hae := (integral_eq_zero_iff_of_nonneg herr0 herr).mp hZero
    filter_upwards [hae] with z hz
    exact sub_eq_zero.mp hz
  filter_upwards [ae_all_iff.2 hCut] with z hz
  rcases lt_trichotomy (u z) (v z) with h | h | h
  · obtain ⟨q, huq, hqv⟩ := exists_rat_btwn h
    have hmem : z ∈ v ⁻¹' Ioi (q : ℝ) := hqv
    have hq := hz q
    rw [indicator_of_mem hmem, max_eq_right (sub_nonpos.mpr huq.le)] at hq
    linarith
  · exact h
  · obtain ⟨q, hvq, hqu⟩ := exists_rat_btwn h
    have hmem : z ∉ v ⁻¹' Ioi (q : ℝ) := not_lt_of_ge hvq.le
    have hq := hz q
    rw [indicator_of_notMem hmem, max_eq_left (sub_nonneg.mpr hqu.le)] at hq
    linarith

-- For two stationary laws, the density is invariant for almost every random step.
theorem stationary_rnDeriv_ae {G W : Type} [Group G] [MulAction G W]
    [MeasurableSpace G] [MeasurableSpace W] [MeasurableSMul₂ G W]
    (μ : Measure G) [IsProbabilityMeasure μ] (η ξ : Measure W)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] (hξ : ξ ≪ η)
    (hηstat : (μ.prod η).map (fun p : G × W => p.1 • p.2) = η)
    (hξstat : (μ.prod ξ).map (fun p : G × W => p.1 • p.2) = ξ) :
    ∀ᵐ g ∂μ, ∀ᵐ w ∂η, ξ.rnDeriv η (g • w) = ξ.rnDeriv η w := by
  let h : G × W → W := fun p => p.1 • p.2
  have hh : Measurable h := measurable_fst.smul measurable_snd
  let τ := μ.prod η
  let τ' := μ.prod ξ
  let f : W → ℝ := fun w => (ξ.rnDeriv η w).toReal
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let u : G × W → ℝ := f ∘ Prod.snd
  let v : G × W → ℝ := f ∘ h
  have hu : Measurable u := hf.comp measurable_snd
  have hv : Measurable v := hf.comp hh
  have hSnd : MeasurePreserving Prod.snd τ η := measurePreserving_snd
  have hAct : MeasurePreserving h τ η := ⟨hh, hηstat⟩
  have hAct' : MeasurePreserving h τ' ξ := ⟨hh, hξstat⟩
  have hfi : Integrable f η := by
    simpa only [mul_one] using
      (integrable_toReal_rnDeriv_mul_iff hξ (f := (fun _ : W => (1 : ℝ)))).2 (integrable_const 1)
  have hui : Integrable u τ := hSnd.integrable_comp_of_integrable hfi
  have hvi : Integrable v τ := hAct.integrable_comp_of_integrable hfi
  have hLaw : τ.map u = τ.map v := by
    change τ.map (f ∘ Prod.snd) = τ.map (f ∘ h)
    rw [← Measure.map_map hf measurable_snd, ← Measure.map_map hf hh,
      hSnd.map_eq, hAct.map_eq]
  have hτ' : τ' = τ.withDensity (fun p => ξ.rnDeriv η p.2) := by
    change μ.prod ξ = _
    nth_rw 1 [← Measure.withDensity_rnDeriv_eq ξ η hξ]
    exact prod_withDensity_right (Measure.measurable_rnDeriv _ _)
  have hτ'ac : τ' ≪ τ := by rw [hτ']; exact withDensity_absolutelyContinuous _ _
  have huDensity : (fun p => (τ'.rnDeriv τ p).toReal) =ᵐ[τ] u := by
    rw [hτ']
    exact (Measure.rnDeriv_withDensity τ ((Measure.measurable_rnDeriv ξ η).comp measurable_snd)).mono
      fun p hp => congrArg ENNReal.toReal hp
  have hMom (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ p in v ⁻¹' s, u p ∂τ) = ∫ p in v ⁻¹' s, v p ∂τ := by
    let D := f ⁻¹' s
    have hD : MeasurableSet D := hf hs
    have hs' : MeasurableSet (v ⁻¹' s) := hv hs
    have hξD :
        (∫ p in v ⁻¹' s, u p ∂τ) = ξ.real D := by
      calc
        _ = ∫ p in v ⁻¹' s, (τ'.rnDeriv τ p).toReal * (1 : ℝ) ∂τ := by
          simp only [mul_one]
          exact setIntegral_congr_ae hs' (huDensity.symm.mono fun _ hp _ => hp)
        _ = ∫ _p in v ⁻¹' s, (1 : ℝ) ∂τ' := setIntegral_toReal_rnDeriv_mul hτ'ac hs'
        _ = _ := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
          change (τ' (h ⁻¹' D)).toReal = (ξ D).toReal
          rw [← Measure.map_apply hh hD, hAct'.map_eq]
    have hηD :
        (∫ p in v ⁻¹' s, v p ∂τ) = ξ.real D := by
      rw [← integral_indicator hs']
      have hd : D.indicator f ∘ h = (v ⁻¹' s).indicator v := by
        funext p
        change D.indicator f (h p) = (h ⁻¹' D).indicator (f ∘ h) p
        by_cases hp : h p ∈ D
        · exact (indicator_of_mem hp f).trans
            (indicator_of_mem (show p ∈ h ⁻¹' D from hp) (f ∘ h)).symm
        · exact (indicator_of_notMem hp f).trans
            (indicator_of_notMem (show p ∉ h ⁻¹' D from hp) (f ∘ h)).symm
      rw [← hd]
      have hi := integral_map (μ := τ) hh.aemeasurable (hf.indicator hD).aestronglyMeasurable
      rw [hAct.map_eq] at hi
      change ∫ p, (D.indicator f) (h p) ∂τ = _
      rw [← hi, integral_indicator hD]
      have hD' := setIntegral_toReal_rnDeriv_mul (f := (fun _ : W => (1 : ℝ))) hξ hD
      simpa only [Pi.one_apply, mul_one, setIntegral_const, smul_eq_mul] using hD'
    exact hξD.trans hηD.symm
  have huv := ae_eq_of_same_law_of_setIntegral_preimage τ hu hv hui hvi hLaw hMom
  have hFinite : ∀ᵐ w ∂η, ξ.rnDeriv η w ≠ ⊤ := Measure.rnDeriv_ne_top ξ η
  have hJoint : ∀ᵐ p ∂τ, ξ.rnDeriv η (h p) = ξ.rnDeriv η p.2 := by
    filter_upwards [huv, hAct.quasiMeasurePreserving.ae hFinite,
      hSnd.quasiMeasurePreserving.ae hFinite] with p hp h1 h2
    exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp hp.symm
  exact Measure.ae_ae_of_ae_prod hJoint

-- An almost-everywhere invariant observable for almost every Haar step
-- is invariant for each step, with an exceptional set depending on that step.
theorem invariance_of_haar_ae {G W U : Type} [Group G] [MulAction G W]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace W]
    (μ ζ : Measure G) (η : Measure W) [Measure.IsMulLeftInvariant ζ] [NeZero ζ] (hζ : ζ ≪ μ)
    (hNS : ∀ g : G, Measure.QuasiMeasurePreserving (g • ·) η η)
    (f : W → U) (hAE : ∀ᵐ g ∂μ, ∀ᵐ w ∂η, f (g • w) = f w) :
    ∀ g : G, ∀ᵐ w ∂η, f (g • w) = f w := by
  intro g
  have hHaar : ∀ᵐ z ∂ζ, ∀ᵐ w ∂η, f (z • w) = f w := hζ.ae_le hAE
  have hPair : ∀ᵐ z ∂ζ, (∀ᵐ w ∂η, f (z • w) = f w) ∧
      (∀ᵐ w ∂η, f ((g * z) • w) = f w) :=
    hHaar.and ((measurePreserving_mul_left ζ g).quasiMeasurePreserving.ae hHaar)
  obtain ⟨z, hz, hgz⟩ := hPair.exists
  have hz' := (hNS z⁻¹).ae hz
  have hgz' := (hNS z⁻¹).ae hgz
  filter_upwards [hz', hgz'] with w hw₁ hw₂
  change f (z • (z⁻¹ • w)) = f (z⁻¹ • w) at hw₁
  change f ((g * z) • (z⁻¹ • w)) = f (z⁻¹ • w) at hw₂
  simp only [smul_inv_smul] at hw₁
  rw [← mul_smul, mul_inv_cancel_right] at hw₂
  exact hw₂.trans hw₁.symm

-- A commuting translate of a stationary law is stationary for the same walk.
theorem stationary_commuting_map {G W : Type} [Group G] [MulAction G W]
    [MeasurableSpace G] [MeasurableSpace W] [MeasurableSMul₂ G W]
    (μ : Measure G) [IsProbabilityMeasure μ] (η : Measure W) [IsProbabilityMeasure η]
    {t : W → W} (ht : Measurable t) (hcomm : ∀ (g : G) w, t (g • w) = g • t w)
    (hstat : (μ.prod η).map (fun p : G × W => p.1 • p.2) = η) :
    (μ.prod (η.map t)).map (fun p : G × W => p.1 • p.2) = η.map t := by
  let h : G × W → W := fun p => p.1 • p.2
  have hh : Measurable h := measurable_fst.smul measurable_snd
  have hprod : μ.prod (η.map t) = (μ.prod η).map (Prod.map id t) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map μ η measurable_id ht)
  have hcomp : h ∘ Prod.map id t = t ∘ h := by
    funext p
    exact (hcomm p.1 p.2).symm
  change (μ.prod (η.map t)).map h = η.map t
  rw [hprod, Measure.map_map hh (measurable_id.prodMap ht), hcomp,
    ← Measure.map_map ht hh, hstat]

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

private theorem map_withDensity_observable {W C : Type} [MeasurableSpace W] [MeasurableSpace C]
    (η : Measure W) {q : W → C} (hq : Measurable q)
    {d : C → ℝ≥0∞} (hd : Measurable d) :
    (η.withDensity (d ∘ q)).map q = (η.map q).withDensity d := by
  ext s hs
  rw [Measure.map_apply hq hs, withDensity_apply _ (hq hs),
    withDensity_apply _ hs, setLIntegral_map hs hd hq]
  rfl

private theorem compProd_withDensity_base {W C : Type} [MeasurableSpace W] [MeasurableSpace C]
    (μ : Measure C) [IsFiniteMeasure μ] (d : C → ℝ≥0∞) (hd : Measurable d)
    [IsFiniteMeasure (μ.withDensity d)] (K : Kernel C W) [IsMarkovKernel K] :
    (μ.withDensity d) ⊗ₘ K = (μ ⊗ₘ K).withDensity (d ∘ Prod.fst) := by
  refine Measure.ext_prod ?_
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, withDensity_apply _ (hs.prod ht),
    Measure.setLIntegral_compProd (hd.comp measurable_fst) hs ht,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hd (K.measurable_coe ht) hs]
  refine lintegral_congr fun c => ?_
  change d c * (K c) t = ∫⁻ _ : W in t, d c ∂K c
  rw [lintegral_const, Measure.restrict_apply_univ]

set_option maxHeartbeats 1000000 in
theorem condDistrib_withDensity_observable {W C : Type} [MeasurableSpace W]
    [StandardBorelSpace W] [Nonempty W] [MeasurableSpace C]
    (η : Measure W) [IsFiniteMeasure η] {ξ : Measure W} [IsFiniteMeasure ξ]
    {q : W → C} (hq : Measurable q)
    {d : C → ℝ≥0∞} (hd : Measurable d) (hξ : ξ = η.withDensity (d ∘ q)) :
    condDistrib id q ξ =ᵐ[ξ.map q] condDistrib id q η := by
  have hqξ : ξ.map q = (η.map q).withDensity d :=
    hξ.symm ▸ map_withDensity_observable η hq hd
  have hFinite : IsFiniteMeasure ((η.map q).withDensity d) := hqξ ▸ inferInstanceAs (IsFiniteMeasure (ξ.map q))
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hq measurable_id ?_
  let v : W → C × W := fun w => (q w, w)
  have hv : Measurable v := hq.prodMk measurable_id
  change ξ.map v = ξ.map q ⊗ₘ condDistrib id q η
  have hvξ : ξ.map v = (η.map v).withDensity (d ∘ Prod.fst) := by
    rw [hξ]
    exact map_withDensity_observable η hv (hd.comp measurable_fst)
  have hdis : η.map v = (η.map q) ⊗ₘ condDistrib id q η :=
    (compProd_map_condDistrib (μ := η) (X := q)
      (Y := id) measurable_id.aemeasurable).symm
  rw [hvξ, hqξ, compProd_withDensity_base _ _ hd, hdis]

-- A change of observation with an almost everywhere measurable inverse
-- preserves the conditional law, evaluated at the corresponding observation.
set_option maxHeartbeats 1000000 in
theorem condDistrib_changeIndex_ae {W C D : Type}
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace D]
    (η : Measure W) [IsFiniteMeasure η] {q : W → C} (hq : Measurable q)
    {s : C → D} (hs : Measurable s) {t : D → C} (ht : Measurable t)
    (hinv : ∀ᵐ c ∂η.map q, t (s c) = c) :
    condDistrib id (s ∘ q) η =ᵐ[η.map (s ∘ q)]
      (condDistrib id q η).comap t ht := by
  let κ := condDistrib id q η
  let μ := η.map q
  let K := κ.comap t ht
  have h := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := η) (hs.comp hq) measurable_id (κ := K)
  apply h
  have hp : Measurable (fun w : W => (q w, w)) := hq.prodMk measurable_id
  have hsprod : Measurable (Prod.map s (id : W → W)) := hs.prodMap measurable_id
  have hdist : η.map (fun w => (q w, w)) = μ ⊗ₘ κ := by
    exact (compProd_map_condDistrib (μ := η) (X := q)
      (Y := id) measurable_id.aemeasurable).symm
  calc
    η.map (fun w => ((s ∘ q) w, id w)) =
        (η.map (fun w => (q w, w))).map (Prod.map s id) :=
      (Measure.map_map hsprod hp).symm
    _ = (μ ⊗ₘ κ).map (Prod.map s id) := by rw [hdist]
    _ = (μ.map s) ⊗ₘ K := by
      refine Measure.ext_prod ?_
      intro U V hU hV
      rw [Measure.map_apply hsprod (hU.prod hV), Set.preimage_prod_map_prod, Set.preimage_id_eq]
      change (μ ⊗ₘ κ) ((s ⁻¹' U) ×ˢ V) = ((μ.map s) ⊗ₘ K) (U ×ˢ V)
      rw [Measure.compProd_apply_prod (hs hU) hV,
        Measure.compProd_apply_prod hU hV, setLIntegral_map hU (K.measurable_coe hV) hs]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hinv] with c hc
      change κ c V = κ (t (s c)) V
      rw [hc]
    _ = η.map (s ∘ q) ⊗ₘ K := by rw [Measure.map_map hs hq]

set_option maxHeartbeats 1000000 in
theorem condDistrib_covariance_of_density {W C : Type}
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace C] [StandardBorelSpace C]
    (η : Measure W) [IsFiniteMeasure η] {q : W → C} (hq : Measurable q)
    {a : W → W} (ha : Measurable a)
    {s t : C → C} (hs : Measurable s) (ht : Measurable t)
    (hobs : q ∘ a =ᵐ[η] s ∘ q)
    (hinv : ∀ᵐ c ∂η.map q, t (s c) = c)
    {d : C → ℝ≥0∞} (hd : Measurable d)
    (hdens : η.map a = η.withDensity (d ∘ q)) :
    ∀ᵐ w ∂η, condDistrib id q η (q (a w)) = (condDistrib id q η (q w)).map a := by
  let κ := condDistrib id q η
  have hrw : (η.map a).map q = η.map (q ∘ a) := Measure.map_map hq ha
  have hKeep := condDistrib_withDensity_observable η hq hd hdens
  rw [hrw] at hKeep
  have hMap := condDistrib_map (X := q) (Y := id) hq.aemeasurable
    measurable_id.aemeasurable (ν := η) ha.aemeasurable
  have hMap' : condDistrib id q (η.map a) =ᵐ[η.map (q ∘ a)] condDistrib a (q ∘ a) η := hMap
  have hPush' : condDistrib a (q ∘ a) η =ᵐ[η.map (q ∘ a)]
      (condDistrib id (q ∘ a) η).map a :=
    condDistrib_comp (q ∘ a) (Y := id) (μ := η) (mβ := ‹MeasurableSpace C›)
      measurable_id.aemeasurable ha
  have hChanged := condDistrib_changeIndex_ae η hq hs ht hinv
  rw [← Measure.map_congr hobs, ← condDistrib_congr_right hobs (Y := id)] at hChanged
  have hAll := (hKeep.symm.trans (hMap'.trans hPush'))
  have hAE := ae_of_ae_map (hq.comp ha).aemeasurable hAll
  have hLabel := ae_of_ae_map (hq.comp ha).aemeasurable hChanged
  have hInv := ae_of_ae_map hq.aemeasurable hinv
  filter_upwards [hAE, hLabel, hInv, hobs] with w hw hlabel hinv' hobs'
  change q (a w) = s (q w) at hobs'
  change t (s (q w)) = q w at hinv'
  change condDistrib id (q ∘ a) η (q (a w)) = κ (t (q (a w))) at hlabel
  have hlabel' : condDistrib id (q ∘ a) η (q (a w)) = κ (q w) :=
    hlabel.trans (congrArg κ ((congrArg t hobs').trans hinv'))
  rw [Kernel.map_apply _ ha] at hw
  change κ (q (a w)) = Measure.map a (condDistrib id (q ∘ a) η (q (a w))) at hw
  rw [hlabel'] at hw
  exact hw

open scoped Topology

-- A family of integrable functions on a countably generated finite measure
-- space has a countable subfamily that generates every member modulo null sets.
theorem countable_observable_family {W I : Type} [MeasurableSpace W] [StandardBorelSpace W]
    (η : Measure W) [IsFiniteMeasure η] (f : I → W → ℝ)
    (hf : ∀ i, Measurable (f i)) (hfI : ∀ i, Integrable (f i) η) :
    ∃ (J : Type) (_ : Countable J) (k : J → I),
      Measurable (fun w j => f (k j) w) ∧
      ∀ i, ∃ s : (J → ℝ) → ℝ, Measurable s ∧
        ∀ᵐ w ∂η, f i w = s (fun j => f (k j) w) := by
  classical
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let m (i : I) : MemLp (f i) 1 η := memLp_one_iff_integrable.mpr (hfI i)
  let U (i : I) : Lp ℝ 1 η := (m i).toLp (f i)
  let S := Set.range U
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense S
  let J := T
  letI : Countable J := hTc.to_subtype
  let k (j : J) : I := j.1.2.choose
  have hk (j : J) : U (k j) = j.1.1 := j.1.2.choose_spec
  refine ⟨J, inferInstance, k, measurable_pi_lambda _ (fun j => hf (k j)), ?_⟩
  intro i
  let x : S := ⟨U i, Set.mem_range_self i⟩
  obtain ⟨z, hzT, hz⟩ := mem_closure_iff_seq_limit.mp (hTd x)
  let seq (n : ℕ) : J := ⟨z n, hzT n⟩
  have hConv : Tendsto (fun n => U (k (seq n))) atTop (𝓝 (U i)) := by
    simp only [hk]
    change Tendsto (Subtype.val ∘ z) atTop (𝓝 x.val)
    exact ((continuous_subtype_val : Continuous (Subtype.val : S → Lp ℝ 1 η)).tendsto x).comp hz
  obtain ⟨ns, _hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hConv).exists_seq_tendsto_ae
  let s (r : J → ℝ) := Filter.limsup (fun n => r (seq (ns n))) atTop
  have hs : Measurable s := Measurable.limsup fun n => measurable_pi_apply (seq (ns n))
  refine ⟨s, hs, ?_⟩
  have hAll := ae_all_iff.2
    (fun n => (m (k (seq (ns n)))).coeFn_toLp)
  filter_upwards [hlim, (m i).coeFn_toLp, hAll] with w hw hwi hwAll
  change Tendsto (fun n => U (k (seq (ns n))) w) atTop (𝓝 (U i w)) at hw
  have hwi' : U i w = f i w := hwi
  have heq : (fun n => U (k (seq (ns n))) w) = fun n => f (k (seq (ns n))) w :=
    funext fun n => hwAll n
  rw [heq, hwi'] at hw
  exact hw.limsup_eq.symm

noncomputable def jacobian {A W : Type} [SMul A W] [MeasurableSpace W]
    (η : Measure W) (a : A) (w : W) : ℝ :=
  ((η.map (a • ·)).rnDeriv η w).toReal

private theorem translate_mul {A W : Type} [Group A] [MulAction A W] [MeasurableSpace W]
    [MeasurableConstSMul A W] (η : Measure W) (a b : A) :
    (η.map (b • ·)).map (a • ·) = η.map ((a * b) • ·) := by
  rw [Measure.map_map (measurable_const_smul a) (measurable_const_smul b)]
  simp only [Function.comp_def, mul_smul]

theorem jacobian_cocycle {A W : Type} [Group A] [MulAction A W] [MeasurableSpace W]
    [MeasurableConstSMul A W] (η : Measure W) [IsFiniteMeasure η]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η) (a b : A) :
    ∀ᵐ w ∂η, jacobian η (a * b) w =
      jacobian η b (a⁻¹ • w) * jacobian η a w := by
  have hEmb : MeasurableEmbedding (a • · : W → W) := measurableEmbedding_const_smul a
  have hAC : η.map ((a * b) • ·) ≪ η.map (a • ·) := by
    rw [← translate_mul η a b]
    exact hEmb.absolutelyContinuous_map (hNS b).absolutelyContinuous
  have hChain := Measure.rnDeriv_mul_rnDeriv (κ := η) hAC
  have hRN := hEmb.rnDeriv_map_aux (hNS b).absolutelyContinuous
  rw [translate_mul] at hRN
  have hRN' := (hNS a⁻¹).ae hRN
  filter_upwards [hChain, hRN'] with w hw hww
  change ((η.map ((a * b) • ·)).rnDeriv (η.map (a • ·)) (a • (a⁻¹ • w))) =
    (η.map (b • ·)).rnDeriv η (a⁻¹ • w) at hww
  simp only [smul_inv_smul] at hww
  change (η.map ((a * b) • ·)).rnDeriv (η.map (a • ·)) w *
    (η.map (a • ·)).rnDeriv η w = (η.map ((a * b) • ·)).rnDeriv η w at hw
  rw [hww] at hw
  exact (congrArg ENNReal.toReal hw.symm).trans ENNReal.toReal_mul

theorem jacobian_nonzero {A W : Type} [Group A] [MulAction A W] [MeasurableSpace W]
    [MeasurableConstSMul A W] (η : Measure W) [IsFiniteMeasure η]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η) (a : A) :
    ∀ᵐ w ∂η, jacobian η a w ≠ 0 := by
  have hAC : η ≪ η.map (a • ·) := by
    have h := (measurableEmbedding_const_smul (α := W) a).absolutelyContinuous_map
      (hNS a⁻¹).absolutelyContinuous
    simpa only [translate_mul, mul_inv_cancel, one_smul, Measure.map_id'] using h
  have hp := hAC.ae_le (Measure.rnDeriv_pos (hNS a).absolutelyContinuous)
  filter_upwards [hp, Measure.rnDeriv_ne_top (η.map (a • ·)) η] with w hw hwtop
  exact (ENNReal.toReal_pos hw.ne' hwtop).ne'
theorem jacobian_isInvariant {G A W : Type} [Group G] [Group A]
    [MulAction A W] [MeasurableSpace A] [MeasurableSpace W] [MeasurableSMul₂ A W]
    [MeasurableSpace G] [MeasurableMul G] (i : G →* A) (hi : Measurable i)
    (μ ζ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant ζ] [NeZero ζ]
    (hζ : ζ ≪ μ) (η : Measure W) [IsProbabilityMeasure η]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η)
    (hstat : (μ.prod η).map (fun p : G × W => i p.1 • p.2) = η)
    (a : A) (hcomm : ∀ g, a * i g = i g * a) :
    ∀ g : G, ∀ᵐ w ∂η, jacobian η a (i g • w) = jacobian η a w := by
  letI : MulAction G W := MulAction.compHom W i
  letI : MeasurableSMul₂ G W :=
    ⟨(hi.comp measurable_fst).smul measurable_snd⟩
  let ξ := η.map (a • · : W → W)
  letI : IsProbabilityMeasure ξ :=
    Measure.isProbabilityMeasure_map (measurable_const_smul a).aemeasurable
  have hξstat : (μ.prod ξ).map (fun p : G × W => p.1 • p.2) = ξ :=
    stationary_commuting_map μ η (measurable_const_smul a) (fun g w => by
      change a • (i g • w) = i g • (a • w)
      rw [← mul_smul, ← mul_smul, hcomm g]) hstat
  have hAE := stationary_rnDeriv_ae μ η ξ (hNS a).absolutelyContinuous hstat hξstat
  have hall := invariance_of_haar_ae μ ζ η hζ (fun g => hNS (i g))
    (ξ.rnDeriv η) hAE
  intro g
  exact (hall g).mono fun _ hw => congrArg ENNReal.toReal hw

theorem jacobian_division {G A W : Type} [Group G] [Group A]
    [MulAction A W] [MeasurableSpace W] [MeasurableConstSMul A W]
    (i : G →* A) (η : Measure W) [IsFiniteMeasure η]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η) (g t : G) :
    ∀ᵐ w ∂η, jacobian η (i t) (i g • w) =
      jacobian η (i (g⁻¹ * t)) w / jacobian η (i g⁻¹) w := by
  filter_upwards [jacobian_cocycle η hNS (i g⁻¹) (i t), jacobian_nonzero η hNS (i g⁻¹)]
    with w hw hne
  rw [← map_mul, map_inv, inv_inv] at hw
  apply (eq_div_iff hne).2
  simpa only [map_inv] using hw.symm

theorem jacobian_integrable {A W : Type} [Group A]
    [MulAction A W] [MeasurableSpace W] [MeasurableConstSMul A W]
    (η : Measure W) [IsProbabilityMeasure η]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η) (a : A) :
    Integrable (jacobian η a) η := by
  have h := (integrable_toReal_rnDeriv_mul_iff (hNS a).absolutelyContinuous
    (f := fun _ : W => (1 : ℝ))).2 (integrable_const 1)
  change Integrable (fun w => ((η.map (a • ·)).rnDeriv η w).toReal) η
  simpa only [mul_one] using h

-- The chosen coordinates for one subgroup transform using the density cocycle.
theorem covariant_along {G A W J C : Type}
    [Group G] [Group A] [MulAction A W] [MeasurableSpace W] [MeasurableConstSMul A W]
    [StandardBorelSpace W] [Nonempty W] [Countable J]
    [MeasurableSpace C] [StandardBorelSpace C]
    (η : Measure W) [IsProbabilityMeasure η] (i : G →* A)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η)
    (k : J → G) (b : W → C) (hb : Measurable b)
    (hbInv : ∀ g, ∀ᵐ w ∂η, b (i g • w) = b w)
    (d : G → (J → ℝ) → ℝ) (hd : ∀ g, Measurable (d g))
    (hRep : ∀ g, ∀ᵐ w ∂η, jacobian η (i g) w = d g (fun j => jacobian η (i (k j)) w)) :
    let q (w : W) : (J → ℝ) × C := (fun j => jacobian η (i (k j)) w, b w)
    ∀ g, ∀ᵐ w ∂η,
      condDistrib id q η (q (i g • w)) = (condDistrib id q η (q w)).map (i g • ·) := by
  intro q g
  let u (g : G) (c : (J → ℝ) × C) : (J → ℝ) × C :=
    (fun j => d (g⁻¹ * k j) c.1 / d g⁻¹ c.1, c.2)
  have hq : Measurable q := (measurable_pi_lambda _ fun j =>
    (Measure.measurable_rnDeriv _ _).ennreal_toReal).prodMk hb
  have hu (g : G) : Measurable (u g) :=
    (measurable_pi_lambda _ fun j =>
      ((hd (g⁻¹ * k j)).comp measurable_fst).div ((hd g⁻¹).comp measurable_fst)).prodMk
      measurable_snd
  have hObs (g : G) : q ∘ (i g • ·) =ᵐ[η] u g ∘ q := by
    have hRepAll := ae_all_iff.2 (fun j : J => hRep (g⁻¹ * k j))
    have hDivAll := ae_all_iff.2 (fun j : J => jacobian_division i η hNS g (k j))
    filter_upwards [hbInv g, hRepAll, hDivAll, hRep g⁻¹] with w hbW hr hdiv hr'
    apply Prod.ext
    · funext j
      change jacobian η (i (k j)) (i g • w) = d (g⁻¹ * k j) (q w).1 / d g⁻¹ (q w).1
      exact (hdiv j).trans (congrArg₂ (· / ·) (hr j) hr')
    · exact hbW
  have hInv : ∀ᵐ c ∂η.map q, u g⁻¹ (u g c) = c := by
    apply (ae_map_iff hq.aemeasurable
      (measurableSet_eq_fun ((hu g⁻¹).comp (hu g)) measurable_id)).2
    filter_upwards [hObs g, (hNS (i g)).ae (hObs g⁻¹)] with w hw hwi
    change q (i g • w) = u g (q w) at hw
    change q (i g⁻¹ • (i g • w)) = u g⁻¹ (q (i g • w)) at hwi
    rw [map_inv, inv_smul_smul, hw] at hwi
    exact hwi.symm
  let D (c : (J → ℝ) × C) := ENNReal.ofReal (d g c.1)
  have hD : Measurable D := ((hd g).comp measurable_fst).ennreal_ofReal
  have hDens : η.map (i g • ·) = η.withDensity (D ∘ q) := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ (hNS (i g)).absolutelyContinuous]
    apply withDensity_congr_ae
    filter_upwards [hRep g, Measure.rnDeriv_ne_top (η.map (i g • ·)) η] with w hw hfin
    change (η.map (i g • ·)).rnDeriv η w = ENNReal.ofReal (d g (q w).1)
    rw [← hw, jacobian, ENNReal.ofReal_toReal hfin]
  exact condDistrib_covariance_of_density η hq (measurable_const_smul (i g))
    (hu g) (hu g⁻¹) (hObs g) hInv hD hDens


end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro L R W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ ν η hμ hν hL hR hNS
  let A := L × R
  let i : L →* A := MonoidHom.inl L R
  let j : R →* A := MonoidHom.inr L R
  have hi : Measurable i := measurable_id.prodMk measurable_const
  have hj : Measurable j := measurable_const.prodMk measurable_id
  have hComm (l : L) (r : R) : i l * j r = j r * i l := by
    change (l, (1 : R)) * ((1 : L), r) = (1, r) * (l, 1)
    simp
  let M := (η : Measure W)
  let fL (l : L) := jacobian M (i l)
  let fR (r : R) := jacobian M (j r)
  have hmL (l : L) : Measurable (fL l) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hmR (r : R) : Measurable (fR r) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  obtain ⟨ζL, hζL, _, hζLmu⟩ := hμ
  obtain ⟨ζR, hζR, _, hζRnu⟩ := hν
  letI := hζL
  letI := hζR
  have hInvL (l : L) (r : R) : ∀ᵐ w ∂M, fL l (j r • w) = fL l w :=
    jacobian_isInvariant j hj ν ζR hζRnu M hNS hR (i l) (fun r => hComm l r) r
  have hInvR (r : R) (l : L) : ∀ᵐ w ∂M, fR r (i l • w) = fR r w :=
    jacobian_isInvariant i hi μ ζL hζLmu M hNS hL (j r) (fun l => (hComm l r).symm) l
  obtain ⟨I, hI, kL, hqL, hdL⟩ :=
    countable_observable_family M fL hmL (fun l => jacobian_integrable M hNS (i l))
  obtain ⟨J, hJ, kR, hqR, hdR⟩ :=
    countable_observable_family M fR hmR (fun r => jacobian_integrable M hNS (j r))
  letI := hI
  letI := hJ
  choose dL hdLm hdLr using hdL
  choose dR hdRm hdRr using hdR
  let C := I → ℝ
  let D := J → ℝ
  let qL (w : W) : C := fun k => fL (kL k) w
  let qR (w : W) : D := fun k => fR (kR k) w
  let q (w : W) := (qL w, qR w)
  have hq : Measurable q := hqL.prodMk hqR
  have hqInvL (r : R) : ∀ᵐ w ∂M, qL (j r • w) = qL w := by
    filter_upwards [ae_all_iff.2 fun k : I => hInvL (kL k) r] with w hw
    exact funext hw
  have hqInvR (l : L) : ∀ᵐ w ∂M, qR (i l • w) = qR w := by
    filter_upwards [ae_all_iff.2 fun k : J => hInvR (kR k) l] with w hw
    exact funext hw
  letI : Nonempty W := η.nonempty
  let K := condDistrib id q M
  let κ (c : C × D) : ProbabilityMeasure W := ⟨K c, inferInstance⟩
  have hκ : Measurable κ := Measurable.subtype_mk K.measurable
  have hCovL (l : L) : ∀ᵐ w ∂M, K (q (i l • w)) = (K (q w)).map (i l • ·) :=
    covariant_along M i hNS kL qR hqR hqInvR dL hdLm hdLr l
  have hCovR (r : R) : ∀ᵐ w ∂M, K (q (j r • w)) = (K (q w)).map (j r • ·) := by
    let q' : W → D × C := Prod.swap ∘ q
    have hChanged := condDistrib_changeIndex_ae M hq (s := Prod.swap) measurable_swap
      (t := Prod.swap) measurable_swap (Eventually.of_forall Prod.swap_swap)
    have heq : ∀ᵐ w ∂M, condDistrib id q' M (q' w) = K (q w) := by
      have hl := ae_of_ae_map (measurable_swap.comp hq).aemeasurable hChanged
      filter_upwards [hl] with w hw
      exact hw
    have hCov : ∀ᵐ w ∂M,
        condDistrib id q' M (q' (j r • w)) = (condDistrib id q' M (q' w)).map (j r • ·) :=
      covariant_along M j hNS kR qL hqL hqInvL dR hdRm hdRr r
    filter_upwards [hCov, heq, (hNS (j r)).ae heq] with w hw h₁ h₂
    exact h₂.symm.trans (hw.trans (congrArg (Measure.map (j r • ·)) h₁))
  refine ⟨C, D, inferInstance, inferInstance, inferInstance, inferInstance,
    qL, qR, κ, hqL, hqR, hκ, hqInvL, hqInvR, ?_, ?_⟩
  · intro s hs
    change (∫ w, (K (q w)).real s ∂M) = M.real s
    rw [integral_congr_ae (condDistrib_ae_eq_condExp (μ := M) hq measurable_id hs),
      integral_condExp hq.comap_le]
    exact integral_indicator_one hs
  · rintro ⟨l, r⟩
    filter_upwards [hCovR r, (hNS (j r)).ae (hCovL l)] with w hr hl
    have hprod : i l * j r = (l, r) := by
      change (l, (1 : R)) * ((1 : L), r) = (l, r)
      simp
    change K (q ((l, r) • w)) = (K (q w)).map ((l, r) • ·)
    conv_lhs => rw [← hprod, mul_smul]
    change K (q (i l • (j r • w))) = (K (q (j r • w))).map (i l • ·) at hl
    rw [hl, hr, translate_mul, hprod]
