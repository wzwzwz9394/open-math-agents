import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1


open MeasureTheory Set Filter
open scoped ENNReal ProbabilityTheory

noncomputable section

private def ReflectsBounds (A Y : Type) [SMul A Y] [MeasurableSpace Y]
    (β : ProbabilityMeasure Y) : Prop :=
  ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ y, |f y| ≤ K) → ∀ K : ℝ,
    (∀ a : A, |∫ y, f (a • y) ∂(β : Measure Y)| ≤ K) →
    ∀ᵐ y ∂(β : Measure Y), |f y| ≤ K

private def HasMean {Y W : Type} [MeasurableSpace Y] [MeasurableSpace W]
    (β : ProbabilityMeasure Y) (η : Measure W) (F : Y → ProbabilityMeasure W) : Prop :=
  ∀ s : Set W, MeasurableSet s →
    (∫ y, (F y : Measure W).real s ∂(β : Measure Y)) = η.real s

private def Covariant {A Y W : Type} [SMul A Y] [SMul A W]
    [MeasurableSpace Y] [MeasurableSpace W]
    (β : Measure Y) (F : Y → ProbabilityMeasure W) : Prop :=
  ∀ a : A, ∀ᵐ y ∂β, (F (a • y) : Measure W) = (F y : Measure W).map (a • ·)

open scoped BoundedContinuousFunction

private def StationaryUnder {B A W : Type} [MeasurableSpace B] [MeasurableSpace W]
    [SMul A W] (i : B → A) (μ : Measure B) (η : Measure W) : Prop :=
  (μ.prod η).map (fun p : B × W => i p.1 • p.2) = η

private def HaarClass {A : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A]
    (μ : ProbabilityMeasure A) : Prop :=
  ∃ ξ : Measure A, ξ.IsHaarMeasure ∧ (μ : Measure A) ≪ ξ ∧ ξ ≪ (μ : Measure A)

private def PoissonModel {A Y : Type} [Group A] [MeasurableSpace A] [TopologicalSpace A]
    [MeasurableSpace Y] [MulAction A Y] (η : Measure A) (β : ProbabilityMeasure Y) : Prop :=
  let T (f : Y → ℝ) (x : A) := ∫ b, f (x • b) ∂(β : Measure Y)
  let bounded (f : Y → ℝ) := ∃ K : ℝ, ∀ b, |f b| ≤ K
  let harmonic (u : A → ℝ) := ∀ x, (∫ z, u (x * z) ∂η) = u x
  (∀ f : Y → ℝ, Measurable f → bounded f →
    ∃ u : A →ᵇ ℝ, (∀ x, T f x = u x) ∧ harmonic u) ∧
  (∀ u : A →ᵇ ℝ, harmonic u →
    ∃ f : Y → ℝ, Measurable f ∧ bounded f ∧ ∀ x, T f x = u x) ∧
  ReflectsBounds A Y β

private def FactorErgodic (L R X : Type) [Group L] [Group R] [MulAction (L × R) X]
    [MeasurableSpace X] (ρ : Measure X) : Prop :=
  letI : MulAction L X := MulAction.compHom X (MonoidHom.inl L R)
  letI : MulAction R X := MulAction.compHom X (MonoidHom.inr L R)
  ErgodicSMul L X ρ ∧ ErgodicSMul R X ρ

private def CoordinateDescent (L R X Y : Type) [Group L] [Group R]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MulAction (L × R) X] [MulAction (L × R) Y]
    (ρ : ProbabilityMeasure X) (β : ProbabilityMeasure Y) : Prop :=
    ∀ (C : Type) [MeasurableSpace C] [StandardBorelSpace C] (f : Y × X → C), Measurable f →
      ((∀ r : R, ∀ᵐ p ∂(β : Measure Y).prod (ρ : Measure X), f (((1 : L), r) • p) = f p) ∨
       (∀ l : L, ∀ᵐ p ∂(β : Measure Y).prod (ρ : Measure X), f ((l, (1 : R)) • p) = f p)) →
      ∃ c : Y → C, Measurable c ∧
        (fun p : Y × X => c p.1) =ᵐ[(β : Measure Y).prod (ρ : Measure X)] f

private theorem measurableProbabilityMap {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {f : U → V} (hf : Measurable f) :
    Measurable (fun m : ProbabilityMeasure U => m.map hf.aemeasurable) :=
  Measurable.subtype_mk ((Measure.measurable_map f hf).comp measurable_subtype_coe)

private theorem measurableSlice {Y X W : Type} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace W] (ρ : ProbabilityMeasure X)
    {ψ : Y × X → W} (hψ : Measurable ψ) :
    Measurable (fun y => ρ.map (hψ.comp (measurable_prodMk_left (x := y))).aemeasurable) := by

  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  change Measurable (fun y : Y => (ρ : Measure X).map (ψ ∘ Prod.mk y) s)
  have hApply (y : Y) :
      (ρ : Measure X).map (ψ ∘ Prod.mk y) s = (ρ : Measure X) ((Prod.mk y) ⁻¹' (ψ ⁻¹' s)) :=
    (Measure.map_apply (hψ.comp (measurable_prodMk_left (x := y))) hs).trans
      (congrArg (ρ : Measure X) Set.preimage_preimage)
  simp_rw [hApply]
  exact measurable_measure_prodMk_left (hs.preimage hψ)

private theorem stationaryImage {B A X Y W : Type} [Group A]
    [MeasurableSpace B] [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace W] [MulAction A X] [MulAction A Y] [MulAction A W]
    [MeasurableSMul₂ A X] [MeasurableSMul₂ A Y] [MeasurableSMul₂ A W]
    (ρ : ProbabilityMeasure X) [SMulInvariantMeasure A X (ρ : Measure X)]
    (β : ProbabilityMeasure Y) (μ : ProbabilityMeasure B)
    {i : B → A} (hi : Measurable i) (hst : StationaryUnder i (μ : Measure B) (β : Measure Y))
    {ψ : Y × X → W} (hψ : Measurable ψ)
    (hψeq : ∀ (a : A) y x, ψ (a • y, a • x) = a • ψ (y, x)) :
    StationaryUnder i (μ : Measure B) (((β : Measure Y).prod (ρ : Measure X)).map ψ) := by
  let μB := (μ : Measure B)
  let βY := (β : Measure Y)
  let ρX := (ρ : Measure X)
  let g : B × Y → Y := fun p => i p.1 • p.2
  let v : B × W → W := fun p => i p.1 • p.2
  have hg : Measurable g := (hi.comp measurable_fst).smul measurable_snd
  have hv : Measurable v := (hi.comp measurable_fst).smul measurable_snd
  change (μB.prod ((βY.prod ρX).map ψ)).map v = (βY.prod ρX).map ψ
  have h₁ : μB.prod ((βY.prod ρX).map ψ) =
      ((μB.prod (βY.prod ρX)).map (Prod.map id ψ)) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map μB (βY.prod ρX) measurable_id hψ)
  rw [h₁, Measure.map_map hv (measurable_id.prodMap hψ)]
  rw [← Measure.prodAssoc_prod (μ := μB) (ν := βY) (τ := ρX),
    Measure.map_map (hv.comp (measurable_id.prodMap hψ)) MeasurableEquiv.prodAssoc.measurable]
  let k : (B × Y) × X → Y × X := fun p => (g p.1, i p.1.1 • p.2)
  have hgp : MeasurePreserving g (μB.prod βY) βY := ⟨hg, hst⟩
  have hgm : Measurable (fun p : (B × Y) × X => i p.1.1 • p.2) :=
    (hi.comp measurable_fst.fst).smul measurable_snd
  have hkp : MeasurePreserving k ((μB.prod βY).prod ρX) (βY.prod ρX) :=
    hgp.skew_product hgm (Eventually.of_forall fun p => (measurePreserving_smul (i p.1) ρX).map_eq)
  have hComp : (v ∘ Prod.map id ψ) ∘ MeasurableEquiv.prodAssoc = ψ ∘ k := by
    funext p
    exact (hψeq (i p.1.1) p.1.2 p.2).symm
  rw [hComp, ← Measure.map_map hψ hkp.measurable, hkp.map_eq]

private theorem meanSlice {Y X W : Type} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace W] (β : ProbabilityMeasure Y) (ρ : ProbabilityMeasure X)
    {ψ : Y × X → W} (hψ : Measurable ψ) :
    HasMean β (((β : Measure Y).prod (ρ : Measure X)).map ψ)
      (fun y => ρ.map (hψ.comp (measurable_prodMk_left (x := y))).aemeasurable) := by
  intro s hs
  let S := ψ ⁻¹' s
  have hS : MeasurableSet S := hs.preimage hψ
  let f := S.indicator (fun _ : Y × X => (1 : ℝ))
  have hf : Integrable f ((β : Measure Y).prod (ρ : Measure X)) :=
    Integrable.indicator (integrable_const _) hS
  calc
    _ = ∫ y, ∫ x, f (y, x) ∂(ρ : Measure X) ∂(β : Measure Y) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      let g : X → W := fun x => ψ (y, x)
      have hg : Measurable g := hψ.comp (measurable_prodMk_left (x := y))
      change ((ρ : Measure X).map g).real s =
        ∫ x, (g ⁻¹' s).indicator (fun _ : X => (1 : ℝ)) x ∂(ρ : Measure X)
      refine Eq.trans ?_ (integral_indicator_one (μ := (ρ : Measure X)) (hs.preimage hg)).symm
      change ((ρ : Measure X).map g s).toReal = ((ρ : Measure X) (g ⁻¹' s)).toReal
      rw [Measure.map_apply hg hs]
    _ = ∫ p, f p ∂(β : Measure Y).prod (ρ : Measure X) := (integral_prod f hf).symm
    _ = ((β : Measure Y).prod (ρ : Measure X)).real S := integral_indicator_one hS
    _ = _ := by
      change (((β : Measure Y).prod (ρ : Measure X)) (ψ ⁻¹' s)).toReal =
        (Measure.map ψ ((β : Measure Y).prod (ρ : Measure X)) s).toReal
      rw [Measure.map_apply hψ hs]
-- Relative measure preservation over the two coordinate invariant factors.
-- This is the conditional-law form of Proposition 5.9 in Houdayer's notes.
def H1 : Prop :=
  ∀ (L R W : Type) [Group L] [Group R]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    [MeasurableSpace W] [StandardBorelSpace W] [MulAction (L × R) W]
    [MeasurableSMul₂ (L × R) W]
    (μ : ProbabilityMeasure L) (ν : ProbabilityMeasure R) (η : ProbabilityMeasure W),
    HaarClass μ → HaarClass ν →
    StationaryUnder (fun l : L => (l, (1 : R))) (μ : Measure L) (η : Measure W) →
    StationaryUnder (fun r : R => ((1 : L), r)) (ν : Measure R) (η : Measure W) →
    (∀ a : L × R, Measure.QuasiMeasurePreserving (a • ·) (η : Measure W) (η : Measure W)) →
    ∃ (C₁ C₂ : Type) (m₁ : MeasurableSpace C₁) (m₂ : MeasurableSpace C₂),
      letI := m₁
      letI := m₂
      StandardBorelSpace C₁ ∧ StandardBorelSpace C₂ ∧
      ∃ (q₁ : W → C₁) (q₂ : W → C₂) (κ : C₁ × C₂ → ProbabilityMeasure W),
        Measurable q₁ ∧ Measurable q₂ ∧ Measurable κ ∧
        (∀ r : R, ∀ᵐ w ∂(η : Measure W), q₁ (((1 : L), r) • w) = q₁ w) ∧
        (∀ l : L, ∀ᵐ w ∂(η : Measure W), q₂ ((l, (1 : R)) • w) = q₂ w) ∧
        HasMean η (η : Measure W) (fun w => κ (q₁ w, q₂ w)) ∧
        Covariant (A := L × R) (η : Measure W) (fun w => κ (q₁ w, q₂ w))

-- On the product Poisson boundary times a factorwise ergodic pmp action,
-- coordinate invariant observables descend to the boundary.
-- Use Corollaries 5.10 and 3.29 in Houdayer's notes.
def H2 : Prop :=
  ∀ (L R X Y : Type) [Group L] [Group R]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MulAction (L × R) X] [MulAction (L × R) Y]
    [MeasurableSMul₂ (L × R) X] [MeasurableSMul₂ (L × R) Y]
    (ρ : ProbabilityMeasure X) (β : ProbabilityMeasure Y),
    SMulInvariantMeasure (L × R) X (ρ : Measure X) →
    FactorErgodic L R X (ρ : Measure X) →
    ∀ (μ : ProbabilityMeasure L) (ν : ProbabilityMeasure R),
    HaarClass μ → HaarClass ν →
    (∀ p : L × R, Measure.QuasiMeasurePreserving (p • ·) (β : Measure Y) (β : Measure Y)) →
    PoissonModel ((μ : Measure L).prod (ν : Measure R)) β →
    StationaryUnder id ((μ : Measure L).prod (ν : Measure R)) (β : Measure Y) →
    StationaryUnder (fun l : L => (l, (1 : R))) (μ : Measure L) (β : Measure Y) ∧
    StationaryUnder (fun r : R => ((1 : L), r)) (ν : Measure R) (β : Measure Y) ∧
    CoordinateDescent L R X Y ρ β
def H3 : Prop :=
  ∀ (A Y W : Type) [Group A] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace W]
    [MeasurableSpace.CountablyGenerated W] [MulAction A Y] [MulAction A W]
    [MeasurableSMul₂ A Y] [MeasurableSMul₂ A W]
    (β : ProbabilityMeasure Y) (η : Measure W)
    (F D : Y → ProbabilityMeasure W), ReflectsBounds A Y β →
    Measurable F → Measurable D → HasMean β η F → HasMean β η D →
    Covariant (A := A) (β : Measure Y) F → Covariant (A := A) (β : Measure Y) D →
    F =ᵐ[(β : Measure Y)] D

theorem main : H1 → H2 → H3 → OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 L R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    X Y W _ _ _ _ _ _ _ _ _ _ _ _ ρ β hρ hErg μ ν hμ hν hNS hModel hStat
    π hπ _hπEq ψ hψ hψπ hψEq
  let A := L × R
  let μYX := (β : Measure Y).prod (ρ : Measure X)
  let η : ProbabilityMeasure W :=
    ProbabilityMeasure.map ⟨μYX, inferInstance⟩ hψ.aemeasurable
  letI : SMulInvariantMeasure A X (ρ : Measure X) := hρ
  have hη : (η : Measure W) = μYX.map ψ := rfl
  have hQΨ : Measure.QuasiMeasurePreserving ψ μYX (η : Measure W) :=
    ⟨hψ, by rw [hη]⟩
  have hQ (a : A) : Measure.QuasiMeasurePreserving (a • · : Y × X → Y × X) μYX μYX := by
    have hY : Measurable (a • · : Y → Y) := measurable_const_smul a
    have hX : Measurable (a • · : X → X) := measurable_const_smul a
    refine ⟨hY.prodMap hX, ?_⟩
    change μYX.map (Prod.map (a • · : Y → Y) (a • · : X → X)) ≪ μYX
    rw [show μYX = (β : Measure Y).prod (ρ : Measure X) from rfl,
      ← Measure.map_prod_map _ _ hY hX, (measurePreserving_smul a (ρ : Measure X)).map_eq]
    exact (hNS a).absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
  have hNSη (a : A) :
      Measure.QuasiMeasurePreserving (a • · : W → W) (η : Measure W) η := by
    have hqa := hQΨ.comp (hQ a)
    have heq : ψ ∘ (a • · : Y × X → Y × X) = (a • · : W → W) ∘ ψ := by
      funext p
      exact hψEq a p.1 p.2
    rw [heq] at hqa
    refine ⟨measurable_const_smul a, ?_⟩
    rw [hη, Measure.map_map (measurable_const_smul a) hψ, ← hη]
    exact hqa.absolutelyContinuous
  obtain ⟨hL, hR, hDesc⟩ := h2 L R X Y ρ β hρ hErg μ ν hμ hν hNS hModel hStat
  have hηL : StationaryUnder (fun l : L => (l, (1 : R))) (μ : Measure L) (η : Measure W) :=
    stationaryImage ρ β μ (measurable_id.prodMk measurable_const) hL hψ hψEq
  have hηR : StationaryUnder (fun r : R => ((1 : L), r)) (ν : Measure R) (η : Measure W) :=
    stationaryImage ρ β ν (measurable_const.prodMk measurable_id) hR hψ hψEq
  obtain ⟨C₁, C₂, m₁, m₂, sb₁, sb₂, q₁, q₂, κ, hq₁, hq₂, hκ, hi₁, hi₂, hMean, hCov⟩ :=
    h1 L R W μ ν η hμ hν hηL hηR hNSη
  letI := m₁
  letI := m₂
  letI := sb₁
  letI := sb₂
  obtain ⟨c₁, hc₁, hC₁⟩ := hDesc C₁ (q₁ ∘ ψ) (hq₁.comp hψ) (Or.inl fun r => by
    filter_upwards [hQΨ.ae (hi₁ r)] with p hp
    change q₁ (ψ (((1 : L), r) • p.1, (1, r) • p.2)) = q₁ (ψ p)
    rw [hψEq]
    exact hp)
  obtain ⟨c₂, hc₂, hC₂⟩ := hDesc C₂ (q₂ ∘ ψ) (hq₂.comp hψ) (Or.inr fun l => by
    filter_upwards [hQΨ.ae (hi₂ l)] with p hp
    change q₂ (ψ ((l, (1 : R)) • p.1, (l, 1) • p.2)) = q₂ (ψ p)
    rw [hψEq]
    exact hp)
  let e : W → ProbabilityMeasure W := fun w => κ (q₁ w, q₂ w)
  let d : Y → ProbabilityMeasure W := fun y => κ (c₁ y, c₂ y)
  have he : Measurable e := hκ.comp (hq₁.prodMk hq₂)
  have hd : Measurable d := hκ.comp (hc₁.prodMk hc₂)
  have hdψ : ∀ᵐ p ∂μYX, d p.1 = e (ψ p) := by
    filter_upwards [hC₁, hC₂] with p hp₁ hp₂
    change c₁ p.1 = q₁ (ψ p) at hp₁
    change c₂ p.1 = q₂ (ψ p) at hp₂
    simp only [d, e, hp₁, hp₂]
  have hMeand : HasMean β (η : Measure W) d := by
    intro s hs
    have hRe : Measurable (fun w => (e w : Measure W).real s) :=
      ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp he)).ennreal_toReal
    have hM := hMean s hs
    change (∫ w, (e w : Measure W).real s ∂(η : Measure W)) = _ at hM
    rw [hη, integral_map hψ.aemeasurable hRe.aestronglyMeasurable] at hM
    rw [hη, ← hM]
    have hAE : (fun p : Y × X => (e (ψ p) : Measure W).real s) =ᵐ[μYX]
        fun p => (d p.1 : Measure W).real s :=
      hdψ.mono fun _ hp => congrArg (fun m : ProbabilityMeasure W => (m : Measure W).real s) hp.symm
    rw [integral_congr_ae hAE]
    have hdRe : Measurable (fun y => (d y : Measure W).real s) :=
      ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hd)).ennreal_toReal
    have hf := measurePreserving_fst (μ := (β : Measure Y)) (ν := (ρ : Measure X))
    have hI := integral_map (μ := μYX) hf.measurable.aemeasurable hdRe.aestronglyMeasurable
    rw [hf.map_eq] at hI
    exact hI
  have hCovd : Covariant (A := A) (β : Measure Y) d := by
    intro a
    have hOver : ∀ᵐ p ∂μYX,
        (d (a • p.1) : Measure W) = (d p.1 : Measure W).map (a • ·) := by
      filter_upwards [hdψ, (hQ a).ae hdψ, hQΨ.ae (hCov a)] with p hp hpa hCa
      change d (a • p.1) = e (ψ (a • p.1, a • p.2)) at hpa
      rw [hpa, hp, hψEq]
      exact hCa
    exact (Measure.ae_ae_of_ae_prod hOver).mono fun _ hy => hy.exists.choose_spec
  let F : Y → ProbabilityMeasure W := fun y =>
    ρ.map (hψ.comp (measurable_prodMk_left (x := y))).aemeasurable
  have hF : Measurable F := measurableSlice ρ hψ
  have hMeanF : HasMean β (η : Measure W) F := meanSlice β ρ hψ
  have hCovF : Covariant (A := A) (β : Measure Y) F := by
    intro a
    refine Eventually.of_forall fun y => ?_
    let f (y : Y) (x : X) := ψ (y, x)
    have hf (y : Y) : Measurable (f y) := hψ.comp measurable_prodMk_left
    change (ρ : Measure X).map (f (a • y)) =
      ((ρ : Measure X).map (f y)).map (a • ·)
    rw [Measure.map_map (measurable_const_smul a) (hf y)]
    have heq : (a • · : W → W) ∘ f y = f (a • y) ∘ (a • · : X → X) := by
      funext x
      exact (hψEq a y x).symm
    rw [heq, ← Measure.map_map (hf (a • y)) (measurable_const_smul a),
      (measurePreserving_smul a (ρ : Measure X)).map_eq]
  have hdF : d =ᵐ[(β : Measure Y)] F :=
    h3 A Y W β η d F hModel.2.2 hd hF hMeand hMeanF hCovd hCovF
  let j : W → X × W := fun w => (π w, w)
  have hj : Measurable j := hπ.prodMk measurable_id
  let enc : W → ProbabilityMeasure (X × W) := fun w => (e w).map hj.aemeasurable
  refine ⟨enc, (measurableProbabilityMap hj).comp he, ?_⟩
  have hSupport : ∀ᵐ p ∂μYX, e (ψ p) = F p.1 := by
    filter_upwards [hdψ, Measure.quasiMeasurePreserving_fst.ae hdF] with p hp hp'
    exact hp.symm.trans hp'
  have hSwapped := (Measure.measurePreserving_swap (μ := (ρ : Measure X))
    (ν := (β : Measure Y))).quasiMeasurePreserving.ae hSupport
  filter_upwards [hSwapped] with p hp
  apply Subtype.ext
  change (e (ψ (p.2, p.1)) : Measure W).map j =
    (ρ : Measure X).map (fun x => (x, ψ (p.2, x)))
  change e (ψ (p.2, p.1)) = F p.2 at hp
  rw [hp]
  change ((ρ : Measure X).map (fun x => ψ (p.2, x))).map j = _
  have hSlice : Measurable (fun x : X => ψ (p.2, x)) :=
    hψ.comp (measurable_prodMk_left (x := p.2))
  rw [Measure.map_map hj hSlice]
  congr 1
  funext x
  exact Prod.ext (hψπ p.2 x) rfl

end

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
