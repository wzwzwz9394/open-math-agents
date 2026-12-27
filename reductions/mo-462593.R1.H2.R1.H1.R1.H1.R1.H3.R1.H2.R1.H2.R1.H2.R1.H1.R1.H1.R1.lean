import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

private abbrev Walk (C : Type) := C × (ℕ → C)

private def translate {C : Type} [Mul C] (p : C) (w : Walk C) : Walk C :=
  (p * w.1, w.2)

private def advance {C : Type} [Mul C] (w : Walk C) : Walk C :=
  (w.1 * w.2 0, fun n => w.2 (n + 1))

private def position {C : Type} [Mul C] (w : Walk C) (n : ℕ) : C :=
  Nat.rec w.1 (fun i x => x * w.2 i) n

private noncomputable def walkLaw {C : Type} [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Measure (Walk C) :=
  (μ : Measure C).prod (Measure.infinitePi fun _ : ℕ => (μ : Measure C))

private instance {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    IsProbabilityMeasure (walkLaw μ) := by
  unfold walkLaw
  infer_instance

private def Bounded {X : Type} (f : X → ℝ) : Prop :=
  ∃ K : ℝ, ∀ x, |f x| ≤ K

private def Harmonic {C : Type} [Mul C] [MeasurableSpace C] (μ : ProbabilityMeasure C)
    (u : C → ℝ) : Prop :=
  ∀ p, (∫ z, u (p * z) ∂(μ : Measure C)) = u p

private def HaarPair {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) : Prop :=
  (μ : Measure C) ≪ m ∧ m ≪ (μ : Measure C)

private noncomputable def walkMoment {C : Type} [Mul C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) (f : Walk C → ℝ) (p : C) : ℝ :=
  ∫ w, f (translate p w) ∂walkLaw μ

private structure WalkLaws {C : Type} [Group C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Prop where
  translateQMP : ∀ p : C, Measure.QuasiMeasurePreserving (translate p) (walkLaw μ) (walkLaw μ)
  advanceQMP : Measure.QuasiMeasurePreserving advance (walkLaw μ) (walkLaw μ)
  advanceMap : (walkLaw μ).map advance =
    ((μ : Measure C).prod (walkLaw μ)).map (fun pw : C × Walk C => translate pw.1 pw.2)

private structure WalkFactor {C : Type} [Group C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) where
  Space : Type
  measurableSpace : MeasurableSpace Space
  standardBorel : @StandardBorelSpace Space measurableSpace
  action : MulAction C Space
  measurableAction : @MeasurableSMul₂ C Space action.toSMul _ measurableSpace
  project : Walk C → Space
  measurableProject : @Measurable (Walk C) Space _ measurableSpace project
  shiftFixed : (fun w => project (advance w)) =ᵐ[walkLaw μ] project
  equivariant :
    letI := action
    ∀ p : C, (fun w => project (translate p w)) =ᵐ[walkLaw μ] fun w => p • project w
  lift :
    letI := measurableSpace
    ∀ f : Walk C → ℝ, Measurable f → Bounded f →
      (fun w => f (advance w)) =ᵐ[walkLaw μ] f →
      ∃ g : Space → ℝ, Measurable g ∧ Bounded g ∧ f =ᵐ[walkLaw μ] g ∘ project

private theorem bounded_integrable {X : Type} [MeasurableSpace X] {η : Measure X}
    [IsFiniteMeasure η] {f : X → ℝ} (hf : Measurable f) (K : ℝ)
    (hK : ∀ x, |f x| ≤ K) : Integrable f η :=
  (integrable_const K).mono' hf.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hK x

private theorem measurable_translate {C : Type} [Mul C] [MeasurableSpace C]
    [MeasurableMul₂ C] :
    Measurable (fun v : C × Walk C => translate v.1 v.2) :=
  (measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)

private theorem stationaryMoment {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] (μ : ProbabilityMeasure C) (h : WalkLaws μ)
    {f : Walk C → ℝ} (hf : Measurable f) (hb : Bounded f)
    (hs : (fun w => f (advance w)) =ᵐ[walkLaw μ] f) :
    Harmonic μ (walkMoment μ f) := by
  obtain ⟨K, hK⟩ := hb
  intro p
  let F : Walk C → ℝ := fun w => f (translate p w)
  have hF : Measurable F := hf.comp (h.translateQMP p).measurable
  have hsmul : Measurable (fun v : C × Walk C => translate v.1 v.2) := measurable_translate
  have hfub : Integrable (fun v : C × Walk C => F (translate v.1 v.2))
      ((μ : Measure C).prod (walkLaw μ)) :=
    bounded_integrable (hF.comp hsmul) K (fun v => hK _)
  have hShift : (fun w => F (advance w)) =ᵐ[walkLaw μ] F := by
    filter_upwards [(h.translateQMP p).ae_eq_comp hs] with w hw
    simpa only [F, Function.comp_apply, advance, translate, mul_assoc] using hw
  calc
    (∫ z, walkMoment μ f (p * z) ∂(μ : Measure C)) =
        ∫ v : C × Walk C, F (translate v.1 v.2) ∂((μ : Measure C).prod (walkLaw μ)) := by
      rw [integral_prod _ hfub]
      simp only [walkMoment, F, translate, mul_assoc]
    _ = ∫ w, F w ∂(walkLaw μ).map advance := by
      rw [h.advanceMap, integral_map hsmul.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ w, F (advance w) ∂walkLaw μ := by
      rw [integral_map h.advanceQMP.measurable.aemeasurable hF.aestronglyMeasurable]
    _ = walkMoment μ f p := integral_congr_ae hShift

/-- Product measure for the initial position and the independent increments. -/
def H1 : Prop :=
  ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure], HaarPair μ m → WalkLaws μ

/-- The two martingale limits for shift-invariant path observables and harmonic functions. -/
def H2 : Prop :=
  ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure], HaarPair μ m → WalkLaws μ →
    (∀ f : Walk C → ℝ, Measurable f → Bounded f →
      (fun w => f (advance w)) =ᵐ[walkLaw μ] f →
      ∀ᵐ w ∂walkLaw μ,
        Tendsto (fun n => walkMoment μ f (position w n)) atTop (𝓝 (f w))) ∧
    (∀ u : C →ᵇ ℝ, Harmonic μ u →
      ∃ f : Walk C → ℝ, Measurable f ∧ Bounded f ∧
        (fun w => f (advance w)) =ᵐ[walkLaw μ] f ∧ ∀ p, walkMoment μ f p = u p)

/-- Standard Borel realization of the shift-invariant factor of the path space.
The shift commutes with the group translations. Its fixed observables form an
invariant subalgebra of the essentially bounded functions. Proposition 3.3
and Section 3 of Chapter 3 in Houdayer give the equivariant realization.
Clipping a representative gives the everywhere bound required by the lift. -/
def H3 : Prop :=
  ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure], HaarPair μ m → WalkLaws μ → Nonempty (WalkFactor μ)

/-- Averaging a bounded measurable function against a law with Haar density is continuous. -/
def H4 : Prop :=
  ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure], (μ : Measure C) ≪ m →
    ∀ v : C → ℝ, Measurable v → Bounded v →
      Continuous (fun p => ∫ z, v (p * z) ∂(μ : Measure C))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 C gC tC tgC lcC scC t2C msC bC μ hEq
  obtain ⟨m, hm, hμ, hmμ⟩ := hEq
  let := hm
  have hPair : HaarPair μ m := ⟨hμ, hmμ⟩
  have hLaw := h1 C μ m hPair
  obtain ⟨hLimit, hRepresent⟩ := h2 C μ m hPair hLaw
  obtain ⟨B⟩ := h3 C μ m hPair hLaw
  let : MeasurableSpace B.Space := B.measurableSpace
  let : MulAction C B.Space := B.action
  let : MeasurableSMul₂ C B.Space := B.measurableAction
  have hπ : Measurable B.project := B.measurableProject
  let η : Measure B.Space := (walkLaw μ).map B.project
  let : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map hπ.aemeasurable
  have hmap (p : C) : η.map (p • ·) = ((walkLaw μ).map (translate p)).map B.project := by
    rw [show η = (walkLaw μ).map B.project from rfl,
      Measure.map_map (measurable_const_smul p) hπ,
      Measure.map_map hπ (hLaw.translateQMP p).measurable]
    exact Measure.map_congr (B.equivariant p).symm
  have hNonsingular (p : C) : Measure.QuasiMeasurePreserving (p • ·) η η := by
    refine ⟨measurable_const_smul p, ?_⟩
    rw [hmap]
    exact Measure.AbsolutelyContinuous.map (hLaw.translateQMP p).absolutelyContinuous hπ
  let ηp : ProbabilityMeasure B.Space := ⟨η, inferInstance⟩
  have hMoment (g : B.Space → ℝ) (hg : Measurable g) (p : C) :
      walkMoment μ (g ∘ B.project) p = ∫ b, g (p • b) ∂η := by
    have hg' : Measurable (fun b => g (p • b)) := hg.comp (measurable_const_smul p)
    rw [show η = (walkLaw μ).map B.project from rfl,
      integral_map hπ.aemeasurable hg'.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [B.equivariant p] with w hw
    exact congrArg g hw
  refine ⟨?model, ?isModel⟩
  case model =>
    constructor
    case Space => exact B.Space
    case measurableSpace => exact B.measurableSpace
    case standardBorel => exact B.standardBorel
    case action => exact B.action
    case measurableAction => exact B.measurableAction
    case law => exact ηp
    case nonsingular => exact hNonsingular
  case isModel =>
    constructor
    · intro g hg hgb
      change Measurable g at hg
      change Bounded g at hgb
      let f := g ∘ B.project
      have hf : Measurable f := hg.comp hπ
      obtain ⟨K, hK⟩ := hgb
      have hfb : Bounded f := ⟨K, fun w => hK (B.project w)⟩
      have hfix : (fun w => f (advance w)) =ᵐ[walkLaw μ] f := by
        filter_upwards [B.shiftFixed] with w hw
        exact congrArg g hw
      have hH := stationaryMoment μ hLaw hf hfb hfix
      have hMeas : Measurable (walkMoment μ f) := by
        exact ((hf.comp measurable_translate).stronglyMeasurable.integral_prod_right'
          (ν := walkLaw μ)).measurable
      have hBound (p : C) : |walkMoment μ f p| ≤ K := by
        rw [← Real.norm_eq_abs]
        have hN : ∀ᵐ w ∂walkLaw μ, ‖f (translate p w)‖ ≤ K :=
          Filter.Eventually.of_forall fun w => by
            simpa [Real.norm_eq_abs, f] using hK (B.project (translate p w))
        simpa [walkMoment] using norm_integral_le_of_norm_le_const hN
      have hCont : Continuous (walkMoment μ f) := by
        have hMean : (fun p => ∫ z, walkMoment μ f (p * z) ∂(μ : Measure C)) =
            walkMoment μ f := funext hH
        rw [← hMean]
        exact h4 C μ m hμ (walkMoment μ f) hMeas ⟨K, hBound⟩
      let u := BoundedContinuousFunction.mkOfBound ⟨walkMoment μ f, hCont⟩ (K + K)
        (fun x y => (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans (add_le_add (hBound x) (hBound y))))
      have hu : ∀ p, u p = walkMoment μ f p := by
        intro p
        rfl
      exact ⟨u, fun p => (hMoment g hg p).symm.trans (hu p).symm, hH⟩
    · intro u hu
      obtain ⟨f, hf, hb, hfix, hRep⟩ := hRepresent u hu
      obtain ⟨g, hg, hgb, heq⟩ := B.lift f hf hb hfix
      exact ⟨g, hg, hgb, fun p => (hMoment g hg p).symm.trans <|
        (integral_congr_ae ((hLaw.translateQMP p).ae_eq_comp heq.symm)).trans (hRep p)⟩
    · intro g hg hgb K hK
      change Measurable g at hg
      change Bounded g at hgb
      change ∀ p, |∫ b, g (p • b) ∂η| ≤ K at hK
      let f := g ∘ B.project
      have hf : Measurable f := hg.comp hπ
      obtain ⟨L, hL⟩ := hgb
      have hfb : Bounded f := ⟨L, fun w => hL (B.project w)⟩
      have hfix : (fun w => f (advance w)) =ᵐ[walkLaw μ] f := by
        filter_upwards [B.shiftFixed] with w hw
        exact congrArg g hw
      change ∀ᵐ b ∂η, |g b| ≤ K
      refine (ae_map_iff hπ.aemeasurable (measurableSet_le hg.abs measurable_const)).2 ?_
      filter_upwards [hLimit f hf hfb hfix] with w hw
      apply le_of_tendsto hw.abs
      exact Filter.Eventually.of_forall fun n => by
        rw [hMoment g hg]
        exact hK (position w n)

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
