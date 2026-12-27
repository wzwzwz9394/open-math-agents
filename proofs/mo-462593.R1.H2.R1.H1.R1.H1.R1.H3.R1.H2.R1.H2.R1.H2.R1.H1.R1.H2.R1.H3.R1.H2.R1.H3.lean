import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set Filter
open scoped ENNReal ProbabilityTheory

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro A Y W _ _ _ _ _ _ _ _ _ β η F D reflect hF hD hMeanF hMeanD hCovF hCovD
  have hApply (s : Set W) (hs : MeasurableSet s) :
      ∀ᵐ y ∂(β : Measure Y), (F y : Measure W) s = (D y : Measure W) s := by
    let f : Y → ℝ := fun y => (F y : Measure W).real s
    let d : Y → ℝ := fun y => (D y : Measure W).real s
    have hf : Measurable f :=
      ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hF)).ennreal_toReal
    have hd : Measurable d :=
      ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hD)).ennreal_toReal
    have hfB (y : Y) : |f y| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ f y from ENNReal.toReal_nonneg)]
      exact measureReal_le_one
    have hdB (y : Y) : |d y| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ d y from ENNReal.toReal_nonneg)]
      exact measureReal_le_one
    have hMoment (a : A) : (∫ y, f (a • y) ∂(β : Measure Y)) =
        (∫ y, d (a • y) ∂(β : Measure Y)) := by
      have ha : Measurable (a • · : W → W) := measurable_const_smul a
      have hsa := hs.preimage ha
      have hF' : (fun y => f (a • y)) =ᵐ[(β : Measure Y)]
          fun y => (F y : Measure W).real ((a • ·) ⁻¹' s) := by
        filter_upwards [hCovF a] with y hy
        change (F (a • y) : Measure W).real s = _
        simp only [Measure.real, hy, Measure.map_apply ha hs]
      have hD' : (fun y => d (a • y)) =ᵐ[(β : Measure Y)]
          fun y => (D y : Measure W).real ((a • ·) ⁻¹' s) := by
        filter_upwards [hCovD a] with y hy
        change (D (a • y) : Measure W).real s = _
        simp only [Measure.real, hy, Measure.map_apply ha hs]
      rw [integral_congr_ae hF', integral_congr_ae hD', hMeanF _ hsa, hMeanD _ hsa]
    have boundedIntegrable (g : Y → ℝ) (hg : Measurable g) (hB : ∀ y, |g y| ≤ 1)
        (a : A) : Integrable (fun y => g (a • y)) (β : Measure Y) :=
      (integrable_const (1 : ℝ)).mono'
        (hg.comp (measurable_const_smul a)).aestronglyMeasurable
        (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hB (a • y))
    have hz := reflect (fun y => f y - d y) (hf.sub hd)
      ⟨2, fun y => (abs_sub _ _).trans (by linarith [hfB y, hdB y])⟩ 0 (fun a => by
        rw [integral_sub (boundedIntegrable f hf hfB a) (boundedIntegrable d hd hdB a),
          hMoment a, sub_self, abs_zero])
    filter_upwards [hz] with y hy
    have hEq : f y = d y := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hy (abs_nonneg _)))
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hEq
  obtain ⟨S, hSc, hSgen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := W)
  let T := generateSetAlgebra S
  have hTc : T.Countable := countable_generateSetAlgebra hSc
  have hTgen : ‹MeasurableSpace W› = MeasurableSpace.generateFrom T :=
    hSgen.trans generateFrom_generateSetAlgebra_eq.symm
  have hTpi : IsPiSystem T := fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  have hAll : ∀ᵐ y ∂(β : Measure Y), ∀ s ∈ T,
      (F y : Measure W) s = (D y : Measure W) s := by
    rw [ae_ball_iff hTc]
    intro s hs
    apply hApply s
    rw [hTgen]
    exact MeasurableSpace.measurableSet_generateFrom hs
  filter_upwards [hAll] with y hy
  apply Subtype.ext
  letI : IsProbabilityMeasure (F y : Measure W) := (F y).prop
  letI : IsProbabilityMeasure (D y : Measure W) := (D y).prop
  exact ext_of_generate_finite (μ := (F y : Measure W)) (ν := (D y : Measure W))
    T hTgen hTpi hy (by simp)
