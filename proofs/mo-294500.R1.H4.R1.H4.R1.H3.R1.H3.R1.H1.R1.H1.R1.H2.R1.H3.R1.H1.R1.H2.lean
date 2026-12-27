import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

open MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace

-- Credit: @bigdegenenergy

open OMA.S_mo_294500 OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2

private noncomputable def graphPt {d : ℕ} (φ : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

private noncomputable def extOp {d : ℕ} (φ : Space d → ℝ) (U : Set (Space d))
    (g : Space d → ℂ) (x : Space (d + 1)) : ℂ :=
  ∫ u in U, (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u

private lemma continuousOn_graphPt {d : ℕ} {φ : Space d → ℝ} {s : Set (Space d)}
    (hφ : ContinuousOn φ s) : ContinuousOn (graphPt φ) s := by
  unfold graphPt
  have hpi : ContinuousOn (fun u : Space d =>
      (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) (φ u) : Fin (d + 1) → ℝ)) s := by
    refine continuousOn_pi.mpr fun i => Fin.lastCases ?_ ?_ i
    · simpa only [Fin.snoc_last] using hφ
    · intro j
      simpa only [Fin.snoc_castSucc] using
        (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).continuousOn
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).continuousOn.comp hpi
    (fun _ _ => Set.mem_univ _)

private theorem inputBound : H2 := by
  intro d
  let V := volume (ball (0 : Space d) (1 / 2)) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hV : V < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  refine ⟨V.toReal + 1, by positivity, ?_⟩
  intro φ hφ U hUm hUs g hgm hg
  let μ : Measure (Space d) := volume.restrict U
  have hUfin : volume U < ⊤ := (measure_mono hUs).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure μ := ⟨by simpa [μ, hUm] using hUfin⟩
  have hg' : ∀ᵐ u ∂μ, ‖g u‖ ≤ 1 := (ae_restrict_mem hUm).mono fun u hu => hg u (hUs hu)
  refine ⟨(memLp_indicator_iff_restrict hUm).mpr
    (MemLp.of_bound hgm.aestronglyMeasurable _ hg'), ?_, ?_⟩
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hUm]
    calc
      _ ≤ μ Set.univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal 1 := eLpNorm_le_of_ae_bound hg'
      _ ≤ V := by
        rw [ENNReal.ofReal_one, mul_one]
        exact ENNReal.rpow_le_rpow (by simpa [μ] using measure_mono hUs) (by positivity)
      _ = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal hV.ne).symm
      _ ≤ ENNReal.ofReal (V.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  · change Continuous (extOp φ U g)
    have hUs' := hUs.trans (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    have hgraph := continuousOn_graphPt (hφ.mono hUs')
    apply continuous_of_dominated (μ := μ) (bound := fun _ => (1 : ℝ))
    · intro x
      have hchar : ContinuousOn (fun u => (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ)) U :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          ((continuous_const.inner continuous_id).neg))).continuousOn.comp hgraph
            (fun _ _ => mem_univ _)
      exact (hchar.aestronglyMeasurable hUm).mul hgm.aestronglyMeasurable
    · intro x
      filter_upwards [hg'] with u hu
      simpa only [norm_mul, Circle.norm_coe, one_mul] using hu
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun u =>
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          ((continuous_id.inner continuous_const).neg))).mul continuous_const

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2.inputBound
