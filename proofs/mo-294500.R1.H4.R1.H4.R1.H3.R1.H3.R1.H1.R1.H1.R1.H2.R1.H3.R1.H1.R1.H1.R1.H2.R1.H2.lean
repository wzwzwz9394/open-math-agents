import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology BigOperators

private noncomputable def phaseFactor {d : ℕ} (φ : Space d → ℝ) (y : Space (d + 1))
    (u : Space d) : ℂ :=
  (Real.fourierChar (-⟪y, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))⟫) : ℂ)

private noncomputable def extension {d : ℕ} (φ : Space d → ℝ) (g : Space d → ℂ)
    (x : Space (d + 1)) : ℂ :=
  ∫ u in univ, phaseFactor φ x u * g u

private lemma continuousOn_graph {d : ℕ} {φ : Space d → ℝ} {U : Set (Space d)}
    (hφ : ContinuousOn φ U) :
    ContinuousOn (fun u : Space d =>
      (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u)) : Space (d + 1))) U := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (d + 1) => ℝ)).comp_continuousOn
    (continuousOn_pi.mpr ?_)
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hφ
  · simpa only [Fin.snoc_castSucc] using
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) j).continuousOn (s := U)

theorem result : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro d φ U hU hφ g hg hs y
  let h : Space d → ℂ := fun u => phaseFactor φ y u * g u
  have hfactor : ContinuousOn (phaseFactor φ y) U := by
    unfold phaseFactor
    exact (continuous_subtype_val.comp Real.continuous_fourierChar).comp_continuousOn
      ((continuousOn_const.inner (continuousOn_graph hφ)).neg)
  have hm : Measurable (U.indicator (phaseFactor φ y)) :=
    hfactor.measurable_piecewise continuousOn_const hU
  have heq : h = fun u => U.indicator (phaseFactor φ y) u * g u := by
    funext u
    by_cases hu : u ∈ U
    · simp [h, hu]
    · have hgu : g u = 0 := Function.notMem_support.mp (fun hg => hu (hs hg))
      simp [h, hgu]
  have ha : AEStronglyMeasurable h volume := by
    rw [heq]
    exact hm.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hn : eLpNorm h 2 volume = eLpNorm g 2 volume := by
    apply eLpNorm_congr_norm_ae
    exact Filter.Eventually.of_forall fun u => by simp only [h, phaseFactor, norm_mul, Circle.norm_coe, one_mul]
  refine ⟨h, ⟨ha, hn.trans_lt hg.2⟩, ?_, hn, ?_⟩
  · intro u hu
    by_contra hgu
    exact hu (by simp [h, Function.notMem_support.mp hgu])
  · intro x
    change extension φ h x = extension φ g (x + y)
    unfold extension
    congr 1
    funext u
    simp only [h, phaseFactor, inner_add_left, neg_add, AddChar.map_add_eq_mul,
      Circle.coe_mul, mul_assoc]

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2.result
