import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro A B gA gB mA mB mMul π law v hπ hv hInv hH p
  let τ := law.map π
  have hL : Measure.map (π p * ·) τ = τ :=
    @map_mul_left_eq_self B mB _ τ hInv (π p)
  have hm : Measurable (π p * ·) := measurable_const_mul _
  calc
    v (π p) = ∫ z, v (π (p * z)) ∂law := (hH p).symm
    _ = ∫ y, v (π p * y) ∂τ := by
      symm
      simpa only [Function.comp_apply, map_mul, τ] using
        (integral_map (μ := law) hπ.aemeasurable (hv.comp hm).aestronglyMeasurable)
    _ = ∫ y, v y ∂τ := by
      calc
        _ = ∫ y, v y ∂τ.map (π p * ·) :=
          (integral_map (μ := τ) hm.aemeasurable hv.aestronglyMeasurable).symm
        _ = _ := by rw [hL]
    _ = ∫ z, v (π z) ∂law := integral_map hπ.aemeasurable hv.aestronglyMeasurable
    _ = v (π 1) := by simpa only [one_mul] using hH 1
