import OMAReductions.R_mo_496227_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set OMA.S_mo_496227

namespace OMA.P_mo_496227_R1_H3_R1_H3_R1_H2

private theorem signed_power_integrable (k : ℕ) (hk : 0 < (k : ℤ))
    (f : LevelOneCuspForm k) (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) *
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) (Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair hk f).hasMellin (r : ℂ)).1
  change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((r : ℂ) - 1) •
    f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) (Ioi 0) at h
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp h.re
  intro t ht
  have ht' : 0 < t := ht
  change ((t : ℂ) ^ ((r : ℂ) - 1) *
    f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re = _
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht'.le]
  simp

private theorem signed_cosh_integrable (k : ℕ) (hk : 0 < (k : ℤ))
    (f : LevelOneCuspForm k) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (t ^ ((k : ℝ) / 2 - 1) *
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) *
        Real.cosh (x * |Real.log t|)) (Ioi 0) := by
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp
    (((signed_power_integrable k hk f ((k : ℝ) / 2 + x)).add
      (signed_power_integrable k hk f ((k : ℝ) / 2 - x))).div_const (2 : ℝ))
  intro t ht
  have ht' : 0 < t := ht
  dsimp
  have hcosh : Real.cosh (x * |Real.log t|) = Real.cosh (x * Real.log t) := by
    rcases le_total 0 (Real.log t) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cosh_neg]
  rw [hcosh, Real.cosh_eq]
  have hpos : t ^ ((k : ℝ) / 2 + x - 1) = t ^ ((k : ℝ) / 2 - 1) *
      Real.exp (x * Real.log t) := by
    rw [show (k : ℝ) / 2 + x - 1 = ((k : ℝ) / 2 - 1) + x by ring,
      Real.rpow_add ht', Real.rpow_def_of_pos ht' x, mul_comm (Real.log t) x]
  have hneg : t ^ ((k : ℝ) / 2 - x - 1) = t ^ ((k : ℝ) / 2 - 1) *
      Real.exp (-(x * Real.log t)) := by
    rw [show (k : ℝ) / 2 - x - 1 = ((k : ℝ) / 2 - 1) + -x by ring,
      Real.rpow_add ht', Real.rpow_def_of_pos ht' (-x), mul_neg, mul_comm (Real.log t) x]
  rw [hpos, hneg]
  ring

end OMA.P_mo_496227_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H3_R1.H2 := by
  intro k hk f x
  exact OMA.P_mo_496227_R1_H3_R1_H3_R1_H2.signed_cosh_integrable k hk f x
