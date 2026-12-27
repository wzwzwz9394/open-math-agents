import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set OMA.S_mo_496227

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1.H1 := by
  intro k hk f x
  let a := (k : ℝ) / 2
  -- One family of shifted Mellin transforms supplies both exponentials.
  have power (y : ℝ) : IntegrableOn (fun t : ℝ ↦ t ^ (a + y - 1) *
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) (Ioi 0) := by
    have h := ((CuspForm.isStrongFEPair hk f).hasMellin ((a + y : ℝ) : ℂ)).1
    change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (((a + y : ℝ) : ℂ) - 1) •
      f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) (Ioi 0) at h
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp h.re
    intro t ht
    change ((t : ℂ) ^ (((a + y : ℝ) : ℂ) - 1) *
      f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re = _
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow (le_of_lt (show 0 < t from ht))]
    simp
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp
    (((power x).add (power (-x))).div_const (2 : ℝ))
  intro t ht
  have ht' : 0 < t := ht
  have shift (y : ℝ) : t ^ (a + y - 1) = t ^ (a - 1) * Real.exp (y * Real.log t) := by
    rw [show a + y - 1 = a - 1 + y by ring, Real.rpow_add ht',
      Real.rpow_def_of_pos ht' y, mul_comm y]
  have hc : Real.cosh (x * |Real.log t|) = Real.cosh (x * Real.log t) := by
    rw [← Real.cosh_abs, abs_mul, abs_abs, ← abs_mul, Real.cosh_abs]
  dsimp only [Pi.add_apply]
  rw [shift, shift, neg_mul, hc, Real.cosh_eq]
  unfold a
  ring
