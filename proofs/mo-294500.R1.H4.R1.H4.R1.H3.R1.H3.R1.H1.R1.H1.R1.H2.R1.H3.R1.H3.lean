import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ENNReal

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro m r s hr hrs
  let a : ℝ := 1 / r - 1 / s
  have ha : 0 ≤ a := sub_nonneg.mpr (one_div_le_one_div_of_le hr hrs)
  let B := (volume : Measure (Space m)) (ball 0 1)
  have hBfin : B ≠ ⊤ := (measure_ball_lt_top : (volume : Measure (Space m)) (ball 0 1) < ⊤).ne
  have hAfin : B ^ a ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg ha hBfin).ne
  refine ⟨(B ^ a).toReal + 1, by positivity, ?_⟩
  intro R hR f hf
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let μ := (volume : Measure (Space m)).restrict (ball 0 R)
  have hvol : μ univ = ENNReal.ofReal (R ^ m) * B := by
    simp only [μ, Measure.restrict_apply_univ]
    simpa only [B, finrank_euclideanSpace, Fintype.card_fin] using
      (volume : Measure (Space m)).addHaar_ball_of_pos (0 : Space m) hRpos
  have hscale : (ENNReal.ofReal (R ^ m)) ^ a =
      ENNReal.ofReal (R ^ ((m : ℝ) * a)) := by
    rw [ENNReal.ofReal_rpow_of_pos (pow_pos hRpos _), ← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
  have hfactor : μ univ ^ a ≤
      ENNReal.ofReal (((B ^ a).toReal + 1) * R ^ ((m : ℝ) * a)) := by
    rw [hvol, ENNReal.mul_rpow_of_nonneg _ _ ha, hscale, mul_comm,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (B ^ a).toReal + 1)]
    refine mul_le_mul' ?_ le_rfl
    calc
      B ^ a = ENNReal.ofReal (B ^ a).toReal := (ENNReal.ofReal_toReal hAfin).symm
      _ ≤ ENNReal.ofReal ((B ^ a).toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
    (ENNReal.ofReal_le_ofReal hrs) hf.restrict
  have hs : 0 ≤ s := hr.le.trans hrs
  rw [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hs] at hcomp
  exact hcomp.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) hfactor)
