import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @xterLeVrai

open OMA.S_mo_379489 MeasureTheory Metric
open scoped ENNReal

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  let K := closedBall (0 : Space 3) 4
  refine ⟨max 1 (volume K).toReal, le_max_left _ _, ?_⟩
  intro δ hδ hhalf m hm S hb hKT
  -- Use the whole family as the test subfamily in a single fixed convex body.
  have h := hKT K (convex_closedBall _ _) S (Finset.Subset.refl _) (by
    intro p hp x hx
    obtain ⟨t, ht, hdist⟩ := hx
    have hu : ‖(p.1 : Space 3)‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using p.1.property
    apply mem_closedBall.mpr
    refine (dist_triangle x (p.2 + t • (p.1 : Space 3)) 0).trans ?_
    rw [dist_zero_right]
    refine (add_le_add hdist (norm_add_le _ _)).trans ?_
    rw [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_one]
    linarith [hb p hp, ht.2])
  have hfin : volume K ≠ ∞ := measure_closedBall_lt_top.ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  rw [ENNReal.toReal_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ m / δ ^ 2)] at hr
  calc
    _ ≤ δ ^ 2 * (m / δ ^ 2 * (volume K).toReal) :=
      mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = (volume K).toReal * m := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hm
