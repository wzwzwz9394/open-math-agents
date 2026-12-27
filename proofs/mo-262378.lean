import OMAStatements.S_mo_262378
import Mathlib

/-! Take `u = i f` with `f` a smooth bump supported in `[-2, 2]`. For `x > 4` the kernel is not singular on the support, the
transform of `u` at `x` is `∫ f y / (π (x - y)) dy`, and this is at least `c / x` with `c = ∫ f / (2 π) > 0`. Since `q < 1`,
`x ^ (-q)` is not integrable at infinity, so the left side is infinite while the right side is finite. -/

open MeasureTheory Complex Filter Topology Real OMA.S_mo_262378

theorem OMA.solution : type_of% @OMA.S_mo_262378.main := by
  rintro ⟨p, q, C, -, -, a, b, d, H⟩
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have z {y : ℝ} (h : 2 ≤ |y|) : f y = 0 := f.zero_of_le_dist (by simpa [Real.dist_eq] using h)
  have i := f.integrable (μ := volume)
  let u y := I * f y
  have v : Continuous u := continuous_const.mul (continuous_ofReal.comp f.continuous)
  have w : HasCompactSupport u := f.hasCompactSupport.comp_left (g := fun y : ℝ => I * y) (by simp)
  have h := (H u (contDiff_const.mul (ofRealCLM.contDiff.comp f.contDiff)) w).trans_lt (ENNReal.mul_lt_top d (v.memLp_of_hasCompactSupport w).eLpNorm_lt_top)
  let c := (∫ y, f y) * (2 * π)⁻¹
  have c0 : 0 < c := mul_pos f.integral_pos (by positivity)
  let g := (Set.Ioi 4).indicator fun x : ℝ => c * x⁻¹
  have m : eLpNorm g q volume ≤ eLpNorm (hilbertTransform u) q volume := by
    refine eLpNorm_mono fun x => ?_
    by_cases l : 4 < x
    · have e : hilbertTransform u x = (∫ y, f y / (π * (x - y)) : ℝ) := by
        refine (tendsto_const_nhds.congr' ?_).limUnder_eq
        filter_upwards [Ioo_mem_nhdsGT one_pos] with r k
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · refine (Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))).symm
          congr with y
          simp only [u]
          rw [mul_assoc, mul_div_mul_left _ _ I_ne_zero]
          push_cast
          rfl
        · intro y n
          have : 2 ≤ |y| := by
            simp only [Set.mem_setOf_eq, not_lt] at n
            exact (by linarith [(abs_le.1 n).2, k.2] : 2 ≤ y).trans (le_abs_self y)
          simp [u, z this]
      have t y : 0 ≤ f y / (π * (x - y)) ∧ f y / (π * (x - y)) ≤ f y ∧ f y * (2 * π * x)⁻¹ ≤ f y / (π * (x - y)) := by
        obtain n | n := le_or_gt 2 |y|
        · simp [z n]
        have := abs_lt.1 n
        have k : 1 ≤ π * (x - y) := by nlinarith [pi_gt_three]
        exact ⟨div_nonneg f.nonneg (by linarith), div_le_self f.nonneg k,
          mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by nlinarith [pi_gt_three])) f.nonneg⟩
      rw [e, norm_real]
      simp only [g, Set.indicator_of_mem (Set.mem_Ioi.2 l)]
      rw [norm_of_nonneg (by positivity), mul_assoc, ← mul_inv, ← integral_mul_const]
      exact (integral_mono (i.mul_const _) (i.mono' (f.continuous.measurable.div (by fun_prop)).aestronglyMeasurable (.of_forall fun y => (norm_of_nonneg (t y).1).trans_le (t y).2.1)) fun y => (t y).2.2).trans (Real.le_norm_self _)
    · simp [g, l]
  have n : MemLp g q := ⟨((measurable_id.inv.const_mul c).indicator measurableSet_Ioi).aestronglyMeasurable, m.trans_lt h⟩
  have o := ((n.integrable_norm_rpow a.ne' (b.trans ENNReal.one_lt_top).ne).const_mul (c ^ (-q.toReal))).integrableOn (s := Set.Ioi 4)
  have r := (integrableOn_Ioi_rpow_iff (s := -q.toReal) four_pos).1 (o.congr_fun (fun x l => ?_) measurableSet_Ioi)
  · have := (ENNReal.toReal_lt_toReal b.ne_top ENNReal.one_ne_top).2 b
    simp at this
    linarith
  · have : 0 < x := four_pos.trans l
    simp only [g, Set.indicator_of_mem l]
    rw [norm_of_nonneg (by positivity), mul_rpow c0.le (by positivity), ← mul_assoc, ← rpow_add c0, inv_rpow this.le, rpow_neg this.le]
    simp
