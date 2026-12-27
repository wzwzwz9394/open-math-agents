import OMAReductions.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set OMA.S_mo_496227 OMA.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1

namespace OMA.P_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2

private noncomputable def density {k : ℕ} (f : LevelOneCuspForm k) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re

private noncomputable def coefficient {k : ℕ} (f : LevelOneCuspForm k) (n : ℕ) : ℝ :=
  (fourierCoefficient f (n + 1)).re

private noncomputable def mode (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * (n + 1 : ℕ) * t)

private noncomputable def prefixDensity {k : ℕ} (f : LevelOneCuspForm k) (N : ℕ) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * ∑ n ∈ Finset.range N, coefficient f n * mode n t

private noncomputable def envelope (k : ℕ) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * Real.exp (-2 * Real.pi * (t - 1))

private noncomputable def prefixBound {k : ℕ} (f : LevelOneCuspForm k) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, |coefficient f n| * mode n 1

private noncomputable def tailBound {k : ℕ} (f : LevelOneCuspForm k) (N : ℕ) : ℝ :=
  (∑' n : ℕ, |coefficient f n| * mode n (1 / 2)) *
    Real.exp (-Real.pi * (N + 1 : ℕ))

private noncomputable def wide (t : ℝ) : ℝ := Real.cosh (2 * |Real.log t|)

private theorem envelope_integrable {k : ℕ} (hk : 0 < (k : ℤ)) :
    IntegrableOn (fun t ↦ envelope k t * wide t) (Ioi 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let s : ℝ := (k : ℝ) / 2
  have hpos : 0 < s := by dsimp [s]; positivity
  have hExp : 0 < 2 * Real.pi := by positivity
  have hi {p : ℝ} (hp : -1 < p) :
      IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-(2 * Real.pi) * t)) (Ioi 1) := by
    apply IntegrableOn.mono_set ?_ (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hp
      (show (0 : ℝ) < 1 by norm_num) hExp
  have ha := hi (p := s + 1) (by linarith)
  have hb := hi (p := s - 1) (by linarith)
  apply ((ha.add hb).const_mul (Real.exp (2 * Real.pi) / 2)).mono'
  · simp only [envelope, wide]
    fun_prop
  · apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold envelope wide; positivity)]
    have hw : wide t = (t ^ 2 + (t ^ 2)⁻¹) / 2 := by
      unfold wide
      rw [abs_of_pos (Real.log_pos ht1),
        show 2 * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; norm_num,
        Real.cosh_log (by positivity)]
    have hpow : t ^ (s + 1) = t ^ (s - 1) * t ^ 2 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]
      congr 1
      push_cast
      ring
    have hE : Real.exp (-2 * Real.pi * (t - 1)) =
        Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi) * t) := by rw [← Real.exp_add]; congr 1; ring
    have hInv : (t ^ 2)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ (by nlinarith : (1 : ℝ) < t ^ 2)).le
    rw [hw]
    change (t ^ (s - 1) * Real.exp (-2 * Real.pi * (t - 1))) * ((t ^ 2 + (t ^ 2)⁻¹) / 2) ≤ _
    simp only [Pi.add_apply]
    rw [hE, hpow]
    calc
      _ ≤ (t ^ (s - 1) * (Real.exp (2 * Real.pi) * Real.exp (-(2 * Real.pi) * t))) *
        ((t ^ 2 + 1) / 2) := by gcongr
      _ = _ := by ring

private theorem hasSum_modes {k : ℕ} (f : LevelOneCuspForm k) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ coefficient f n * mode n t)
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re := by
  let z := UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))
  have hq : Function.Periodic.qParam 1 (z : ℂ) =
      (Real.exp (-2 * Real.pi * t) : ℂ) := by
    rw [Complex.ofReal_exp]
    unfold Function.Periodic.qParam z
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using ht)]
    simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    congr 1
    calc
      _ = 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have h := ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL z
  rw [hq] at h
  have hzero : (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
  have hr := Complex.reCLM.hasSum h
  have htail := (hasSum_nat_add_iff' 1).mpr hr
  simp only [Finset.sum_range_one, pow_zero, mul_one, hzero, map_zero, sub_zero] at htail
  have heq (n : ℕ) :
      coefficient f n * mode n t =
        (((UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff (n + 1)) *
          (Real.exp (-2 * Real.pi * t) : ℂ) ^ (n + 1)).re := by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    unfold coefficient fourierCoefficient mode
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [heq]
  exact htail

private theorem prefix_exp_bound (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    mode n t ≤ mode n 1 * Real.exp (-2 * Real.pi * (t - 1)) := by
  unfold mode
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp := mul_nonneg Real.pi_pos.le
    (mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr ht))
  push_cast
  nlinarith

private theorem tail_exp_bound (N j : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    mode (j + N) t ≤ mode (j + N) (1 / 2) *
      (Real.exp (-Real.pi * (N + 1 : ℕ)) * Real.exp (-2 * Real.pi * (t - 1))) := by
  unfold mode
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp := mul_nonneg Real.pi_pos.le (show 0 ≤ (j : ℝ) by positivity)
  have hpt := mul_nonneg Real.pi_pos.le
    (mul_nonneg (show 0 ≤ (j : ℝ) + N by positivity) (sub_nonneg.mpr ht))
  push_cast
  nlinarith

theorem prove_envelopes : OMA.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro k hk
  refine ⟨envelope_integrable hk, ?_⟩
  intro f N
  change 0 ≤ tailBound f N ∧ ∀ t ∈ Ioi (1 : ℝ),
    |prefixDensity f N t| ≤ prefixBound f N * envelope k t ∧
    |density f t - prefixDensity f N t| ≤ tailBound f N * envelope k t
  let B (n : ℕ) := |coefficient f n| * mode n (1 / 2)
  have hB : Summable B := by
    simpa [B, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mode] using
      (hasSum_modes f (by norm_num : (0 : ℝ) < 1 / 2)).summable.norm
  refine ⟨mul_nonneg (tsum_nonneg (fun _ ↦ by unfold mode; positivity))
    (Real.exp_pos _).le, ?_⟩
  intro t ht
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := by linarith
  let d := t ^ ((k : ℝ) / 2 - 1)
  let e := Real.exp (-2 * Real.pi * (t - 1))
  let b := Real.exp (-Real.pi * (N + 1 : ℕ))
  let F (n : ℕ) := coefficient f n * mode n t
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hf := hasSum_modes f ht0
  refine ⟨?_, ?_⟩
  · change |d * ∑ n ∈ Finset.range N, F n| ≤ prefixBound f N * (d * e)
    rw [abs_mul, abs_of_nonneg hd, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hd
    calc
      _ ≤ ∑ n ∈ Finset.range N, |F n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        unfold prefixBound
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro n _
        rw [show |F n| = |coefficient f n| * mode n t by
          simp [F, abs_mul, abs_of_pos (show 0 < mode n t by unfold mode; positivity)],
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (prefix_exp_bound n ht1.le) (abs_nonneg _)
  · have hf_tail : Summable (fun j ↦ |F (j + N)|) := by
      simpa only [Real.norm_eq_abs] using (summable_nat_add_iff N).2 hf.summable.norm
    have hs := hf.summable.sum_add_tsum_nat_add N
    rw [hf.tsum_eq] at hs
    change |d * _ - d * ∑ n ∈ Finset.range N, F n| ≤ (∑' n, B n) * b * (d * e)
    rw [← mul_sub, abs_mul, abs_of_nonneg hd, ← hs, add_sub_cancel_left]
    have hT : |∑' j, F (j + N)| ≤ ∑' j, |F (j + N)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := fun j ↦ F (j + N)) (by simpa only [Real.norm_eq_abs] using hf_tail))
    have hU : (∑' j, |F (j + N)|) ≤ (∑' n, B n) * (b * e) := by
      have hBs : Summable (fun j ↦ B (j + N)) := (summable_nat_add_iff N).2 hB
      calc
        _ ≤ ∑' j, B (j + N) * (b * e) := hf_tail.tsum_le_tsum
          (fun j ↦ by
            dsimp [F, B]
            rw [abs_mul, abs_of_pos (show 0 < mode (j + N) t by unfold mode; positivity),
              mul_assoc]
            exact mul_le_mul_of_nonneg_left (tail_exp_bound N j ht1.le) (abs_nonneg _))
          (hBs.mul_right _)
        _ = (∑' j, B (j + N)) * (b * e) := tsum_mul_right
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hb he)
          rw [← hB.sum_add_tsum_nat_add N]
          have hsB : 0 ≤ ∑ j ∈ Finset.range N, B j := Finset.sum_nonneg fun _ _ ↦ by
            unfold B mode
            positivity
          linarith
    calc
      _ ≤ d * ((∑' n, B n) * (b * e)) := mul_le_mul_of_nonneg_left (hT.trans hU) hd
      _ = _ := by ring

end OMA.P_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2.prove_envelopes
