import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set MeasureTheory Filter
open scoped Topology
open private μ kernel mode moment envelope coshWeight kernel_nonneg kernel_le
  ae_above_one envelope_integrable weighted_integrable mode_le
  from OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

namespace OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2

private noncomputable def index (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)

private theorem one_le_index (n : ℕ) : 1 ≤ index n := by
  unfold index
  exact_mod_cast (Nat.succ_pos n)

private theorem index_pos (n : ℕ) : 0 < index n := zero_lt_one.trans_le (one_le_index n)

private noncomputable def term (k n : ℕ) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * mode n t

private noncomputable def dilated (k n j : ℕ) (t : ℝ) : ℝ :=
  term k 0 t * kernel (t / index n) j

private noncomputable def weight (k j n : ℕ) : ℝ :=
  ∫ t in Ioi (index n), dilated k n j t

private theorem kernel_pos {t : ℝ} (ht : 1 < t) (j : ℕ) : 0 < kernel t j := by
  unfold kernel
  have := Real.log_pos ht
  positivity

private theorem kernel_order {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (j : ℕ) :
    kernel x j ≤ kernel y j := by
  have hlog := Real.log_le_log (zero_lt_one.trans_le hx) hxy
  unfold kernel
  rw [abs_of_nonneg (Real.log_nonneg hx), abs_of_nonneg (Real.log_nonneg (hx.trans hxy))]
  gcongr
  exact div_nonneg (Real.log_nonneg hx) (by norm_num)

private theorem mode_nonneg (n : ℕ) (t : ℝ) : 0 ≤ mode n t := (Real.exp_pos _).le

private theorem term_nonneg (k n : ℕ) {t : ℝ} (ht : 1 < t) : 0 ≤ term k n t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  unfold term mode
  positivity

private theorem term_le (k n : ℕ) {t : ℝ} (ht : 1 < t) :
    term k n t ≤ mode n 1 * envelope k t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  unfold term envelope
  calc
    _ ≤ t ^ ((k : ℝ) / 2 - 1) * (mode n 1 * Real.exp (-2 * Real.pi * (t - 1))) :=
      mul_le_mul_of_nonneg_left (mode_le n ht.le) (by positivity)
    _ = _ := by ring

private theorem dilated_integrable (k n j : ℕ) :
    IntegrableOn (dilated k n j) (Ioi (index n)) := by
  have hsub := Ioi_subset_Ioi (one_le_index n)
  have hB₁ : IntegrableOn (fun t ↦ mode 0 1 * (envelope k t * coshWeight t)) (Ioi 1) :=
    (envelope_integrable k).const_mul (mode 0 1)
  have hB := hB₁.mono_set hsub
  refine hB.mono' (by unfold dilated term mode kernel; fun_prop) ?_
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  refine Eventually.of_forall fun t ht ↦ ?_
  have ht' : index n < t := ht
  have ht1 : 1 < t := (one_le_index n).trans_lt ht'
  have hT := term_nonneg k 0 ht1
  have hKn := kernel_nonneg (t / index n) j
  have horder : kernel (t / index n) j ≤ kernel t j := by
    apply kernel_order
    · exact (one_le_div (index_pos n)).mpr ht'.le
    · exact div_le_self (zero_lt_one.trans ht1).le (one_le_index n)
  calc
    ‖dilated k n j t‖ = term k 0 t * kernel (t / index n) j := by
      unfold dilated
      exact Real.norm_of_nonneg (mul_nonneg hT hKn)
    _ ≤ term k 0 t * coshWeight t :=
      mul_le_mul_of_nonneg_left (horder.trans (kernel_le t j)) hT
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (term_le k 0 ht1) (Real.cosh_pos _).le

private theorem weight_antitone (k j : ℕ) : Antitone (weight k j) := by
  intro n m hnm
  have hindex : index n ≤ index m := by
    unfold index
    exact_mod_cast (Nat.add_le_add_right hnm 1)
  have hsub := Ioi_subset_Ioi hindex
  have hi := dilated_integrable k n j
  unfold weight
  calc
    _ ≤ ∫ t in Ioi (index m), dilated k n j t := by
      apply setIntegral_mono_on (dilated_integrable k m j) (hi.mono_set hsub) measurableSet_Ioi
      intro t ht
      have ht' : index m < t := ht
      have ht1 := (one_le_index m).trans_lt ht'
      have ht0 : 0 < t := zero_lt_one.trans ht1
      apply mul_le_mul_of_nonneg_left _ (term_nonneg k 0 ht1)
      apply kernel_order
      · exact (one_le_div (index_pos m)).mpr ht'.le
      · exact div_le_div_of_nonneg_left ht0.le (index_pos n) hindex
    _ ≤ _ := by
      apply setIntegral_mono_set hi
      · apply (ae_restrict_iff' measurableSet_Ioi).mpr
        exact Eventually.of_forall fun t ht ↦
          mul_nonneg (term_nonneg k 0 ((one_le_index n).trans_lt ht)) (kernel_nonneg _ _)
      · exact hsub.eventuallyLE

private theorem weight_pos (k j n : ℕ) : 0 < weight k j n := by
  have hd (t : ℝ) (ht : t ∈ Ioi (index n)) : 0 < dilated k n j t := by
    have ht' : index n < t := ht
    have ht0 : 0 < t := (index_pos n).trans ht'
    have hK := kernel_pos ((lt_div_iff₀ (index_pos n)).2 (by simpa using ht')) j
    have hT : 0 < term k 0 t := by unfold term mode; positivity
    exact mul_pos hT hK
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (index n))] dilated k n j :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ (hd t ht).le)
  unfold weight
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnon (dilated_integrable k n j)]
  refine lt_of_lt_of_le (b := volume (Ioi (index n))) (by simp) (measure_mono ?_)
  intro t ht
  exact ⟨(hd t ht).ne', ht⟩

private theorem mode_integral (k j n : ℕ) (a : ℝ) :
    (∫ t, (a * term k n t) * kernel t j ∂μ) =
      (a / index n ^ ((k : ℝ) / 2)) * weight k j n := by
  have hc := index_pos n
  have hs := integral_comp_mul_left_Ioi' (dilated k n j) 1 hc
  simp only [smul_eq_mul, mul_one] at hs
  unfold weight
  rw [← hs, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_above_one] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  change (a * term k n t) * kernel t j = (a / index n ^ ((k : ℝ) / 2) * index n) * dilated k n j (index n * t)
  have hm : mode 0 (index n * t) = mode n t := by
    unfold mode
    simp only [Nat.zero_add, Nat.cast_one, mul_one]
    congr 1
    unfold index
    ring
  unfold dilated term
  rw [hm, mul_div_cancel_left₀ _ hc.ne', Real.mul_rpow hc.le ht0.le,
    Real.rpow_sub_one hc.ne']
  have hpow : index n ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  field_simp

private theorem abel_lower {b W : ℕ → ℝ} {ε : ℝ}
    (hb : ∀ N : ℕ, 0 < N → ε ≤ ∑ i ∈ Finset.range N, b i)
    (hw : Antitone W) (hw0 : ∀ i, 0 ≤ W i) {N : ℕ} (hN : 0 < N) :
    ε * W 0 ≤ ∑ i ∈ Finset.range N, W i * b i := by
  let G (m : ℕ) := ∑ i ∈ Finset.range m, b i
  have hW (i : ℕ) : W (i + 1) - W i ≤ 0 := sub_nonpos.mpr (hw (Nat.le_succ i))
  have hbd : (∑ i ∈ Finset.range (N - 1), (W (i + 1) - W i) * G (i + 1)) ≤
      ∑ i ∈ Finset.range (N - 1), (W (i + 1) - W i) * ε :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonpos_left (hb _ (Nat.succ_pos _)) (hW i)
  rw [← Finset.sum_mul, Finset.sum_range_sub, sub_mul] at hbd
  rw [show (∑ i ∈ Finset.range N, W i * b i) =
      W (N - 1) * G N - ∑ i ∈ Finset.range (N - 1), (W (i + 1) - W i) * G (i + 1) by
        simpa only [smul_eq_mul] using Finset.sum_range_by_parts W b N]
  have hl := mul_le_mul_of_nonneg_left (hb N hN) (hw0 (N - 1))
  change _ ≤ W (N - 1) * G N at hl
  rw [mul_comm ε (W 0)]
  linarith only [hbd, hl]

private theorem transfer (k : ℕ) (a : ℕ → ℝ) (ε : ℝ) (he : 0 < ε)
    (ha : Summable (fun n ↦ a n * mode n 1))
    (hPrefix : ∀ N : ℕ, 0 < N →
      ε ≤ ∑ n ∈ Finset.range N, a n / index n ^ ((k : ℝ) / 2))
    (j : ℕ) :
    0 < moment (fun t ↦ t ^ ((k : ℝ) / 2 - 1) * ∑' n, a n * mode n t) j := by
  let d (n : ℕ) : ℝ := |a n| * mode n 1
  have hd : Summable d := by
    simpa only [d, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mode_nonneg _ _)] using ha.norm
  let B := ∑' n, d n
  let F (n : ℕ) (t : ℝ) := (a n * term k n t) * kernel t j
  let G (N : ℕ) (t : ℝ) := ∑ n ∈ Finset.range N, F n t
  have hF (n : ℕ) : Integrable (F n) μ := by
    apply weighted_integrable (a := d n)
      (by unfold term mode; fun_prop) (by unfold kernel; fun_prop)
    · filter_upwards [ae_above_one] with t ht
      rw [abs_mul, abs_of_nonneg (term_nonneg k n ht), show d n = |a n| * mode n 1 from rfl, mul_assoc]
      exact mul_le_mul_of_nonneg_left (term_le k n ht) (abs_nonneg _)
    · exact fun t ↦ kernel_nonneg t j
    · exact fun t ↦ kernel_le t j
  have hG (N : ℕ) : Integrable (G N) μ := integrable_finsetSum _ (fun n _ ↦ hF n)
  have hb (n : ℕ) (t : ℝ) (ht : 1 < t) :
      ‖F n t‖ ≤ d n * (envelope k t * coshWeight t) := by
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (term_nonneg k n ht),
      abs_of_nonneg (kernel_nonneg t j)]
    have ht0 : 0 < t := zero_lt_one.trans ht
    have htB := mul_le_mul_of_nonneg_left (term_le k n ht) (abs_nonneg (a n))
    rw [← mul_assoc] at htB
    calc
      _ ≤ (d n * envelope k t) * kernel t j :=
        mul_le_mul_of_nonneg_right htB (kernel_nonneg t j)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (kernel_le t j)
          (mul_nonneg (by unfold d mode; positivity) (by unfold envelope; positivity))
  have hlim : Tendsto (fun N ↦ ∫ t, G N t ∂μ) atTop
      (𝓝 (moment (fun t ↦ t ^ ((k : ℝ) / 2 - 1) * ∑' n, a n * mode n t) j)) := by
    unfold moment
    apply tendsto_integral_of_dominated_convergence (fun t ↦ B * (envelope k t * coshWeight t))
    · exact fun N ↦ (hG N).aestronglyMeasurable
    · exact (envelope_integrable k).const_mul B
    · intro N
      filter_upwards [ae_above_one] with t ht
      calc
        ‖G N t‖ ≤ ∑ n ∈ Finset.range N, ‖F n t‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N, d n * (envelope k t * coshWeight t) :=
          Finset.sum_le_sum fun n _ ↦ hb n t ht
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          apply mul_le_mul_of_nonneg_right (hd.sum_le_tsum _ (fun i _ ↦ ?_))
          · unfold envelope coshWeight
            have : 0 < t := zero_lt_one.trans ht
            positivity
          · unfold d mode
            positivity
    · filter_upwards [ae_above_one] with t ht
      have hs : Summable (fun n ↦ a n * mode n t) := hd.of_norm_bounded fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mode_nonneg _ _)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        unfold mode
        apply Real.exp_le_exp.mpr
        have h := mul_nonneg (show 0 ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) by positivity)
          (sub_nonneg.mpr ht.le)
        linarith only [h]
      convert ((hs.hasSum.tendsto_sum_nat.const_mul (t ^ ((k : ℝ) / 2 - 1))).mul_const
        (kernel t j)) using 1
      funext N
      simp only [G, F, term, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      ring
  refine (mul_pos he (weight_pos k j 0)).trans_le (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [show (∫ t, G N t ∂μ) = ∑ n ∈ Finset.range N, (∫ t, F n t ∂μ) from
    integral_finsetSum _ (fun n _ ↦ hF n)]
  simp only [F, mode_integral, mul_comm (a _ / _)]
  exact abel_lower hPrefix (weight_antitone k j) (fun n ↦ (weight_pos k j n).le) hN

end OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2.transfer
