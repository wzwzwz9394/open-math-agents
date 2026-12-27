import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set Filter
open OMA.S_mo_496227
open scoped Topology

namespace OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

private noncomputable def density {k : ℕ} (f : LevelOneCuspForm k) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re

private noncomputable def μ : Measure ℝ := volume.restrict (Ioi 1)

private noncomputable def kernel (t : ℝ) (j : ℕ) : ℝ :=
  (|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)

private noncomputable def coshWeight (t : ℝ) : ℝ := Real.cosh (|Real.log t| / 2)

private noncomputable def remaining (r : ℕ) (t : ℝ) : ℝ :=
  coshWeight t - 1 - ∑ j ∈ Finset.range r, kernel t (j + 1)

private noncomputable def coefficient {k : ℕ} (f : LevelOneCuspForm k) (n : ℕ) : ℝ :=
  (fourierCoefficient f (n + 1)).re

private noncomputable def mode (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * (n + 1 : ℕ) * t)

private noncomputable def truncation {k : ℕ} (f : LevelOneCuspForm k) (N : ℕ) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * ∑ n ∈ Finset.range N, coefficient f n * mode n t

private noncomputable def envelope (k : ℕ) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * Real.exp (-2 * Real.pi * (t - 1))

private noncomputable def prefixNorm {k : ℕ} (f : LevelOneCuspForm k) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, |coefficient f n| * mode n 1

private noncomputable def ratio : ℝ := Real.exp (1 - 2 * Real.pi)

private noncomputable def tailNorm (k N : ℕ) (A : ℝ) : ℝ :=
  A * ((N + 1 : ℕ) : ℝ) ^ k * mode N 1 / (1 - ratio)

private noncomputable def moment (D : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ t, D t * kernel t j ∂μ

private def CoeffBound {k : ℕ} (f : LevelOneCuspForm k) (A : ℝ) : Prop :=
  0 < A ∧ ∀ n : ℕ, |coefficient f n| ≤ A * ((n + 1 : ℕ) : ℝ) ^ k

private theorem kernel_nonneg (t : ℝ) (j : ℕ) : 0 ≤ kernel t j := by
  unfold kernel
  positivity

private theorem kernel_hasSum (t : ℝ) : HasSum (kernel t) (coshWeight t) :=
  Real.hasSum_cosh (|Real.log t| / 2)

private theorem kernel_le (t : ℝ) (j : ℕ) : kernel t j ≤ coshWeight t := by
  simpa only [Finset.sum_singleton, (kernel_hasSum t).tsum_eq] using
    (kernel_hasSum t).summable.sum_le_tsum {j} (fun i _ ↦ kernel_nonneg t i)

private theorem kernel_sum (t : ℝ) (r : ℕ) :
    (∑ j ∈ Finset.range r, kernel t (j + 1)) ≤ coshWeight t - 1 := by
  have hs := (kernel_hasSum t).summable.sum_le_tsum (Finset.range (r + 1))
    (fun j _ ↦ kernel_nonneg t j)
  rw [Finset.sum_range_succ', (kernel_hasSum t).tsum_eq, show kernel t 0 = 1 by simp [kernel]] at hs
  linarith

private theorem remaining_nonneg (r : ℕ) (t : ℝ) : 0 ≤ remaining r t :=
  sub_nonneg.mpr (kernel_sum t r)

private theorem remaining_le (r : ℕ) (t : ℝ) : remaining r t ≤ coshWeight t := by
  unfold remaining
  linarith [Finset.sum_nonneg (s := Finset.range r) fun j _ ↦ kernel_nonneg t (j + 1)]

private theorem ae_above_one : ∀ᵐ t ∂μ, 1 < t :=
  (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ ht ↦ ht)

private theorem ratio_lt_one : ratio < 1 := by
  unfold ratio
  exact Real.exp_lt_one_iff.mpr (by linarith [Real.pi_gt_three])

private theorem tailNorm_nonneg {k N : ℕ} {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ tailNorm k N A := by
  unfold tailNorm
  have : 0 < 1 - ratio := sub_pos.mpr ratio_lt_one
  unfold mode
  positivity

private theorem expansion {k : ℕ} (f : LevelOneCuspForm k) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (fourierCoefficient f (n + 1)).re *
      Real.exp (-2 * Real.pi * (n + 1 : ℕ) * t))
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re := by
  let z : UpperHalfPlane := UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))
  have hzi : 0 < (Complex.I * (t : ℂ)).im := by simpa [Complex.mul_im] using ht
  have hz : (z : ℂ) = Complex.I * (t : ℂ) := by
    change ((UpperHalfPlane.ofComplex _) : ℂ) = _
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzi]
  have hq : Function.Periodic.qParam 1 z = (Real.exp (-2 * Real.pi * t) : ℂ) := by
    rw [Function.Periodic.qParam, hz, Complex.ofReal_exp]
    congr 1
    simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    rw [mul_assoc (2 * (Real.pi : ℂ)) Complex.I, ← mul_assoc Complex.I, Complex.I_mul_I]
    ring
  have hterm (n : ℕ) : (Function.Periodic.qParam 1 z) ^ n =
      (Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℂ) := by
    rw [hq, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hs := ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL z
  have hsRe := Complex.reCLM.hasSum hs
  have hReal : HasSum (fun n : ℕ ↦ (fourierCoefficient f n).re *
      Real.exp (-2 * Real.pi * (n : ℝ) * t)) (f z).re := by
    change HasSum (fun n : ℕ ↦
      (fourierCoefficient f n • (Function.Periodic.qParam 1 z) ^ n).re) (f z).re at hsRe
    simpa only [smul_eq_mul, hterm, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using hsRe
  have h0 : fourierCoefficient f 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
  refine (hasSum_nat_add_iff (f := fun n : ℕ ↦
    (fourierCoefficient f n).re * Real.exp (-2 * Real.pi * (n : ℝ) * t)) 1).2 ?_
  simpa [Finset.sum_range_one, h0] using hReal

private theorem density_integrable {k : ℕ} (hk : 0 < (k : ℤ))
    (f : LevelOneCuspForm k) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) *
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) (Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair hk f).hasMellin (s : ℂ)).1
  change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((s : ℂ) - 1) •
    f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) (Ioi 0) at h
  apply (Complex.reCLM.integrable_comp h).congr
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall (fun t ht ↦ by
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    change (((t : ℂ) ^ ((s : ℂ) - 1)) •
      f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re = _
    rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht',
      Complex.mul_re]
    simp)

private theorem envelope_nonneg (k : ℕ) {t : ℝ} (ht : 1 < t) : 0 ≤ envelope k t := by
  unfold envelope
  have : 0 < t := zero_lt_one.trans ht
  positivity

private theorem envelope_integrable (k : ℕ) :
    Integrable (fun t ↦ envelope k t * coshWeight t) μ := by
  let s : ℝ := (k : ℝ) / 2
  have hs : 0 ≤ s := by unfold s; positivity
  have h : IntegrableOn (fun t : ℝ ↦ t ^ s * Real.exp (-(2 * Real.pi) * t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := s) (p := 1) (b := 2 * Real.pi)
        (by linarith) one_pos Real.two_pi_pos)
  have hi : Integrable (fun t : ℝ ↦ t ^ s * Real.exp (-(2 * Real.pi) * t)) μ :=
    h.mono_set (Ioi_subset_Ioi (by norm_num))
  refine (hi.const_mul (Real.exp (2 * Real.pi))).mono' (by unfold envelope coshWeight; fun_prop) ?_
  filter_upwards [ae_above_one] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hcosh : coshWeight t ≤ t := by
    unfold coshWeight
    have hhalf : Real.cosh (|Real.log t| / 2) ≤ Real.cosh |Real.log t| := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ |Real.log t| / 2), abs_abs]
      linarith [abs_nonneg (Real.log t)]
    refine hhalf.trans ?_
    rw [Real.cosh_abs, Real.cosh_log ht0]
    have hInv : t⁻¹ ≤ 1 := (inv_le_one₀ ht0).2 ht.le
    linarith
  have hc : 0 ≤ coshWeight t := (Real.cosh_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (envelope_nonneg k ht) hc)]
  calc
    _ ≤ envelope k t * t := mul_le_mul_of_nonneg_left hcosh (envelope_nonneg k ht)
    _ = _ := by
      unfold envelope
      change t ^ (s - 1) * _ * t = _
      rw [show -2 * Real.pi * (t - 1) = -(2 * Real.pi) * t + 2 * Real.pi by ring, Real.exp_add]
      calc
        _ = (t ^ (s - 1) * t ^ (1 : ℝ)) *
            (Real.exp (-(2 * Real.pi) * t) * Real.exp (2 * Real.pi)) := by
              rw [Real.rpow_one]
              ring
        _ = _ := by rw [← Real.rpow_add ht0, sub_add_cancel]; ring

private theorem weighted_integrable {k : ℕ} {F K : ℝ → ℝ} {a : ℝ}
    (hF : AEStronglyMeasurable F μ) (hK : AEStronglyMeasurable K μ)
    (hbound : ∀ᵐ t ∂μ, |F t| ≤ a * envelope k t)
    (hK0 : ∀ t, 0 ≤ K t) (hKC : ∀ t, K t ≤ coshWeight t) :
    Integrable (fun t ↦ F t * K t) μ := by
  apply ((envelope_integrable k).const_mul a).mono' (hF.mul hK)
  filter_upwards [hbound] with t ht
  change ‖F t * K t‖ ≤ a * (envelope k t * coshWeight t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 t), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht (hK0 t)).trans
    (mul_le_mul_of_nonneg_left (hKC t) ((abs_nonneg _).trans ht))

private theorem mode_le (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    mode n t ≤ mode n 1 * Real.exp (-2 * Real.pi * (t - 1)) := by
  unfold mode
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have h := mul_nonneg (by positivity : 0 ≤ Real.pi * (n : ℝ)) (sub_nonneg.mpr ht)
  nlinarith only [h]

private theorem prefix_le {k N : ℕ} (f : LevelOneCuspForm k) {t : ℝ} (ht : 1 < t) :
    |truncation f N t| ≤ prefixNorm f N * envelope k t := by
  have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
  unfold truncation prefixNorm envelope
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0 _)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [abs_mul, abs_of_pos (show 0 < mode n t from Real.exp_pos _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mode_le n ht.le) (abs_nonneg _)

private theorem prefix_measurable {k N : ℕ} (f : LevelOneCuspForm k) :
    AEStronglyMeasurable (truncation f N) μ := by
  unfold truncation mode
  fun_prop

private theorem step_bound {k n : ℕ} (hn : k ≤ n) :
    ((n + 1 + 1 : ℕ) : ℝ) ^ k * mode (n + 1) 1 ≤
      (((n + 1 : ℕ) : ℝ) ^ k * mode n 1) * ratio := by
  let y : ℝ := (n + 1 : ℕ)
  have hy : 0 < y := by dsimp [y]; positivity
  have hk : (k : ℝ) ≤ y := by dsimp [y]; exact_mod_cast (show k ≤ n + 1 by omega)
  have hex : y + 1 ≤ y * Real.exp (1 / y) := by
    calc
      y + 1 = y * (1 / y + 1) := by field_simp [hy.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / y)) hy.le
  have he : Real.exp (1 / y) ^ k ≤ Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [mul_one_div]
    exact (div_le_one hy).mpr hk
  have hm : mode (n + 1) 1 * Real.exp 1 = mode n 1 * ratio := by
    unfold mode ratio
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [show ((n + 1 + 1 : ℕ) : ℝ) = y + 1 by simp [y]]
  change (y + 1) ^ k * mode (n + 1) 1 ≤ (y ^ k * mode n 1) * ratio
  calc
    _ ≤ (y * Real.exp (1 / y)) ^ k * mode (n + 1) 1 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hex _) (by unfold mode; positivity)
    _ = (y ^ k * mode (n + 1) 1) * Real.exp (1 / y) ^ k := by rw [mul_pow]; ring
    _ ≤ (y ^ k * mode (n + 1) 1) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left he (by unfold mode; positivity)
    _ = _ := by rw [mul_assoc, hm, ← mul_assoc]

private theorem geom_bound {k N : ℕ} (hN : k ≤ N) (i : ℕ) :
    ((N + i + 1 : ℕ) : ℝ) ^ k * mode (N + i) 1 ≤
      (((N + 1 : ℕ) : ℝ) ^ k * mode N 1) * ratio ^ i := by
  induction i with
  | zero => simp
  | succ i hi =>
    rw [Nat.add_succ, pow_succ]
    exact (step_bound (n := N + i) (by omega)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)

private theorem prefix_error {k N : ℕ} {f : LevelOneCuspForm k} {A t : ℝ}
    (hA : CoeffBound f A) (hN : k ≤ N) (ht : 1 < t) :
    |density f t - truncation f N t| ≤ tailNorm k N A * envelope k t := by
  have hs : HasSum (fun n ↦ coefficient f n * mode n t)
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re :=
    expansion f (zero_lt_one.trans ht)
  let b := A * ((N + 1 : ℕ) : ℝ) ^ k * mode N 1 *
    Real.exp (-2 * Real.pi * (t - 1))
  have hterm (i : ℕ) : ‖coefficient f (N + i) * mode (N + i) t‖ ≤ b * ratio ^ i := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < mode (N + i) t from Real.exp_pos _)]
    calc
      _ ≤ (A * ((N + i + 1 : ℕ) : ℝ) ^ k) * mode (N + i) t :=
        mul_le_mul_of_nonneg_right (hA.2 (N + i)) (Real.exp_pos _).le
      _ ≤ (A * ((N + i + 1 : ℕ) : ℝ) ^ k) *
          (mode (N + i) 1 * Real.exp (-2 * Real.pi * (t - 1))) :=
        mul_le_mul_of_nonneg_left (mode_le _ ht.le) (by have := hA.1; positivity)
      _ = A * (((N + i + 1 : ℕ) : ℝ) ^ k * mode (N + i) 1) *
          Real.exp (-2 * Real.pi * (t - 1)) := by ring
      _ ≤ A * ((((N + 1 : ℕ) : ℝ) ^ k * mode N 1) * ratio ^ i) *
          Real.exp (-2 * Real.pi * (t - 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (geom_bound hN i) hA.1.le)
          (Real.exp_pos _).le
      _ = _ := by unfold b; ring
  have hratio0 : 0 ≤ ratio := (Real.exp_pos _).le
  have hg := (hasSum_geometric_of_lt_one hratio0 ratio_lt_one).mul_left b
  have habs := hg.summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hterm
  have hle := (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum hterm hg.summable)
  rw [hg.tsum_eq, Real.norm_eq_abs] at hle
  have hsplit := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at hsplit
  simp only [Nat.add_comm _ N] at hsplit
  have hEq : (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re -
      (∑ n ∈ Finset.range N, coefficient f n * mode n t) =
        ∑' i : ℕ, coefficient f (N + i) * mode (N + i) t := by
    linarith
  unfold density truncation envelope tailNorm
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _), hEq]
  refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (zero_lt_one.trans ht).le _)).trans_eq ?_
  simp only [b, div_eq_mul_inv]
  ring

private theorem moment_le_add {F G R : ℝ → ℝ} {a : ℝ} {j : ℕ}
    (hF : Integrable (fun t ↦ F t * kernel t j) μ)
    (hG : Integrable (fun t ↦ G t * kernel t j) μ)
    (hR : Integrable (fun t ↦ R t * kernel t j) μ)
    (h : ∀ᵐ t ∂μ, F t ≤ G t + a * R t) :
    moment F j ≤ moment G j + a * moment R j := by
  have hle := integral_mono_ae hF (hG.add (hR.const_mul a)) (by
    filter_upwards [h] with t ht
    change F t * kernel t j ≤ G t * kernel t j + a * (R t * kernel t j)
    simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right ht (kernel_nonneg t j))
  change _ ≤ ∫ t, G t * kernel t j + a * (R t * kernel t j) ∂μ at hle
  rw [integral_add hG (hR.const_mul a), integral_const_mul] at hle
  exact hle

private theorem sum_moment_le {R K : ℝ → ℝ} {r n : ℕ}
    (hR : ∀ j, Integrable (fun t ↦ R t * kernel t j) μ)
    (hK : Integrable (fun t ↦ R t * K t) μ)
    (hR0 : ∀ᵐ t ∂μ, 0 ≤ R t)
    (hKbd : ∀ t, (∑ j ∈ Finset.range n, kernel t (r + j + 1)) ≤ K t) :
    (∑ j ∈ Finset.range n, moment R (r + j + 1)) ≤ ∫ t, R t * K t ∂μ := by
  simp only [moment, ← integral_finsetSum _ (fun j _ ↦ hR (r + j + 1))]
  apply integral_mono_ae (integrable_finsetSum _ (fun j _ ↦ hR (r + j + 1))) hK
  filter_upwards [hR0] with t ht
  simpa only [Finset.mul_sum] using mul_le_mul_of_nonneg_left (hKbd t) ht

private theorem moment_tail_sum (k r n : ℕ)
    (hR : ∀ j, Integrable (fun t ↦ envelope k t * kernel t j) μ) :
    (∑ j ∈ Finset.range n, moment (envelope k) (r + j + 1)) ≤
      ∫ t, envelope k t * remaining r t ∂μ := by
  have hm : AEStronglyMeasurable (remaining r) μ := by
    unfold remaining coshWeight kernel
    fun_prop
  have hEnv : AEStronglyMeasurable (envelope k) μ := by unfold envelope; fun_prop
  have hEnv0 := ae_above_one.mono fun t ht ↦ envelope_nonneg k ht
  have hInt := weighted_integrable (k := k) hEnv hm (a := 1)
    (hEnv0.mono fun t ht ↦ by simp [abs_of_nonneg ht]) (remaining_nonneg r) (remaining_le r)
  apply sum_moment_le hR hInt hEnv0
  intro t
  have hs := kernel_sum t (r + n)
  rw [Finset.sum_range_add] at hs
  unfold remaining
  linarith

private theorem moment_budget (k n : ℕ)
    (hR : ∀ j, Integrable (fun t ↦ envelope k t * kernel t j) μ) :
    (∑ j ∈ Finset.range n, moment (envelope k) (j + 1)) + moment (envelope k) 0 ≤
      ∫ t, envelope k t * coshWeight t ∂μ := by
  have hEnv : AEStronglyMeasurable (envelope k) μ := by unfold envelope; fun_prop
  have hEnv0 := ae_above_one.mono fun t ht ↦ envelope_nonneg k ht
  have hm : AEStronglyMeasurable (fun t ↦ coshWeight t - 1) μ := by unfold coshWeight; fun_prop
  have h1 (t : ℝ) : 0 ≤ coshWeight t - 1 := sub_nonneg.mpr (Real.one_le_cosh _)
  have h2 (t : ℝ) : coshWeight t - 1 ≤ coshWeight t := sub_le_self _ zero_le_one
  have hInt := weighted_integrable (k := k) hEnv hm (a := 1)
    (hEnv0.mono fun t ht ↦ by simp [abs_of_nonneg ht]) h1 h2
  have hs := sum_moment_le (r := 0) (n := n) hR hInt hEnv0
    (fun t ↦ by simpa only [zero_add] using kernel_sum t n)
  have hR0 : Integrable (envelope k) μ := by simpa [kernel] using hR 0
  simp only [zero_add] at hs
  have hzero : moment (envelope k) 0 = ∫ t, envelope k t ∂μ := by simp [moment, kernel]
  rw [hzero]
  have he : (fun t ↦ envelope k t * (coshWeight t - 1)) =
      fun t ↦ envelope k t * coshWeight t - envelope k t := by
    funext t
    ring
  rw [he, integral_sub (envelope_integrable k) hR0] at hs
  linarith

/-- A polynomial Fourier coefficient bound with a form-dependent constant. -/
def H1 : Prop := ∀ (k : ℕ) (f : LevelOneCuspForm k), ∃ A, CoeffBound f A

/-- A finite Fourier and Taylor certificate. Its integrals use fixed kernels and
finite sums of exponential modes. The coefficient bound controls the omitted modes. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 0 →
    ∃ f : LevelOneCuspForm k, IsNormalizedHeckeEigenform f ∧
      ∀ A, CoeffBound f A → ∃ N r : ℕ, k ≤ N ∧
        let P := truncation f N
        (∑ j ∈ Finset.range r, max 0 (-moment P (j + 1))) +
          prefixNorm f N * (∫ t, envelope k t * remaining r t ∂μ) +
          tailNorm k N A * (∫ t, envelope k t * coshWeight t ∂μ) < moment P 0

theorem main : H1 → H2 → OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro hBounds hCert k hk hd hk4 cutoff _
  obtain ⟨f, hf, hFinite⟩ := hCert k hk hd hk4
  obtain ⟨A, hA⟩ := hBounds k f
  obtain ⟨N, r, hN, hMargin⟩ := hFinite A hA
  let D := density f
  let P := truncation f N
  let R := envelope k
  let B := prefixNorm f N
  let E := tailNorm k N A
  have hB : 0 ≤ B := by
    unfold B prefixNorm mode
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hE : 0 ≤ E := tailNorm_nonneg hA.1.le
  have hR0 : ∀ᵐ t ∂μ, 0 ≤ R t := ae_above_one.mono fun t ht ↦ envelope_nonneg k ht
  have hPbd : ∀ᵐ t ∂μ, |P t| ≤ B * R t := ae_above_one.mono fun t ht ↦ prefix_le f ht
  have hErr : ∀ᵐ t ∂μ, |D t - P t| ≤ E * R t :=
    ae_above_one.mono fun _ ht ↦ prefix_error hA hN ht
  have hDbd : ∀ᵐ t ∂μ, |D t| ≤ (B + E) * R t := by
    filter_upwards [hPbd, hErr] with t hp he
    calc
      _ = |P t + (D t - P t)| := by ring_nf
      _ ≤ |P t| + |D t - P t| := abs_add_le _ _
      _ ≤ _ := by rw [add_mul]; linarith
  have hPm : AEStronglyMeasurable P μ := prefix_measurable f
  have hDm : AEStronglyMeasurable D μ :=
    ((density_integrable hk f ((k : ℝ) / 2)).mono_set (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
  have hRm : AEStronglyMeasurable R μ := by unfold R envelope; fun_prop
  have hRbd : ∀ᵐ t ∂μ, |R t| ≤ 1 * R t :=
    hR0.mono fun t ht ↦ by simp [abs_of_nonneg ht]
  have hKm (j : ℕ) : AEStronglyMeasurable (fun t ↦ kernel t j) μ := by unfold kernel; fun_prop
  have hRi (j : ℕ) : Integrable (fun t ↦ R t * kernel t j) μ :=
    weighted_integrable hRm (hKm j) hRbd (fun t ↦ kernel_nonneg t j) (fun t ↦ kernel_le t j)
  have hPi (j : ℕ) : Integrable (fun t ↦ P t * kernel t j) μ :=
    weighted_integrable hPm (hKm j) hPbd (fun t ↦ kernel_nonneg t j) (fun t ↦ kernel_le t j)
  have hDi (j : ℕ) : Integrable (fun t ↦ D t * kernel t j) μ :=
    weighted_integrable hDm (hKm j) hDbd (fun t ↦ kernel_nonneg t j) (fun t ↦ kernel_le t j)
  have hMR (j : ℕ) : 0 ≤ moment R j :=
    integral_nonneg_of_ae (hR0.mono fun t ht ↦ mul_nonneg ht (kernel_nonneg t j))
  have hCompare (j : ℕ) : moment P j ≤ moment D j + E * moment R j :=
    moment_le_add (hPi j) (hDi j) (hRi j) (hErr.mono fun t ht ↦ by linarith [neg_abs_le (D t - P t)])
  have hHead (j : ℕ) :
      max 0 (-moment D (j + 1)) ≤ max 0 (-moment P (j + 1)) + E * moment R (j + 1) := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (mul_nonneg hE (hMR _))
    · linarith [hCompare (j + 1), le_max_right (0 : ℝ) (-moment P (j + 1))]
  have hTail (j : ℕ) : max 0 (-moment P (j + 1)) ≤ B * moment R (j + 1) := by
    apply max_le (mul_nonneg hB (hMR _))
    have hp : 0 ≤ moment P (j + 1) + B * moment R (j + 1) := by
      apply le_trans (b := moment (fun _ ↦ 0) (j + 1)) (by simp [moment])
      exact moment_le_add (by simp) (hPi _) (hRi _) (hPbd.mono fun t ht ↦ by linarith [neg_abs_le (P t)])
    linarith
  let m := max (cutoff f) r
  obtain ⟨n, hn⟩ : ∃ n, m = r + n := ⟨m - r, by dsimp [m]; omega⟩
  have hcut : cutoff f ≤ m := le_max_left _ _
  have hcut_sum :
      (∑ j ∈ Finset.range (cutoff f), max 0 (-moment D (j + 1))) ≤
        ∑ j ∈ Finset.range m, max 0 (-moment D (j + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcut) (fun _ _ _ ↦ le_max_left _ _)
  have htail_sum :
      (∑ j ∈ Finset.range n, max 0 (-moment P (r + j + 1))) ≤
        B * (∫ t, R t * remaining r t ∂μ) := by
    refine (Finset.sum_le_sum fun j _ ↦ hTail (r + j)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (moment_tail_sum k r n hRi) hB
  have hp_sum :
      (∑ j ∈ Finset.range m, max 0 (-moment P (j + 1))) ≤
        (∑ j ∈ Finset.range r, max 0 (-moment P (j + 1))) +
          B * (∫ t, R t * remaining r t ∂μ) := by
    rw [hn, Finset.sum_range_add]
    exact add_le_add_right htail_sum _
  have hd_sum := Finset.sum_le_sum (s := Finset.range m) (fun j _ ↦ hHead j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hd_sum
  have hbudget := mul_le_mul_of_nonneg_left (moment_budget k m hRi) hE
  rw [mul_add] at hbudget
  change _ ≤ E * (∫ t, R t * coshWeight t ∂μ) at hbudget
  change (∑ j ∈ Finset.range r, max 0 (-moment P (j + 1))) +
    B * (∫ t, R t * remaining r t ∂μ) +
    E * (∫ t, R t * coshWeight t ∂μ) < moment P 0 at hMargin
  refine ⟨f, hf, ?_⟩
  change (∑ j ∈ Finset.range (cutoff f), max 0 (-moment D (j + 1))) < moment D 0
  linarith only [hcut_sum, hp_sum, hd_sum, hbudget, hMargin, hCompare 0]

end OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
