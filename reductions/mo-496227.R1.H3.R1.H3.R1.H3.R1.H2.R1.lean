import OMAReductions.R_mo_496227_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Odd root number: fold the signed Mellin moments at the point one, then replace the
cusp form by a finite Fourier prefix with explicit exponential error envelopes. -/

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set OMA.S_mo_496227

namespace OMA.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1

private noncomputable def density {k : ℕ} (f : LevelOneCuspForm k) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re

private noncomputable def sgn (t : ℝ) : ℝ := if 1 ≤ t then 1 else -1

private noncomputable def kernel (t : ℝ) (j : ℕ) : ℝ :=
  |Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

private noncomputable def wide (t : ℝ) : ℝ := Real.cosh (2 * |Real.log t|)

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

private noncomputable def weight (k : ℕ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), envelope k t * wide t

private noncomputable def moment (P : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), P t * kernel t j

private noncomputable def endpoints (P : ℝ → ℝ) : ℝ :=
  moment P 0 + ∫ t in Ioi (1 : ℝ), P t * Real.sinh |Real.log t|

private def EnvelopeBounds (k : ℕ) : Prop :=
  IntegrableOn (fun t ↦ envelope k t * wide t) (Ioi 1) ∧
  ∀ (f : LevelOneCuspForm k) (N : ℕ),
    0 ≤ tailBound f N ∧
    ∀ t ∈ Ioi (1 : ℝ),
      |prefixDensity f N t| ≤ prefixBound f N * envelope k t ∧
      |density f t - prefixDensity f N t| ≤ tailBound f N * envelope k t

private theorem kernel_nonneg (t : ℝ) (j : ℕ) : 0 ≤ kernel t j := by
  unfold kernel
  positivity

private theorem kernel_le_scaled {t : ℝ} {j m : ℕ} (hm : m ≤ j) :
    kernel t j ≤ (1 / 4 : ℝ) ^ m *
      ((2 * |Real.log t|) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
  unfold kernel
  have hu : 0 ≤ |Real.log t| := abs_nonneg _
  have h4 : (1 : ℝ) ≤ (1 / 4 : ℝ) ^ m * 4 ^ j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, ← mul_assoc, ← mul_pow]
    have hh : ((1 / 4 : ℝ) * 4) ^ m * 4 ^ d = 4 ^ d := by norm_num
    rw [hh]
    exact one_le_pow₀ (by norm_num)
  have heq : (2 * |Real.log t|) ^ (2 * j + 1) =
      (2 * 4 ^ j) * |Real.log t| ^ (2 * j + 1) := by
    rw [mul_pow, pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring
  rw [heq]
  have hT : 0 ≤ |Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by positivity
  calc
    _ = 1 * (|Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by ring
    _ ≤ ((1 / 4 : ℝ) ^ m * 4 ^ j * 2) *
        (|Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hT
    _ = _ := by ring

private theorem kernel_le_sinh (t : ℝ) (j : ℕ) : kernel t j ≤ Real.sinh |Real.log t| := by
  have h := Real.hasSum_sinh |Real.log t|
  rw [← h.tsum_eq]
  unfold kernel
  simpa using h.summable.sum_le_tsum ({j} : Finset ℕ) (fun i _ ↦ by positivity)

private theorem kernel_le_cosh (t : ℝ) (j : ℕ) : kernel t j ≤ Real.cosh |Real.log t| :=
  (kernel_le_sinh t j).trans (Real.sinh_lt_cosh _).le

private theorem sinh_nonneg' (t : ℝ) : 0 ≤ Real.sinh |Real.log t| :=
  Real.sinh_nonneg_iff.mpr (abs_nonneg _)

private theorem sinh_le_cosh' (t : ℝ) : Real.sinh |Real.log t| ≤ Real.cosh |Real.log t| :=
  (Real.sinh_lt_cosh _).le

private theorem sinh_le_wide (t : ℝ) : Real.sinh |Real.log t| ≤ wide t := by
  unfold wide
  refine (Real.sinh_lt_cosh _).le.trans (Real.cosh_le_cosh.mpr ?_)
  rw [abs_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * |Real.log t|)]
  linarith [abs_nonneg (Real.log t)]

private theorem kernel_le_wide (t : ℝ) (j : ℕ) : kernel t j ≤ wide t := by
  have h := Real.hasSum_sinh (2 * |Real.log t|)
  refine (kernel_le_scaled (Nat.zero_le j)).trans ?_
  rw [pow_zero, one_mul]
  refine le_trans ?_ (Real.sinh_lt_cosh _).le
  rw [← h.tsum_eq]
  simpa using h.summable.sum_le_tsum ({j} : Finset ℕ) (fun i _ ↦ by positivity)

private theorem integral_control {F R W : ℝ → ℝ} {μ : Measure ℝ} {a : ℝ}
    (hR : Integrable (fun t ↦ R t * W t) μ)
    (hF : AEStronglyMeasurable F μ)
    (hb : ∀ᵐ t ∂μ, |F t| ≤ a * R t) {K : ℝ → ℝ}
    (hK : AEStronglyMeasurable K μ) (h₀ : ∀ t, 0 ≤ K t)
    (h₁ : ∀ t, K t ≤ W t) :
    Integrable (fun t ↦ F t * K t) μ ∧
      |∫ t, F t * K t ∂μ| ≤ a * ∫ t, R t * W t ∂μ := by
  have hBound : ∀ᵐ t ∂μ, ‖F t * K t‖ ≤ a * (R t * W t) := by
    filter_upwards [hb] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h₀ t), ← mul_assoc]
    have hpos := (abs_nonneg _).trans ht
    exact (mul_le_mul_of_nonneg_right ht (h₀ t)).trans
      (mul_le_mul_of_nonneg_left (h₁ t) hpos)
  have hInt := (hR.const_mul a).mono' (hF.mul hK) hBound
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ t, ‖F t * K t‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun t ↦ F t * K t) (μ := μ))
    _ ≤ ∫ t, a * (R t * W t) ∂μ := integral_mono_ae hInt.norm (hR.const_mul a) hBound
    _ = _ := integral_const_mul _ _

private theorem measurable_kernel (μ : Measure ℝ) (j : ℕ) :
    AEStronglyMeasurable (fun t ↦ kernel t j) μ := by
  unfold kernel
  fun_prop

private theorem moment_budget {F R : ℝ → ℝ} {μ : Measure ℝ} {a : ℝ}
    (hR : Integrable (fun t ↦ R t * wide t) μ)
    (hF : AEStronglyMeasurable F μ) (ha : 0 ≤ a)
    (hb : ∀ᵐ t ∂μ, |F t| ≤ a * R t) (m : ℕ) :
    Summable (fun j : ℕ ↦ |∫ t, F t * kernel t (j + m) ∂μ|) ∧
      (∑' j : ℕ, |∫ t, F t * kernel t (j + m) ∂μ|) ≤
        (1 / 4 : ℝ) ^ m * a * ∫ t, R t * wide t ∂μ := by
  let V (j : ℕ) (t : ℝ) := F t * kernel t (j + m)
  let U (t : ℝ) := ((1 / 4 : ℝ) ^ m * a) * (R t * wide t)
  let bound := ∫ t, U t ∂μ
  have hUI : Integrable U μ := hR.const_mul _
  have hVI (j : ℕ) : Integrable (V j) μ :=
    (integral_control hR hF hb (K := fun t ↦ kernel t (j + m))
      (measurable_kernel μ _) (fun t ↦ kernel_nonneg t _) (fun t ↦ kernel_le_wide t _)).1
  have hs (s : Finset ℕ) : (∑ j ∈ s, |∫ t, V j t ∂μ|) ≤ bound := by
    have hSI : Integrable (fun t ↦ ∑ j ∈ s, ‖V j t‖) μ :=
      integrable_finsetSum _ (fun j _ ↦ (hVI j).norm)
    have hP : ∀ᵐ t ∂μ, ∑ j ∈ s, ‖V j t‖ ≤ U t := by
      filter_upwards [hb] with t ht
      let T (i : ℕ) := (2 * |Real.log t|) ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)
      have hT : HasSum T (Real.sinh (2 * |Real.log t|)) := Real.hasSum_sinh _
      have hTpos (j : ℕ) : 0 ≤ T j := by dsimp [T]; positivity
      have hps : ∑ j ∈ s, T (j + m) ≤ Real.sinh (2 * |Real.log t|) := by
        rw [← hT.tsum_eq]
        have hinj : Function.Injective (fun j : ℕ ↦ j + m) := fun _ _ h ↦ Nat.add_right_cancel h
        rw [← Finset.sum_image (f := T) (hinj.injOn)]
        exact hT.summable.sum_le_tsum _ (fun j _ ↦ hTpos j)
      have haR : 0 ≤ a * R t := (abs_nonneg _).trans ht
      calc
        _ = |F t| * ∑ j ∈ s, kernel t (j + m) := by
          simp only [V, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (kernel_nonneg t _), Finset.mul_sum]
        _ ≤ (a * R t) * ∑ j ∈ s, kernel t (j + m) := by
          exact mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg fun j _ ↦ kernel_nonneg t _)
        _ ≤ (a * R t) * ((1 / 4 : ℝ) ^ m * ∑ j ∈ s, T (j + m)) := by
          apply mul_le_mul_of_nonneg_left _ haR
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦ kernel_le_scaled (Nat.le_add_left m j)
        _ ≤ (a * R t) * ((1 / 4 : ℝ) ^ m * wide t) := by
          apply mul_le_mul_of_nonneg_left _ haR
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hps.trans (Real.sinh_lt_cosh _).le
        _ = U t := by dsimp [U]; ring
    calc
      _ ≤ ∑ j ∈ s, ∫ t, ‖V j t‖ ∂μ := Finset.sum_le_sum fun j _ ↦ by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := V j) (μ := μ)
      _ = ∫ t, ∑ j ∈ s, ‖V j t‖ ∂μ := (integral_finsetSum s fun j _ ↦ (hVI j).norm).symm
      _ ≤ bound := integral_mono_ae hSI hUI hP
  have hS : Summable (fun j : ℕ ↦ |∫ t, V j t ∂μ|) :=
    summable_of_sum_le (fun _ ↦ abs_nonneg _) hs
  refine ⟨hS, ?_⟩
  simpa only [bound, U, integral_const_mul] using hS.tsum_le_of_sum_le hs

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

private theorem density_envelope {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k) :
    IntegrableOn (fun t ↦ |density f t| * Real.cosh |Real.log t|) (Ioi 0) := by
  let a (t : ℝ) := t ^ ((k : ℝ) / 2 + 1 - 1) *
    (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re
  let b (t : ℝ) := t ^ ((k : ℝ) / 2 - 1 - 1) *
    (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re
  have ha : IntegrableOn a (Ioi 0) := density_integrable hk f ((k : ℝ) / 2 + 1)
  have hb : IntegrableOn b (Ioi 0) := density_integrable hk f ((k : ℝ) / 2 - 1)
  change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
  apply ((ha.add hb).const_mul (1 / 2 : ℝ)).abs.congr
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  refine Filter.Eventually.of_forall (fun t ht ↦ ?_)
  have hpos : 0 < t := mem_Ioi.mp ht
  change |(1 / 2 : ℝ) * (a t + b t)| = |density f t| * Real.cosh |Real.log t|
  have hA : a t = density f t * t := by
    dsimp [a, density]
    rw [show (k : ℝ) / 2 + 1 - 1 = ((k : ℝ) / 2 - 1) + 1 by ring,
      Real.rpow_add hpos, Real.rpow_one]
    ring
  have hB : b t = density f t * t⁻¹ := by
    dsimp [b, density]
    rw [sub_eq_add_neg ((k : ℝ) / 2 - 1), Real.rpow_add hpos, Real.rpow_neg_one]
    ring
  rw [hA, hB, Real.cosh_abs, Real.cosh_log hpos]
  rw [show (1 / 2 : ℝ) * (density f t * t + density f t * t⁻¹) =
      density f t * ((t + t⁻¹) / 2) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t + t⁻¹) / 2)]

private theorem upper_margin {k N m : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k)
    (hEll : EnvelopeBounds k)
    (hcert : (∑ j ∈ Finset.range m, |moment (prefixDensity f N) (j + 1)|) +
        ((1 / 4 : ℝ) ^ (m + 1) * (prefixBound f N + tailBound f N) + 3 * tailBound f N) *
          weight k < |endpoints (prefixDensity f N)|) :
    (∑' j : ℕ, |moment (density f) (j + 1)|) < |endpoints (density f)| := by
  let μ := volume.restrict (Ioi (1 : ℝ))
  let D := density f
  let P := prefixDensity f N
  let R := envelope k
  let A := prefixBound f N
  let E := tailBound f N
  let Q := weight k
  let Z : ℝ → ℝ := fun t ↦ D t - P t
  obtain ⟨hR, hbound⟩ := hEll
  obtain ⟨hE, hpoint⟩ := hbound f N
  have hRi : Integrable (fun t ↦ R t * wide t) μ := hR
  have hA : 0 ≤ A := by unfold A prefixBound mode; positivity
  have hQ : 0 ≤ Q := by
    apply integral_nonneg_of_ae
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
      fun t ht ↦ by
        have : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
        unfold envelope wide
        positivity)
  have hp : ∀ᵐ t ∂μ, |P t| ≤ A * R t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht ↦ (hpoint t ht).1)
  have hz : ∀ᵐ t ∂μ, |Z t| ≤ E * R t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht ↦ (hpoint t ht).2)
  have hd : ∀ᵐ t ∂μ, |D t| ≤ (A + E) * R t := by
    filter_upwards [hp, hz] with t hp hz
    have hD : D t = P t + Z t := by dsimp [Z]; ring
    calc
      _ = |P t + Z t| := congrArg abs hD
      _ ≤ |P t| + |Z t| := abs_add_le _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add hp hz
  have hPm : AEStronglyMeasurable P μ := by
    change AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ ((k : ℝ) / 2 - 1) *
        ∑ n ∈ Finset.range N, coefficient f n * mode n t) μ
    have hSum : Continuous (fun t : ℝ ↦ ∑ n ∈ Finset.range N, coefficient f n * mode n t) :=
      continuous_finsetSum _ fun n _ ↦ by unfold mode; fun_prop
    exact (show AEStronglyMeasurable (fun t : ℝ ↦ t ^ ((k : ℝ) / 2 - 1)) μ by fun_prop).mul
      hSum.aestronglyMeasurable
  have hDi : Integrable D μ := by
    exact (density_integrable hk f ((k : ℝ) / 2)).mono_set (Ioi_subset_Ioi (by norm_num))
  have hDm := hDi.aestronglyMeasurable
  have hZm := hDm.sub hPm
  have hSum := (moment_budget hRi hDm (add_nonneg hA hE) hd 1).1
  change Summable (fun j ↦ |moment D (j + 1)|) at hSum
  have hTail := (moment_budget hRi hDm (add_nonneg hA hE) hd (m + 1)).2
  change (∑' j : ℕ, |moment D (j + (m + 1))|) ≤ (1 / 4 : ℝ) ^ (m + 1) * (A + E) * Q at hTail
  obtain ⟨hZSum, hZBound⟩ := moment_budget hRi hZm hE hz 1
  change Summable (fun j ↦ |moment Z (j + 1)|) at hZSum
  change (∑' j : ℕ, |moment Z (j + 1)|) ≤ (1 / 4 : ℝ) ^ 1 * E * Q at hZBound
  have hZHead : (∑ j ∈ Finset.range m, |moment Z (j + 1)|) ≤ E * Q := by
    apply (hZSum.sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)).trans (hZBound.trans ?_)
    rw [pow_one, mul_assoc]
    nlinarith only [mul_nonneg hE hQ]
  have hmoment_split (j : ℕ) : moment D j = moment P j + moment Z j := by
    have hPD := (integral_control hRi hDm hd
      (measurable_kernel μ j) (fun t ↦ kernel_nonneg t _) (fun t ↦ kernel_le_wide t _)).1
    have hPP := (integral_control hRi hPm hp
      (measurable_kernel μ j) (fun t ↦ kernel_nonneg t _) (fun t ↦ kernel_le_wide t _)).1
    have heq : (fun t ↦ Z t * kernel t j) = fun t ↦ D t * kernel t j - P t * kernel t j := by
      funext t
      exact sub_mul _ _ _
    change (∫ t, D t * kernel t j ∂μ) =
      (∫ t, P t * kernel t j ∂μ) + ∫ t, Z t * kernel t j ∂μ
    rw [heq, integral_sub hPD hPP]
    ring
  have hHead : (∑ j ∈ Finset.range m, |moment D (j + 1)|) ≤
      (∑ j ∈ Finset.range m, |moment P (j + 1)|) + E * Q := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (|moment P (j + 1)| + |moment Z (j + 1)|) :=
        Finset.sum_le_sum fun j _ ↦ by rw [hmoment_split]; exact abs_add_le _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; gcongr
  have hV (K : ℝ → ℝ) (hK : AEStronglyMeasurable K μ) (hn : ∀ t, 0 ≤ K t)
      (hb : ∀ t, K t ≤ wide t) :
      |(∫ t, D t * K t ∂μ) - ∫ t, P t * K t ∂μ| ≤ E * Q := by
    have hKD := (integral_control hRi hDm hd hK hn hb).1
    have hKP := (integral_control hRi hPm hp hK hn hb).1
    have hZ := (integral_control hRi hZm hz hK hn hb).2
    have heq : (fun t ↦ Z t * K t) = fun t ↦ D t * K t - P t * K t := by
      funext t
      exact sub_mul _ _ _
    change |∫ t, Z t * K t ∂μ| ≤ E * Q at hZ
    rw [heq, integral_sub hKD hKP] at hZ
    exact hZ
  have h0 : |moment D 0 - moment P 0| ≤ E * Q :=
    hV (fun t ↦ kernel t 0) (measurable_kernel μ 0) (fun t ↦ kernel_nonneg t 0)
      (fun t ↦ kernel_le_wide t 0)
  have h1 : |(∫ t in Ioi (1 : ℝ), D t * Real.sinh |Real.log t|) -
      (∫ t in Ioi (1 : ℝ), P t * Real.sinh |Real.log t|)| ≤ E * Q :=
    hV (fun t ↦ Real.sinh |Real.log t|) (by fun_prop) sinh_nonneg' sinh_le_wide
  have hEnds : |endpoints P| ≤ |endpoints D| + 2 * (E * Q) := by
    have heq : endpoints P - endpoints D =
        -(moment D 0 - moment P 0) -
        ((∫ t in Ioi (1 : ℝ), D t * Real.sinh |Real.log t|) -
          ∫ t in Ioi (1 : ℝ), P t * Real.sinh |Real.log t|) := by unfold endpoints; ring
    have hdiff : |endpoints P - endpoints D| ≤ 2 * (E * Q) := by
      rw [heq, sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_neg]
      linarith
    have h := abs_add_le (endpoints P - endpoints D) (endpoints D)
    rw [sub_add_cancel] at h
    linarith
  have hFull := hSum.sum_add_tsum_nat_add m
  change (∑ j ∈ Finset.range m, |moment D (j + 1)|) +
    (∑' j : ℕ, |moment D (j + (m + 1))|) = _ at hFull
  change (∑ j ∈ Finset.range m, |moment P (j + 1)|) +
    ((1 / 4 : ℝ) ^ (m + 1) * (A + E) + 3 * E) * Q < |endpoints P| at hcert
  rw [← hFull]
  nlinarith only [hcert, hEnds, hHead, hTail]

/-- For negative root number, inversion folds signed Mellin integrals with
inversion-invariant kernels at the point one. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → k % 4 = 2 → ∀ (f : LevelOneCuspForm k) (K : ℝ → ℝ),
    (∀ t : ℝ, 0 < t → K t⁻¹ = K t) →
    IntegrableOn (fun t ↦ sgn t * density f t * K t) (Ioi 0) →
    (∫ t in Ioi (0 : ℝ), sgn t * density f t * K t) =
      2 * ∫ t in Ioi (1 : ℝ), density f t * K t

/-- The absolute Fourier prefix and the omitted terms have exponential envelopes. -/
def H2 : Prop := ∀ k : ℕ, 0 < (k : ℤ) → EnvelopeBounds k

/-- For negative root number, a finite Fourier prefix of one normalized eigenform
has a positive margin after both truncation errors. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 2 →
    ∃ (f : LevelOneCuspForm k) (N m : ℕ), IsNormalizedHeckeEigenform f ∧
      let P := prefixDensity f N
      let A := prefixBound f N
      let E := tailBound f N
      (∑ j ∈ Finset.range m, |moment P (j + 1)|) +
        ((1 / 4 : ℝ) ^ (m + 1) * (A + E) + 3 * E) * weight k < |endpoints P|

theorem main : H1 → H2 → H3 → OMA.R_mo_496227_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro hFold hEll hCert k hk hd hk4
  obtain ⟨f, N, m, hf, hcert⟩ := hCert k hk hd hk4
  have hMargin := upper_margin hk f (hEll k hk) hcert
  refine ⟨f, hf, ?_⟩
  let S (t : ℝ) := sgn t * density f t
  let μ := volume.restrict (Ioi (0 : ℝ))
  let M (j : ℕ) := ∫ t, S t * kernel t j ∂μ
  let J := ∫ t, S t * Real.sinh |Real.log t| ∂μ
  simp only [one_mul]
  change (∑' j : ℕ, |M (j + 1)|) < |M 0 + J|
  have hDi : Integrable (density f) μ := density_integrable hk f ((k : ℝ) / 2)
  have hsgm : Measurable sgn :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hSm : AEStronglyMeasurable S μ :=
    hsgm.aestronglyMeasurable.mul hDi.aestronglyMeasurable
  have hAbs : Integrable (fun t ↦ |density f t| * Real.cosh |Real.log t|) μ :=
    density_envelope hk f
  have hb : ∀ᵐ t ∂μ, |S t| ≤ (1 : ℝ) * |density f t| :=
    Filter.Eventually.of_forall fun t ↦ by
      simp only [S, sgn]
      split_ifs <;> simp
  have hi (j : ℕ) : IntegrableOn (fun t ↦ sgn t * density f t * kernel t j) (Ioi 0) :=
    (integral_control hAbs hSm hb (measurable_kernel μ j)
      (fun t ↦ kernel_nonneg t _) (fun t ↦ kernel_le_cosh t _)).1
  have hJi : IntegrableOn (fun t ↦ sgn t * density f t * Real.sinh |Real.log t|) (Ioi 0) :=
    (integral_control hAbs hSm hb (by fun_prop) sinh_nonneg' sinh_le_cosh').1
  have hlog (t : ℝ) : |Real.log t⁻¹| = |Real.log t| := by rw [Real.log_inv, abs_neg]
  have hM (j : ℕ) : M j = 2 * moment (density f) j :=
    hFold k hk hk4 f (fun t ↦ kernel t j) (fun t _ ↦ by simp only [kernel, hlog]) (hi j)
  have hJ : J = 2 * ∫ t in Ioi (1 : ℝ), density f t * Real.sinh |Real.log t| :=
    hFold k hk hk4 f (fun t ↦ Real.sinh |Real.log t|)
      (fun t _ ↦ by simp only [hlog]) hJi
  simp_rw [hM, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), tsum_mul_left]
  rw [hJ, ← mul_add, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_lt_mul_of_pos_left hMargin (by norm_num)

end OMA.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1
