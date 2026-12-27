import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set Filter OMA.S_mo_496227
open scoped Topology

namespace OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

private noncomputable def density {k : ℕ} (f : LevelOneCuspForm k) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re

private noncomputable def kernel (t : ℝ) (j : ℕ) : ℝ :=
  (|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)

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
  ∫ t in Ioi (1 : ℝ), envelope k t * Real.cosh |Real.log t|

private noncomputable def moment (P : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), P t * kernel t j

private noncomputable def endpoints (P : ℝ → ℝ) : ℝ :=
  (∫ t in Ioi (1 : ℝ), P t) + ∫ t in Ioi (1 : ℝ), P t * Real.cosh (|Real.log t| / 2)

private noncomputable def μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))

private noncomputable def C (t : ℝ) : ℝ := Real.cosh (|Real.log t| / 2)

private noncomputable def W (t : ℝ) : ℝ := Real.cosh |Real.log t|

private theorem half_le (t : ℝ) : C t ≤ W t := by
  unfold C W
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ |Real.log t| / 2), abs_abs]
  linarith [abs_nonneg (Real.log t)]

private theorem one_le_half (t : ℝ) : 1 ≤ C t := Real.one_le_cosh _

private theorem kernel_sum (t : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, kernel t (j + 1)) ≤ C t - 1 := by
  have h := Real.hasSum_cosh (|Real.log t| / 2)
  change HasSum (kernel t) (C t) at h
  have hpart := h.summable.sum_le_tsum (Finset.range (m + 1)) (fun j _ ↦ by
    unfold kernel
    positivity)
  rw [Finset.sum_range_succ', h.tsum_eq, show kernel t 0 = 1 by simp [kernel]] at hpart
  linarith

private theorem weighted_integrable {F R K : ℝ → ℝ} {a : ℝ}
    (hR : Integrable (fun t ↦ R t * W t) μ)
    (hF : AEStronglyMeasurable F μ) (hK : AEStronglyMeasurable K μ)
    (hbound : ∀ᵐ t ∂μ, |F t| ≤ a * R t)
    (hK0 : ∀ t, 0 ≤ K t) (hKW : ∀ t, K t ≤ W t) :
    Integrable (fun t ↦ F t * K t) μ := by
  apply (hR.const_mul a).mono' (hF.mul hK)
  filter_upwards [hbound] with t ht
  change ‖F t * K t‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 t), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht (hK0 t)).trans
    (mul_le_mul_of_nonneg_left (hKW t) ((abs_nonneg _).trans ht))

private theorem integral_control {F R : ℝ → ℝ} {a : ℝ}
    (hR : Integrable (fun t ↦ R t * W t) μ)
    (hF : AEStronglyMeasurable F μ) (_ha : 0 ≤ a)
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

private theorem prefix_le {k N : ℕ} (f : LevelOneCuspForm k) {t : ℝ} (ht : 1 ≤ t) :
    |prefixDensity f N t| ≤ prefixBound f N * envelope k t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hex (n : ℕ) : mode n t ≤ mode n 1 * Real.exp (-2 * Real.pi * (t - 1)) := by
    unfold mode
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hprod : 0 ≤ (n : ℝ) * (t - 1) := mul_nonneg hn (sub_nonneg.mpr ht)
    have h := mul_nonneg (le_of_lt Real.pi_pos) hprod
    linarith only [show 0 ≤ Real.pi * ((n : ℝ) * (t - 1)) from h]
  unfold prefixDensity prefixBound envelope
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0 _)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [abs_mul, abs_of_pos (show 0 < mode n t from Real.exp_pos _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hex n) (abs_nonneg _)

private theorem tail_le {k N : ℕ} (f : LevelOneCuspForm k)
    (hs : Summable (fun n ↦ |coefficient f n| * mode n (1 / 2)))
    {t : ℝ} (ht : 1 ≤ t)
    (hq : HasSum (fun n ↦ coefficient f n * mode n t)
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) :
    |density f t - prefixDensity f N t| ≤ tailBound f N * envelope k t := by
  let b (n : ℕ) := |coefficient f n| * mode n (1 / 2)
  let c := Real.exp (-Real.pi * (N + 1 : ℕ)) * Real.exp (-2 * Real.pi * (t - 1))
  let a (n : ℕ) := coefficient f n * mode n t
  have hb := (summable_nat_add_iff N).2 hs
  have hpoint (n : ℕ) : |a (n + N)| ≤ b (n + N) * c := by
    change |coefficient f (n + N) * mode (n + N) t| ≤
      (|coefficient f (n + N)| * mode (n + N) (1 / 2)) * c
    rw [abs_mul, abs_of_pos (show 0 < mode (n + N) t from Real.exp_pos _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold mode c
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have h0 : 0 ≤ (n : ℝ) + N := by positivity
    have h1 : 0 ≤ Real.pi * (n : ℝ) := by positivity
    have h2 := mul_nonneg Real.pi_pos.le (mul_nonneg h0 (sub_nonneg.mpr ht))
    linarith only [h1, h2]
  have hpos (n : ℕ) : 0 ≤ b n := by unfold b mode; positivity
  have hnorm : Summable (fun n : ℕ ↦ ‖a (n + N)‖) := by
    apply (hb.mul_right c).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    simpa only [Real.norm_eq_abs] using hpoint
  have htotal : (∑' n : ℕ, b (n + N)) ≤ ∑' n : ℕ, b n := by
    have he := hs.sum_add_tsum_nat_add N
    change (∑ n ∈ Finset.range N, b n) + (∑' n : ℕ, b (n + N)) = _ at he
    have hnonneg : 0 ≤ ∑ n ∈ Finset.range N, b n := Finset.sum_nonneg fun n _ ↦ hpos n
    linarith
  have habs : |∑' n : ℕ, a (n + N)| ≤ (∑' n : ℕ, b n) * c := by
    calc
      _ ≤ ∑' n : ℕ, ‖a (n + N)‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' n : ℕ, b (n + N) * c :=
        hnorm.tsum_mono (hb.mul_right c) (fun n ↦ by simpa only [Real.norm_eq_abs] using hpoint n)
      _ = (∑' n : ℕ, b (n + N)) * c := tsum_mul_right
      _ ≤ _ := mul_le_mul_of_nonneg_right htotal (by unfold c; positivity)
  have heq := hq.summable.sum_add_tsum_nat_add N
  change (∑ n ∈ Finset.range N, a n) + (∑' n : ℕ, a (n + N)) = ∑' n : ℕ, a n at heq
  have hdiff : (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re -
      (∑ n ∈ Finset.range N, a n) = ∑' n : ℕ, a (n + N) := by
    rw [hq.tsum_eq] at heq
    linarith
  let p := t ^ ((k : ℝ) / 2 - 1)
  have hp : 0 ≤ p := Real.rpow_nonneg (zero_le_one.trans ht) _
  change |p * _ - p * (∑ n ∈ Finset.range N, a n)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hp, hdiff]
  refine (mul_le_mul_of_nonneg_left habs hp).trans_eq ?_
  unfold p tailBound envelope b c
  ring

private theorem choose_cutoff {r δ : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hδ : 0 < δ)
    (b : ℝ) : ∃ n : ℕ, r ^ (n + 1) * b < δ := by
  have hb : 0 < |b| + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hb) hr'
  have hrb : r * b ≤ |b| + 1 := by
    calc
      _ ≤ r * |b| := mul_le_mul_of_nonneg_left (le_abs_self _) hr
      _ ≤ 1 * |b| := mul_le_mul_of_nonneg_right hr'.le (abs_nonneg _)
      _ ≤ _ := by linarith
  refine ⟨n, ?_⟩
  rw [pow_succ, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hrb (pow_nonneg hr _)).trans_lt ((lt_div_iff₀ hb).mp hn)

private theorem prefix_measurable {k N : ℕ} (f : LevelOneCuspForm k) :
    AEStronglyMeasurable (prefixDensity f N) μ := by
  have hSum : Continuous (fun t : ℝ ↦ ∑ n ∈ Finset.range N, coefficient f n * mode n t) :=
    continuous_finsetSum _ fun n _ ↦ by unfold mode; fun_prop
  exact (show AEStronglyMeasurable (fun t : ℝ ↦ t ^ ((k : ℝ) / 2 - 1)) μ by fun_prop).mul
    hSum.aestronglyMeasurable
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

private noncomputable def remainder (r : ℕ) (t : ℝ) : ℝ :=
  C t - 1 - ∑ j ∈ Finset.range r, kernel t (j + 1)

private theorem kernel_nonneg' (t : ℝ) (j : ℕ) : 0 ≤ kernel t j := by
  unfold kernel
  positivity

private theorem remainder_nonneg (r : ℕ) (t : ℝ) : 0 ≤ remainder r t :=
  sub_nonneg.mpr (kernel_sum t r)

private theorem remainder_le (r : ℕ) (t : ℝ) : remainder r t ≤ W t := by
  have hs : 0 ≤ ∑ j ∈ Finset.range r, kernel t (j + 1) :=
    Finset.sum_nonneg (fun j _ ↦ kernel_nonneg' t (j + 1))
  unfold remainder
  linarith [half_le t]

private theorem remainder_measurable (r : ℕ) : AEStronglyMeasurable (remainder r) μ := by
  unfold remainder C
  have hs : Measurable (fun t : ℝ ↦ ∑ j ∈ Finset.range r, kernel t (j + 1)) :=
    Finset.measurable_sum _ (fun j _ ↦ by unfold kernel; fun_prop)
  exact (show Measurable (fun t : ℝ ↦ Real.cosh (|Real.log t| / 2) - 1) by fun_prop).sub
    hs |>.aestronglyMeasurable

private theorem kernel_le (t : ℝ) (j : ℕ) : kernel t j ≤ W t := by
  have h := Real.hasSum_cosh (|Real.log t| / 2)
  have hh := h.summable.sum_le_tsum ({j} : Finset ℕ) (fun i _ ↦ by positivity)
  rw [h.tsum_eq] at hh
  exact (by simpa [kernel, C] using hh : kernel t j ≤ C t).trans (half_le t)

private theorem kernel_integrable {F R : ℝ → ℝ} {a : ℝ}
    (hR : Integrable (fun t ↦ R t * W t) μ) (hF : AEStronglyMeasurable F μ)
    (hbound : ∀ᵐ t ∂μ, |F t| ≤ a * R t) (j : ℕ) :
    Integrable (fun t ↦ F t * kernel t j) μ :=
  weighted_integrable hR hF (by unfold kernel; fun_prop) hbound
    (fun t ↦ kernel_nonneg' t j) (fun t ↦ kernel_le t j)

private theorem batch_bound {F K : ℝ → ℝ} (r n : ℕ)
    (hFi : ∀ j, Integrable (fun t ↦ F t * kernel t j) μ)
    (hKi : Integrable (fun t ↦ |F t| * K t) μ)
    (hK : ∀ t, (∑ j ∈ Finset.range n, kernel t (r + j + 1)) ≤ K t) :
    (∑ j ∈ Finset.range n, |moment F (r + j + 1)|) ≤ ∫ t, |F t| * K t ∂μ := by
  let U (j : ℕ) (t : ℝ) := ‖F t * kernel t (r + j + 1)‖
  calc
    _ ≤ ∑ j ∈ Finset.range n, ∫ t, U j t ∂μ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [moment, U, Real.norm_eq_abs, μ] using
        norm_integral_le_integral_norm (f := fun t ↦ F t * kernel t (r + j + 1)) (μ := μ)
    _ = ∫ t, ∑ j ∈ Finset.range n, U j t ∂μ :=
      (integral_finsetSum _ fun j _ ↦ (hFi _).norm).symm
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum _ fun j _ ↦ (hFi _).norm) hKi
      intro t
      change (∑ j ∈ Finset.range n, U j t) ≤ _
      have he (j : ℕ) : U j t = |F t| * kernel t (r + j + 1) := by
        change ‖F t * kernel t (r + j + 1)‖ = _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg' _ _)]
      simp_rw [he, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hK t) (abs_nonneg _)

private theorem batch_remainder {F : ℝ → ℝ} (r n : ℕ)
    (hFi : ∀ j, Integrable (fun t ↦ F t * kernel t j) μ)
    (hKi : Integrable (fun t ↦ |F t| * remainder r t) μ) :
    (∑ j ∈ Finset.range (r + n), |moment F (j + 1)|) ≤
      (∑ j ∈ Finset.range r, |moment F (j + 1)|) + ∫ t, |F t| * remainder r t ∂μ := by
  rw [Finset.sum_range_add]
  apply add_le_add_right
  apply batch_bound r n hFi hKi
  intro t
  have h := kernel_sum t (r + n)
  rw [Finset.sum_range_add] at h
  unfold remainder
  linarith

private theorem endpoint_error {D P Z R : ℝ → ℝ} {e : ℝ}
    (hZ : Z = fun t ↦ P t - D t)
    (hR : Integrable (fun t ↦ R t * W t) μ)
    (hmD : AEStronglyMeasurable D μ) (hmP : AEStronglyMeasurable P μ)
    (hbZ : ∀ᵐ t ∂μ, |Z t| ≤ e * R t)
    (hD : ∀ K : ℝ → ℝ, AEStronglyMeasurable K μ → (∀ t, 0 ≤ K t) →
      (∀ t, K t ≤ W t) → Integrable (fun t ↦ D t * K t) μ)
    (hP : ∀ K : ℝ → ℝ, AEStronglyMeasurable K μ → (∀ t, 0 ≤ K t) →
      (∀ t, K t ≤ W t) → Integrable (fun t ↦ P t * K t) μ)
    (he : 0 ≤ e) :
    |endpoints D| ≤ |endpoints P| + 2 * e * ∫ t, R t * W t ∂μ := by
  have err (K : ℝ → ℝ) (hmK : AEStronglyMeasurable K μ) (hn : ∀ t, 0 ≤ K t)
      (hK : ∀ t, K t ≤ W t) :
      |(∫ t, P t * K t ∂μ) - ∫ t, D t * K t ∂μ| ≤ e * ∫ t, R t * W t ∂μ := by
    have hmZ : AEStronglyMeasurable Z μ := hZ ▸ hmP.sub hmD
    have hh := (integral_control hR hmZ he hbZ hmK hn hK).2
    have heq : (fun t ↦ Z t * K t) = fun t ↦ P t * K t - D t * K t := by
      rw [hZ]
      funext t
      exact sub_mul _ _ _
    rwa [heq, integral_sub (hP K hmK hn hK) (hD K hmK hn hK)] at hh
  have h0 := err (fun _ ↦ 1) aestronglyMeasurable_const (fun _ ↦ zero_le_one)
    (fun t ↦ (one_le_half t).trans (half_le t))
  simp only [mul_one] at h0
  have h1 := err C (by unfold C; fun_prop) (fun _ ↦ (Real.cosh_pos _).le) half_le
  have heq : endpoints P - endpoints D =
      ((∫ t, P t ∂μ) - ∫ t, D t ∂μ) +
        ((∫ t, P t * C t ∂μ) - ∫ t, D t * C t ∂μ) := by
    unfold endpoints C μ
    ring
  have hdiff : |endpoints P - endpoints D| ≤ 2 * e * ∫ t, R t * W t ∂μ := by
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith)
  have hlast := abs_sub_abs_le_abs_sub (endpoints D) (endpoints P)
  rw [abs_sub_comm (endpoints D) (endpoints P)] at hlast
  linarith

private theorem moment_error {D P Z R : ℝ → ℝ} {e : ℝ}
    (hZ : Z = fun t ↦ P t - D t)
    (hR : Integrable (fun t ↦ R t * W t) μ)
    (hmZ : AEStronglyMeasurable Z μ)
    (hDi : ∀ j, Integrable (fun t ↦ D t * kernel t j) μ)
    (hPi : ∀ j, Integrable (fun t ↦ P t * kernel t j) μ)
    (hbZ : ∀ᵐ t ∂μ, |Z t| ≤ e * R t) (he : 0 ≤ e) (r : ℕ) :
    (∑ j ∈ Finset.range r, |moment P (j + 1)|) ≤
      (∑ j ∈ Finset.range r, |moment D (j + 1)|) + e * ∫ t, R t * W t ∂μ := by
  have hsplit (j : ℕ) : moment P j = moment D j + moment Z j := by
    have heq : (fun t ↦ Z t * kernel t j) =
        fun t ↦ P t * kernel t j - D t * kernel t j := by
      rw [hZ]
      funext t
      exact sub_mul _ _ _
    change (∫ t, P t * kernel t j ∂μ) =
      (∫ t, D t * kernel t j ∂μ) + ∫ t, Z t * kernel t j ∂μ
    rw [heq, integral_sub (hPi j) (hDi j)]
    ring
  have hm : Measurable (fun t ↦ C t - 1) := by unfold C; fun_prop
  have hmAbs : AEStronglyMeasurable (fun t ↦ |Z t|) μ := by fun_prop
  have hc0 (t : ℝ) : 0 ≤ C t - 1 := sub_nonneg.mpr (one_le_half t)
  have hcW (t : ℝ) : C t - 1 ≤ W t := (sub_le_self _ zero_le_one).trans (half_le t)
  have hInt := integral_control hR hmAbs he (by simpa only [abs_abs] using hbZ)
    hm.aestronglyMeasurable hc0 hcW
  have hb := batch_bound 0 r (kernel_integrable hR hmZ hbZ) hInt.1
    (fun t ↦ by simpa only [zero_add] using kernel_sum t r)
  simp only [zero_add] at hb
  have hts := hb.trans ((le_abs_self _).trans hInt.2)
  calc
    _ ≤ ∑ j ∈ Finset.range r, (|moment D (j + 1)| + |moment Z (j + 1)|) :=
      Finset.sum_le_sum fun j _ ↦ by rw [hsplit]; exact abs_add_le _ _
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add_right hts _

private theorem remainder_error {D P Z R : ℝ → ℝ} {e : ℝ} {r : ℕ}
    (hZ : Z = fun t ↦ P t - D t)
    (hR : Integrable (fun t ↦ R t * W t) μ)
    (hPi : Integrable (fun t ↦ |P t| * remainder r t) μ)
    (hDi : Integrable (fun t ↦ |D t| * remainder r t) μ)
    (hbZ : ∀ᵐ t ∂μ, |Z t| ≤ e * R t) :
    (∫ t, |P t| * remainder r t ∂μ) ≤ (∫ t, |D t| * remainder r t ∂μ) +
      e * ∫ t, R t * W t ∂μ := by
  have hle := integral_mono_ae hPi (hDi.add (hR.const_mul e)) (by
    filter_upwards [hbZ] with t ht
    have hs := abs_sub_abs_le_abs_sub (P t) (D t)
    have hh : |P t| ≤ |D t| + e * R t := by
      rw [hZ] at ht
      linarith
    change |P t| * remainder r t ≤ |D t| * remainder r t + e * (R t * W t)
    calc
      _ ≤ (|D t| + e * R t) * remainder r t :=
        mul_le_mul_of_nonneg_right hh (remainder_nonneg _ _)
      _ = |D t| * remainder r t + (e * R t) * remainder r t := add_mul _ _ _
      _ ≤ _ := by
        rw [← mul_assoc]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left (remainder_le _ _) ((abs_nonneg _).trans ht)) _)
  change _ ≤ ∫ t, |D t| * remainder r t + e * (R t * W t) ∂μ at hle
  rwa [integral_add hDi (hR.const_mul e), integral_const_mul] at hle
def H1 : Prop :=
  ∀ (k : ℕ) (f : LevelOneCuspForm k),
    Summable (fun n : ℕ ↦ |(fourierCoefficient f (n + 1)).re| *
      Real.exp (-2 * Real.pi * (n + 1 : ℕ) * (1 / 2))) ∧
    ∀ t ∈ Ioi (1 : ℝ), HasSum
      (fun n : ℕ ↦ (fourierCoefficient f (n + 1)).re *
        Real.exp (-2 * Real.pi * (n + 1 : ℕ) * t))
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re

def H2 : Prop :=
  ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦
    t ^ ((k : ℝ) / 2 - 1) * Real.exp (-2 * Real.pi * (t - 1)) *
      Real.cosh |Real.log t|) (Ioi 1)

def H3 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 0 →
    ∃ (f : LevelOneCuspForm k) (r : ℕ), IsNormalizedHeckeEigenform f ∧
      let D := density f
      (∑ j ∈ Finset.range r, |moment D (j + 1)|) +
        (∫ t in Ioi (1 : ℝ), |D t| * remainder r t) < |endpoints D|

theorem main : H1 → H2 → H3 → OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro hFourier hEnvelope hMargin k hk hd hk4
  obtain ⟨f, r, hf, hg⟩ := hMargin k hk hd hk4
  obtain ⟨hs, hq⟩ := hFourier k f
  let D := density f
  let R := envelope k
  let Q := weight k
  let J := (∑ j ∈ Finset.range r, |moment D (j + 1)|) +
    ∫ t, |D t| * remainder r t ∂μ
  let G := |endpoints D| - J
  let B := ∑' n : ℕ, |coefficient f n| * mode n (1 / 2)
  have hG : 0 < G := sub_pos.mpr hg
  have hR : Integrable (fun t ↦ R t * W t) μ := hEnvelope k
  have hr : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos Real.pi_pos)
  obtain ⟨N, hN⟩ := choose_cutoff (Real.exp_pos _).le hr hG (7 * B * Q)
  let P := prefixDensity f N
  let Z := fun t ↦ P t - D t
  let A := prefixBound f N
  let E := tailBound f N
  have hE0 : 0 ≤ E := by
    unfold E tailBound
    exact mul_nonneg (tsum_nonneg fun n ↦ by unfold mode; positivity) (Real.exp_pos _).le
  have he : Real.exp (-Real.pi * (N + 1 : ℕ)) = Real.exp (-Real.pi) ^ (N + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hE : 7 * E * Q < G := by
    unfold E tailBound
    rw [he]
    change 7 * (B * Real.exp (-Real.pi) ^ (N + 1)) * Q < G
    convert hN using 1
    ring
  have hδ : 0 < G - 7 * E * Q := sub_pos.mpr hE
  obtain ⟨n, hn⟩ := choose_cutoff (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    hδ ((1 / 4 : ℝ) ^ r * (A + E) * Q)
  have hp : ∀ᵐ t ∂μ, |P t| ≤ A * R t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht ↦
      prefix_le f ht.le)
  have hz : ∀ᵐ t ∂μ, |Z t| ≤ E * R t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht ↦ by
      simpa only [Z, abs_sub_comm (P t) (D t)] using tail_le f hs ht.le (hq t ht))
  have hbound : ∀ᵐ t ∂μ, |D t| ≤ (A + E) * R t := by
    filter_upwards [hp, hz] with t hpt hzt
    calc
      _ = |P t + (-Z t)| := by unfold Z; congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [add_mul, abs_neg]; exact add_le_add hpt hzt
  have hDi : Integrable D μ :=
    (density_integrable hk f ((k : ℝ) / 2)).mono_set (Ioi_subset_Ioi (by norm_num))
  have hPm : AEStronglyMeasurable P μ := prefix_measurable f
  have hDm := hDi.aestronglyMeasurable
  have hZm : AEStronglyMeasurable Z μ := hPm.sub hDm
  have hPRem : Integrable (fun t ↦ |P t| * remainder r t) μ :=
    weighted_integrable hR (by fun_prop) (remainder_measurable r)
      (by simpa only [abs_abs] using hp) (remainder_nonneg r) (remainder_le r)
  have hDRem : Integrable (fun t ↦ |D t| * remainder r t) μ :=
    weighted_integrable hR (by fun_prop) (remainder_measurable r)
      (by simpa only [abs_abs] using hbound) (remainder_nonneg r) (remainder_le r)
  have hPmom := kernel_integrable hR hPm hp
  have hDmom := kernel_integrable hR hDm hbound
  have he1 := moment_error rfl hR hZm hDmom hPmom hz hE0 r
  have he2 := remainder_error rfl hR hPRem hDRem hz
  have he3 := endpoint_error rfl hR hDm hPm hz (fun _ hk ↦ weighted_integrable hR hDm hk hbound)
    (fun _ hk ↦ weighted_integrable hR hPm hk hp) hE0
  have hsplit := batch_remainder r n hPmom hPRem
  have hhead : (∑ j ∈ Finset.range (r + n), |moment P (j + 1)|) ≤ J + 2 * E * Q := by
    change _ ≤ _ + E * Q at he1 he2
    unfold J
    linarith
  change |endpoints D| ≤ |endpoints P| + 2 * E * Q at he3
  have htail : (1 / 4 : ℝ) ^ (r + n + 1) * (A + E) * Q < G - 7 * E * Q := by
    have hpow : (1 / 4 : ℝ) ^ (r + n + 1) =
        (1 / 4 : ℝ) ^ r * (1 / 4 : ℝ) ^ (n + 1) := by
      rw [show r + n + 1 = r + (n + 1) by omega, pow_add]
    calc
      _ = (1 / 4 : ℝ) ^ (n + 1) * ((1 / 4 : ℝ) ^ r * (A + E) * Q) := by
        rw [hpow]
        ring
      _ < _ := hn
  refine ⟨f, N, r + n, hf, ?_⟩
  change (∑ j ∈ Finset.range (r + n), |moment P (j + 1)|) +
    (((1 / 4 : ℝ) ^ (r + n + 1) * (A + E) + 3 * E) * Q) < |endpoints P|
  unfold G at htail
  nlinarith only [hhead, htail, he3]

end OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
