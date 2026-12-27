import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set Filter OMA.S_mo_496227
open scoped Topology

namespace OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

private noncomputable def density {k : ℕ} (f : LevelOneCuspForm k) (t : ℝ) : ℝ :=
  t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re

private noncomputable def μ : Measure ℝ := volume.restrict (Ioi 1)

private noncomputable def kernel (t : ℝ) (j : ℕ) : ℝ :=
  (|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)

private noncomputable def C (t : ℝ) : ℝ := Real.cosh (|Real.log t| / 2)

private noncomputable def moment {k : ℕ} (f : LevelOneCuspForm k) (j : ℕ) : ℝ :=
  ∫ t, density f t * kernel t j ∂μ

private noncomputable def remainder (r : ℕ) (t : ℝ) : ℝ :=
  C t - 1 - ∑ j ∈ Finset.range r, kernel t (j + 1)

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

private theorem ae_above_one : ∀ᵐ t ∂μ, 1 < t :=
  (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ ht ↦ ht)

private theorem density_int {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k) :
    Integrable (density f) μ :=
  (density_integrable hk f ((k : ℝ) / 2)).mono_set (Ioi_subset_Ioi zero_le_one)

private theorem C_le {t : ℝ} (ht : 1 < t) : C t ≤ t := by
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht.le
  calc
    C t ≤ Real.cosh (Real.log t) := by
      unfold C
      rw [abs_of_nonneg hlog, Real.cosh_le_cosh, abs_of_nonneg (by positivity : 0 ≤ Real.log t / 2),
        abs_of_nonneg hlog]
      linarith
    _ ≤ Real.exp (Real.log t) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (show -Real.log t ≤ Real.log t by linarith)]
    _ = t := Real.exp_log ht₀

private theorem C_pos (t : ℝ) : 0 < C t := Real.cosh_pos _

private theorem envelope_int {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k) :
    Integrable (fun t ↦ |density f t| * C t) μ := by
  have hi := (density_integrable hk f ((k : ℝ) / 2 + 1)).mono_set (Ioi_subset_Ioi zero_le_one)
  have hm : AEStronglyMeasurable C μ := by unfold C; fun_prop
  apply hi.norm.mono' ((density_int hk f).abs.aestronglyMeasurable.mul hm)
  filter_upwards [ae_above_one] with t ht
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have he : t ^ ((k : ℝ) / 2 + 1 - 1) = t ^ ((k : ℝ) / 2 - 1) * t := by
    rw [show (k : ℝ) / 2 + 1 - 1 = (k : ℝ) / 2 - 1 + 1 by ring,
      Real.rpow_add ht₀, Real.rpow_one]
  change ‖|density f t| * C t‖ ≤ ‖t ^ ((k : ℝ) / 2 + 1 - 1) *
    (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re‖
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (C_pos t).le),
    he, mul_right_comm, Real.norm_eq_abs, ← density, abs_mul, abs_of_pos ht₀]
  exact mul_le_mul_of_nonneg_left (C_le ht) (abs_nonneg _)

private theorem kernel_nonneg (t : ℝ) (j : ℕ) : 0 ≤ kernel t j := by
  unfold kernel
  positivity

private theorem kernel_hasSum (t : ℝ) : HasSum (kernel t) (C t) :=
  Real.hasSum_cosh (|Real.log t| / 2)

private theorem kernel_le (t : ℝ) (j : ℕ) : kernel t j ≤ C t := by
  simpa only [Finset.sum_singleton, (kernel_hasSum t).tsum_eq] using
    (kernel_hasSum t).summable.sum_le_tsum {j} (fun i _ ↦ kernel_nonneg t i)

private theorem kernel_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (j : ℕ) :
    kernel a j ≤ kernel b j := by
  have hb := ha.trans hab
  have hlog := Real.log_le_log (zero_lt_one.trans_le ha) hab
  unfold kernel
  rw [abs_of_nonneg (Real.log_nonneg ha), abs_of_nonneg (Real.log_nonneg hb)]
  gcongr
  exact div_nonneg (Real.log_nonneg ha) (by norm_num)

private theorem kernel_sum (t : ℝ) (r : ℕ) :
    (∑ j ∈ Finset.range r, kernel t (j + 1)) ≤ C t - 1 := by
  have hs := (kernel_hasSum t).summable.sum_le_tsum (Finset.range (r + 1))
    (fun j _ ↦ kernel_nonneg t j)
  rw [Finset.sum_range_succ', (kernel_hasSum t).tsum_eq, show kernel t 0 = 1 by simp [kernel]] at hs
  linarith

private theorem remainder_nonneg (r : ℕ) (t : ℝ) : 0 ≤ remainder r t :=
  sub_nonneg.mpr (kernel_sum t r)

private theorem remainder_le (r : ℕ) (t : ℝ) : remainder r t ≤ C t := by
  unfold remainder
  linarith [Finset.sum_nonneg (s := Finset.range r) fun j _ ↦ kernel_nonneg t (j + 1)]

private theorem weighted_int {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k)
    (K : ℝ → ℝ) (hm : Measurable K) (hK : ∀ t, 0 ≤ K t ∧ K t ≤ C t) :
    Integrable (fun t ↦ density f t * K t) μ := by
  apply (envelope_int hk f).mono' ((density_int hk f).aestronglyMeasurable.mul hm.aestronglyMeasurable)
  exact Eventually.of_forall fun t ↦ by
    change ‖density f t * K t‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK t).1]
    exact mul_le_mul_of_nonneg_left (hK t).2 (abs_nonneg _)

private theorem kernel_int {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k) (j : ℕ) :
    Integrable (fun t ↦ density f t * kernel t j) μ :=
  weighted_int hk f (fun t ↦ kernel t j) (by unfold kernel; fun_prop)
    (fun t ↦ ⟨kernel_nonneg t j, kernel_le t j⟩)

private theorem remainder_measurable (r : ℕ) : Measurable (remainder r) := by
  unfold remainder C
  apply Measurable.sub (by fun_prop)
  exact Finset.measurable_sum _ (fun _ _ ↦ by unfold kernel; fun_prop)

private theorem remainder_tendsto (t : ℝ) :
    Tendsto (fun r ↦ remainder r t) atTop (𝓝 0) := by
  have h := (kernel_hasSum t).tendsto_sum_nat
  have h' := h.comp (tendsto_add_atTop_nat 1)
  have he (r : ℕ) : remainder r t = C t - ∑ j ∈ Finset.range (r + 1), kernel t j := by
    rw [Finset.sum_range_succ', show kernel t 0 = 1 by simp [kernel]]
    unfold remainder
    ring
  simp_rw [he]
  simpa only [Function.comp_apply, sub_self] using
    (tendsto_const_nhds (x := C t)).sub h'

private theorem remainder_integral_tendsto {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k) :
    Tendsto (fun r ↦ ∫ t, |density f t| * remainder r t ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun r t ↦ |density f t| * remainder r t) (f := fun _ ↦ 0)
    (fun t ↦ |density f t| * C t)
    (fun r ↦ (density_int hk f).abs.aestronglyMeasurable.mul (remainder_measurable r).aestronglyMeasurable)
    (envelope_int hk f)
    (fun r ↦ Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (remainder_nonneg r t))]
      exact mul_le_mul_of_nonneg_left (remainder_le r t) (abs_nonneg _))
    (Eventually.of_forall fun t ↦ by
      simpa only [mul_zero] using (remainder_tendsto t).const_mul |density f t|)
  simpa only [integral_zero] using h

private theorem band_lower {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k)
    {a : ℝ} (ha : 1 < a) (hpos : ∀ t ≥ a, 0 < density f t) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
      ∀ j, B * kernel (a + 1) j - A * kernel a j ≤ moment f j := by
  let I := Ioo (a + 1) (a + 2)
  let d := density f
  let A := ∫ t, |d t| ∂μ
  let B := ∫ t, I.indicator d t ∂μ
  have hI : MeasurableSet I := measurableSet_Ioo
  have hdi : Integrable d μ := density_int hk f
  have hIi : Integrable (I.indicator d) μ := hdi.indicator hI
  have hIpos (t : ℝ) (ht : t ∈ I) : 0 < d t := hpos t (by
    have ht' := ht.1
    linarith)
  have hB : 0 < B := by
    apply (integral_pos_iff_support_of_nonneg (fun t ↦ ?_) hIi).mpr
    · have hsubset : I ⊆ Function.support (I.indicator d) := fun t ht ↦ by
        rw [Function.mem_support, indicator_of_mem ht]
        exact (hIpos t ht).ne'
      have hle := measure_mono (μ := μ) hsubset
      have hp : 0 < μ I := by
        unfold μ
        rw [Measure.restrict_apply hI, inter_eq_left.mpr]
        · simp [I]
        · intro t ht
          have ht' := ht.1
          show 1 < t
          linarith
      exact hp.trans_le hle
    · by_cases ht : t ∈ I
      · rw [indicator_of_mem ht]
        exact (hIpos t ht).le
      · rw [indicator_of_notMem ht]
        exact le_rfl
  refine ⟨A, B, integral_nonneg (fun _ ↦ abs_nonneg _), hB, fun j ↦ ?_⟩
  have hab : 1 ≤ a + 1 := by linarith
  have hle : (∫ t, I.indicator d t * kernel (a + 1) j - |d t| * kernel a j ∂μ) ≤ moment f j := by
    apply integral_mono_ae ((hIi.mul_const _).sub (hdi.abs.mul_const _)) (kernel_int hk f j)
    filter_upwards [ae_above_one] with t ht
    change I.indicator d t * kernel (a + 1) j - |d t| * kernel a j ≤ d t * kernel t j
    have hn : 0 ≤ |d t| * kernel a j := mul_nonneg (abs_nonneg _) (kernel_nonneg _ _)
    by_cases htI : t ∈ I
    · rw [indicator_of_mem htI]
      exact (sub_le_self _ hn).trans
        (mul_le_mul_of_nonneg_left (kernel_mono hab htI.1.le j) (hIpos t htI).le)
    · rw [indicator_of_notMem htI, zero_mul, zero_sub]
      by_cases hat : a ≤ t
      · exact (neg_nonpos.mpr hn).trans (mul_nonneg (hpos t hat).le (kernel_nonneg _ _))
      · calc
          _ ≤ -(|d t| * kernel t j) := neg_le_neg
            (mul_le_mul_of_nonneg_left (kernel_mono ht.le (le_of_not_ge hat) j) (abs_nonneg _))
          _ ≤ _ := by rw [← neg_mul]; exact
            mul_le_mul_of_nonneg_right (neg_abs_le _) (kernel_nonneg _ _)
  rwa [integral_sub (hIi.mul_const _) (hdi.abs.mul_const _), integral_mul_const,
    integral_mul_const] at hle

private theorem eventual_moment_nonneg {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k)
    {a : ℝ} (ha : 1 < a) (hf : ∀ t ≥ a, 0 < density f t) :
    ∃ J : ℕ, ∀ j ≥ J, 0 ≤ moment f (j + 1) := by
  obtain ⟨A, B, hA, hB, hlow⟩ := band_lower hk f ha hf
  let u := Real.log a / 2
  let v := Real.log (a + 1) / 2
  have hu : 0 < u := div_pos (Real.log_pos ha) (by norm_num)
  have huv : u < v := by
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact Real.log_lt_log (zero_lt_one.trans ha) (by linarith)
  have hv := hu.trans huv
  have hq₀ : 0 ≤ u / v := div_nonneg hu.le hv.le
  have hq₁ : u / v < 1 := (div_lt_one hv).mpr huv
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).const_mul A
  have hlt : ∀ᶠ n : ℕ in atTop, A * (u / v) ^ n < B := by
    apply Tendsto.eventually_lt_const hB
    simpa only [mul_zero] using hlim
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hlt
  refine ⟨J, fun j hj ↦ le_trans ?_ (hlow (j + 1))⟩
  have h := hJ (2 * (j + 1)) (by omega)
  have he : A * u ^ (2 * (j + 1)) ≤ B * v ^ (2 * (j + 1)) := by
    rw [div_pow, ← mul_div_assoc] at h
    exact ((div_lt_iff₀ (pow_pos hv _)).mp h).le
  have ha' : 1 ≤ a + 1 := by linarith
  unfold kernel
  rw [abs_of_nonneg (Real.log_nonneg ha.le), abs_of_nonneg (Real.log_nonneg ha'), sub_nonneg]
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (by positivity)

/-- The negative-moment sum is independent of the cutoff once all later moments
are nonnegative. A witness established at any valid cutoff works at every valid
cutoff by comparing both sums at their maximum. -/
theorem deficit_constant {k : ℕ} (f : LevelOneCuspForm k) {J r : ℕ}
    (hJ : ∀ j ≥ J, 0 ≤ moment f (j + 1)) (hr : J ≤ r) :
    (∑ j ∈ Finset.range r, max 0 (-moment f (j + 1))) =
      ∑ j ∈ Finset.range J, max 0 (-moment f (j + 1)) := by
  symm
  apply Finset.sum_subset (Finset.range_mono hr)
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  exact max_eq_left (neg_nonpos.mpr (hJ j hj))

private theorem abs_sum {k : ℕ} (f : LevelOneCuspForm k) (r : ℕ) :
    (∑ j ∈ Finset.range r, |moment f (j + 1)|) =
      (∑ j ∈ Finset.range r, moment f (j + 1)) +
        2 * ∑ j ∈ Finset.range r, max 0 (-moment f (j + 1)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases le_total 0 (moment f (j + 1)) with h | h
  · rw [abs_of_nonneg h, max_eq_left (neg_nonpos.mpr h), mul_zero, add_zero]
  · rw [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]
    ring

private theorem endpoint_split {k : ℕ} (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k) (r : ℕ) :
    (∫ t, density f t ∂μ) + (∫ t, density f t * C t ∂μ) =
      2 * moment f 0 + (∑ j ∈ Finset.range r, moment f (j + 1)) +
      ∫ t, density f t * remainder r t ∂μ := by
  let d := density f
  have hei : Integrable (fun t ↦ d t * C t) μ :=
    weighted_int hk f C (by unfold C; fun_prop) (fun t ↦ ⟨(C_pos t).le, le_rfl⟩)
  have hsi : Integrable (fun t ↦ ∑ j ∈ Finset.range r, d t * kernel t (j + 1)) μ :=
    integrable_finsetSum _ (fun j _ ↦ kernel_int hk f (j + 1))
  have hre : (fun t ↦ d t * remainder r t) =
      fun t ↦ d t * C t - d t - ∑ j ∈ Finset.range r, d t * kernel t (j + 1) := by
    funext t
    rw [← Finset.mul_sum]
    unfold remainder
    ring
  have hiDC : Integrable (fun t ↦ d t * C t - d t) μ := hei.sub (density_int hk f)
  rw [hre, integral_sub hiDC hsi, integral_sub hei (density_int hk f),
    integral_finsetSum _ (fun j _ ↦ kernel_int hk f (j + 1))]
  have h0 : moment f 0 = ∫ t, d t ∂μ := by simp [moment, kernel, d]
  rw [h0]
  change (∫ t, d t ∂μ) + (∫ t, d t * C t ∂μ) =
    2 * (∫ t, d t ∂μ) + (∑ j ∈ Finset.range r, moment f (j + 1)) +
      ((∫ t, d t * C t ∂μ) - (∫ t, d t ∂μ) -
        ∑ j ∈ Finset.range r, moment f (j + 1))
  ring

/-- The normalized first Fourier term gives eventual positivity on the imaginary axis. -/
def H1 : Prop :=
  ∀ (k : ℕ) (f : LevelOneCuspForm k), IsNormalizedHeckeEigenform f →
    ∃ a : ℝ, 1 < a ∧ ∀ t ≥ a, 0 < density f t

/-- Once a moment cutoff is known, only the central moment and the finitely many
negative moments before the cutoff enter the test. Positive central value and
nonnegative even Taylor coefficients of the completed L-function suffice. The
level-one results of Goldfeld and Huang use a family averaging over weights,
whereas this bound is needed at each weight. https://arxiv.org/abs/1612.09359 -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 0 →
    ∀ cutoff : LevelOneCuspForm k → ℕ,
      (∀ f, IsNormalizedHeckeEigenform f → ∀ j ≥ cutoff f, 0 ≤ moment f (j + 1)) →
      ∃ f, IsNormalizedHeckeEigenform f ∧
        (∑ j ∈ Finset.range (cutoff f), max 0 (-moment f (j + 1))) < moment f 0

theorem main : H1 → H2 →
    OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro hTail hFinite k hk hdim hk4
  classical
  have hc (f : LevelOneCuspForm k) : ∃ J : ℕ,
      IsNormalizedHeckeEigenform f → ∀ j ≥ J, 0 ≤ moment f (j + 1) := by
    by_cases hf : IsNormalizedHeckeEigenform f
    · obtain ⟨a, ha, hp⟩ := hTail k f hf
      obtain ⟨J, hJ⟩ := eventual_moment_nonneg hk f ha hp
      exact ⟨J, fun _ ↦ hJ⟩
    · exact ⟨0, fun hn ↦ (hf hn).elim⟩
  choose J hJ using hc
  obtain ⟨f, hf, hmargin⟩ := hFinite k hk hdim hk4 J hJ
  let δ := moment f 0 - ∑ j ∈ Finset.range (J f), max 0 (-moment f (j + 1))
  have hδ : 0 < δ := sub_pos.mpr hmargin
  have hsmall : ∀ᶠ r : ℕ in atTop, (∫ t, |density f t| * remainder r t ∂μ) < δ :=
    (remainder_integral_tendsto hk f).eventually_lt_const hδ
  obtain ⟨r, hr, hsr⟩ := ((eventually_ge_atTop (J f)).and hsmall).exists
  refine ⟨f, r, hf, ?_⟩
  change (∑ j ∈ Finset.range r, |moment f (j + 1)|) +
    (∫ t, |density f t| * remainder r t ∂μ) <
    |(∫ t, density f t ∂μ) + (∫ t, density f t * C t ∂μ)|
  rw [abs_sum, deficit_constant f (hJ f hf) hr]
  have hrem : -(∫ t, |density f t| * remainder r t ∂μ) ≤
      ∫ t, density f t * remainder r t ∂μ := by
    have hn := norm_integral_le_integral_norm
      (f := fun t ↦ density f t * remainder r t) (μ := μ)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (remainder_nonneg r _)] at hn
    linarith [neg_abs_le (∫ t, density f t * remainder r t ∂μ)]
  apply lt_of_lt_of_le _ (le_abs_self _)
  have hsplit := endpoint_split hk f r
  dsimp [δ] at hsr
  linarith only [hrem, hsplit, hsr]

end OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
