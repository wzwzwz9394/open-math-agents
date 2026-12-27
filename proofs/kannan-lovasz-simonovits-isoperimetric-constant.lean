import OMAStatements.S_kannan_lovasz_simonovits_isoperimetric_constant

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace OMA.S_kannan_lovasz_simonovits_isoperimetric_constant

private theorem radius_pos : 0 < (Real.sqrt 3) := by positivity
private theorem height_pos : 0 < (1 / (2 * Real.sqrt 3) : ℝ) := by positivity

private theorem uniform_eq :
    uniform = ENNReal.ofReal (1 / (2 * Real.sqrt 3) : ℝ) • (volume.restrict (Icc (-Real.sqrt 3) (Real.sqrt 3))) := by
  have h : (fun x => ENNReal.ofReal (density x)) =
      (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => ENNReal.ofReal (1 / (2 * Real.sqrt 3) : ℝ)) := by
    funext x
    by_cases hx : x ∈ (Icc (-Real.sqrt 3) (Real.sqrt 3)) <;> simp [density, hx]
  rw [uniform, h, withDensity_indicator measurableSet_Icc, withDensity_const]

private theorem mass (A : Set ℝ) : uniform.real A = (1 / (2 * Real.sqrt 3) : ℝ) * volume.real (A ∩ (Icc (-Real.sqrt 3) (Real.sqrt 3))) := by
  rw [uniform_eq, measureReal_ennreal_smul_apply, measureReal_restrict_apply' measurableSet_Icc,
    ENNReal.toReal_ofReal height_pos.le]

private theorem full_mass : uniform.real (Icc (-Real.sqrt 3) (Real.sqrt 3)) = 1 := by
  rw [mass, inter_self, Real.volume_real_Icc_of_le (by linarith [radius_pos])]
  field_simp
  ring

private theorem prob : IsProbabilityMeasure uniform := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  change uniform.real univ = 1
  rw [mass, univ_inter]
  simpa only [mass, inter_self] using full_mass

private theorem density_nonneg (x : ℝ) : 0 ≤ density x := by
  by_cases hx : x ∈ (Icc (-Real.sqrt 3) (Real.sqrt 3))
  · rw [density, indicator_of_mem hx]
    exact height_pos.le
  · rw [density, indicator_of_notMem hx]

private theorem log_concave (x y t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    density x ^ t * density y ^ (1 - t) ≤ density (t * x + (1 - t) * y) := by
  by_cases hx : x ∈ (Icc (-Real.sqrt 3) (Real.sqrt 3))
  · by_cases hy : y ∈ (Icc (-Real.sqrt 3) (Real.sqrt 3))
    · have hz : t * x + (1 - t) * y ∈ (Icc (-Real.sqrt 3) (Real.sqrt 3)) :=
        (convex_Icc (-Real.sqrt 3) (Real.sqrt 3)) hx hy ht.le (sub_nonneg.mpr ht'.le) (by ring)
      simp only [density, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz,
        ← Real.rpow_add height_pos, add_sub_cancel, Real.rpow_one, le_refl]
    · have h : density y = 0 := indicator_of_notMem hy _
      rw [h, Real.zero_rpow (sub_pos.mpr ht').ne', mul_zero]
      exact density_nonneg _
  · have h : density x = 0 := indicator_of_notMem hx _
    rw [h, Real.zero_rpow ht.ne', zero_mul]
    exact density_nonneg _

private theorem integrable_cont {f : ℝ → ℝ} (hf : Continuous f) : Integrable f uniform := by
  rw [uniform_eq]
  exact hf.integrableOn_Icc.integrable.smul_measure ENNReal.ofReal_ne_top

private theorem integral_formula (f : ℝ → ℝ) :
    (∫ x, f x ∂uniform) = (1 / (2 * Real.sqrt 3) : ℝ) * ∫ x in (-Real.sqrt 3)..(Real.sqrt 3), f x := by
  rw [uniform_eq, integral_smul_measure, ENNReal.toReal_ofReal height_pos.le, smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith [radius_pos])]

private theorem mean_zero : (∫ x : ℝ, x ∂uniform) = 0 := by
  rw [integral_formula, integral_id]
  ring

private theorem second_moment : (∫ x : ℝ, x ^ 2 ∂uniform) = 1 := by
  rw [integral_formula, integral_pow]
  norm_num
  have h : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * (Real.sqrt 3)) h]

private theorem thick_iff {A : Set ℝ} (hA : A.Nonempty) {ε : ℝ} (he : 0 ≤ ε) (z : ℝ) :
    z ∈ cthickening ε A ↔ infDist z A ≤ ε := by
  rw [mem_cthickening_iff, ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hA) he]
  rfl

-- 在 x 和 y 之间选取到 A 的距离恰为 ε/2 的点，得到整段新增的长度 ε。
private theorem gap {A : Set ℝ} {x y ε : ℝ} (hx : x ∈ A) (hy : ε < infDist y A)
    (he : 0 < ε) :
    ∃ z : ℝ, ball z (ε / 2) ⊆ uIcc x y ∧ Disjoint A (ball z (ε / 2)) ∧
      ball z (ε / 2) ⊆ cthickening ε A := by
  have hm : ε / 2 ∈ uIcc (infDist x A) (infDist y A) := by
    rw [infDist_zero_of_mem hx]
    exact mem_uIcc_of_le (by linarith) (by linarith)
  obtain ⟨z, hzxy, hz⟩ := intermediate_value_uIcc (a := x) (b := y)
    (continuous_infDist_pt A).continuousOn hm
  change infDist z A = ε / 2 at hz
  refine ⟨z, ?_, ?_, ?_⟩
  · have hzx := infDist_le_dist_of_mem (x := z) hx
    have hyz : infDist y A ≤ infDist z A + dist y z := infDist_le_infDist_add_dist
    rw [Real.dist_eq] at hzx hyz
    rw [Real.ball_eq_Ioo]
    intro w hw
    rcases mem_uIcc.mp hzxy with ⟨hxz, hzy⟩ | ⟨hyz', hzx'⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hxz)] at hzx
      rw [abs_of_nonneg (sub_nonneg.mpr hzy)] at hyz
      exact mem_uIcc_of_le (by linarith [hw.1]) (by linarith [hw.2])
    · rw [abs_of_nonpos (sub_nonpos.mpr hzx')] at hzx
      rw [abs_of_nonpos (sub_nonpos.mpr hyz')] at hyz
      exact mem_uIcc_of_ge (by linarith [hw.1]) (by linarith [hw.2])
  · rw [← hz]
    exact disjoint_ball_infDist.symm
  · intro w hw
    apply (thick_iff ⟨x, hx⟩ he.le w).mpr
    have h : infDist w A ≤ infDist z A + dist w z := infDist_le_infDist_add_dist
    linarith [mem_ball.mp hw]

private theorem growth {A : Set ℝ} (hp : 0 < uniform.real A) {ε : ℝ} (he : 0 < ε) :
    min 1 (uniform.real A + (1 / (2 * Real.sqrt 3) : ℝ) * ε) ≤ uniform.real (cthickening ε A) := by
  let _ := prob
  by_cases hc : (Icc (-Real.sqrt 3) (Real.sqrt 3)) ⊆ cthickening ε A
  · exact (min_le_left _ _).trans (full_mass ▸ measureReal_mono (μ := uniform) hc)
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hc
  have hA : volume.real (A ∩ (Icc (-Real.sqrt 3) (Real.sqrt 3))) ≠ 0 := by
    intro h
    rw [mass, h, mul_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨x, hx, hx'⟩ := nonempty_of_measureReal_ne_zero hA
  rw [thick_iff ⟨x, hx⟩ he.le y, not_le] at hy'
  obtain ⟨z, hz, hd, hs⟩ := gap hx hy' he
  have hb : ball z (ε / 2) ⊆ (Icc (-Real.sqrt 3) (Real.sqrt 3)) := hz.trans (uIcc_subset_Icc hx' hy)
  have hm : uniform.real (ball z (ε / 2)) = (1 / (2 * Real.sqrt 3) : ℝ) * ε := by
    rw [mass, inter_eq_self_of_subset_left hb, Real.volume_real_ball (by positivity)]
    ring
  calc
    _ ≤ uniform.real A + (1 / (2 * Real.sqrt 3) : ℝ) * ε := min_le_right _ _
    _ = uniform.real (A ∪ ball z (ε / 2)) := by rw [measureReal_union hd measurableSet_ball, hm]
    _ ≤ _ := measureReal_mono (union_subset (self_subset_cthickening A) hs)

private theorem boundary_lower {A : Set ℝ} (hp : 0 < uniform.real A) (hq : uniform.real A < 1) :
    ENNReal.ofReal (1 / (2 * Real.sqrt 3) : ℝ) ≤ outerContent uniform A := by
  unfold outerContent
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < (1 - uniform.real A) / (1 / (2 * Real.sqrt 3) : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos (sub_pos.mpr hq) height_pos))
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε he he'
  change 0 < ε at he
  have h := growth hp he
  have heq : uniform.real A + (1 / (2 * Real.sqrt 3) : ℝ) * ε ≤ 1 := by
    linarith [(lt_div_iff₀ height_pos).mp he']
  rw [min_eq_right heq] at h
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ he).mpr (by linarith))

private theorem thick_Iic (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    cthickening ε (Iic t) = Iic (t + ε) := by
  ext x
  constructor
  · intro hx
    have h : x - t ≤ infDist x (Iic t) := by
      apply (le_infDist nonempty_Iic).mpr
      intro y hy
      rw [Real.dist_eq]
      exact (sub_le_sub_left (mem_Iic.mp hy) x).trans (le_abs_self _)
    have h' := (thick_iff nonempty_Iic he.le x).mp hx
    exact mem_Iic.mpr (by linarith)
  · intro hx
    rcases le_or_gt x t with h | h
    · exact self_subset_cthickening (Iic t) h
    · apply mem_cthickening_of_dist_le x t ε (Iic t) self_mem_Iic
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h)]
      linarith [mem_Iic.mp hx]

private theorem mass_Iic {t : ℝ} (hl : -Real.sqrt 3 ≤ t) (hr : t ≤ (Real.sqrt 3)) :
    uniform.real (Iic t) = (1 / (2 * Real.sqrt 3) : ℝ) * (t + (Real.sqrt 3)) := by
  have h : Iic t ∩ (Icc (-Real.sqrt 3) (Real.sqrt 3)) = Icc (-Real.sqrt 3) t := by
    ext x
    exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.trans hr⟩⟩
  rw [mass, h, Real.volume_real_Icc_of_le hl, sub_neg_eq_add]

private theorem boundary_Iic {t : ℝ} (hl : -Real.sqrt 3 ≤ t) (hr : t < (Real.sqrt 3)) :
    outerContent uniform (Iic t) = ENNReal.ofReal (1 / (2 * Real.sqrt 3) : ℝ) := by
  unfold outerContent
  refine (liminf_congr (v := fun _ : ℝ => ENNReal.ofReal (1 / (2 * Real.sqrt 3) : ℝ)) ?_).trans (liminf_const _)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < (Real.sqrt 3) - t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hr))
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε he he'
  change 0 < ε at he
  rw [thick_Iic t he, mass_Iic hl hr.le, mass_Iic (t := t + ε) (by linarith) (by linarith)]
  apply congrArg ENNReal.ofReal
  exact (div_eq_iff he.ne').mpr (by ring)

-- 每个质量 p 均由相应分位点左侧的半直线达到最小外边界测度。
private theorem profile (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    IsLeast {b : ℝ≥0∞ | ∃ A : Set ℝ, MeasurableSet A ∧ uniform.real A = p ∧
      outerContent uniform A = b} (ENNReal.ofReal (1 / (2 * Real.sqrt 3) : ℝ)) := by
  constructor
  · let t := 2 * (Real.sqrt 3) * p - (Real.sqrt 3)
    have hl : -Real.sqrt 3 ≤ t := by
      dsimp [t]
      linarith [mul_pos radius_pos hp]
    have hr : t < (Real.sqrt 3) := by
      dsimp [t]
      linarith [mul_lt_mul_of_pos_left hq radius_pos]
    refine ⟨Iic t, measurableSet_Iic, ?_, boundary_Iic hl hr⟩
    rw [mass_Iic hl hr.le]
    dsimp [t]
    field_simp
    ring
  · rintro b ⟨A, _, hm, rfl⟩
    exact boundary_lower (hm.symm ▸ hp) (hm.symm ▸ hq)

private theorem cheeger_eq : cheeger uniform = (ENNReal.ofReal (Real.sqrt 3))⁻¹ := by
  have hratio : ENNReal.ofReal (1 / (2 * Real.sqrt 3) : ℝ) / ENNReal.ofReal (1 / 2) = (ENNReal.ofReal (Real.sqrt 3))⁻¹ := by
    rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← ENNReal.ofReal_inv_of_pos radius_pos]
    congr 1
    ring
  rw [← hratio, cheeger]
  apply le_antisymm
  · obtain ⟨A, hA, hm, hb⟩ := (profile (1/2) (by norm_num) (by norm_num)).1
    have ha : MeasurableSet A ∧ 0 < uniform.real A ∧ uniform.real A < 1 :=
      ⟨hA, by rw [hm]; norm_num, by rw [hm]; norm_num⟩
    refine iInf_le_of_le A (iInf_le_of_le ha ?_)
    rw [hm, hb, show (1 : ℝ) - 1/2 = 1/2 by norm_num, min_self]
  · refine le_iInf fun A => le_iInf fun hA => ENNReal.div_le_div
      (boundary_lower hA.2.1 hA.2.2) (ENNReal.ofReal_le_ofReal ?_)
    rcases le_total (uniform.real A) (1/2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)

end OMA.S_kannan_lovasz_simonovits_isoperimetric_constant

open OMA.S_kannan_lovasz_simonovits_isoperimetric_constant

theorem OMA.solution : type_of% @OMA.S_kannan_lovasz_simonovits_isoperimetric_constant.main := by
  have hmeas : Measurable density := measurable_const.indicator measurableSet_Icc
  exact ⟨prob, hmeas, density_nonneg, log_concave, integrable_cont continuous_id,
    integrable_cont (continuous_id.pow 2), mean_zero, second_moment, profile, cheeger_eq⟩
