import OMAStatements.S_mo_160113

open MeasureTheory OMA.S_mo_160113

theorem OMA.solution : type_of% @OMA.S_mo_160113.main := by
  intro n m b μ hμ
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let f := fun (v : E) (x : Sphere n) => |@inner ℝ _ _ x.val v|
  have hc (v : E) : Continuous (f v) :=
    (continuous_subtype_val.inner (continuous_const (y := v))).abs
  have hi (v : E) : Integrable (f v) μ := by
    refine (integrable_const ‖v‖).mono' (hc v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hx : ‖x.val‖ = 1 := by simpa [Metric.mem_sphere] using x.property
    simpa [f, Real.norm_eq_abs, hx] using abs_real_inner_le_norm x.val v
  have hz (v : E) : cosineTransform μ v = 0 ↔
      ∀ x ∈ μ.support, @inner ℝ _ _ x.val v = 0 := by
    change (∫ x, f v x ∂μ) = 0 ↔ _
    rw [integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) (hi v)]
    constructor
    · intro h x hx
      have hs : IsClosed {y | f v y = 0} := isClosed_eq (hc v) continuous_const
      exact abs_eq_zero.mp (Measure.support_subset_of_isClosed hs h hx)
    · intro h
      filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
      exact abs_eq_zero.mpr (h x hx)
  refine ⟨fun v => integral_nonneg (fun x => abs_nonneg _), ?_, ?_, ?_⟩
  · intro c v
    unfold cosineTransform
    simp_rw [real_inner_smul_right, abs_mul, integral_const_mul]
  · intro v w
    change (∫ x, f (v + w) x ∂μ) ≤ (∫ x, f v x ∂μ) + ∫ x, f w x ∂μ
    rw [← integral_add (hi v) (hi w)]
    apply integral_mono (hi _) ((hi v).add (hi w))
    intro x
    simp only [f, Pi.add_apply, inner_add_right]
    exact abs_add_le _ _
  · constructor
    · intro h v hv
      by_contra! hzero
      exact hv (h v ((hz v).mpr hzero))
    · intro h v hv
      by_contra hn
      obtain ⟨x, hx, hne⟩ := h v hn
      exact hne ((hz v).mp hv x hx)
