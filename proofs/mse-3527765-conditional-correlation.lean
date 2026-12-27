import OMAStatements.S_mse_3527765_conditional_correlation
import Mathlib

/-! The correlation is the cosine of the angle between the centred variables in `L²`. Put `S = X + Y`. Since
`U` is `X`-measurable and has the same covariance as `S` with every `X`-measurable variable, `U` is the
projection of `S`, so `angle U S ≤ angle X S`; likewise `angle V S ≤ angle Y S`. Hence
`angle U V ≤ angle U S + angle S V ≤ angle X S + angle Y S = angle X Y`.
The earlier proof (#346541, by Masquer) uses the same projections with a Gram determinant. -/

open MeasureTheory ProbabilityTheory InnerProductGeometry OMA.S_mse_3527765_conditional_correlation

variable {S} {n : MeasurableSpace S} {μ : Measure S} [IsProbabilityMeasure μ] {X Y : S → ℝ}
  (h : MemLp X 2 μ) (i : MemLp Y 2 μ)

noncomputable def T := (h.sub (memLp_const μ[X])).toLp

theorem c : inner ℝ (T h) (T i) = covariance X Y μ :=
  covariance_comm X Y ▸ integral_congr_ae ((MemLp.coeFn_toLp _).mul (MemLp.coeFn_toLp _))

theorem u : ‖T h‖ = √(variance X μ) := by
  rw [norm_eq_sqrt_real_inner, c, covariance_self h.1.aemeasurable]

theorem p : pearsonCorr X Y μ = (angle (T h) (T i)).cos := by
  rw [pearsonCorr, cos_angle, u, u, c]

theorem v (a : 0 < variance X μ) : ‖T h‖ ≠ 0 := by rw [u]; positivity

theorem k {m} (l : m ≤ n) (o : StronglyMeasurable[m] X) (j : MemLp (X + μ[Y | m]) 2 μ)
    (a : ‖T h‖ ≠ 0) (b : ‖T j‖ ≠ 0) : angle (T j) (T h + T i) ≤ angle (T h) (T h + T i) := by
  have e := i.condExp (m := m) one_le_two
  have q {Z} (r : StronglyMeasurable[m] Z) (s : MemLp Z 2 μ) :
      inner ℝ (T s) (T h + T i) = inner ℝ (T s) (T j) := by
    rw [inner_add_right, c, c, c, covariance_add_right s h e, covariance_eq_sub s i, covariance_eq_sub s e,
      integral_condExp l, ← integral_condExp l, integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left r (s.integrable_mul i) (i.integrable one_le_two))]
  unfold angle
  rw [q o, q (o.add stronglyMeasurable_condExp), real_inner_self_eq_norm_mul_norm, mul_div_mul_left _ _ b,
    ← mul_div_mul_left ‖T j‖ _ a]
  gcongr
  apply real_inner_le_norm

theorem OMA.solution : type_of% @OMA.S_mse_3527765_conditional_correlation.main := by
  intro _ _ μ _ X Y f g h i U V a b d e
  have j : MemLp U 2 μ := h.add (i.condExp one_le_two)
  have l : MemLp V 2 μ := i.add (h.condExp one_le_two)
  have z := k i h g.comap_le (comap_measurable Y).stronglyMeasurable l (v i b) (v l e)
  rw [add_comm (T i), angle_comm] at z
  rw [p h i, p j l]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg ..) (angle_le_pi ..) (((angle_le_angle_add_angle ..).trans
    (add_le_add (k h i f.comap_le (comap_measurable X).stronglyMeasurable j (v h a) (v j d)) z)).trans_eq
    (angle_eq_angle_add_add_angle_add _ (norm_ne_zero_iff.1 (v i b))).symm)
