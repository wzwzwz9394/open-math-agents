import OMAStatements.S_mo_5137
-- Idea: the bound by the volume comes from integrating the inequality given by the square of p + c; the barrier is a quotient
-- whose derivative and monotonicity are read off directly.
open MeasureTheory OMA.S_mo_5137

theorem OMA.solution : type_of% @OMA.S_mo_5137.main := by
  refine ⟨fun M _ μ _ s g p c a b d e f h i j => ?_, fun c h => ?_⟩
  · have Z {f : M → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ ∫ x, f x ∂μ := integral_nonneg h
    have C := Z fun x => sq_nonneg (p x)
    have D := integral_mono (b.const_mul c) d fun x => mul_le_mul_of_nonneg_right (i x) (h x)
    have E := integral_mono (b.const_mul (-2 * c)) (e.add (integrable_const (c ^ 2)))
      fun x => by simp; nlinarith [sq_nonneg (p x + c)]
    rw [integral_add' e (by fun_prop)] at E
    simp [integral_const_mul, integral_neg] at D E
    refine ⟨fun k => ?_, fun k => ⟨?_, ?_, ?_⟩⟩
    · have := mul_nonneg k (Z h)
      constructor <;> linarith [Z f]
    all_goals linarith [Z f, Z h]
  · have d t (i : 0 ≤ t) : 0 < 1 - 2 / 3 * c * t := by nlinarith
    have n t i : ricciBarrier c t < 0 := div_neg_of_neg_of_pos h (d t i)
    have m : StrictMonoOn (ricciBarrier c) (Set.Ici 0) := fun x a y b l => by
      unfold ricciBarrier
      rw [div_lt_div_iff₀ (d x a) (d y b)]
      nlinarith [mul_pos_of_neg_of_neg h h]
    refine ⟨by simp [ricciBarrier], fun t i => ⟨n t i, ?_⟩, m, fun x a y b l => ?_⟩
    · exact ((hasDerivAt_const t c).div (((hasDerivAt_id t).const_mul (2 / 3 * c)).const_sub 1)
        (d t i).ne').congr_deriv (by simp [ricciBarrier, div_pow]; ring)
    · nlinarith [m a b l, n x a, n y b]
