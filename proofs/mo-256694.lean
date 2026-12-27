import OMAStatements.S_mo_256694
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

-- Use the two disks and the quadratic forms already bound in the statement.
-- Completing the two squares gives the absorption estimate under the integral.
theorem OMA.solution : type_of% @OMA.S_mo_256694.main := by
  intro r u φ f gu gφ hr S₁ S₂ N D hu hφ i₁ i₂ i₄ i₅ i₃ hE
  have hm₁ : MeasurableSet S₁ := measurableSet_lt (by fun_prop) measurable_const
  have hm₂ : MeasurableSet S₂ := measurableSet_lt (by fun_prop) measurable_const
  have hY : -(∫ x in S₂, 2 * φ x * u x * D (gu x) (gφ x)) ≤
      (1 / 2) * (∫ x in S₂, φ x ^ 2 * N (gu x)) +
        2 * (∫ x in S₂, u x ^ 2 * N (gφ x)) := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i₁.const_mul _) (i₄.const_mul _)]
    apply integral_mono i₂.neg ((i₁.const_mul _).add (i₄.const_mul _))
    intro x
    change -(2 * φ x * u x * D (gu x) (gφ x)) ≤
      1 / 2 * (φ x ^ 2 * N (gu x)) + 2 * (u x ^ 2 * N (gφ x))
    unfold D N
    nlinarith [sq_nonneg (φ x * gu x 0 + 2 * u x * gφ x 0),
      sq_nonneg (φ x * gu x 1 + 2 * u x * gφ x 1)]
  have hF : (∫ x in S₂, -(f (u x) * u x * φ x ^ 2)) ≤
      ∫ x in S₂, |f (u x)| * u x * φ x ^ 2 := by
    apply setIntegral_mono_on i₃ i₅ hm₂
    intro x hx
    rw [← neg_mul, ← neg_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_abs _) (hu x hx)) (sq_nonneg _)
  calc
    _ = ∫ x in S₁, φ x ^ 2 * N (gu x) := by
      apply setIntegral_congr_fun hm₁
      intro x hx
      simp [hφ x hx]
    _ ≤ ∫ x in S₂, φ x ^ 2 * N (gu x) := by
      apply setIntegral_mono_set i₁
      · exact Filter.Eventually.of_forall (fun x => by unfold N; positivity)
      · apply Filter.Eventually.of_forall
        intro x hx
        change (x 0)^2 + (x 1)^2 < r^2 at hx
        change (x 0)^2 + (x 1)^2 < (2*r)^2
        nlinarith
    _ ≤ _ := by linarith
