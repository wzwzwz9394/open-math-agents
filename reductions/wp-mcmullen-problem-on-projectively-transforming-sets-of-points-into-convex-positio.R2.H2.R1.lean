import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2

-- Reduction wp-mcmullen-problem-on-projectively-transforming-sets-of-points-into-convex-positio.R2.H2.R1 of step wp-mcmullen-problem-on-projectively-transforming-sets-of-points-into-convex-positio.R2.H2
-- Credit: @para1lel

namespace OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2_H2_R1

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

/-- The three small dimensions admit explicit configurations. -/
def H1 : Prop := ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ¬ McMullenProp d (2 * d + 2)

/-- In the remaining dimensions, find general integer rows whose affine dependencies
obstruct every reorientation. This step only involves integers and finite index sets. -/
def H2 : Prop := ∀ d : ℕ, 5 ≤ d → ∃ x : Fin (2*d+2) → Fin d → ℤ,
  (∀ e : Fin (d+1) → Fin (2*d+2), StrictMono e →
    (Matrix.of fun i => Matrix.vecCons (1 : ℤ) (x (e i))).det ≠ 0) ∧
  ∀ s : Fin (2*d+2) → Bool, ∃ (w : Fin (2*d+2) → ℤ) (i : Fin (2*d+2)),
    (∑ j, w j) = 0 ∧ (∀ t, (∑ j, w j * x j t) = 0) ∧
    (∀ j ≠ i, 0 ≤ if s j then w j else -w j) ∧
    (∃ j ≠ i, 0 < if s j then w j else -w j)

/-- A homogeneous minor and signed affine dependence certificate obstructs every
projective map to convex position, in any dimension and for any number of points. -/
def H3 : Prop := ∀ (d n : ℕ) (x : Fin n → Fin d → ℤ),
  (∀ e : Fin (d+1) → Fin n, StrictMono e →
    (Matrix.of fun i => Matrix.vecCons (1 : ℤ) (x (e i))).det ≠ 0) →
  (∀ s : Fin n → Bool, ∃ (w : Fin n → ℤ) (i : Fin n),
    (∑ j, w j) = 0 ∧ (∀ t, (∑ j, w j * x j t) = 0) ∧
    (∀ j ≠ i, 0 ≤ if s j then w j else -w j) ∧
    (∃ j ≠ i, 0 < if s j then w j else -w j)) → ¬ McMullenProp d n

theorem main : H1 → H2 → H3 → OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2.H2 := by
  intro small configs sound d hd
  by_cases h : d ≤ 4
  · exact small d hd h
  · obtain ⟨x, hm, hw⟩ := configs d (by omega)
    exact sound d _ x hm hw

end OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2_H2_R1
