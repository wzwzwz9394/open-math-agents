import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1

/-!
Split H3 at d = 300.
-/

namespace OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H3_R1

open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → 4 ≤ d → d ≤ 5 →
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
      ¬ (∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
        inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0) →
      ¬ ((∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) ∨
        (∃ i₀ : Fin (d + 1), ∀ j k : Fin (d + 1),
          j ≠ i₀ → k ≠ i₀ → j ≠ k → inner ℝ (v j - v i₀) (v k - v i₀) = 0)) →
      ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
        ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → 4 ≤ d → d ≤ 5 →
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
      ¬ (∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
        inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0) →
      ¬ ((∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) ∨
        (∃ i₀ : Fin (d + 1), ∀ j k : Fin (d + 1),
          j ≠ i₀ → k ≠ i₀ → j ≠ k → inner ℝ (v j - v i₀) (v k - v i₀) = 0)) →
      ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
        ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

theorem main : H1 → H2 → OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1.H3 := by
  intro h1 h2 d
  by_cases h : d ≤ 300
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H3_R1
