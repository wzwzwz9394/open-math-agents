import OMAStatements.S_topp_2_quadratic_kinetic_voronoi

-- Credit: @bigdegenenergy

namespace OMA.R_topp_2_quadratic_kinetic_voronoi_R1

open OMA.S_topp_2_quadratic_kinetic_voronoi (Pt Motion Generic IsChange)

/-- An explicit quadratic bound in the common-translation case with at most one outlier. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Motion n), Generic M →
    (∃ (w : Pt) (E : Finset (Fin n)), E.card ≤ 1 ∧ ∀ i ∉ E, M.v i = w) →
    {t : ℝ | IsChange M t}.encard ≤ ((3 * n ^ 2 : ℕ) : ℕ∞)

/-- The open remainder: no velocity is shared by all but at most one site. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (M : Motion n), Generic M →
    (¬ ∃ (w : Pt) (E : Finset (Fin n)), E.card ≤ 1 ∧ ∀ i ∉ E, M.v i = w) →
    {t : ℝ | IsChange M t}.encard ≤ ((C * n ^ 2 : ℕ) : ℕ∞)

theorem main : H1 → H2 → type_of% @OMA.S_topp_2_quadratic_kinetic_voronoi.main := by
  classical
  intro h₁ h₂
  obtain ⟨C, hC⟩ := h₂
  refine ⟨max 3 C, ?_⟩
  intro n M hM
  by_cases h : ∃ (w : Pt) (E : Finset (Fin n)), E.card ≤ 1 ∧ ∀ i ∉ E, M.v i = w
  · exact (h₁ n M hM h).trans (by
      exact_mod_cast Nat.mul_le_mul_right (n ^ 2) (le_max_left 3 C))
  · exact (hC n M hM h).trans (by
      exact_mod_cast Nat.mul_le_mul_right (n ^ 2) (le_max_right 3 C))

end OMA.R_topp_2_quadratic_kinetic_voronoi_R1
