import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R2

/-!
Split H1 at η = 0.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R2_H1_R1

open Finset Filter
open scoped BigOperators

def H1 : Prop :=
  ∀ η : ℝ, η ≤ 0 → 0 < η → ∀ M : ℕ, ∃ K : ℕ, M ≤ K ∧ ∀ᶠ N : ℕ in atTop,
    (∑ j ∈ range K, |∑ n ∈ Icc 1 N, (ArithmeticFunction.liouville n *
      ArithmeticFunction.liouville (n + (j + 1)) : ℝ)|) ≤ η * (K : ℝ) * N

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → 0 < η → ∀ M : ℕ, ∃ K : ℕ, M ≤ K ∧ ∀ᶠ N : ℕ in atTop,
    (∑ j ∈ range K, |∑ n ∈ Icc 1 N, (ArithmeticFunction.liouville n *
      ArithmeticFunction.liouville (n + (j + 1)) : ℝ)|) ≤ η * (K : ℝ) * N

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R2.H1 := by
  intro h1 h2 η
  rcases le_or_gt η 0 with hle | hgt
  · exact h1 η hle
  · exact h2 η hgt

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R2_H1_R1
