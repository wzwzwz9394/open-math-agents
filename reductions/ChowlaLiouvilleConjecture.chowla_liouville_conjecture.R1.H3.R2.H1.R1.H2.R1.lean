import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1_H2_R1

open Filter Topology

def H1 : Prop :=
  ∀ (r : ℕ), r ≤ 300 → ∀ (g : Fin (2 * r + 3) → ℕ), StrictMono g → (∀ i : Fin (2 * r + 3), 0 < g i) →
    ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (m : ℤ) * |∑ n ∈ Finset.Icc 1 (t ^ 2),
        ArithmeticFunction.liouville n *
          ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i)| ≤
        ((t ^ 2 : ℕ) : ℤ)

def H2 : Prop :=
  ∀ (r : ℕ), 300 < r → ∀ (g : Fin (2 * r + 3) → ℕ), StrictMono g → (∀ i : Fin (2 * r + 3), 0 < g i) →
    ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (m : ℤ) * |∑ n ∈ Finset.Icc 1 (t ^ 2),
        ArithmeticFunction.liouville n *
          ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i)| ≤
        ((t ^ 2 : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 r
  by_cases h : r ≤ 300
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1_H2_R1
