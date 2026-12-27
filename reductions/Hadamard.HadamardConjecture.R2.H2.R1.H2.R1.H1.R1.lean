import OMAReductions.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H1_R1

open Matrix Polynomial
open scoped BigOperators Matrix

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [NeZero p], p.Prime → 23 ≤ p → p % 4 = 3 →
    ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ p = q ^ 2 + q + 1) →
    p % 8 = 3 →
    ∃ (a b c d : ZMod p → ℝ),
      (∀ x : ZMod p, a x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, c x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod p,
        ∑ t : ZMod p, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) =
          if k = 0 then (4 * (p : ℝ)) else 0

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [NeZero p], p.Prime → 23 ≤ p → p % 4 = 3 →
    ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ p = q ^ 2 + q + 1) →
    p % 8 = 3 →
    ∃ (a b c d : ZMod p → ℝ),
      (∀ x : ZMod p, a x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, c x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x : ZMod p, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod p,
        ∑ t : ZMod p, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) =
          if k = 0 then (4 * (p : ℝ)) else 0

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H1_R1
