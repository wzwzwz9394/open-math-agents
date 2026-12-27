import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1

/-!
Split H2 at L = 300.
-/

namespace OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1_H2_R1

open Finset AddChar ZMod
open scoped BigOperators ComplexConjugate

def H1 : Prop :=
  ∀ (L : ℕ), L ≤ 300 → ∀ [NeZero L], L%2=1 → (∀ p : ℕ, p.Prime → p ∣ L → p*p ∣ L) →
    ∀ (χ : AddChar (ZMod L) ℂ), (∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ))) →
    ∀ (A : Finset (ZMod L)) (ℬ : Finset (Finset (ZMod L))), 5 ≤ A.card →
      (∀ B ∈ ℬ, 5 ≤ B.card ∧ ∀ z : ZMod L, ∃! q : A × B, q.1.1+q.2.1=z) →
      ∃ Γ : Finset (ZMod L), 0 ∈ Γ ∧ (∀ B ∈ ℬ, Γ.card = B.card) ∧
        (∀ B ∈ ℬ, ∀ g ∈ Γ, ∀ j ∈ Γ, g ≠ j → ∑ b ∈ B, χ ((g-j)*b)=0)

def H2 : Prop :=
  ∀ (L : ℕ), 300 < L → ∀ [NeZero L], L%2=1 → (∀ p : ℕ, p.Prime → p ∣ L → p*p ∣ L) →
    ∀ (χ : AddChar (ZMod L) ℂ), (∀ z : ℤ, χ (z : ZMod L) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (L : ℂ))) →
    ∀ (A : Finset (ZMod L)) (ℬ : Finset (Finset (ZMod L))), 5 ≤ A.card →
      (∀ B ∈ ℬ, 5 ≤ B.card ∧ ∀ z : ZMod L, ∃! q : A × B, q.1.1+q.2.1=z) →
      ∃ Γ : Finset (ZMod L), 0 ∈ Γ ∧ (∀ B ∈ ℬ, Γ.card = B.card) ∧
        (∀ B ∈ ℬ, ∀ g ∈ Γ, ∀ j ∈ Γ, g ≠ j → ∑ b ∈ B, χ ((g-j)*b)=0)

theorem main : H1 → H2 → OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 L
  by_cases h : L ≤ 300
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1_H2_R1
