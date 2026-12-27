import OMAReductions.R_Green47_green_47_variants_finite_exceptions_R3

/-!
Split H2 on 0 ∈ A.
-/

namespace OMA.R_Green47_green_47_variants_finite_exceptions_R3_H2_R1

open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter
open Complex LSeries DirichletCharacter in
open Finset
open Filter Real
open Filter
open Filter
open Classical in
open Filter

def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → (∀ᶠ p in Filter.atTop, Nat.Prime p →
      ∃ k α : ZMod p, ∀ a ∈ A, ∃ x : ZMod p, (a : ZMod p) = k + α * x ^ 2) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
    ∨ ∃ m : ℕ, 0 < m ∧ ∃ b : ℤ, ∃ C : Finset ℕ,
        {a ∈ A | ¬∃ c ∈ C, ∃ y : ℕ, (m : ℤ) * a + b = (c : ℤ) * (y : ℤ) ^ 2}.Finite

def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → (∀ᶠ p in Filter.atTop, Nat.Prime p →
      ∃ k α : ZMod p, ∀ a ∈ A, ∃ x : ZMod p, (a : ZMod p) = k + α * x ^ 2) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
    ∨ ∃ m : ℕ, 0 < m ∧ ∃ b : ℤ, ∃ C : Finset ℕ,
        {a ∈ A | ¬∃ c ∈ C, ∃ y : ℕ, (m : ℤ) * a + b = (c : ℤ) * (y : ℤ) ^ 2}.Finite

theorem main : H1 → H2 → OMA.R_Green47_green_47_variants_finite_exceptions_R3.H2 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A h

end OMA.R_Green47_green_47_variants_finite_exceptions_R3_H2_R1
