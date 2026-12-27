import OMAReductions.R_Green47_green_47_variants_finite_exceptions_R3

/-!
Split H1 on 0 ∈ A.
-/

namespace OMA.R_Green47_green_47_variants_finite_exceptions_R3_H1_R1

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
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
    ∨ ∃ E : Finset ℕ, ∀ᶠ p in Filter.atTop, Nat.Prime p →
        ∃ k α : ZMod p, ∀ a ∈ A, a ∉ E → ∃ x : ZMod p, (a : ZMod p) = k + α * x ^ 2

def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → (∀ᶠ p in Filter.atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
    ∨ ∃ E : Finset ℕ, ∀ᶠ p in Filter.atTop, Nat.Prime p →
        ∃ k α : ZMod p, ∀ a ∈ A, a ∉ E → ∃ x : ZMod p, (a : ZMod p) = k + α * x ^ 2

theorem main : H1 → H2 → OMA.R_Green47_green_47_variants_finite_exceptions_R3.H1 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A h

end OMA.R_Green47_green_47_variants_finite_exceptions_R3_H1_R1
