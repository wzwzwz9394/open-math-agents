import OMAReductions.R_Erdos158_erdos_158_R1_H2_R1

/-!
Split H2 on 0 ∈ A.
-/

namespace OMA.R_Erdos158_erdos_158_R1_H2_R1_H2_R1

open Filter Real
open scoped Classical
open Finset
open scoped Classical
open Finset
open Finset
open Filter Real
open scoped Classical
open Filter Real
open scoped Classical
open Finset Filter Real
open scoped Classical
open Filter Real Erdos158ColorCollisionSupport.E158
open scoped Classical

def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → A.Infinite → Erdos158.B2 2 A → ¬ IsSidon A →
    (∃ d : ℕ, 0 < d ∧ {a | a ∈ A ∧ a+d ∈ A}.Infinite) →
    (∀ r q : ℕ, 0 < r → ∃ L > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ χ : ℕ → ℕ,
      (∀ x, χ x < r) → N ≤ L*((fun (A : Set ℕ) (χ : ℕ → ℕ) (q N : ℕ) => (show Finset ℕ from by classical exact (Finset.range (2*N)).filter (fun s => ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a < b ∧ b < c ∧ c < d ∧ d < N ∧ a+d = s ∧ b+c = s ∧ χ a = χ b ∧ χ a = χ c ∧ χ a = χ d ∧ q*(b-a) ≤ N))) A χ q N).card) →
    liminf (fun N : ℕ => (A ∩ Set.Iio N).ncard * (N : ℝ)^(-1/2 : ℝ)) atTop = 0

def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → A.Infinite → Erdos158.B2 2 A → ¬ IsSidon A →
    (∃ d : ℕ, 0 < d ∧ {a | a ∈ A ∧ a+d ∈ A}.Infinite) →
    (∀ r q : ℕ, 0 < r → ∃ L > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ χ : ℕ → ℕ,
      (∀ x, χ x < r) → N ≤ L*((fun (A : Set ℕ) (χ : ℕ → ℕ) (q N : ℕ) => (show Finset ℕ from by classical exact (Finset.range (2*N)).filter (fun s => ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a < b ∧ b < c ∧ c < d ∧ d < N ∧ a+d = s ∧ b+c = s ∧ χ a = χ b ∧ χ a = χ c ∧ χ a = χ d ∧ q*(b-a) ≤ N))) A χ q N).card) →
    liminf (fun N : ℕ => (A ∩ Set.Iio N).ncard * (N : ℝ)^(-1/2 : ℝ)) atTop = 0

theorem main : H1 → H2 → OMA.R_Erdos158_erdos_158_R1_H2_R1.H2 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A h

end OMA.R_Erdos158_erdos_158_R1_H2_R1_H2_R1
