import OMAReductions.R_arxiv_2410_19186_R1_H2_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_arxiv_2410_19186_R1_H2_R1_H2_R1_H1_R1

open Polynomial
open Polynomial
open Polynomial
open RFCommon
open Polynomial
open Polynomial
open RFCommon RFComp
open Polynomial

def H1 : Prop :=
  ∀ a b c : ℕ, a ≤ 300 → 2 ≤ b →
    (∑ j ∈ Finset.range ((a + b + c) / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ Finset.range (a + b + c - 2 * j + 1),
          (Nat.choose b (a + b + c - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0 →
    (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 0)

def H2 : Prop :=
  ∀ a b c : ℕ, 300 < a → 2 ≤ b →
    (∑ j ∈ Finset.range ((a + b + c) / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ Finset.range (a + b + c - 2 * j + 1),
          (Nat.choose b (a + b + c - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0 →
    (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 0)

theorem main : H1 → H2 → OMA.R_arxiv_2410_19186_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b c
  by_cases h : a ≤ 300
  · exact h1 a b c h
  · exact h2 a b c (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2410_19186_R1_H2_R1_H2_R1_H1_R1
