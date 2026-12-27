import OMAReductions.R_oeis_a401737_R1_H2_R1

/-!
Split H1 at T 0 0 = 300.
-/

namespace OMA.R_oeis_a401737_R1_H2_R1_H1_R1

open OMA.S_oeis_a401737 OMA.R_oeis_a401737_R1
open Finset
open OMA.S_oeis_a401737
open OMA.S_oeis_a401737
open OMA.S_oeis_a401737
open OMA.S_oeis_a401737
open OMA.S_oeis_a401737

def H1 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, T 0 0 ≤ 300 → Good T →
    ¬ ∃ K a b c : ℕ,
      (∀ n : ℕ, 110 ≤ n → (n % 32 = 29 ∨ n % 32 = 30) → T n n ≤ K) ∧
      1087 ≤ a ∧ (a % 512 = 125 ∨ a % 512 = 253) ∧ 0 < b ∧ 512 ∣ b ∧ 8 ≤ c ∧ c ≤ K ∧
      c ^ 3 ≤ 64 * ((a + 1) * (a + 1)) ∧
      (∀ j : ℕ, T (a + b * j) (a + b * j) = c) ∧
      (∀ i j : ℕ, T i i = c → T i (a + b * j) = c → a + b * j < ((c + 2) ^ i) ^ (i + 1)) ∧
      (∀ L : ℕ, ∃ u v : ℕ, L < T (a + b * u) (a + b * v))

def H2 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, 300 < T 0 0 → Good T →
    ¬ ∃ K a b c : ℕ,
      (∀ n : ℕ, 110 ≤ n → (n % 32 = 29 ∨ n % 32 = 30) → T n n ≤ K) ∧
      1087 ≤ a ∧ (a % 512 = 125 ∨ a % 512 = 253) ∧ 0 < b ∧ 512 ∣ b ∧ 8 ≤ c ∧ c ≤ K ∧
      c ^ 3 ≤ 64 * ((a + 1) * (a + 1)) ∧
      (∀ j : ℕ, T (a + b * j) (a + b * j) = c) ∧
      (∀ i j : ℕ, T i i = c → T i (a + b * j) = c → a + b * j < ((c + 2) ^ i) ^ (i + 1)) ∧
      (∀ L : ℕ, ∃ u v : ℕ, L < T (a + b * u) (a + b * v))

theorem main : H1 → H2 → OMA.R_oeis_a401737_R1_H2_R1.H1 := by
  intro h1 h2 T
  by_cases h : T 0 0 ≤ 300
  · exact h1 T h
  · exact h2 T (Nat.lt_of_not_ge h)

end OMA.R_oeis_a401737_R1_H2_R1_H1_R1
