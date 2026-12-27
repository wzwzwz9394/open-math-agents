import OMAReductions.R_oeis_a401737_R1_H2_R1

/-!
Split H2 at T 0 0 = 300.
-/

namespace OMA.R_oeis_a401737_R1_H2_R1_H2_R1

open OMA.S_oeis_a401737 OMA.R_oeis_a401737_R1
open Finset
open OMA.S_oeis_a401737
open OMA.S_oeis_a401737
open OMA.S_oeis_a401737
open OMA.S_oeis_a401737
open OMA.S_oeis_a401737

def H1 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, T 0 0 ≤ 300 → Good T →
    ¬ ∃ K a b c d : ℕ,
      (∀ n : ℕ, 110 ≤ n → (n % 32 = 29 ∨ n % 32 = 30) → T n n ≤ K) ∧
      1087 ≤ a ∧ (a % 512 = 125 ∨ a % 512 = 253) ∧ 0 < b ∧ 512 ∣ b ∧ 8 ≤ c ∧ c < d ∧ d ≤ K ∧
      (∀ j : ℕ, c ≤ T (a + b * j) (a + b * j)) ∧
      (∀ j v : ℕ, 0 < v → ∃ t : ℕ, T (a + b * (j + v * t)) (a + b * (j + v * t)) = c) ∧
      (∀ j v : ℕ, 0 < v → ∃ t : ℕ, T (a + b * (j + v * t)) (a + b * (j + v * t)) = d) ∧
      (∀ i z j : ℕ, T (a + b * z) (a + b * z) = T i i → T i (a + b * j) = T i i →
        a + b * j < ((T i i + 2) ^ i) ^ (i + 1)) ∧
      (∀ j M : ℕ, c < T (a + b * j) (a + b * j) → ((c + 2) ^ M) ^ (M + 1) ≤ a + b * j →
        ∃ i < a + b * j, M < i ∧ T i i = c ∧ T i (a + b * j) = c ∧
          c ^ 3 ≤ 64 * ((i + 1) * (i + 1)) ∧ a + b * j < ((c + 2) ^ i) ^ (i + 1)) ∧
      (∀ L : ℕ, ∃ u v : ℕ, L < T (a + b * u) (a + b * v))

def H2 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, 300 < T 0 0 → Good T →
    ¬ ∃ K a b c d : ℕ,
      (∀ n : ℕ, 110 ≤ n → (n % 32 = 29 ∨ n % 32 = 30) → T n n ≤ K) ∧
      1087 ≤ a ∧ (a % 512 = 125 ∨ a % 512 = 253) ∧ 0 < b ∧ 512 ∣ b ∧ 8 ≤ c ∧ c < d ∧ d ≤ K ∧
      (∀ j : ℕ, c ≤ T (a + b * j) (a + b * j)) ∧
      (∀ j v : ℕ, 0 < v → ∃ t : ℕ, T (a + b * (j + v * t)) (a + b * (j + v * t)) = c) ∧
      (∀ j v : ℕ, 0 < v → ∃ t : ℕ, T (a + b * (j + v * t)) (a + b * (j + v * t)) = d) ∧
      (∀ i z j : ℕ, T (a + b * z) (a + b * z) = T i i → T i (a + b * j) = T i i →
        a + b * j < ((T i i + 2) ^ i) ^ (i + 1)) ∧
      (∀ j M : ℕ, c < T (a + b * j) (a + b * j) → ((c + 2) ^ M) ^ (M + 1) ≤ a + b * j →
        ∃ i < a + b * j, M < i ∧ T i i = c ∧ T i (a + b * j) = c ∧
          c ^ 3 ≤ 64 * ((i + 1) * (i + 1)) ∧ a + b * j < ((c + 2) ^ i) ^ (i + 1)) ∧
      (∀ L : ℕ, ∃ u v : ℕ, L < T (a + b * u) (a + b * v))

theorem main : H1 → H2 → OMA.R_oeis_a401737_R1_H2_R1.H2 := by
  intro h1 h2 T
  by_cases h : T 0 0 ≤ 300
  · exact h1 T h
  · exact h2 T (Nat.lt_of_not_ge h)

end OMA.R_oeis_a401737_R1_H2_R1_H2_R1
