import OMAReductions.R_oeis_a179812_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_oeis_a179812_R1_H1_R1

open OMA.S_oeis_a179812

def H1 : Prop :=
  ∀ a b c : ℕ, a ≤ 300 → 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 3 ≤ (10 ^ 4 : ℕ) ^ 3 * (∏ p ∈ (a * b * c).primeFactors, p) ^ 4

def H2 : Prop :=
  ∀ a b c : ℕ, 300 < a → 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 3 ≤ (10 ^ 4 : ℕ) ^ 3 * (∏ p ∈ (a * b * c).primeFactors, p) ^ 4

theorem main : H1 → H2 → OMA.R_oeis_a179812_R1.H1 := by
  intro h1 h2 a b c
  by_cases h : a ≤ 300
  · exact h1 a b c h
  · exact h2 a b c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a179812_R1_H1_R1
