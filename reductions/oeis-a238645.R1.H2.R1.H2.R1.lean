import OMAReductions.R_oeis_a238645_R1_H2_R1

/-!
Split H2 at n = 340.
-/

namespace OMA.R_oeis_a238645_R1_H2_R1_H2_R1

open OMA.S_oeis_a238645

def H1 : Prop :=
  ∀ n : ℕ, 40 < n → n ≤ 340 → Odd n → n ∉ ({43, 51, 63, 81, 115} : Finset ℕ) →
    ∃ p : ℕ, p < 2 * n ∧ p % 4 = 1 ∧ p.Prime ∧ (Q ((p - 1) / 2 * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 340 < n → Odd n → n ∉ ({43, 51, 63, 81, 115} : Finset ℕ) →
    ∃ p : ℕ, p < 2 * n ∧ p % 4 = 1 ∧ p.Prime ∧ (Q ((p - 1) / 2 * n)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a238645_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 340
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a238645_R1_H2_R1_H2_R1
