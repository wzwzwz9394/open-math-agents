import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H3_R1

open Nat

def H1 : Prop :=
  ∀ n q k m : ℕ, n ≤ 300 → Odd n → Perfect n → (¬ 3 ∣ n ∨ 9 ∣ n) → q.Prime → q % 4 = 1 →
    k % 4 = 1 → ¬ q ∣ m → n = q ^ k * m ^ 2 →
      101 ≤ k + 2 * m.primeFactorsList.length

def H2 : Prop :=
  ∀ n q k m : ℕ, 300 < n → Odd n → Perfect n → (¬ 3 ∣ n ∨ 9 ∣ n) → q.Prime → q % 4 = 1 →
    k % 4 = 1 → ¬ q ∣ m → n = q ^ k * m ^ 2 →
      101 ≤ k + 2 * m.primeFactorsList.length

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1.H3 := by
  intro h1 h2 n q k m
  by_cases h : n ≤ 300
  · exact h1 n q k m h
  · exact h2 n q k m (Nat.lt_of_not_ge h)

end OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H3_R1
