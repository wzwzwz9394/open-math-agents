import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H2_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ n d b : ℕ, n ≤ 300 → 3 ≤ n → 9 ≤ d → Odd d → ¬ d.Prime → n < d →
    (∀ e, e ∣ d → e < d → e ≤ max n 5) →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    (∀ p r : ℕ, p.Prime → 2 < p → r ≤ d → n+1 < p^r → (p^r).totient ∣ d*2 →
      (univ.filter (fun i => (a i)^d % (p^r) = 1)).card + (if p^r ∣ b^d+1 then 1 else 0) =
      (univ.filter (fun i => p^r ∣ (a i)^d+1)).card + (if b^d % (p^r) = 1 then 1 else 0)) →
    ∑ i, (a i)^d ≠ b^d

def H2 : Prop :=
  ∀ n d b : ℕ, 300 < n → 3 ≤ n → 9 ≤ d → Odd d → ¬ d.Prime → n < d →
    (∀ e, e ∣ d → e < d → e ≤ max n 5) →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    (∀ p r : ℕ, p.Prime → 2 < p → r ≤ d → n+1 < p^r → (p^r).totient ∣ d*2 →
      (univ.filter (fun i => (a i)^d % (p^r) = 1)).card + (if p^r ∣ b^d+1 then 1 else 0) =
      (univ.filter (fun i => p^r ∣ (a i)^d+1)).card + (if b^d % (p^r) = 1 then 1 else 0)) →
    ∑ i, (a i)^d ≠ b^d

theorem main : H1 → H2 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H2_R1.H3 := by
  intro h1 h2 n d b
  by_cases h : n ≤ 300
  · exact h1 n d b h
  · exact h2 n d b (Nat.lt_of_not_ge h)

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H2_R1_H3_R1
