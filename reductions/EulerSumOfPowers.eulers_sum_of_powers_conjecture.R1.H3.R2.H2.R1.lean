import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R2_H2_R1

open Finset
open Finset EulerPowerLocal

def H1 : Prop :=
  ∀ n k b : ℕ, n ≤ 300 → 3 ≤ n → n < k → 6 ≤ k → Even k → 2^(padicValNat 2 k+2) ≤ n →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    1 ≤ (univ.filter (fun i => Odd (a i))).card →
    (univ.filter (fun i => Odd (a i))).card % 2^(padicValNat 2 k+2) =
      (if Odd b then 1 else 0) →
    ∑ i, (a i)^k ≠ b^k

def H2 : Prop :=
  ∀ n k b : ℕ, 300 < n → 3 ≤ n → n < k → 6 ≤ k → Even k → 2^(padicValNat 2 k+2) ≤ n →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) → univ.gcd a = 1 →
    1 ≤ (univ.filter (fun i => Odd (a i))).card →
    (univ.filter (fun i => Odd (a i))).card % 2^(padicValNat 2 k+2) =
      (if Odd b then 1 else 0) →
    ∑ i, (a i)^k ≠ b^k

theorem main : H1 → H2 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R2.H2 := by
  intro h1 h2 n k b
  by_cases h : n ≤ 300
  · exact h1 n k b h
  · exact h2 n k b (Nat.lt_of_not_ge h)

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R2_H2_R1
