import OMAReductions.R_mse_3534503_R3_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_mse_3534503_R3_H1_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ p q r a : ℕ, p ≤ 300 → p.Prime → q.Prime → r.Prime → 2 < r → r < q → q < p →
    r ∣ q-1 → ¬r ∣ p-1 → r < a → 1 < Nat.gcd a (p-1) →
    (∑ i ∈ range r, p^i) ≠ q^a

def H2 : Prop :=
  ∀ p q r a : ℕ, 300 < p → p.Prime → q.Prime → r.Prime → 2 < r → r < q → q < p →
    r ∣ q-1 → ¬r ∣ p-1 → r < a → 1 < Nat.gcd a (p-1) →
    (∑ i ∈ range r, p^i) ≠ q^a

theorem main : H1 → H2 → OMA.R_mse_3534503_R3_H1_R1.H1 := by
  intro h1 h2 p q r a
  by_cases h : p ≤ 300
  · exact h1 p q r a h
  · exact h2 p q r a (Nat.lt_of_not_ge h)

end OMA.R_mse_3534503_R3_H1_R1_H1_R1
