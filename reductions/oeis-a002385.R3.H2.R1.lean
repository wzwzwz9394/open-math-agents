import OMAReductions.R_oeis_a002385_R3

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a002385_R3_H2_R1

open OMA.S_oeis_a002385

def H1 : Prop :=
  ∀ p m g : ℕ, p ≤ 300 → Even m → Even g → 4 ≤ g → (Nat.digits 10 p).length = m + 1 →
    (Nat.digits 10 p.primeCounting).length + g = m + 1 →
    10^g < 40*m → 2*(m+1) < 3*10^(g+1) →
    (∀ k : ℕ, Odd k → 3*10^k ≤ 2*(m+1) → 10*(m+1) ≤ 21*10^k → p < 7*10^m) →
    ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

def H2 : Prop :=
  ∀ p m g : ℕ, 300 < p → Even m → Even g → 4 ≤ g → (Nat.digits 10 p).length = m + 1 →
    (Nat.digits 10 p.primeCounting).length + g = m + 1 →
    10^g < 40*m → 2*(m+1) < 3*10^(g+1) →
    (∀ k : ℕ, Odd k → 3*10^k ≤ 2*(m+1) → 10*(m+1) ≤ 21*10^k → p < 7*10^m) →
    ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

theorem main : H1 → H2 → OMA.R_oeis_a002385_R3.H2 := by
  intro h1 h2 p m g
  by_cases h : p ≤ 300
  · exact h1 p m g h
  · exact h2 p m g (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002385_R3_H2_R1
