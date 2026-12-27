import OMAReductions.R_oeis_a208494_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a208494_R1_H2_R1

open OMA.S_oeis_a208494

def H1 : Prop :=
  ∀ n p r : ℕ, n ≤ 300 → 13 ≤ n → p.Prime → n ≤ p → 2 ≤ r → 2 * r < n →
    2 * (p * r) < n ^ 2 →
    (∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧
      (i + 1).ascFactorial (j - i) ≡ 1 [MOD p * (r / r.gcd i.factorial)]) ∨
    ∃ q : ℕ, q.Prime ∧ n + 3 ≤ q ∧ q < p * r ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
        ¬ ((i + 1).ascFactorial (j - i) ≡ 1 [MOD q])

def H2 : Prop :=
  ∀ n p r : ℕ, 300 < n → 13 ≤ n → p.Prime → n ≤ p → 2 ≤ r → 2 * r < n →
    2 * (p * r) < n ^ 2 →
    (∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧
      (i + 1).ascFactorial (j - i) ≡ 1 [MOD p * (r / r.gcd i.factorial)]) ∨
    ∃ q : ℕ, q.Prime ∧ n + 3 ≤ q ∧ q < p * r ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
        ¬ ((i + 1).ascFactorial (j - i) ≡ 1 [MOD q])

theorem main : H1 → H2 → OMA.R_oeis_a208494_R1.H2 := by
  intro h1 h2 n p r
  by_cases h : n ≤ 300
  · exact h1 n p r h
  · exact h2 n p r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a208494_R1_H2_R1
