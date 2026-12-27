import OMAReductions.R_oeis_a034878_R1_H1_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a034878_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a034878

def H1 : Prop :=
  ∀ k d p m : ℕ, k ≤ 300 → 3 ≤ k → 2 ∣ k → 2 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬q.Prime) →
    p.Prime → 19 < p → p ∣ k - 1 → p ≠ k - 1 → p ≤ m →
    p.factorial ^ ((k * (k - 1)).factorization p) ∣ k.descFactorial d →
    (∃ l : List ℕ, k.descFactorial d = m.factorial * (l.map Nat.factorial).prod) →
    IsJordanPolya k

def H2 : Prop :=
  ∀ k d p m : ℕ, 300 < k → 3 ≤ k → 2 ∣ k → 2 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬q.Prime) →
    p.Prime → 19 < p → p ∣ k - 1 → p ≠ k - 1 → p ≤ m →
    p.factorial ^ ((k * (k - 1)).factorization p) ∣ k.descFactorial d →
    (∃ l : List ℕ, k.descFactorial d = m.factorial * (l.map Nat.factorial).prod) →
    IsJordanPolya k

theorem main : H1 → H2 → OMA.R_oeis_a034878_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k d p m
  by_cases h : k ≤ 300
  · exact h1 k d p m h
  · exact h2 k d p m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a034878_R1_H1_R1_H2_R1_H2_R1
