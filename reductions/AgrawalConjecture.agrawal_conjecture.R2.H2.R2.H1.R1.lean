import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ p q k : ℕ, p ≤ 300 → p.Prime → q.Prime → 0 < k → p.Coprime q → q ≠ 2 →
    q ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    q = 3 ∧ k = 1

def H2 : Prop :=
  ∀ p q k : ℕ, 300 < p → p.Prime → q.Prime → 0 < k → p.Coprime q → q ≠ 2 →
    q ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    q = 3 ∧ k = 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2.H1 := by
  intro h1 h2 p q k
  by_cases h : p ≤ 300
  · exact h1 p q k h
  · exact h2 p q k (Nat.lt_of_not_ge h)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H1_R1
