import OMAReductions.R_wp_agrawal_s_conjecture_R2_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_wp_agrawal_s_conjecture_R2_H1_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ p q k : ℕ, p ≤ 300 → p.Prime → q.Prime → 0 < k → p.Coprime q → 5 ≤ q →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

def H2 : Prop :=
  ∀ p q k : ℕ, 300 < p → p.Prime → q.Prime → 0 < k → p.Coprime q → 5 ≤ q →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 p q k
  by_cases h : p ≤ 300
  · exact h1 p q k h
  · exact h2 p q k (Nat.lt_of_not_ge h)

end OMA.R_wp_agrawal_s_conjecture_R2_H1_R1_H1_R1
