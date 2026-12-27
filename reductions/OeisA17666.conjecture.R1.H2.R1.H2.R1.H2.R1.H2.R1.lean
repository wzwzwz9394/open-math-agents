import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n k p e m : ℕ, n ≤ 300 → 1 < n → Odd n → 3 ≤ k → 7 ≤ n.primeFactors.card →
    k % 4 = 2 → p.Prime → p % 4 = 1 → 5 ≤ e → e % 4 = 1 → p.Coprime m →
    n = p ^ e * m ^ 2 → sigma 1 n ≠ k * n

def H2 : Prop :=
  ∀ n k p e m : ℕ, 300 < n → 1 < n → Odd n → 3 ≤ k → 7 ≤ n.primeFactors.card →
    k % 4 = 2 → p.Prime → p % 4 = 1 → 5 ≤ e → e % 4 = 1 → p.Coprime m →
    n = p ^ e * m ^ 2 → sigma 1 n ≠ k * n

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k p e m
  by_cases h : n ≤ 300
  · exact h1 n k p e m h
  · exact h2 n k p e m (Nat.lt_of_not_ge h)

end OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
