import OMAReductions.R_oeis_a066435_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a066435_R1_H1_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n e o : ℕ, n ≤ 300 → (n=3 ∨ n=21) → 3000<e → 3000<o → 2∣e → o%2=1 →
    e%3=1 → 3/2 < (sigma 1 o : ℚ)/(o : ℚ) → 3≤o.primeFactors.card →
    (∀ a : ℕ, e≠2^a) → (sigma 1 e)%2=0 → (sigma 1 o)%2=0 →
    ((∃ p ∈ e.primeFactors, p%3=1 ∧ e.factorization p%2=1) ∨
      (∃ p ∈ o.primeFactors, p%3=1 ∧ o.factorization p%2=1)) →
    ¬ ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
       (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n))

def H2 : Prop :=
  ∀ n e o : ℕ, 300 < n → (n=3 ∨ n=21) → 3000<e → 3000<o → 2∣e → o%2=1 →
    e%3=1 → 3/2 < (sigma 1 o : ℚ)/(o : ℚ) → 3≤o.primeFactors.card →
    (∀ a : ℕ, e≠2^a) → (sigma 1 e)%2=0 → (sigma 1 o)%2=0 →
    ((∃ p ∈ e.primeFactors, p%3=1 ∧ e.factorization p%2=1) ∨
      (∃ p ∈ o.primeFactors, p%3=1 ∧ o.factorization p%2=1)) →
    ¬ ((e=o+n ∧ sigma 1 e=sigma 1 o+sigma 1 n) ∨
       (o=e+n ∧ sigma 1 o=sigma 1 e+sigma 1 n))

theorem main : H1 → H2 → OMA.R_oeis_a066435_R1_H1_R1.H1 := by
  intro h1 h2 n e o
  by_cases h : n ≤ 300
  · exact h1 n e o h
  · exact h2 n e o (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066435_R1_H1_R1_H1_R1
