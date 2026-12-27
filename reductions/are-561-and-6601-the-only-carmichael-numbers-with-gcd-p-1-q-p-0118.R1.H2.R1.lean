import OMAReductions.R_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118_R1

-- Reduction are-561-and-6601-the-only-carmichael-numbers-with-gcd-p-1-q-p-0118.R1.H2.R1 of step are-561-and-6601-the-only-carmichael-numbers-with-gcd-p-1-q-p-0118.R1.H2
-- Credit: @qizhihuanying

-- Based on the reduction of @PaulClark4AWC. Separate the two fixed counts
-- for which finite search certificates are available from the unbounded case.
-- This allows the two enumerations to be checked independently.
-- The recursion behind the certificates was discussed by @Harry-Jing.

namespace OMA.R_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118_R1_H2_R1

open OMA.S_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118

def H1 : Prop :=
  ∀ n : ℕ, IsCarmichael n → n.primeFactors.card = 5 →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → Nat.gcd (p - 1) (q - 1) = 2) →
    n = 561 ∨ n = 6601

def H2 : Prop :=
  ∀ n : ℕ, IsCarmichael n → n.primeFactors.card = 6 →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → Nat.gcd (p - 1) (q - 1) = 2) →
    n = 561 ∨ n = 6601

def H3 : Prop :=
  ∀ n : ℕ, IsCarmichael n → 7 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → Nat.gcd (p - 1) (q - 1) = 2) →
    n = 561 ∨ n = 6601

theorem main : H1 → H2 → H3 → OMA.R_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118_R1.H2 := by
  intro h5 h6 h7 n hn hcard hg
  by_cases h : n.primeFactors.card = 5
  · exact h5 n hn h hg
  by_cases h' : n.primeFactors.card = 6
  · exact h6 n hn h' hg
  exact h7 n hn (by omega) hg

end OMA.R_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118_R1_H2_R1
