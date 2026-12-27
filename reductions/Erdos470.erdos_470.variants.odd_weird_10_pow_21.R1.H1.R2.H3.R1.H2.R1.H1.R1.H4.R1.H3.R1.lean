import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1_H4_R1

/-!
Split Erdos470 H2.R1.H1.R1.H4.R1.H3 (e=4, e5=2, 13 | n) by the least prime
factor s of n above 13 so every leaf has <= 76 batches and passes cleanly
within the 30-minute CI limit.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1

open ArithmeticFunction

private abbrev Q (n : ℕ) : Prop :=
  n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 7 → 2 ≤ n.factorization 3 → 5 ∣ n → ¬ 7 ∣ n →
    (∃ p ∈ n.primeFactors \ ({3, 5} : Finset ℕ), 11 ≤ p ∧ p ≤ 67 ∧
      (n.factorization 3 = 2 ∨ n.factorization 5 = 1 → p ≤ 41) ∧
      (n.factorization 3 = 2 → n.factorization 5 = 1 → p ≤ 29)) →
    (11 ∣ n → ¬ 13 ∣ n ∧ ¬ 17 ∣ n ∧ ¬ (27 ∣ n ∧ 25 ∣ n) ∧
      ∀ p ∈ n.primeFactors \ ({3, 5, 11} : Finset ℕ),
        (25 ∣ n → 43 ≤ p) ∧ (27 ∣ n → 37 ≤ p)) →
    (∀ p ∈ n.primeFactors, ∃ k > 0,
      sigma 1 n - 2 * n + k * p = sigma 1 (ordCompl[p] n)) →
    n.Pseudoperfect

def H1 : Prop := ∀ n, n.factorization 3 = 4 → n.factorization 5 = 2 → 13 ∣ n → (∃ p ∈ n.primeFactors, 13 < p ∧ p < 451) → Q n
def H2 : Prop := ∀ n, n.factorization 3 = 4 → n.factorization 5 = 2 → 13 ∣ n → (∀ p ∈ n.primeFactors, 13 < p → 451 ≤ p) → (∃ p ∈ n.primeFactors, 13 < p ∧ p < 515) → Q n
def H3 : Prop := ∀ n, n.factorization 3 = 4 → n.factorization 5 = 2 → 13 ∣ n → (∀ p ∈ n.primeFactors, 13 < p → 515 ≤ p) → (∃ p ∈ n.primeFactors, 13 < p ∧ p < 643) → Q n
def H4 : Prop := ∀ n, n.factorization 3 = 4 → n.factorization 5 = 2 → 13 ∣ n → (∀ p ∈ n.primeFactors, 13 < p → 643 ≤ p) → Q n

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n he4 he5 h13 hn ho ha hprim hc he2 h5 hno7 hp h11 hsig
  by_cases c1 : ∃ p ∈ n.primeFactors, 13 < p ∧ p < 451
  · exact h1 n he4 he5 h13 c1 hn ho ha hprim hc he2 h5 hno7 hp h11 hsig
  · push Not at c1
    have g1 : ∀ p ∈ n.primeFactors, 13 < p → 451 ≤ p := c1
    by_cases c2 : ∃ p ∈ n.primeFactors, 13 < p ∧ p < 515
    · exact h2 n he4 he5 h13 g1 c2 hn ho ha hprim hc he2 h5 hno7 hp h11 hsig
    · push Not at c2
      have g2 : ∀ p ∈ n.primeFactors, 13 < p → 515 ≤ p := c2
      by_cases c3 : ∃ p ∈ n.primeFactors, 13 < p ∧ p < 643
      · exact h3 n he4 he5 h13 g2 c3 hn ho ha hprim hc he2 h5 hno7 hp h11 hsig
      · push Not at c3
        exact h4 n he4 he5 h13 c3 hn ho ha hprim hc he2 h5 hno7 hp h11 hsig

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
