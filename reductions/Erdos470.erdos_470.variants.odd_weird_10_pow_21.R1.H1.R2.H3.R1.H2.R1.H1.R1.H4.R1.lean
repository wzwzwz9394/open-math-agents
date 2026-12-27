import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1

/-!
Split Erdos470 H2.R1.H1.R1.H4 (2 <= v3(n), 5 | n, 7 not | n) by v3(n), v5(n),
and divisibility by 13 so the heavy (e=4, e5=2, 13 | n) subtree is isolated
from the remaining small cases.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1_H4_R1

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

def H1 : Prop := ∀ n, n.factorization 3 = 2 → Q n
def H2 : Prop := ∀ n, n.factorization 3 = 3 → Q n
def H3 : Prop := ∀ n, n.factorization 3 = 4 → n.factorization 5 = 2 → 13 ∣ n → Q n
def H4 : Prop := ∀ n, ¬ (n.factorization 3 = 2) → ¬ (n.factorization 3 = 3) →
  ¬ (n.factorization 3 = 4 ∧ n.factorization 5 = 2 ∧ 13 ∣ n) → Q n

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n hn ho ha hprim hc he2 h5 hno7 hp h11 hsig
  by_cases hA : n.factorization 3 = 2
  · exact h1 n hA hn ho ha hprim hc he2 h5 hno7 hp h11 hsig
  · by_cases hB : n.factorization 3 = 3
    · exact h2 n hB hn ho ha hprim hc he2 h5 hno7 hp h11 hsig
    · by_cases hC : n.factorization 3 = 4 ∧ n.factorization 5 = 2 ∧ 13 ∣ n
      · exact h3 n hC.1 hC.2.1 hC.2.2 hn ho ha hprim hc he2 h5 hno7 hp h11 hsig
      · exact h4 n hA hB hC hn ho ha hprim hc he2 h5 hno7 hp h11 hsig

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1_H4_R1
