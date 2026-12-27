import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1

/-!
Split Erdos470 H3.R1.H1.R1.H2.R1.H1 (v3=1, v5=1, r<43) by (r=7, v7=1) and
the fourth prime factor so every leaf has <= 19 T-groups and finishes well
within the 30-minute CI limit.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

private abbrev Q (n r : ℕ) (ps : List ℕ) : Prop :=
  n.factorization 3 = 1 → n.factorization 5 = 1 →
  n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 5 :: r :: ps → r < 43 →
    n.factorization 3 ≤ 28 → n.factorization 5 ≤ 19 →
    r ≤ (match min (n.factorization 3) 5, min (n.factorization 5) 3 with
      | 1, 1 => 17 | 1, 2 => 19 | 1, _ => 23
      | 2, 1 => 31 | 2, 2 => 43 | 2, _ => 47
      | 3, 1 => 41 | 3, 2 => 59 | 3, _ => 67
      | 4, 1 => 43 | 4, 2 => 67 | 4, _ => 73
      | _, 1 => 43 | _, 2 => 71 | _, _ => 79) →
    (7 ∣ n → n.factorization 3 ≤ 2 ∧
      (2 ≤ n.factorization 3 → n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧
        ∀ p ∈ n.primeFactors, 7 < p → 104 < p)) →
    (7 ∣ n → 11 ∣ n → ∀ p ∈ n.primeFactors, 11 < p → 384 < p) →
    n.Pseudoperfect

def H1 : Prop := ∀ n r ps, r = 7 → n.factorization 7 = 1 → (∃ p ∈ ps, p < 17) → Q n r ps
def H2 : Prop := ∀ n r ps, r = 7 → n.factorization 7 = 1 → (∀ p ∈ ps, 17 ≤ p) → (∃ p ∈ ps, p < 19) → Q n r ps
def H3 : Prop := ∀ n r ps, r = 7 → n.factorization 7 = 1 → (∀ p ∈ ps, 19 ≤ p) → Q n r ps
def H4 : Prop := ∀ n r ps, ¬ (r = 7 ∧ n.factorization 7 = 1) → Q n r ps

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n r ps he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
  by_cases h71 : r = 7 ∧ n.factorization 7 = 1
  · by_cases c1 : ∃ p ∈ ps, p < 17
    · exact h1 n r ps h71.1 h71.2 c1 he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
    · push Not at c1
      by_cases c2 : ∃ p ∈ ps, p < 19
      · exact h2 n r ps h71.1 h71.2 c1 c2 he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
      · push Not at c2
        exact h3 n r ps h71.1 h71.2 c2 he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
  · exact h4 n r ps h71 he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
