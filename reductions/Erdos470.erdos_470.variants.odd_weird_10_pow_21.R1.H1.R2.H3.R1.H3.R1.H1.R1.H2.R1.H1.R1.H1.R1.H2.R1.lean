import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Split Erdos470 H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2 (s=13, v13=1, t<105, timed out at
30m in #382479) by fifth prime t at 89/97/101 with trimmed block lists so every
leaf checks only 1-2 blocks and finishes cleanly in ~4-8 minutes.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

private abbrev Q (n r : ℕ) (ps : List ℕ) : Prop :=
  (∀ s ∈ ps, 13 ≤ s) → (13 ∈ ps ∧ n.factorization 13 = 1) →
  (∃ t ∈ ps, 13 < t ∧ t < 105) →
  r = 7 → n.factorization 7 = 1 → (∃ p ∈ ps, p < 17) →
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

def H1 : Prop := ∀ n r ps, (∃ t ∈ ps, 13 < t ∧ t < 89) → Q n r ps
def H2 : Prop := ∀ n r ps, (∀ t ∈ ps, 13 < t → 89 ≤ t) → (∃ t ∈ ps, 13 < t ∧ t < 97) → Q n r ps
def H3 : Prop := ∀ n r ps, (∀ t ∈ ps, 13 < t → 97 ≤ t) → (∃ t ∈ ps, 13 < t ∧ t < 101) → Q n r ps
def H4 : Prop := ∀ n r ps, (∀ t ∈ ps, 13 < t → 101 ≤ t) → Q n r ps

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n r ps hs_lo hc13 ht hr7 hv7 hs he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
  by_cases c1 : ∃ t ∈ ps, 13 < t ∧ t < 89
  · exact h1 n r ps c1 hs_lo hc13 ht hr7 hv7 hs he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
  · push Not at c1
    by_cases c2 : ∃ t ∈ ps, 13 < t ∧ t < 97
    · exact h2 n r ps c1 c2 hs_lo hc13 ht hr7 hv7 hs he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
    · push Not at c2
      by_cases c3 : ∃ t ∈ ps, 13 < t ∧ t < 101
      · exact h3 n r ps c2 c3 hs_lo hc13 ht hr7 hv7 hs he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
      · push Not at c3
        exact h4 n r ps c3 hs_lo hc13 ht hr7 hv7 hs he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
