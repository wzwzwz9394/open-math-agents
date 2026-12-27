import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Split Erdos470 H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1 (s < 13, 7 groups, timed out at
30m in #382478) by (s=11, v11=1) and fifth prime t at 1201/1249 so every leaf
checks only 1-4 trimmed blocks and finishes in ~4-6 minutes.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

private abbrev Q (n r : ℕ) (ps : List ℕ) : Prop :=
  (∃ s ∈ ps, s < 13) →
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

private abbrev Cond (n : ℕ) (ps : List ℕ) : Prop := 11 ∈ ps ∧ n.factorization 11 = 1

def H1 : Prop := ∀ n r ps, Cond n ps → (∃ t ∈ ps, 11 < t ∧ t < 1201) → Q n r ps
def H2 : Prop := ∀ n r ps, Cond n ps → (∀ t ∈ ps, 11 < t → 1201 ≤ t) → (∃ t ∈ ps, 11 < t ∧ t < 1249) → Q n r ps
def H3 : Prop := ∀ n r ps, Cond n ps → (∀ t ∈ ps, 11 < t → 1249 ≤ t) → Q n r ps
def H4 : Prop := ∀ n r ps, ¬ Cond n ps → Q n r ps

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n r ps hs13 hr7 hv7 hs he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
  by_cases hcnd : Cond n ps
  · by_cases c1 : ∃ t ∈ ps, 11 < t ∧ t < 1201
    · exact h1 n r ps hcnd c1 hs13 hr7 hv7 hs he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
    · push Not at c1
      by_cases c2 : ∃ t ∈ ps, 11 < t ∧ t < 1249
      · exact h2 n r ps hcnd c1 c2 hs13 hr7 hv7 hs he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
      · push Not at c2
        exact h3 n r ps hcnd c2 hs13 hr7 hv7 hs he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711
  · exact h4 n r ps hcnd hs13 hr7 hv7 hs he3 he5 hn ho ha hprim hc hsort hr43 h3c h5c hr h7 h711

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
