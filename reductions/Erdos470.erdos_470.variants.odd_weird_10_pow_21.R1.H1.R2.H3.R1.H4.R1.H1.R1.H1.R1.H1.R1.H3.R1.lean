import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1

private abbrev Q (n r s : ℕ) (tail : List ℕ) : Prop :=
  (∀ t ∈ tail, 1333 ≤ t) →
  (r = 7 ∧ n.factorization 7 = 1 ∧ s = 11 ∧ n.factorization 11 = 1) →
  r < 13 → n.factorization 3 = 1 → n.factorization 5 = 1 →
  n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 9 →
    n.primeFactors.sort = 3 :: 5 :: r :: s :: tail →
    let e := n.factorization 3
    1 ≤ e → e ≤ 25 →
    r ≤ (if e = 1 then 29 else if e = 2 then 53 else if e = 3 then 73 else 97) →
    (r = 7 → e ≤ 2) →
    (r = 7 → e = 2 →
      n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧ 107 ≤ s ∧ s ≤ 613) →
    (r = 7 → e = 1 → n.factorization 5 = 1 → n.factorization 7 = 1 → s ≤ 53) →
    n.Pseudoperfect

def H1 : Prop := ∀ n r s tail, (∃ t ∈ tail, t < 1369) → Q n r s tail
def H2 : Prop := ∀ n r s tail, (∀ t ∈ tail, 1369 ≤ t) → (∃ t ∈ tail, t < 1441) → Q n r s tail
def H3 : Prop := ∀ n r s tail, (∀ t ∈ tail, 1441 ≤ t) → (∃ t ∈ tail, t < 1513) → Q n r s tail
def H4 : Prop := ∀ n r s tail, (∀ t ∈ tail, 1513 ≤ t) → Q n r s tail

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n r s tail hcnd htlo hr13 he3 he5 hn ho ha hprim hc hsort e he1 he25 hr hr7 hr72 hr71
  by_cases c1 : ∃ t ∈ tail, t < 1369
  · exact h1 n r s tail c1 htlo hcnd hr13 he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
  · push Not at c1
    by_cases c2 : ∃ t ∈ tail, t < 1441
    · exact h2 n r s tail c1 c2 htlo hcnd hr13 he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
    · push Not at c2
      by_cases c3 : ∃ t ∈ tail, t < 1513
      · exact h3 n r s tail c2 c3 htlo hcnd hr13 he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
      · push Not at c3
        exact h4 n r s tail c3 htlo hcnd hr13 he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
