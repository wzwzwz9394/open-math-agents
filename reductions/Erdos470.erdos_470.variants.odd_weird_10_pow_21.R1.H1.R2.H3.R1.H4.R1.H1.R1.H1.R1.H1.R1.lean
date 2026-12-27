import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1_H1_R1

/-!
Split Erdos470 H4.R1.H1.R1.H1.R1.H1 (r < 13, 14 groups, timed out at 30m in
#382353) by (r=7, v7=1, s=11, v11=1) and the fifth prime t at 1207/1333 so
every leaf checks <= 6 groups and finishes cleanly inside ~5-8 minutes.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

private abbrev Q (n r s : ℕ) (tail : List ℕ) : Prop :=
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

private abbrev Cond (n r s : ℕ) : Prop :=
  r = 7 ∧ n.factorization 7 = 1 ∧ s = 11 ∧ n.factorization 11 = 1

def H1 : Prop := ∀ n r s tail, Cond n r s → (∃ t ∈ tail, t < 1207) → Q n r s tail
def H2 : Prop := ∀ n r s tail, Cond n r s → (∀ t ∈ tail, 1207 ≤ t) → (∃ t ∈ tail, t < 1333) → Q n r s tail
def H3 : Prop := ∀ n r s tail, Cond n r s → (∀ t ∈ tail, 1333 ≤ t) → Q n r s tail
def H4 : Prop := ∀ n r s tail, ¬ Cond n r s → Q n r s tail

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n r s tail hr13 he3 he5 hn ho ha hprim hc hsort e he1 he25 hr hr7 hr72 hr71
  by_cases hcnd : Cond n r s
  · by_cases c1 : ∃ t ∈ tail, t < 1207
    · exact h1 n r s tail hcnd c1 hr13 he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
    · push Not at c1
      by_cases c2 : ∃ t ∈ tail, t < 1333
      · exact h2 n r s tail hcnd c1 c2 hr13 he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
      · push Not at c2
        exact h3 n r s tail hcnd c2 hr13 he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
  · exact h4 n r s tail hcnd hr13 he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
