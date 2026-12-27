import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1

/-!
Split Erdos470 H4.R1.H2 (nine-prime case, q = 7) by the valuation of 3 so every
leaf has <= 32 groups and passes comfortably inside the 30-minute CI limit.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H2_R1

private abbrev Q (n : ℕ) (r s : ℕ) (tail : List ℕ) : Prop :=
  n < 10 ^ 21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 9 →
    n.primeFactors.sort = 3 :: 7 :: r :: s :: tail →
    let e := n.factorization 3
    1 ≤ e → e ≤ 23 →
    r ≤ (if e = 1 then 17 else if e = 2 then 29 else if e = 3 then 37 else 41) →
    (e = 1 → (r = 11 ∧ s ≤ 29) ∨ (r = 13 ∧ s ≤ 23) ∨ (r = 17 ∧ s = 19)) →
    (11 ∣ n → 13 ∣ n → e ≤ 3 ∧ (e = 3 → n.factorization 7 = 1)) →
    n.Pseudoperfect

def H1 : Prop := ∀ n r s tail, n.factorization 3 = 1 → Q n r s tail
def H2 : Prop := ∀ n r s tail, n.factorization 3 = 2 → Q n r s tail
def H3 : Prop := ∀ n r s tail, n.factorization 3 = 3 → Q n r s tail
def H4 : Prop := ∀ n r s tail, 4 ≤ n.factorization 3 → Q n r s tail

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 n hn ho ha hprim hc r s tail hsort e he1 he23 hr he1c h1113
  by_cases hA : n.factorization 3 = 1
  · exact h1 n r s tail hA hn ho ha hprim hc hsort he1 he23 hr he1c h1113
  · by_cases hB : n.factorization 3 = 2
    · exact h2 n r s tail hB hn ho ha hprim hc hsort he1 he23 hr he1c h1113
    · by_cases hC : n.factorization 3 = 3
      · exact h3 n r s tail hC hn ho ha hprim hc hsort he1 he23 hr he1c h1113
      · exact h4 n r s tail (by omega) hn ho ha hprim hc hsort he1 he23 hr he1c h1113

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H2_R1
