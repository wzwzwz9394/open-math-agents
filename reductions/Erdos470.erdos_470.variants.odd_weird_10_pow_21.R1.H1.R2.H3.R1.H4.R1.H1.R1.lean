import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1

/-!
Split Erdos470 H4.R1.H1 (nine-prime case, q = 5) by the valuations of 3 and 5
so every leaf has <= 42 groups and passes comfortably inside the 30-minute CI limit.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1

private abbrev Q (n : ℕ) (r s : ℕ) (tail : List ℕ) : Prop :=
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

def H1 : Prop := ∀ n r s tail, n.factorization 3 = 1 → n.factorization 5 = 1 → Q n r s tail
def H2 : Prop := ∀ n r s tail, n.factorization 3 = 1 → n.factorization 5 = 2 → Q n r s tail
def H3 : Prop := ∀ n r s tail, n.factorization 3 = 1 → 3 ≤ n.factorization 5 → Q n r s tail
def H4 : Prop := ∀ n r s tail, 2 ≤ n.factorization 3 → Q n r s tail

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 n hn ho ha hprim hc r s tail hsort e he1 he25 hr hr7 hr72 hr71
  have hn0 : n ≠ 0 := ho.pos.ne'
  have h5m : 5 ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; simp)
  have h5p : 1 ≤ n.factorization 5 := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp (Nat.dvd_of_mem_primeFactors h5m)
  by_cases hA : n.factorization 3 = 1
  · by_cases hB : n.factorization 5 = 1
    · exact h1 n r s tail hA hB hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
    · by_cases hC : n.factorization 5 = 2
      · exact h2 n r s tail hA hC hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
      · exact h3 n r s tail hA (by omega) hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
  · exact h4 n r s tail (by omega) hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1
