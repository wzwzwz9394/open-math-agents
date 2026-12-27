import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1

/-!
Split Erdos470 H4.R1.H1.R1.H1 (nine-prime case, v3=1, v5=1) by the third prime r
and its valuation at 13 so every leaf has <= 14 groups and passes comfortably
inside the 30-minute CI limit.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1_H1_R1

private abbrev Q (n r s : ℕ) (tail : List ℕ) : Prop :=
  n.factorization 3 = 1 → n.factorization 5 = 1 →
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

def H1 : Prop := ∀ n r s tail, r < 13 → Q n r s tail
def H2 : Prop := ∀ n r s tail, r = 13 → n.factorization 13 = 1 → Q n r s tail
def H3 : Prop := ∀ n r s tail, r = 13 → n.factorization 13 = 2 → Q n r s tail
def H4 : Prop := ∀ n r s tail, (r = 13 → 3 ≤ n.factorization 13) → 13 ≤ r → Q n r s tail

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n r s tail he3 he5 hn ho ha hprim hc hsort e he1 he25 hr hr7 hr72 hr71
  by_cases hlt : r < 13
  · exact h1 n r s tail hlt he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
  · have hge : 13 ≤ r := by omega
    by_cases h13 : r = 13
    · have hn0 : n ≠ 0 := ho.pos.ne'
      have h13m : 13 ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort, h13]; simp)
      have h13p : 1 ≤ n.factorization 13 := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp (Nat.dvd_of_mem_primeFactors h13m)
      by_cases e1 : n.factorization 13 = 1
      · exact h2 n r s tail h13 e1 he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
      · by_cases e2 : n.factorization 13 = 2
        · exact h3 n r s tail h13 e2 he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
        · exact h4 n r s tail (fun _ => by omega) hge he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71
    · exact h4 n r s tail (fun h => absurd h h13) hge he3 he5 hn ho ha hprim hc hsort he1 he25 hr hr7 hr72 hr71

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1_H1_R1_H1_R1
