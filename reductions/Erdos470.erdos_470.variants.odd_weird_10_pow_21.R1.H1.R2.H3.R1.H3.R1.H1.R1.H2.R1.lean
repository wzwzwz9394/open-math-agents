import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1

/-!
Split Erdos470 H3.R1.H1.R1.H2 (eight-prime case, q = 5, r < 43) by (v3(n), v5(n))
so every leaf has <= 85 groups and passes comfortably inside the 30-minute CI limit.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1

private abbrev Q (n r : ℕ) (ps : List ℕ) : Prop :=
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

def H1 : Prop := ∀ n r ps, n.factorization 3 = 1 → n.factorization 5 = 1 → Q n r ps
def H2 : Prop := ∀ n r ps, n.factorization 3 = 1 → 2 ≤ n.factorization 5 → Q n r ps
def H3 : Prop := ∀ n r ps, n.factorization 3 = 2 → Q n r ps
def H4 : Prop := ∀ n r ps, 3 ≤ n.factorization 3 → Q n r ps

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n r ps hn ho ha hprim hc hsort hr43 he3 he5 hr h7 h711
  have hn0 : n ≠ 0 := ho.pos.ne'
  have h3m : 3 ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; simp)
  have h5m : 5 ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; simp)
  have h3p : 1 ≤ n.factorization 3 := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp (Nat.dvd_of_mem_primeFactors h3m)
  have h5p : 1 ≤ n.factorization 5 := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp (Nat.dvd_of_mem_primeFactors h5m)
  by_cases hA : n.factorization 3 = 1
  · by_cases hB : n.factorization 5 = 1
    · exact h1 n r ps hA hB hn ho ha hprim hc hsort hr43 he3 he5 hr h7 h711
    · exact h2 n r ps hA (by omega) hn ho ha hprim hc hsort hr43 he3 he5 hr h7 h711
  · by_cases hC : n.factorization 3 = 2
    · exact h3 n r ps hC hn ho ha hprim hc hsort hr43 he3 he5 hr h7 h711
    · exact h4 n r ps (by omega) hn ho ha hprim hc hsort hr43 he3 he5 hr h7 h711

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H2_R1
