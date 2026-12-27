import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Threshold split of H2 of PerfectNumbers.odd_perfect_number.lower_bound.R1.H1.R1.H1.R1.H3.R1 at n = 325; the finite range is checked by computation. -/

namespace OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H3_R1_H2_R1

open OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 325 → Odd n → n.Perfect → n ≤ 10 ^ 1500 → n.Coprime 105 → 10^1238 < (∏ p ∈ n.primeFactors, p^(if p ≤ 23815 then min (n.factorization p) (if p = 17 then 24 else if p = 19 then 38 else 42) else n.factorization p)) ∧ (n.factorization 11 ≤ 148 ∧ n.factorization 13 ≤ 154 ∧ n.factorization 17 ≤ 124 ∧ n.factorization 19 ≤ 132 ∧ n.factorization 23 ≤ 120) ∧ 11^6 * 13^4 * 17^2 * 19^4 * 23^4 ∣ n

def H2 : Prop := ∀ n : ℕ, 325 < n → Odd n → n.Perfect → n ≤ 10 ^ 1500 → n.Coprime 105 → 10^1238 < (∏ p ∈ n.primeFactors, p^(if p ≤ 23815 then min (n.factorization p) (if p = 17 then 24 else if p = 19 then 38 else 42) else n.factorization p)) ∧ (n.factorization 11 ≤ 148 ∧ n.factorization 13 ≤ 154 ∧ n.factorization 17 ≤ 124 ∧ n.factorization 19 ≤ 132 ∧ n.factorization 23 ≤ 120) ∧ 11^6 * 13^4 * 17^2 * 19^4 * 23^4 ∣ n

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 325
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H3_R1_H2_R1
