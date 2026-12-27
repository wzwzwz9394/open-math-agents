import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1
open Nat Finset

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1.H1 := by
  intro n B hn hnB
  have hfactors : (range (B + 1)).filter (fun p => p.Prime ∧ p ∣ n) =
      n.primeFactors := by
    ext p
    simp only [mem_filter, mem_range, mem_primeFactors_of_ne_zero hn.ne']
    constructor
    · exact And.right
    · intro hp
      exact ⟨lt_succ_of_le ((le_of_dvd hn hp.2).trans hnB), hp⟩
  rw [hfactors]
  apply le_log_of_pow_le (by decide : 1 < 2)
  calc
    2 ^ (∑ p ∈ n.primeFactors, log 2 p) =
        ∏ p ∈ n.primeFactors, 2 ^ log 2 p := (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod' fun p hp => pow_log_le_self _ (prime_of_mem_primeFactors hp).ne_zero
    _ ≤ n := le_of_dvd hn (prod_primeFactors_dvd n)
    _ ≤ B := hnB
