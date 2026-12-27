import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Source: https://en.wikipedia.org/wiki/Agoh-Giuga_conjecture

/-!
Proof of `AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2.R1.H2.R2.H2.R1.H1`:
If `n ≤ 300` has `3 ≤ n.primeFactors.card`, `n.primeFactors.card % 4 = 1`, and every prime factor
satisfies `p % 4 = 3`, then `n.primeFactors.card ≥ 5`, so `n.primeFactors.erase 3` has at least
`4` primes each `≥ 7`, giving `7 ^ 4 = 2401 ≤ n ≤ 300`, contradiction.
-/

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n _ hle _ _ hcard3 _ _ hpmod4 hcard1 _ _ _ _ _
  have h5 : 5 ≤ n.primeFactors.card := by omega
  have hn0 : n ≠ 0 := by
    intro h
    subst h
    simp at hcard3
  have h4 : 4 ≤ (n.primeFactors.erase 3).card := by
    by_cases h3 : 3 ∈ n.primeFactors
    · rw [Finset.card_erase_of_mem h3]; omega
    · rw [Finset.erase_eq_of_notMem h3]; omega
  have hpow_le : 7 ^ 4 ≤ ∏ p ∈ n.primeFactors.erase 3, p := by
    calc
      7 ^ 4 ≤ 7 ^ (n.primeFactors.erase 3).card := Nat.pow_le_pow_right (by omega) h4
      _ = ∏ _ ∈ n.primeFactors.erase 3, 7 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors.erase 3, p := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
        have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
        have hp_mod : p % 4 = 3 := hpmod4 p hp_mem
        omega
  have hprod_sub : ∏ p ∈ n.primeFactors.erase 3, p ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset 3 _)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd n)
  omega
