import OMAReductions.R_Erdos680_erdos_680_parts_ii_R1

namespace OMA.R_Erdos680_erdos_680_parts_ii_R1_H2_R1

open Real Finset

-- Exponential growth absorbs the additive shift uniformly beyond the cutoff.
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, ∀ t k : ℕ, T ≤ t → t ^ 2 ≤ k →
    exp (t : ℝ) + (k : ℝ) ≤ exp ((1 + 1 / (m : ℝ)) * sqrt (k : ℝ))

-- Sieve only the first quarter of the interval for small divisors.
-- On the remaining three quarters only translates of the primes are removed.
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
    ∃ S : Finset ℕ,
      (∀ n ∈ S, t ≤ n ∧ (n : ℝ) ≤ exp ((↑(2 * t : ℕ)) : ℝ) ∧
        ∀ k : ℕ, 1 ≤ k → k < t ^ 2 →
          ((n + k).minFac : ℝ) ≤ exp ((1 + 1 / (m : ℝ)) * sqrt (k : ℝ)) + (C : ℝ)) ∧
      ((Ico (t ^ 2) ((2 * t) ^ 2)).biUnion
        (fun k => S.filter (fun n => Nat.Prime (n + k)))).card < S.card

theorem main : H1 → H2 → OMA.R_Erdos680_erdos_680_parts_ii_R1.H2 := by
  intro growth sieve m hm
  obtain ⟨T, hT⟩ := growth m hm
  obtain ⟨C, hC⟩ := sieve m hm
  refine ⟨C, fun N => ?_⟩
  obtain ⟨t, ht, S, hS, hc⟩ := hC (T + N + 1)
  obtain ⟨n, hn, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hnt, hnexp, hsmall⟩ := hS n hn
  refine ⟨n, by omega, fun k hk => ?_⟩
  refine ⟨(n + k).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _, ?_⟩
  by_cases hs : k < t ^ 2
  · exact hsmall k hk hs
  apply le_add_of_le_of_nonneg _ (Nat.cast_nonneg C)
  by_cases hl : (2 * t) ^ 2 ≤ k
  · calc
      _ ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.minFac_le (by omega : 0 < n + k)
      _ ≤ exp ((↑(2 * t : ℕ)) : ℝ) + (k : ℝ) := by rw [Nat.cast_add]; gcongr
      _ ≤ _ := hT (2 * t) k (by omega) hl
  have hcomp : ¬ Nat.Prime (n + k) := by
    intro hp
    exact hout (mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨hn, hp⟩⟩)
  have hsq : (((n + k).minFac : ℝ)) ^ 2 ≤ ((n + k : ℕ) : ℝ) := by
    exact_mod_cast Nat.minFac_sq_le_self (by omega : 0 < n + k) hcomp
  have he : exp ((↑(2 * t : ℕ)) : ℝ) = exp (t : ℝ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, exp_add, sq]
  rw [he] at hnexp
  rw [Nat.cast_add] at hsq
  have hkk : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply le_trans _ (hT t k (by omega) (by omega))
  nlinarith [Real.exp_pos (t : ℝ), mul_nonneg (Real.exp_pos (t : ℝ)).le (Nat.cast_nonneg (α := ℝ) k)]

end OMA.R_Erdos680_erdos_680_parts_ii_R1_H2_R1
