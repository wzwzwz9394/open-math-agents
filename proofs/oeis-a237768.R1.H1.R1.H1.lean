import OMAReductions.R_oeis_a237768_R1_H1_R1

open OMA.S_oeis_a237768

-- Step oeis-a237768.R1.H1.R1.H1: for n = 82 the prime p = 79 counts: π(82 - 79) = π(3) = 2, and 2 and 5 are prime.

theorem OMA.solution : OMA.R_oeis_a237768_R1_H1_R1.H1 := by
  intro n _ h
  subst h
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨79, ?_⟩
  rw [Finset.mem_filter]
  have h3 : Nat.primeCounting (82 - 79) = 2 := by decide +kernel
  refine ⟨by decide, by norm_num, ?_⟩
  rw [h3]
  exact ⟨Nat.prime_two, by norm_num⟩
