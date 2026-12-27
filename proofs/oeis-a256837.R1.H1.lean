import OMAReductions.R_oeis_a256837_R1

-- Step oeis-a256837.R1.H1: hypothesis H1 of reduction oeis-a256837.R1
-- Credit: @seionwon

theorem OMA.solution : OMA.R_oeis_a256837_R1.H1 := by
  intro p hp
  by_cases h3 : p = 3
  · subst h3
    exact ⟨1, by norm_num⟩
  · refine ⟨0, ?_⟩
    intro hd
    have hpow : p ∣ 3 ^ 8 := by simpa using hd
    have h3dvd : p ∣ 3 := hp.dvd_of_dvd_pow hpow
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3dvd)
