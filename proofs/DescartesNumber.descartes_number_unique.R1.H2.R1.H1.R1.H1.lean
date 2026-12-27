import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H1_R1.H1 := by
  rintro m w hm _ ⟨s, rfl⟩ _ h3 h5 _ hc _ _
  have h3s := (by decide : Nat.Prime 3).dvd_of_dvd_pow (n := 2) (by rwa [sq])
  have h5s := (by decide : Nat.Prime 5).dvd_of_dvd_pow (n := 2) (by rwa [sq])
  obtain ⟨t, rfl⟩ := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3s h5s
  have ht : t < 2 := by
    by_contra! h
    have h30 := Nat.mul_le_mul_left (3 * 5) h
    exact (show ¬ 30 * 30 ≤ 300 by decide) ((Nat.mul_le_mul h30 h30).trans hm)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp ht) with rfl | rfl
  · simp at hc
  · rw [mul_one, ← sq, Nat.primeFactors_pow _ (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors] at hc
    exact (by decide : ¬ 3 ≤ (({3} : Finset ℕ) ∪ {5}).card) hc
