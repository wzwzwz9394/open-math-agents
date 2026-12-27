import OMAReductions.R_mse_5150281_R1_H1_R1


theorem OMA.solution : OMA.R_mse_5150281_R1_H1_R1.H1 := by
  intro p hp hgt7 hsafe
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h3 : p % 3 = 2 := by
    have hnot0 : p % 3 ≠ 0 := by
      intro h0
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hnot1 : p % 3 ≠ 1 := by
      intro h1
      have hdvd : 3 ∣ 2 * p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hsafe.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
    omega
  have h5_0 : p % 5 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h5_2 : p % 5 ≠ 2 := by
    intro h2'
    have hdvd : 5 ∣ 2 * p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hsafe.eq_one_or_self_of_dvd 5 hdvd with h | h <;> omega
  omega

