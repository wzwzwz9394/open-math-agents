import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R1_H2_R1.H1 := by
  intro k m hm hdvd
  have h := (ZMod.natCast_eq_zero_iff _ m).mpr hdvd
  push_cast at h
  apply orderOf_eq_prime_pow
  · intro he
    rw [he, one_add_one_eq_two] at h
    have hd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · rw [pow_succ, pow_mul, eq_neg_of_add_eq_zero_left h]
    simp
