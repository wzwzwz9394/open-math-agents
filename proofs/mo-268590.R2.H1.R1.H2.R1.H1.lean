import OMAReductions.R_mo_268590_R2_H1_R1_H2_R1

-- Credit: @damred
theorem OMA.solution : OMA.R_mo_268590_R2_H1_R1_H2_R1.H1 := by
  intro N b k hN hb hk hlen _
  have hpow : 5 ^ 4 ≤ (b + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hlt : N < (b + 3) ^ 4 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hN (by decide)) hpow
  have hle := (Nat.digits_length_le_iff (show 1 < b + 3 by omega) N).mpr hlt
  rw [hlen 3 (by decide)] at hle
  omega
