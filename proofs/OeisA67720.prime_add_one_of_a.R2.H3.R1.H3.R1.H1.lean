import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H3_R1

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H3_R1.H1 := by
  intro k p hk hlo _ _ _ _ _ hp hmod _ hd _ _ _ _ h64
  have odd : Odd p := by rw [Nat.odd_iff]; omega
  have cop : Nat.Coprime 64 p := (Nat.coprime_two_left.mpr odd).pow_left 6
  have hpos : 0 < (k+1).totient := Nat.totient_pos.mpr (by omega)
  have hprod := Nat.le_of_dvd hpos (cop.mul_dvd_of_dvd_of_dvd h64 hd)
  have hlt := Nat.totient_lt (k + 1) (by omega)
  have htwo := hp.two_le
  omega
