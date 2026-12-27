import OMAReductions.R_oeis_a333512_R1_H1_R1_H3_R1_H2_R1

-- Step oeis-a333512.R1.H1.R1.H3.R1.H2.R1.H1: vacuous, since (b + 3) ^ (d - 1) ≥ 13 ^ 10 > 300 ≥ n.

theorem OMA.solution : OMA.R_oeis_a333512_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n b d hn _ hb hd _ hpow _
  exfalso
  have h1 : 13 ^ (d - 1) ≤ (b + 3) ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
  have h2 : 13 ^ 10 ≤ 13 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (13 : ℕ) ^ 10 = 137858491849 := by norm_num
  omega
