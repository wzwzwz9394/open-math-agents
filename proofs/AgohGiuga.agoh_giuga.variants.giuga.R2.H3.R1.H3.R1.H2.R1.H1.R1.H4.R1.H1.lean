import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1: vacuous: an odd n > 0 has 3^(number of prime factors) <= n, so n <= 300 has at most 5 prime factors.

private theorem three_pow_card_le (n : ℕ) (hpos : 0 < n) (hodd : Odd n) :
    3 ^ n.primeFactors.card ≤ n := by
  have h := Finset.pow_card_le_prod n.primeFactors (fun p => p) 3 (fun p hp' => by
    have hpr := Nat.prime_of_mem_primeFactors hp'
    have hd := Nat.dvd_of_mem_primeFactors hp'
    have h2 := hpr.two_le
    rcases hpr.eq_two_or_odd' with h3 | ⟨k, hk⟩
    · subst h3
      have := Nat.odd_iff.mp hodd
      omega
    · show 3 ≤ p
      omega)
  exact h.trans (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n))

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro n h0
  intros
  exfalso
  have hodd : Odd n := by assumption
  have hpos : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact absurd hodd (by decide))
  have h3 := three_pow_card_le n hpos hodd
  have h6 : 3 ^ 6 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h729 : (3 : ℕ) ^ 6 = 729 := by norm_num
  rw [h729] at h6
  omega
