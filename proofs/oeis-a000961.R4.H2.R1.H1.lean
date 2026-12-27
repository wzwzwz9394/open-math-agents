import OMAReductions.R_oeis_a000961_R4_H2_R1

-- The cofactor at q = 2 is odd. If it exceeds one, subtracting its
-- even totient still leaves an odd number.
theorem OMA.solution : OMA.R_oeis_a000961_R4_H2_R1.H1 := by
  intro m he hm h
  have hd : 2 ∣ m := even_iff_two_dvd.mp he
  let r := m / 2 ^ m.factorization 2
  have hr : ¬ 2 ∣ r := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
  have ht : 2 ∣ r - r.totient := h 2 Nat.prime_two hd
  have hr1 : r = 1 := by
    by_contra hn
    have hz : r ≠ 0 := fun h0 => hr (h0.symm ▸ dvd_zero 2)
    have h2 : r ≠ 2 := fun h2 => hr (h2.symm ▸ dvd_refl 2)
    have h1 : 1 ≤ r := Nat.pos_of_ne_zero hz
    have hlt : 2 ≤ r := lt_of_le_of_ne h1 (Ne.symm hn)
    have hu : 2 < r := lt_of_le_of_ne hlt (Ne.symm h2)
    have hv : 2 ∣ r.totient := even_iff_two_dvd.mp (Nat.totient_even hu)
    have hw := Nat.totient_le r
    have hsum := Nat.dvd_add ht hv
    rw [Nat.sub_add_cancel hw] at hsum
    exact hr hsum
  right
  refine (isPrimePow_nat_iff m).mpr ⟨2, m.factorization 2, Nat.prime_two,
    Nat.prime_two.factorization_pos_of_dvd hm.ne' hd, ?_⟩
  have hk : r * 2 ^ m.factorization 2 = m := Nat.div_mul_cancel (Nat.ordProj_dvd m 2)
  simpa only [hr1, one_mul] using hk
