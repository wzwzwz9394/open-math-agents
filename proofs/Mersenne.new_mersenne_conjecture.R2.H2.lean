import OMAReductions.R_Mersenne_new_mersenne_conjecture_R2

/-!
# The non-prime exponents in the new Mersenne conjecture

For an odd proper factor a > 1, the unscaled divisor 2^a + 1 lies strictly
between 3 and the Wagstaff candidate. If the latter were prime we could
cancel it from the divisibility, forcing 2^a + 1 to divide 3.

See also the prime-sufficiency theorem in FormalConjectures.Wikipedia.Mersenne.
-/

-- Credit: @zebramaster
-- Source: https://en.wikipedia.org/wiki/Mersenne_conjectures#New_Mersenne_conjecture

private theorem wagstaff_exponent {p : ℕ} (h : Mersenne.Nat.GivesWagstaffPrime p) :
    p.Prime := by
  obtain ⟨ho, hw⟩ := h
  have hp : 2 ≤ p := by
    by_contra! hsmall
    interval_cases p <;> norm_num at hw
  by_contra hn
  obtain ⟨a, ⟨b, he⟩, ha, halt⟩ := Nat.exists_dvd_of_not_prime2 hp hn
  have hab : Odd a ∧ Odd b := Nat.odd_mul.mp (he ▸ ho)
  have gap : a + 2 ≤ p := by
    obtain ⟨i, hi⟩ := hab.1
    obtain ⟨j, hj⟩ := ho
    omega
  have h3 : 3 ∣ 2^p + 1 := by
    simpa using (ho.nat_add_dvd_pow_add_pow (x := 2) (y := 1))
  have df : 2^a + 1 ∣ 3 * ((2^p + 1) / 3) := by
    rw [Nat.mul_div_cancel' h3, he, pow_mul]
    simpa using (hab.2.nat_add_dvd_pow_add_pow (x := 2^a) (y := 1))
  have lower : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have upper : 2^a + 1 < (2^p + 1) / 3 := by
    have hpow : 2^(a+2) ≤ 2^p := Nat.pow_le_pow_right (by decide) gap
    rw [pow_add] at hpow
    omega
  have cop := hw.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by positivity) upper)
  have := Nat.le_of_dvd (by decide : 0 < 3) (cop.symm.dvd_of_dvd_mul_right df)
  omega

theorem OMA.solution : OMA.R_Mersenne_new_mersenne_conjecture_R2.H2 := by
  intro p hn _
  exact ⟨fun h => (hn h.1.of_mersenne).elim, fun h => (hn h.1.of_mersenne).elim,
    fun h => (hn (wagstaff_exponent h.1)).elim⟩
