import OMAReductions.R_oeis_a337332_R1_H3_R1

-- Step oeis-a337332.R1.H3.R1.H1: p ^ 2 divides t ^ 2, so the prime p divides t. Writing t = p s,
-- p ^ 3 ∣ p ^ 2 (s ^ 2 - c), hence p ∣ s ^ 2 - c.

theorem OMA.solution : OMA.R_oeis_a337332_R1_H3_R1.H1 := by
  intro p hp t c h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p : ℤ) ^ 3 ∣ t ^ 2 - (p : ℤ) ^ 2 * c := Int.modEq_iff_dvd.mp h.symm
  have h2 : (p : ℤ) ^ 2 ∣ t ^ 2 - (p : ℤ) ^ 2 * c :=
    dvd_trans (pow_dvd_pow _ (by norm_num)) h1
  have hp2t : (p : ℤ) ^ 2 ∣ t ^ 2 := by
    have := dvd_add h2 (dvd_mul_right ((p : ℤ) ^ 2) c)
    rwa [sub_add_cancel] at this
  have hpt : (p : ℤ) ∣ t := hpZ.dvd_of_dvd_pow (dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hp2t)
  obtain ⟨s, rfl⟩ := hpt
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [Int.mul_ediv_cancel_left _ hp0]
  have e : ((p : ℤ) * s) ^ 2 - (p : ℤ) ^ 2 * c = (p : ℤ) ^ 2 * (s ^ 2 - c) := by ring
  rw [e, show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * p by ring] at h1
  have h3 : (p : ℤ) ∣ s ^ 2 - c := (mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).mp h1
  apply Int.modEq_iff_dvd.mpr
  rw [← neg_sub]
  exact dvd_neg.mpr h3
