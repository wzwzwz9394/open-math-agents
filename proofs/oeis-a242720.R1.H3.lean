import OMAReductions.R_oeis_a242720_R1

-- Credit: @para1lel
-- Step: if t * (q * t + 2) is coprime to primorial (q - 1), no prime below q divides t or q * t + 2.
-- So t is odd (2 < q), q * t is odd and composite with least factor q, and the least factor of
-- q * t + 2 is neither below q nor q itself (q does not divide 2).

namespace OMA.P_oeis_a242720_R1_H3

theorem dvd_prim (q p : ℕ) (hp : p.Prime) (hpq : p < q) : p ∣ primorial (q - 1) := by
  unfold primorial
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)

end OMA.P_oeis_a242720_R1_H3

open OMA.P_oeis_a242720_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a242720_R1.H3 := by
  intro q t hq hq3 ht hc
  have hno : ∀ p : ℕ, p.Prime → p < q → ¬ p ∣ t * (q * t + 2) := by
    intro p hp hpq h
    have h1 := Nat.dvd_gcd h (dvd_prim q p hp hpq)
    rw [hc.gcd_eq_one] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hto : ¬ 2 ∣ t := fun h => hno 2 Nat.prime_two (by omega) (dvd_mul_of_dvd_left h _)
  have hqo : ¬ 2 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h
    omega
  have h6 : 3 * 2 ≤ q * t := Nat.mul_le_mul hq3 ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : (q * t) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.two_dvd_ne_zero.1 hto, Nat.two_dvd_ne_zero.1 hqo]
    exact Nat.even_iff.2 (by omega)
  · exact Nat.not_prime_mul (by omega) (by omega)
  · have hm := Nat.minFac_prime (show q * t ≠ 1 by omega)
    have hle : (q * t).minFac ≤ q := Nat.minFac_le_of_dvd (by omega) (dvd_mul_right q t)
    by_contra hne
    have hlt : (q * t).minFac < q := lt_of_le_of_ne hle hne
    rcases (Nat.Prime.dvd_mul hm).1 (Nat.minFac_dvd _) with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hm hq).1 h
      omega
    · exact hno _ hm hlt (dvd_mul_of_dvd_left h _)
  · have hm := Nat.minFac_prime (show q * t + 2 ≠ 1 by omega)
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.1 hle) with hlt | heq
    · exact hno _ hm hlt (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _)
    · have h2 := Nat.minFac_dvd (q * t + 2)
      rw [heq] at h2
      have h3 : q ∣ 2 := (Nat.dvd_add_right (dvd_mul_right q t)).1 h2
      have := Nat.le_of_dvd (by norm_num) h3
      omega
