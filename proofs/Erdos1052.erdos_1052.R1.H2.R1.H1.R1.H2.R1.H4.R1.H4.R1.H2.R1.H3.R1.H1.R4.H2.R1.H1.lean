import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R4_H2_R1

-- Credit: @damred
-- Balance and uniqueness lemmas come from the merged ancestor reductions.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/- Since 5 already supplies the factor 3, no other simple prime may
supply it. Four divisors of the 257 block rule out four dyadic classes
of the exponent, without any restriction on the exponent of 2. -/
set_option maxHeartbeats 1500000 in
private theorem force512 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∈ P) (h32 : e % 32 = 0) : e % 512 = 0 := by
  obtain ⟨nextPrime, _, uniqueSource, _, _, _, seedPrime, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 257)) E
  have eqFive (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p + 1) : p = 5 :=
    uniqueSource 3 Nat.prime_three (by decide) (by decide) p hp 5 h5 hd (by decide)
  have h64 : e % 64 ≠ 32 := by
    intro h
    have d : 65537 ∣ 1 + 257 ^ e :=
      dvd_trans (by decide : 65537 ∣ 1 + (257 : ℕ) ^ 32)
        (one_add_pow_dvd_of_odd_mul (e0 := 32) h)
    have hp := seedPrime 65537 (by norm_num) (by decide) (by decide) d
    exact (by decide : (65537 : ℕ) ≠ 5) (eqFive 65537 hp (by decide))
  have h128 : e % 128 ≠ 64 := by
    intro h
    have d : 769 ∣ 1 + 257 ^ e :=
      dvd_trans (by decide : 769 ∣ 1 + (257 : ℕ) ^ 64)
        (one_add_pow_dvd_of_odd_mul (e0 := 64) h)
    have hp := seedPrime 769 (by norm_num) (by decide) (by decide) d
    have hr := nextPrime 11 (by norm_num) (by decide) (by decide) 769 hp (by decide)
    exact (by decide : (11 : ℕ) ≠ 5) (eqFive 11 hr (by decide))
  have h256 : e % 256 ≠ 128 := by
    intro h
    have d : 7681 ∣ 1 + 257 ^ e :=
      dvd_trans (by decide : 7681 ∣ 1 + (257 : ℕ) ^ 128)
        (one_add_pow_dvd_of_odd_mul (e0 := 128) h)
    have hp := seedPrime 7681 (by norm_num) (by decide) (by decide) d
    have hr := nextPrime 23 (by norm_num) (by decide) (by decide) 7681 hp (by decide)
    exact (by decide : (23 : ℕ) ≠ 5) (eqFive 23 hr (by decide))
  have h512 : e % 512 ≠ 256 := by
    intro h
    have d : 25601 ∣ 1 + 257 ^ e :=
      dvd_trans (by decide : 25601 ∣ 1 + (257 : ℕ) ^ 256)
        (one_add_pow_dvd_of_odd_mul (e0 := 256) h)
    have hp := seedPrime 25601 (by norm_num) (by decide) (by decide) d
    exact (by decide : (25601 : ℕ) ≠ 5) (eqFive 25601 hp (by decide))
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R4_H2_R1.H1 := by
  intro e he
  refine ⟨0, ?_⟩
  intro n hn hS hexp h32 _ h5 _
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have hlow : 2 ≤ n.factorization 257 :=
    (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 257).mpr rfl).2.2
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [hexp] at E
  have hm := force512 hP E (by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
        ⟨by norm_num, h5, hn.2.ne'⟩⟩, by decide⟩) h32
  omega
