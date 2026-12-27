import OMAReductions.R_oeis_a338790_R1_H1_R1_H1_R1_H2_R1

/-! A lower bound from the two primes in the odd part, independent of the divisor sum. -/
-- Credit: @qwe75983 with OpenAI Codex

namespace OMA.P_oeis_a338790_R1_H1_R1_H1_R1_H2_R1_H1

private theorem oneModFour {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    p = 5 ∨ 13 ≤ p := by
  have := hp.two_le
  have h9 : p ≠ 9 := by rintro rfl; exact (by decide : ¬Nat.Prime 9) hp
  omega

-- After taking out 2*p*r, at least an odd square remains. If the repeated
-- prime is r itself then its exponent is at least five, not merely two.
theorem lower {n p r q : ℕ} (hn : 0 < n) (h2 : n % 4 = 2)
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (mp : p % 4 = 1) (mr : r % 4 = 1)
    (vp : n.factorization p = 1) (vr : n.factorization r % 4 = 1)
    (hq : q.Prime) (hd : q ^ 2 ∣ n) :
    1170 ≤ n := by
  have pCases := oneModFour hp mp
  have rCases := oneModFour hr mr
  have hpr : 65 ≤ p * r := by
    by_cases h : p = 5
    · exact Nat.mul_le_mul (by omega : 5 ≤ p) (by omega : 13 ≤ r)
    · exact Nat.mul_le_mul (by omega : 13 ≤ p) (by omega : 5 ≤ r)
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (by omega : ¬ 4 ∣ n) hd
  have hqp : q ≠ p := by
    rintro rfl
    have := (hq.pow_dvd_iff_le_factorization hn.ne').mp hd
    omega
  have h2p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h2r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have cpr := (Nat.coprime_primes hp hr).mpr hne
  have dp : 2 * p ∣ n :=
    h2p.mul_dvd_of_dvd_of_dvd (by omega) (Nat.dvd_of_factorization_pos (by omega))
  have cx : (2 * p).Coprime r := h2r.mul_left cpr
  have hlo : 1170 ≤ 2 * p * r * 9 := by rw [mul_assoc 2 p r]; omega
  apply hlo.trans
  by_cases eq : q = r
  · subst q
    have ve := (hr.pow_dvd_iff_le_factorization hn.ne').mp hd
    have dr : r ^ 5 ∣ n := (hr.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
    have hy := Nat.le_of_dvd hn ((cx.pow_right 5).mul_dvd_of_dvd_of_dvd dp dr)
    rw [pow_succ, mul_comm (r ^ 4), ← mul_assoc] at hy
    exact le_trans (Nat.mul_le_mul_left _ (show 9 ≤ r ^ 4 from
      le_trans (by decide : 9 ≤ 5 ^ 4) (Nat.pow_le_pow_left (by omega) 4))) hy
  · have dr : r ∣ n := Nat.dvd_of_factorization_pos (by omega)
    have dq : (2 * p * r).Coprime q := by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_primes Nat.prime_two hq,
        Nat.coprime_primes hp hq, Nat.coprime_primes hr hq]
      omega
    have hdiv := (dq.pow_right 2).mul_dvd_of_dvd_of_dvd
      (cx.mul_dvd_of_dvd_of_dvd dp dr) hd
    have := hq.two_le
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 3 ≤ q) 2)).trans
      (Nat.le_of_dvd hn hdiv)

end OMA.P_oeis_a338790_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H2_R1.H1 := by
  rintro n hn hsmall h2 ⟨q, hq, hd⟩ _ _ ⟨p, r, hp, hr, hne, mp, mr, vp, vr, _⟩
  have := OMA.P_oeis_a338790_R1_H1_R1_H1_R1_H2_R1_H1.lower hn h2 hp hr hne mp mr vp vr hq hd
  omega
