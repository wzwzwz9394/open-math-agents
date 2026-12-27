import OMAReductions.R_oeis_a124588_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a124588_R1_H2_R1.H1 := by
  intro p hgt30 hmod hsieve
  have hcases : p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 29 := by simpa using hmod
  constructor
  · by_contra hnp
    set q := p.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ p := Nat.minFac_dvd p
    have hqsq : q ^ 2 ≤ p + 2 := le_trans (Nat.minFac_sq_le_self (by omega) hnp) (by omega)
    by_cases hq7 : 7 ≤ q
    · exact (hsieve q hq hq7 hqsq).1 hqd
    · have := hq.two_le
      rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) with h | h | h | h | h
      · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
      · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
      · rw [h] at hq; exact absurd hq (by norm_num)
      · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
      · rw [h] at hq; exact absurd hq (by norm_num)
  · by_contra hnp2
    set q := (p + 2).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ p + 2 := Nat.minFac_dvd (p + 2)
    have hqsq : q ^ 2 ≤ p + 2 := Nat.minFac_sq_le_self (by omega) hnp2
    by_cases hq7 : 7 ≤ q
    · exact (hsieve q hq hq7 hqsq).2 hqd
    · have := hq.two_le
      rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) with h | h | h | h | h
      · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
      · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
      · rw [h] at hq; exact absurd hq (by norm_num)
      · rw [h] at hqd; rcases hcases with hc | hc | hc <;> omega
      · rw [h] at hq; exact absurd hq (by norm_num)
