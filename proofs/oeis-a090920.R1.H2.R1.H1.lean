import OMAReductions.R_oeis_a090920_R1_H2_R1
import Mathlib

open OMA.S_oeis_a090920

theorem OMA.solution : OMA.R_oeis_a090920_R1_H2_R1.H1 := by
  intro n k hn hk1 h10 hsieve
  have hlen_pos : 1 ≤ (Nat.digits 10 k).length := by
    have hne : Nat.digits 10 k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    exact List.length_pos_of_ne_nil hne
  have hpow10 : 10 ∣ 10 ^ (Nat.digits 10 k).length :=
    dvd_pow_self 10 (by omega)
  have hC_ge2 : 2 ≤ concat n k := by
    have hp1 : 1 ≤ 10 ^ (Nat.digits 10 k).length := Nat.one_le_pow _ 10 (by decide)
    have hge : n ≤ n * 10 ^ (Nat.digits 10 k).length := le_mul_of_one_le_right (Nat.zero_le n) hp1
    unfold concat
    omega
  by_contra hnot_prime
  set q := (concat n k).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ concat n k := Nat.minFac_dvd (concat n k)
  have hq_sq : q ^ 2 ≤ concat n k := Nat.minFac_sq_le_self (by omega) hnot_prime
  have h10_cases : k % 10 = 1 ∨ k % 10 = 3 ∨ k % 10 = 7 ∨ k % 10 = 9 := by
    simpa using h10
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hq_dvd
    have hd2 : 2 ∣ n * 10 ^ (Nat.digits 10 k).length :=
      dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 10) hpow10) n
    have hk2 : 2 ∣ k := (Nat.dvd_add_right hd2).mp hq_dvd
    rcases h10_cases with h | h | h | h <;> omega
  have hq_ne5 : q ≠ 5 := by
    intro hq5
    rw [hq5] at hq_dvd
    have hd5 : 5 ∣ n * 10 ^ (Nat.digits 10 k).length :=
      dvd_mul_of_dvd_right (dvd_trans (by decide : 5 ∣ 10) hpow10) n
    have hk5 : 5 ∣ k := (Nat.dvd_add_right hd5).mp hq_dvd
    rcases h10_cases with h | h | h | h <;> omega
  exact hsieve q hq hq_ne2 hq_ne5 hq_sq hq_dvd
