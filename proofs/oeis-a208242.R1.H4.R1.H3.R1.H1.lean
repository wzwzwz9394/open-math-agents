import OMAReductions.R_oeis_a208242_R1_H4_R1_H3_R1
import Mathlib

private lemma not_prime_pow_ge3 {y e : ℕ} (hy : 1 < y) (he : 3 ≤ e) : ¬ (y ^ e).Prime := by
  intro hp
  have hdvd : y ∣ y ^ e := dvd_pow_self y (by omega)
  have heq : y ^ e = y := (hp.dvd_iff_eq (by omega)).mp hdvd
  have hlt : y ^ 1 < y ^ e := Nat.pow_lt_pow_right hy (by omega)
  rw [pow_one] at hlt
  omega

theorem OMA.solution : OMA.R_oeis_a208242_R1_H4_R1_H3_R1.H1 := by
  intro b m y e hb1 hb2 hm4 hm13 hodd hnot3 hy _hepr he3 heq
  have hb : b = 2 := by omega
  subst hb
  rcases hodd with ⟨k, hk⟩
  interval_cases m
  · have hr : OMA.S_oeis_a208242.repunit 2 5 = 31 := by decide
    rw [hr] at heq
    exact not_prime_pow_ge3 hy he3 (heq ▸ by norm_num)
  · omega
  · have hr : OMA.S_oeis_a208242.repunit 2 7 = 127 := by decide
    rw [hr] at heq
    exact not_prime_pow_ge3 hy he3 (heq ▸ by norm_num)
  · omega
  · exact hnot3 (by decide)
  · omega
  · have hr : OMA.S_oeis_a208242.repunit 2 11 = 2047 := by decide
    rw [hr] at heq
    have hd23 : 23 ∣ y ^ e := heq ▸ (by decide : 23 ∣ 2047)
    have hy23 : 23 ∣ y := (by norm_num : Nat.Prime 23).dvd_of_dvd_pow hd23
    have hd_cube : 23 ^ 3 ∣ y ^ 3 := pow_dvd_pow_of_dvd hy23 3
    have hd_e : y ^ 3 ∣ y ^ e := Nat.pow_dvd_pow y he3
    have hd_2047 : 23 ^ 3 ∣ 2047 := heq ▸ (hd_cube.trans hd_e)
    have hle := Nat.le_of_dvd (by decide) hd_2047
    omega
  · omega
  · have hr : OMA.S_oeis_a208242.repunit 2 13 = 8191 := by decide
    rw [hr] at heq
    exact not_prime_pow_ge3 hy he3 (heq ▸ by norm_num)
