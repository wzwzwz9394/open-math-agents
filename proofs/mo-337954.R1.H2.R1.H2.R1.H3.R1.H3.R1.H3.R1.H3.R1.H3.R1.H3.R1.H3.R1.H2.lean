import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2
end OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro r q hr0 hq0 hsq hmod4
  set a : ℕ := 4 * r - 1
  set Q : ℕ := a ^ 2 + 256 * q
  set b : ℕ := Nat.sqrt Q
  have ha1 : a + 1 = 4 * r := by omega
  have hb2 : b ^ 2 = a ^ 2 + 256 * q := by
    rcases hsq with ⟨m, hm⟩
    have hbm : b = m := by
      dsimp only [b]
      rw [hm, Nat.sqrt_eq]
    dsimp only [Q] at hm
    rw [hbm, hm]
    ring
  have hab : a < b := by
    nlinarith
  have hdiff : (b - a) * (b + a) = 256 * q := by
    zify [le_of_lt hab]
    have hb2Z : (b : ℤ) ^ 2 = (a : ℤ) ^ 2 + 256 * (q : ℤ) := by exact_mod_cast hb2
    nlinarith
  have hba_eq : b + a = 2 * ((b + a) / 2) := by omega
  have hu_odd : Odd ((b + a) / 2) := ⟨(b + a) / 4, by omega⟩
  have hmul : (b - a) * ((b + a) / 2) = 128 * q := by
    have h1 : (b - a) * (2 * ((b + a) / 2)) = 256 * q := by
      rw [← hba_eq]
      exact hdiff
    linarith
  have hcop : Nat.Coprime 128 ((b + a) / 2) := by
    have h2 : Nat.Coprime 2 ((b + a) / 2) := Nat.coprime_two_left.mpr hu_odd
    have hpow : (128 : ℕ) = 2 ^ 7 := by norm_num
    rw [hpow]
    exact h2.pow_left 7
  have h128 : 128 ∣ b - a := by
    have hdvd_mul : 128 ∣ (b - a) * ((b + a) / 2) := ⟨q, hmul⟩
    exact hcop.dvd_of_dvd_mul_right hdvd_mul
  rcases h128 with ⟨m, hm⟩
  have hm0 : 0 < m := by omega
  set k : ℕ := m - 1
  have hb_eq : b = a + 128 * (k + 1) := by omega
  refine ⟨k, ?_⟩
  have h256 : 256 * ((k + 1) * (4 * r + 64 * k + 63)) = 256 * q := by
    have hb2Z : (b : ℤ) ^ 2 = (a : ℤ) ^ 2 + 256 * (q : ℤ) := by exact_mod_cast hb2
    have hbeqZ : (b : ℤ) = (a : ℤ) + 128 * ((k : ℤ) + 1) := by exact_mod_cast hb_eq
    have ha1Z : (a : ℤ) = 4 * (r : ℤ) - 1 := by
      have h : (a : ℤ) + 1 = 4 * (r : ℤ) := by exact_mod_cast ha1
      linarith
    have hZ : 256 * (((k : ℤ) + 1) * (4 * (r : ℤ) + 64 * (k : ℤ) + 63)) = 256 * (q : ℤ) := by
      rw [hbeqZ, ha1Z] at hb2Z
      linear_combination hb2Z
    exact_mod_cast hZ
  omega
