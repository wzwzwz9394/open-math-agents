import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private lemma mod4_of_cube_mod4 {y : ℕ} (h : y ^ 3 % 4 = 3) : y % 4 = 3 := by
  have h1 : (y % 4) ^ 3 % 4 = 3 := by
    simpa [Nat.pow_mod] using h
  rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h0 | h2 | h3 | h4
  · rw [h0] at h1; norm_num at h1
  · rw [h2] at h1; norm_num at h1
  · rw [h3] at h1; norm_num at h1
  · exact h4

private lemma dvd_three_of_cube_mul {c k : ℕ}
    (h : 243 ∣ k * (3 * c ^ 2 + 3 * c * k + k ^ 2)) : 3 ∣ k := by
  have h3 : 3 ∣ k * (3 * c ^ 2 + 3 * c * k + k ^ 2) := dvd_trans (by decide : 3 ∣ 243) h
  have hmod : (k * (3 * c ^ 2 + 3 * c * k + k ^ 2)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have hk3 : k ^ 3 % 3 = 0 := by
    have heq : k * (3 * c ^ 2 + 3 * c * k + k ^ 2) = k ^ 3 + 3 * (k * c ^ 2 + k ^ 2 * c) := by
      ring
    rw [heq] at hmod
    omega
  have hk3' : (k % 3) ^ 3 % 3 = 0 := by
    simpa [Nat.pow_mod] using hk3
  have hkm : k % 3 = 0 := by
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
    · exact h0
    · rw [h1] at hk3'; norm_num at hk3'
    · rw [h2] at hk3'; norm_num at hk3'
  exact Nat.dvd_of_mod_eq_zero hkm

end OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro A S y hA9 hAS hle hlt heq
  have hy3_mod4 : y ^ 3 % 4 = 3 := by
    rw [heq]
    have h4 : 16 * A * (A ^ 2 + 243 * S ^ 2) + 3 = 4 * (4 * A * (A ^ 2 + 243 * S ^ 2)) + 3 := by
      ring
    rw [h4]
    omega
  have hy_mod4 : y % 4 = 3 := mod4_of_cube_mod4 hy3_mod4
  set m : ℕ := A / 9
  have hA : A = 9 * m + 7 := by omega
  set c : ℕ := 4 * A + 3
  set k : ℕ := y - c
  have hy_ck : y = c + k := by omega
  have hc_m : c = 36 * m + 31 := by omega
  have hcube_id :
      k * (3 * c ^ 2 + 3 * c * k + k ^ 2) +
          243 * (144 * m ^ 3 + 384 * m ^ 2 + 340 * m + 100) =
        243 * (16 * A * S ^ 2) := by
    have h1 : y ^ 3 = c ^ 3 + k * (3 * c ^ 2 + 3 * c * k + k ^ 2) := by
      rw [hy_ck]
      ring
    have h2 : c ^ 3 = 16 * A ^ 3 + 3 + 243 * (144 * m ^ 3 + 384 * m ^ 2 + 340 * m + 100) := by
      rw [hc_m, hA]
      ring
    have h3 : 16 * A * (A ^ 2 + 243 * S ^ 2) + 3 = 16 * A ^ 3 + 3 + 243 * (16 * A * S ^ 2) := by
      ring
    linarith
  have hdvd_sum :
      243 ∣ k * (3 * c ^ 2 + 3 * c * k + k ^ 2) +
          243 * (144 * m ^ 3 + 384 * m ^ 2 + 340 * m + 100) := by
    rw [hcube_id]
    exact dvd_mul_right 243 _
  have hdvd243 : 243 ∣ k * (3 * c ^ 2 + 3 * c * k + k ^ 2) :=
    (Nat.dvd_add_left (dvd_mul_right 243 _)).mp hdvd_sum
  have h3k : 3 ∣ k := dvd_three_of_cube_mul hdvd243
  rcases h3k with ⟨k1, hk1⟩
  have hdvd27 : 27 ∣ k1 * (c ^ 2 + 3 * c * k1 + 3 * k1 ^ 2) := by
    have hfac :
        k * (3 * c ^ 2 + 3 * c * k + k ^ 2) =
          9 * (k1 * (c ^ 2 + 3 * c * k1 + 3 * k1 ^ 2)) := by
      rw [hk1]
      ring
    rw [hfac] at hdvd243
    have h243 : (243 : ℕ) = 9 * 27 := by decide
    rw [h243] at hdvd243
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 9)).mp hdvd243
  have hndvd3 : ¬ 3 ∣ (c ^ 2 + 3 * c * k1 + 3 * k1 ^ 2) := by
    intro h3d
    have hmod := Nat.mod_eq_zero_of_dvd h3d
    have hc2 : c ^ 2 + 3 * c * k1 + 3 * k1 ^ 2 =
        3 * (432 * m ^ 2 + 744 * m + 320 + c * k1 + k1 ^ 2) + 1 := by
      rw [hc_m]
      ring
    rw [hc2] at hmod
    omega
  have hcop : Nat.Coprime 27 (c ^ 2 + 3 * c * k1 + 3 * k1 ^ 2) := by
    have h3cop : Nat.Coprime 3 (c ^ 2 + 3 * c * k1 + 3 * k1 ^ 2) :=
      Nat.prime_three.coprime_iff_not_dvd.mpr hndvd3
    simpa using h3cop.pow_left 3
  have h27k1 : 27 ∣ k1 := hcop.dvd_of_dvd_mul_right hdvd27
  have h81k : 81 ∣ k := by
    rcases h27k1 with ⟨q, hq⟩
    exact ⟨q, by omega⟩
  have h4k : 4 ∣ k := by
    have hmod : k % 4 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hmod
  have h324k : 324 ∣ k := by
    have hmod : k % 324 = 0 := by
      have h1 := Nat.mod_eq_zero_of_dvd h4k
      have h2 := Nat.mod_eq_zero_of_dvd h81k
      omega
    exact Nat.dvd_of_mod_eq_zero hmod
  have h36d : 36 ∣ (18 * S + 2 * A - y) - 1 := by
    have h1 := Nat.mod_eq_zero_of_dvd h81k
    have hmod : ((18 * S + 2 * A - y) - 1) % 36 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hmod
  refine ⟨h324k, h36d, ?_⟩
  have hmod := Nat.mod_eq_zero_of_dvd h36d
  omega
