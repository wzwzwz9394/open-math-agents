import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1
end OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro r t hr0 hcub
  dsimp only
  set L : ℕ := t * ((9 * r + 1) ^ 2 + 81 * (9 * r + 1) * t + 2187 * t ^ 2) + 2 * r ^ 2
  have h1le : 1 ≤ 9 * (108 * t + 1) ^ 3 := by
    have hpos : 1 ≤ (108 * t + 1) ^ 3 := Nat.one_le_pow 3 (108 * t + 1) (by omega)
    omega
  have hcubZ : ((36 * r + 1 : ℕ) : ℤ) ∣ 9 * (108 * (t : ℤ) + 1) ^ 3 - 1 := by
    rcases hcub with ⟨c, hc⟩
    refine ⟨(c : ℤ), ?_⟩
    have hsub : ((9 * (108 * t + 1) ^ 3 - 1 : ℕ) : ℤ) = 9 * (108 * (t : ℤ) + 1) ^ 3 - 1 := by
      rw [Nat.cast_sub h1le]
      push_cast
      ring
    have hhc : ((9 * (108 * t + 1) ^ 3 - 1 : ℕ) : ℤ) = ((36 * r + 1 : ℕ) : ℤ) * (c : ℤ) := by
      exact_mod_cast hc
    linarith
  have hid :
      5184 * (L : ℤ) =
        (9 * (108 * (t : ℤ) + 1) ^ 3 - 1) +
          ((36 * r + 1 : ℕ) : ℤ) * (4 * (81 * (t : ℤ) + 2) * (36 * (r : ℤ) + 324 * (t : ℤ) - 1)) := by
    dsimp only [L]
    push_cast
    ring
  have hdvdZ : ((36 * r + 1 : ℕ) : ℤ) ∣ ((5184 * L : ℕ) : ℤ) := by
    rcases hcubZ with ⟨c, hc⟩
    refine ⟨c + 4 * (81 * (t : ℤ) + 2) * (36 * (r : ℤ) + 324 * (t : ℤ) - 1), ?_⟩
    rw [hc] at hid
    push_cast at hid ⊢
    linarith
  have hdvd_mul : (36 * r + 1) ∣ 5184 * L := Int.ofNat_dvd.mp hdvdZ
  have hcop2 : Nat.Coprime (36 * r + 1) 2 := by
    rw [Nat.coprime_two_right]
    exact ⟨18 * r, by omega⟩
  have hcop3 : Nat.Coprime (36 * r + 1) 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  have hcop : Nat.Coprime (36 * r + 1) 5184 := by
    have hpow : (5184 : ℕ) = 2 ^ 6 * 3 ^ 4 := by norm_num
    rw [hpow]
    exact (hcop2.pow_right 6).mul_right (hcop3.pow_right 4)
  have hdvd : (36 * r + 1) ∣ L := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hLpos : 0 < L := by
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    dsimp only [L]
    omega
  have hqpos : 0 < L / (36 * r + 1) := by
    rcases hdvd with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      omega
    have hdiv : L / (36 * r + 1) = q := by
      rw [hq, Nat.mul_div_cancel_left q (by omega : 0 < 36 * r + 1)]
    omega
  exact ⟨hdvd, hqpos⟩
