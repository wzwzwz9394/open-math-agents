import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1
-- Credit: @bigdegenenergy
import Mathlib

-- Credit: @xterLeVrai
-- Original proof: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1.H1 := by
  intro d m hd hdm hdvd hm
  have hm3 := one_le_pow₀ (show 1 ≤ m by omega) (n := 3)
  have hp : d ^ 3 < (2 * m) ^ 3 := Nat.pow_lt_pow_left hdm (by decide)
  rw [mul_pow] at hp
  have hle : d ^ 3 + 12 ≤ 32 * m ^ 3 := by norm_num at hp; omega
  have hcop : Nat.Coprime 3 d :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).2 (by omega)
  refine ⟨hle, (hcop.pow_left 5).mul_dvd_of_dvd_of_dvd ?_ ?_⟩
  · change 243 ∣ _
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_sub hle]
    push_cast
    let k : ℤ := ↑(d / 3)
    have hk : (d : ℤ) = 3 * k + 1 := by unfold k; omega
    let a := 6 * (d : ℤ) ^ 2 + 74 * d + 3
    have ha : a ≡ m [ZMOD 81] := by
      have hz := congrArg (fun n : ℕ => (n : ℤ)) hm.symm
      simpa [a, Int.ModEq] using hz
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ha
    have hc : (3 : ℤ) ∣ k ^ 3 - k := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast
      exact (show ∀ u : ZMod 3, u ^ 3 - u = 0 by decide) k
    obtain ⟨r, hr⟩ := hc
    -- Only the remainder 81(k³-k) survives after collecting multiples of 243.
    refine ⟨32 * (a ^ 2 * t + 81 * a * t ^ 2 + 2187 * t ^ 3) +
      (20736 * k ^ 6 + 297216 * k ^ 5 + 1515648 * k ^ 4 + 3175196 * k ^ 3 +
        2329607 * k ^ 2 + 702168 * k + 75297) + r, ?_⟩
    rw [show (m : ℤ) = a + 81 * t by omega]
    unfold a
    rw [hk]
    linear_combination 81 * hr
  · obtain ⟨q, hq⟩ := hdvd
    have h : 8 * m ^ 3 = d * q + 3 := by omega
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_sub hle]
    push_cast
    zify at h
    exact ⟨4 * (q : ℤ) - (d : ℤ) ^ 2, by linear_combination 4 * h⟩
