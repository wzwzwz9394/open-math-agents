import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @xterLeVrai
-- Original proof: @chrisneeley

private lemma cube_residue (x : ℤ) : (3 : ℤ) ∣ x ^ 3 - x := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast
  exact (show ∀ u : ZMod 3, u ^ 3 - u = 0 by decide) x

-- On this residue class the quadratic factor in a difference of cubes
-- contributes precisely one factor of three.
private lemma descend {m a : ℤ} (ha : a % 3 = 2)
    (h : (243 : ℤ) ∣ m ^ 3 - a ^ 3) : (81 : ℤ) ∣ m - a := by
  have hm := cube_residue m
  have ha' := cube_residue a
  obtain ⟨t, ht⟩ : (3 : ℤ) ∣ m - a := by omega
  let u := a ^ 2 + 3 * a * t + 3 * t ^ 2
  have hu : IsCoprime (3 : ℤ) u := by
    apply Int.prime_three.coprime_iff_not_dvd.mpr
    have hsq : a ^ 2 % 3 = 1 := by rw [sq, Int.mul_emod, ha]; decide
    unfold u
    rw [mul_assoc (3 : ℤ) a t]
    omega
  apply (hu.pow_left (m := 4)).dvd_of_dvd_mul_right
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have hf : m ^ 3 - a ^ 3 = 3 * (m - a) * u := by
    unfold u
    rw [show m = a + 3 * t by omega]
    ring
  linarith

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro d m b hd hd6 _ h
  refine ⟨?_, b, ?_⟩
  · let k : ℤ := ↑(d / 3)
    have hk : (d : ℤ) = 3 * k + 1 := by unfold k; omega
    let a := 6 * (d : ℤ) ^ 2 + 74 * d + 3
    obtain ⟨r, hr⟩ := cube_residue k
    have hc : (243 : ℤ) ∣ 32 * ((m : ℤ) ^ 3 - a ^ 3) := by
      refine ⟨(d : ℤ) * b ^ 2 -
        (20736 * k ^ 6 + 297216 * k ^ 5 + 1515648 * k ^ 4 + 3175196 * k ^ 3 +
          2329607 * k ^ 2 + 702168 * k + 75297 + r), ?_⟩
      zify at h
      unfold a
      rw [hk] at h ⊢
      linear_combination -h - 81 * hr
    have hcop : IsCoprime (243 : ℤ) 32 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
    have h81 := descend (m := m) (a := a) (by unfold a; omega) (hcop.dvd_of_dvd_mul_left hc)
    have hm : a ≡ m [ZMOD 81] := Int.modEq_iff_dvd.mpr h81
    exact_mod_cast (show (m : ℤ) % 81 = (6 * (d : ℤ) ^ 2 + 74 * d + 3) % 81 from hm.symm)
  · rw [show 32 * m ^ 3 - (d ^ 3 + 12) = 243 * d * b ^ 2 by omega,
      Nat.mul_div_cancel_left _ (by omega : 0 < 243 * d), sq]
