import OMAReductions.R_oeis_a096659_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a096659_R1_H2_R1.H1 := by
  intro n C x hn hC _ hloc hbig
  set P := x ^ 2 + (2 * n - 1) * x + C
  have hP_ge2 : 2 ≤ P := by dsimp [P]; omega
  by_contra hnot_prime
  set q := P.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ P := Nat.minFac_dvd P
  have hq_sq : q ^ 2 ≤ P := Nat.minFac_sq_le_self (by omega) hnot_prime
  by_cases hq_le : q ≤ n
  · set r := x % q
    have hr_lt : r < q := Nat.mod_lt x hq.pos
    have hmod : x ≡ r [MOD q] := (Nat.mod_modEq x q).symm
    have hP_mod : P ≡ r ^ 2 + (2 * n - 1) * r + C [MOD q] :=
      ((hmod.pow 2).add ((Nat.ModEq.refl (2 * n - 1)).mul hmod)).add (Nat.ModEq.refl C)
    have hdvd_r : q ∣ r ^ 2 + (2 * n - 1) * r + C :=
      Nat.modEq_zero_iff_dvd.mp (hP_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hq_dvd))
    exact hloc q hq hq_le r hr_lt hdvd_r
  · exact hbig q hq (by omega) hq_sq hq_dvd
