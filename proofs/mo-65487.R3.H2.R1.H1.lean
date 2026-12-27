import OMAReductions.R_mo_65487_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_65487_R3_H2_R1.H1 := by
  intro z hz3 hzpos hsig _hnp
  by_contra hnot_even
  have hz_odd : Odd z := Nat.not_even_iff_odd.mp hnot_even
  set n := 2 * z - 1 with hn_def
  have hn_odd : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hsig_odd : Odd (ArithmeticFunction.sigma 1 n) := by
    rw [hsig]
    exact (by decide : Odd 3).mul hz_odd
  have hsq : IsSquare n := by
    by_contra hnsq
    have hzero : ((ArithmeticFunction.sigma 1 n : ℕ) : ZMod 2) = 0 := by
      rw [ArithmeticFunction.sigma_apply]
      push_cast
      simp only [pow_one]
      refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
      · intro d hd
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hd_odd : d % 2 = 1 := Nat.odd_iff.mp (hn_odd.of_dvd_nat hd_dvd)
        have hq_odd : (n / d) % 2 = 1 := Nat.odd_iff.mp (hn_odd.of_dvd_nat (Nat.div_dvd_of_dvd hd_dvd))
        rw [← Nat.cast_add]
        exact (ZMod.natCast_eq_zero_iff (d + n / d) 2).mpr (by omega)
      · intro d hd _ heq
        apply hnsq
        refine ⟨d, ?_⟩
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        calc
          n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = d * d := by rw [heq]
      · intro d hd
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hn_ne : n ≠ 0 := (Nat.mem_divisors.mp hd).2
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hn_ne⟩
      · intro d hd
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hn_ne : n ≠ 0 := (Nat.mem_divisors.mp hd).2
        exact Nat.div_div_self hd_dvd hn_ne
    have heven : Even (ArithmeticFunction.sigma 1 n) :=
      even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff (ArithmeticFunction.sigma 1 n) 2).mp hzero)
    exact (Nat.not_even_iff_odd.mpr hsig_odd) heven
  rcases hsq with ⟨s, hs⟩
  have hmod3 : (s * s) % 3 = 2 := by
    rw [← hs]
    omega
  have : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [Nat.mul_mod, h] at hmod3
