import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @bigdegenenergy

namespace MO326123W

theorem key (e m : ℕ) : (2^(e/64) % m)^64 * 2^(e%64) % m = 2^e % m := by
  rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
  congr 2
  omega

set_option maxHeartbeats 0 in
theorem c (a : ℕ) (ha : a < 150) : ∀ i < 1000, ((2^((4*(1050000+1000*a+i)+1)/64) % (8*(1050000+1000*a+i)+3)^2)^64 *
    2^((4*(1050000+1000*a+i)+1)%64) + 1) % (8*(1050000+1000*a+i)+3)^2 ≠ 0 := by
  interval_cases a <;> decide +kernel

end MO326123W

open MO326123W in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p _ h1 h2 h3 h
  have hk := c ((p/8-1050000)/1000) (by omega) ((p/8-1050000)%1000) (by omega)
  rw [show 1050000+1000*((p/8-1050000)/1000)+(p/8-1050000)%1000 = p/8 by omega, show 8*(p/8)+3 = p by omega,
    show 4*(p/8)+1 = (p-1)/2 by omega, Nat.add_mod, key, ← Nat.add_mod] at hk
  exact hk (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p (by norm_num)).trans h))
