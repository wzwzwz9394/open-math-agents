import OMAReductions.R_mo_504306_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Recover the model height and discriminant from the translated cubic. -/

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1.H2 := by
  intro A B c hdisc
  let P : Cubic ℤ := ⟨1, 3 * c, 3 * c ^ 2 + A, c ^ 3 + A * c + B⟩
  have hc : (3 * c : ℤ) / 3 = c := by omega
  have ha : 3 * c ^ 2 + A - 3 * c ^ 2 = A := by ring
  have hb : c ^ 3 + A * c + B - c ^ 3 - A * c = B := by ring
  have hd : P.discr = -(4 * A ^ 3 + 27 * B ^ 2) := by
    simp only [P, Cubic.discr]
    ring
  refine ⟨P, rfl, (by rw [hd]; exact neg_ne_zero.mpr hdisc), ?_, ?_⟩
  · simp only [P, hc, ha, hb]
  · intro z y hy p hp hdiv
    have heval : P.toPoly.eval z = y ^ 2 := by
      rw [hy]
      simp [P, Cubic.toPoly]
      ring
    rw [heval, pow_two] at hdiv
    rw [heval]
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain h | h := hp'.dvd_mul.mp hdiv
    all_goals exact pow_dvd_pow_of_dvd h 2
