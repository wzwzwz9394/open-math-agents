import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro r t hr hd d u L Q
  change d ∣ 9 * u ^ 3 - 1 at hd
  -- First clear the denominators formally, without assuming d divides L.
  have heq : 81 * (4 * r - 1) ^ 2 * d + 20736 * L =
      (d + 6 * u) ^ 2 * d + 4 * (9 * u ^ 3 - 1) := by
    have hu : 1 ≤ 9 * u ^ 3 := by change 0 < 9 * u ^ 3; unfold u; positivity
    zify [hu, show 1 ≤ 4 * r by omega]
    dsimp [d, u, L]
    push_cast
    ring
  -- The scale 20736 divides 36^4 and d is 1 modulo 36.
  have hc : Nat.Coprime d 36 := by simp [d]
  have hc' : Nat.Coprime d 20736 :=
    Nat.Coprime.of_dvd_right (show 20736 ∣ 36 ^ 4 by decide) (hc.pow_right 4)
  have hL : d ∣ L := by
    apply hc'.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right (dvd_mul_left d (81 * (4 * r - 1) ^ 2))).mp
    rw [heq]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < d by unfold d; positivity)
  calc
    _ = 81 * (4 * r - 1) ^ 2 * d + 20736 * (L / d * d) := by unfold Q; ring
    _ = (d + 6 * u) ^ 2 * d + 4 * (9 * u ^ 3 - 1) := by rw [Nat.div_mul_cancel hL, heq]
    _ = _ := by rw [add_mul, mul_assoc 4, Nat.div_mul_cancel hd]
