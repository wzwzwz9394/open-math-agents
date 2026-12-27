import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro r t m Q h
  -- The two factors differ by the base of the first square.
  let a := 8 * m + 4 * r + 72 * t + 7
  have hQ : Q = a ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 81 by decide)
    rw [h]
    unfold a
    ring
  refine ⟨⟨a, hQ.trans (pow_two a)⟩, ?_⟩
  rw [hQ, Nat.sqrt_eq']
  unfold a
  omega
