import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2
end OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro r t m A S y hA hy hS heq
  have hS_eq : S = 2 * r + m + 18 * t + 1 := by omega
  have hy_eq : y = 36 * m + 324 * t + 31 := by omega
  rw [hA, hy_eq, hS_eq] at heq
  zify at heq ⊢
  have hid :
      (36 * (m : ℤ) + 324 * (t : ℤ) + 31) ^ 3 -
        (16 * (9 * (m : ℤ) + 7) *
          ((9 * (m : ℤ) + 7) ^ 2 +
            243 * (2 * (r : ℤ) + (m : ℤ) + 18 * (t : ℤ) + 1) ^ 2) + 3) =
      3 * (9 * (108 * (t : ℤ) + 1) ^ 3 -
        ((36 * (r : ℤ) + 1) * (36 * (m : ℤ) + 28) *
          (36 * (m : ℤ) + 36 * (r : ℤ) + 648 * (t : ℤ) + 35) + 1)) := by
    ring
  linarith
