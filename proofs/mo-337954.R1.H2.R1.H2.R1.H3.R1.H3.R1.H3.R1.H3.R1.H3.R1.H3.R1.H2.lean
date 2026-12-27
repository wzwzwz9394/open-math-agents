import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

end OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro r k t heq
  dsimp only
  have heqZ :
      (t : ℤ) * ((9 * (r : ℤ) + 1) ^ 2 + 81 * (9 * (r : ℤ) + 1) * (t : ℤ) + 2187 * (t : ℤ) ^ 2) +
        2 * (r : ℤ) ^ 2 =
        ((k : ℤ) + 1) * (36 * (r : ℤ) + 1) * (4 * (r : ℤ) + 64 * (k : ℤ) + 63) := by
    exact_mod_cast heq
  constructor
  · refine ⟨15552 * ((k : ℤ) + 1) * (4 * (r : ℤ) + 64 * (k : ℤ) + 63) +
      (1296 * (r : ℤ) ^ 2 - 468 * (r : ℤ) + 61), ?_⟩
    push_cast
    linear_combination 15552 * heqZ
  · zify
    linear_combination 64 * heqZ
