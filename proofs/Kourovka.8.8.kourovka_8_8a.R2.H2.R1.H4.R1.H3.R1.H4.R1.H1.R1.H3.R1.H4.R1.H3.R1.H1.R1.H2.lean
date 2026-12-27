import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! Piece lengths for an inner band between marked faces. -/

-- Credit: @bigdegenenergy

open private InnerBand.lengths InnerBand.first InnerBand.second
  InnerBand.first_mem InnerBand.second_mem InnerBand.firstArc InnerBand.secondArc
  InnerBand.firstTail InnerBand.secondTail InnerBand.first_split InnerBand.second_split
  InnerBand.first_length InnerBand.left InnerBand.right InnerBand.left_short
  InnerBand.right_short InnerBand.along_band InnerBand.boundary_nontrivial
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
open private evalG
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
  (eval_append)

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro A G inst X ε ρ r hr b
  have hnonconj :
      evalG X (InnerBand.left b) * evalG X (InnerBand.first b) *
        (evalG X (InnerBand.left b))⁻¹ ≠ evalG X (InnerBand.second b) := by
    intro hconj
    have htail : evalG X (InnerBand.firstTail b) * (evalG X (InnerBand.left b))⁻¹ =
        evalG X (InnerBand.right b) * evalG X (InnerBand.secondTail b) := by
      apply mul_left_cancel (a := evalG X (InnerBand.left b) * evalG X (InnerBand.firstArc b))
      simpa only [InnerBand.first_split b, InnerBand.second_split b, eval_append,
        InnerBand.along_band b, mul_assoc] using hconj
    apply InnerBand.boundary_nontrivial b
    rw [htail]
    group
  have hpiece := hr.2.2 (InnerBand.first b) (InnerBand.first_mem b)
    (InnerBand.second b) (InnerBand.second_mem b)
    (InnerBand.firstArc b) (InnerBand.firstTail b)
    (InnerBand.secondArc b) (InnerBand.secondTail b)
    (InnerBand.left b) (InnerBand.right b)
    (InnerBand.first_split b) (InnerBand.second_split b)
    (InnerBand.left_short b) (InnerBand.right_short b)
    (InnerBand.along_band b) hnonconj
  rw [InnerBand.first_length b] at hpiece
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_max_left _ _)) hpiece,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_max_right _ _)) hpiece⟩

