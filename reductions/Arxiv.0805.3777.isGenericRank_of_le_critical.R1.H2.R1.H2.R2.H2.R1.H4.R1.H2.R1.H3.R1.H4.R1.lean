import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open private Good Mask sideMask bitMask bitFlag
  from OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H3_R1

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
open OMA.HalfTangentWitness

def H1 : Prop := Good 4 7 14 (bitMask 0x0 0x3fffffffc00000000000000 0x1ffe000000 : Mask 90)
def H2 : Prop := Good 4 7 14 (bitMask 0x1fff800 0x3fffffffc00000000000000 0x1fe000000000 : Mask 90)

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro case56 case61
  change Good 4 14 14 (bitMask 0x1fff800 0x3fffffffc00000000000000 0x1ffffe000000 : Mask 90)
  apply unrotate
  refine split (a := 7) (d := 7) (bitMask 0x3fffffffc00000000000000 0x1ffffe000000 0x1fff800 : Mask 90) (bitFlag 0x3ffffffffffffe001ffffff) ?_ ?_
  · rw [show sideMask (bitMask 0x3fffffffc00000000000000 0x1ffffe000000 0x1fff800 : Mask 90) (bitFlag 0x3ffffffffffffe001ffffff) false = bitMask 0x3fffffffc00000000000000 0x1ffe000000 0x0 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (case56))
  · rw [show sideMask (bitMask 0x3fffffffc00000000000000 0x1ffffe000000 0x1fff800 : Mask 90) (bitFlag 0x3ffffffffffffe001ffffff) true = bitMask 0x3fffffffc00000000000000 0x1fe000000000 0x1fff800 from
      maskEq90 (by decide +kernel) (by decide +kernel)]
    exact unrotate _ (unrotate _ (case61))
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
