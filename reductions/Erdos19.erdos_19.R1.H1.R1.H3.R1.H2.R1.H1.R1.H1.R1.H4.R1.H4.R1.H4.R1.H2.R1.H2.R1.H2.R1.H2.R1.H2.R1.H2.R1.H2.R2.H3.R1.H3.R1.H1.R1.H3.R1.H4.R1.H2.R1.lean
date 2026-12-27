import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1

/-! Split the fourth block certificate into four cover checks. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [84, 140, 274] [548, 578])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [84, 140, 274] [642, 656])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [84, 140, 274] [672, 704, 2192])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [84, 140, 274] [2240, 2564, 2624, 2688, 4132, 4162, 4226, 4240, 4256, 4288, 4610, 4612, 4640, 4672, 4736, 6148, 6208, 6272, 6656])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  apply from_cover_form_goal 1 3 [84, 140, 274] ([548, 578] ++ [642, 656] ++ [672, 704, 2192] ++ [2240, 2564, 2624, 2688, 4132, 4162, 4226, 4240, 4256, 4288, 4610, 4612, 4640, 4672, 4736, 6148, 6208, 6272, 6656]) [9, 17, 0, 17, 0, 17, 0, 0, 0, 0, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 17, 17, 0, 17, 0, 0, 17, 2, 2, 2, 2, 2, 0, 17, 0, 17, 0, 0, 0, 0, 17, 17, 17, 17, 0, 0, 17, 17, 0, 0, 0, 17, 2, 2, 2, 2, 2, 2, 2, 2, 0, 17, 0, 0, 17, 0, 2]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 274] ([548, 578] ++ [642, 656] ++ [672, 704, 2192] ++ [2240, 2564, 2624, 2688, 4132, 4162, 4226, 4240, 4256, 4288, 4610, 4612, 4640, 4672, 4736, 6148, 6208, 6272, 6656]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with hm1 | hm2 | hm3 | hm4
    · exact (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 274] [548, 578])).mp h1 m hm1 ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 274] [642, 656])).mp h2 m hm2 ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 274] [672, 704, 2192])).mp h3 m hm3 ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 274] [2240, 2564, 2624, 2688, 4132, 4162, 4226, 4240, 4256, 4288, 4610, 4612, 4640, 4672, 4736, 6148, 6208, 6272, 6656])).mp h4 m hm4 ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
