import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open E19OutsideBoundedTree (cover_form_goal)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2

def H1 : Prop := Classical.choose (cover_form_goal 0 5 [] [52])
def H2 : Prop := Classical.choose (cover_form_goal 0 5 [] [524])
def H3 : Prop := Classical.choose (cover_form_goal 0 5 [] [84, 532, 2060, 2068])
def H4 : Prop := Classical.choose (cover_form_goal 0 5 [] [2562, 2564, 6146, 6148, 6656])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.cover_form0_from_first_masks ([52] ++ [524] ++ [84, 532, 2060, 2068] ++ [2562, 2564, 6146, 6148, 6656]) [0, 8, 24, 0, 4, 8, 24, 4, 4, 4, 4, 4, 8, 8, 8, 24, 0, 24, 0, 8, 24, 8, 8, 8, 24, 4, 4, 8, 4, 4, 4, 4, 4, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 24, 0, 8, 24, 8, 8, 8, 24, 4, 4, 8, 4, 4, 4, 4, 4, 8, 0, 0, 24, 24, 8, 8, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 8, 8, 4, 4, 0, 2]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 5 [] _)).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with hm | hm | hm | hm
    · exact (Classical.choose_spec (cover_form_goal 0 5 [] [52])).mp h1 m hm ht
    · exact (Classical.choose_spec (cover_form_goal 0 5 [] [524])).mp h2 m hm ht
    · exact (Classical.choose_spec (cover_form_goal 0 5 [] [84, 532, 2060, 2068])).mp h3 m hm ht
    · exact (Classical.choose_spec (cover_form_goal 0 5 [] [2562, 2564, 6146, 6148, 6656])).mp h4 m hm ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2

/-! Erdős 19 degree-five star branch. -/
