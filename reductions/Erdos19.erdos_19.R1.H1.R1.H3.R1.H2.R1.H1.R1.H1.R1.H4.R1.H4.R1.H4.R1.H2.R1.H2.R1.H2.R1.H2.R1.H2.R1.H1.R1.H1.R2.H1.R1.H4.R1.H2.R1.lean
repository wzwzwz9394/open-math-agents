import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [52, 324] [524, 656, 800, 2120, 2192, 2312, 2568, 2624])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [52, 324] [578, 704, 776, 2114, 2128, 2306, 2336, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [52, 324] [584, 644, 770, 2066, 2180, 2562, 2564, 2688])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [52, 324] [530, 592, 784, 2060, 2240, 2320, 2576, 2592, 2816, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [52] [324])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 3 [52, 324] ([524, 656, 800, 2120, 2192, 2312, 2568, 2624] ++ [578, 704, 776, 2114, 2128, 2306, 2336, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6656] ++ [584, 644, 770, 2066, 2180, 2562, 2564, 2688] ++ [530, 592, 784, 2060, 2240, 2320, 2576, 2592, 2816, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 0 3 [52, 324] ([524, 656, 800, 2120, 2192, 2312, 2568, 2624] ++ [578, 704, 776, 2114, 2128, 2306, 2336, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6656] ++ [584, 644, 770, 2066, 2180, 2562, 2564, 2688] ++ [530, 592, 784, 2060, 2240, 2320, 2576, 2592, 2816, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 324] [524, 656, 800, 2120, 2192, 2312, 2568, 2624])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 324] [578, 704, 776, 2114, 2128, 2306, 2336, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 324] [584, 644, 770, 2066, 2180, 2562, 2564, 2688])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 324] [530, 592, 784, 2060, 2240, 2320, 2576, 2592, 2816, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 3 [52, 324] ([524, 656, 800, 2120, 2192, 2312, 2568, 2624] ++ [578, 704, 776, 2114, 2128, 2306, 2336, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6656] ++ [584, 644, 770, 2066, 2180, 2562, 2564, 2688] ++ [530, 592, 784, 2060, 2240, 2320, 2576, 2592, 2816, 6400])
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 4 [52, 324])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H2_R1
