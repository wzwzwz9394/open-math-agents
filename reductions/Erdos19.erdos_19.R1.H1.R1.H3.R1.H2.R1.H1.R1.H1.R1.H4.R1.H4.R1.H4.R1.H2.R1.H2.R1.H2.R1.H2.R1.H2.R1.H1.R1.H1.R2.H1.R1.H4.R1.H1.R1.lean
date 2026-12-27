import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [52, 196] [336, 524, 772, 832, 2128, 2308, 2336, 2688, 2816, 6146, 6148, 6152, 6160, 6208, 6400])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [52, 196] [578, 770, 776, 800, 2192, 2312, 2368, 2624, 6176, 6272, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [52, 196] [268, 274, 530, 592, 2066, 2120, 2562, 2568, 2576])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [52, 196] [584, 656, 784, 2060, 2114, 2306, 2320, 2564, 2592])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [52] [196])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 3 [52, 196] ([336, 524, 772, 832, 2128, 2308, 2336, 2688, 2816, 6146, 6148, 6152, 6160, 6208, 6400] ++ [578, 770, 776, 800, 2192, 2312, 2368, 2624, 6176, 6272, 6656] ++ [268, 274, 530, 592, 2066, 2120, 2562, 2568, 2576] ++ [584, 656, 784, 2060, 2114, 2306, 2320, 2564, 2592])) := by
    apply (Classical.choose_spec (cover_form_goal 0 3 [52, 196] ([336, 524, 772, 832, 2128, 2308, 2336, 2688, 2816, 6146, 6148, 6152, 6160, 6208, 6400] ++ [578, 770, 776, 800, 2192, 2312, 2368, 2624, 6176, 6272, 6656] ++ [268, 274, 530, 592, 2066, 2120, 2562, 2568, 2576] ++ [584, 656, 784, 2060, 2114, 2306, 2320, 2564, 2592]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 196] [336, 524, 772, 832, 2128, 2308, 2336, 2688, 2816, 6146, 6148, 6152, 6160, 6208, 6400])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 196] [578, 770, 776, 800, 2192, 2312, 2368, 2624, 6176, 6272, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 196] [268, 274, 530, 592, 2066, 2120, 2562, 2568, 2576])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 196] [584, 656, 784, 2060, 2114, 2306, 2320, 2564, 2592])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 3 [52, 196] ([336, 524, 772, 832, 2128, 2308, 2336, 2688, 2816, 6146, 6148, 6152, 6160, 6208, 6400] ++ [578, 770, 776, 800, 2192, 2312, 2368, 2624, 6176, 6272, 6656] ++ [268, 274, 530, 592, 2066, 2120, 2562, 2568, 2576] ++ [584, 656, 784, 2060, 2114, 2306, 2320, 2564, 2592])
    [0, 0, 16, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 4 [52, 196])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H4_R1_H1_R1
