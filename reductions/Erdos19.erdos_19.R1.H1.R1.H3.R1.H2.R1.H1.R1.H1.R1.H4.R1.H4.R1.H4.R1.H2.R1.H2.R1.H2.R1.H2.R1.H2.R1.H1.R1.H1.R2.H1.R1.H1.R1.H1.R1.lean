import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [52, 524] [578, 832, 1092, 1104, 1288, 1312, 2180, 2240, 2320, 2592, 2688])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [52, 524] [704, 800, 1042, 1096, 1156, 1284, 1344, 2128, 2306, 2562, 2624, 3104, 3200, 3328, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [52, 524] [592, 784, 1090, 1216, 2066, 2114, 2120, 2192, 2336, 2576, 2816])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [52, 524] [530, 656, 770, 1168, 1282, 1296, 2116, 2308, 2312, 2368, 3074, 3076, 3080, 3088, 3136, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [52] [524])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 3 [52, 524] ([578, 832, 1092, 1104, 1288, 1312, 2180, 2240, 2320, 2592, 2688] ++ [704, 800, 1042, 1096, 1156, 1284, 1344, 2128, 2306, 2562, 2624, 3104, 3200, 3328, 6656] ++ [592, 784, 1090, 1216, 2066, 2114, 2120, 2192, 2336, 2576, 2816] ++ [530, 656, 770, 1168, 1282, 1296, 2116, 2308, 2312, 2368, 3074, 3076, 3080, 3088, 3136, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 7168])) := by
    apply (Classical.choose_spec (cover_form_goal 0 3 [52, 524] ([578, 832, 1092, 1104, 1288, 1312, 2180, 2240, 2320, 2592, 2688] ++ [704, 800, 1042, 1096, 1156, 1284, 1344, 2128, 2306, 2562, 2624, 3104, 3200, 3328, 6656] ++ [592, 784, 1090, 1216, 2066, 2114, 2120, 2192, 2336, 2576, 2816] ++ [530, 656, 770, 1168, 1282, 1296, 2116, 2308, 2312, 2368, 3074, 3076, 3080, 3088, 3136, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 7168]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 524] [578, 832, 1092, 1104, 1288, 1312, 2180, 2240, 2320, 2592, 2688])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 524] [704, 800, 1042, 1096, 1156, 1284, 1344, 2128, 2306, 2562, 2624, 3104, 3200, 3328, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 524] [592, 784, 1090, 1216, 2066, 2114, 2120, 2192, 2336, 2576, 2816])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 524] [530, 656, 770, 1168, 1282, 1296, 2116, 2308, 2312, 2368, 3074, 3076, 3080, 3088, 3136, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 7168])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 3 [52, 524] ([578, 832, 1092, 1104, 1288, 1312, 2180, 2240, 2320, 2592, 2688] ++ [704, 800, 1042, 1096, 1156, 1284, 1344, 2128, 2306, 2562, 2624, 3104, 3200, 3328, 6656] ++ [592, 784, 1090, 1216, 2066, 2114, 2120, 2192, 2336, 2576, 2816] ++ [530, 656, 770, 1168, 1282, 1296, 2116, 2308, 2312, 2368, 3074, 3076, 3080, 3088, 3136, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 7168])
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 4 [52, 524])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
