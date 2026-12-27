import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [84, 524] [560, 1042, 1096, 1168, 1216, 1288, 1344, 2096, 2368, 2592, 3074, 3076, 3104, 3200, 6152, 6208, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [84, 524] [704, 832, 1156, 1282, 1296, 2180, 2240, 2312, 2336, 2624, 3088, 3328, 6160, 6272, 7168])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [84, 524] [530, 656, 784, 1060, 1072, 2114, 2120, 2308, 2320, 2576, 2816])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [84, 524] [770, 800, 1284, 1312, 2066, 2084, 2192, 2306, 2562, 2688, 3080, 3136, 6146, 6148, 6176, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [84] [524])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 3 [84, 524] ([560, 1042, 1096, 1168, 1216, 1288, 1344, 2096, 2368, 2592, 3074, 3076, 3104, 3200, 6152, 6208, 6656] ++ [704, 832, 1156, 1282, 1296, 2180, 2240, 2312, 2336, 2624, 3088, 3328, 6160, 6272, 7168] ++ [530, 656, 784, 1060, 1072, 2114, 2120, 2308, 2320, 2576, 2816] ++ [770, 800, 1284, 1312, 2066, 2084, 2192, 2306, 2562, 2688, 3080, 3136, 6146, 6148, 6176, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 0 3 [84, 524] ([560, 1042, 1096, 1168, 1216, 1288, 1344, 2096, 2368, 2592, 3074, 3076, 3104, 3200, 6152, 6208, 6656] ++ [704, 832, 1156, 1282, 1296, 2180, 2240, 2312, 2336, 2624, 3088, 3328, 6160, 6272, 7168] ++ [530, 656, 784, 1060, 1072, 2114, 2120, 2308, 2320, 2576, 2816] ++ [770, 800, 1284, 1312, 2066, 2084, 2192, 2306, 2562, 2688, 3080, 3136, 6146, 6148, 6176, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 524] [560, 1042, 1096, 1168, 1216, 1288, 1344, 2096, 2368, 2592, 3074, 3076, 3104, 3200, 6152, 6208, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 524] [704, 832, 1156, 1282, 1296, 2180, 2240, 2312, 2336, 2624, 3088, 3328, 6160, 6272, 7168])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 524] [530, 656, 784, 1060, 1072, 2114, 2120, 2308, 2320, 2576, 2816])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 524] [770, 800, 1284, 1312, 2066, 2084, 2192, 2306, 2562, 2688, 3080, 3136, 6146, 6148, 6176, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 3 [84, 524] ([560, 1042, 1096, 1168, 1216, 1288, 1344, 2096, 2368, 2592, 3074, 3076, 3104, 3200, 6152, 6208, 6656] ++ [704, 832, 1156, 1282, 1296, 2180, 2240, 2312, 2336, 2624, 3088, 3328, 6160, 6272, 7168] ++ [530, 656, 784, 1060, 1072, 2114, 2120, 2308, 2320, 2576, 2816] ++ [770, 800, 1284, 1312, 2066, 2084, 2192, 2306, 2562, 2688, 3080, 3136, 6146, 6148, 6176, 6400])
    [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1_H1_R1
