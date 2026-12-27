import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [524, 592] [1072, 1156, 1168, 1344, 2066, 2120, 2240, 2306, 2562, 3076, 3104, 3328, 6148, 6176, 6400])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [524, 592] [1044, 1096, 1216, 1282, 2096, 2116, 2192, 2320, 2688, 3080, 3136, 6146, 6152, 6208, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [524, 592] [800, 1042, 1090, 1288, 1296, 2084, 2308, 2312, 2336, 2816])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [524, 592] [1060, 1092, 1284, 1312, 2068, 2114, 2180, 2368, 2592, 3074, 3088, 3200, 6160, 6272, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [524] [592])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 3 [524, 592] ([1072, 1156, 1168, 1344, 2066, 2120, 2240, 2306, 2562, 3076, 3104, 3328, 6148, 6176, 6400] ++ [1044, 1096, 1216, 1282, 2096, 2116, 2192, 2320, 2688, 3080, 3136, 6146, 6152, 6208, 6656] ++ [800, 1042, 1090, 1288, 1296, 2084, 2308, 2312, 2336, 2816] ++ [1060, 1092, 1284, 1312, 2068, 2114, 2180, 2368, 2592, 3074, 3088, 3200, 6160, 6272, 7168])) := by
    apply (Classical.choose_spec (cover_form_goal 0 3 [524, 592] ([1072, 1156, 1168, 1344, 2066, 2120, 2240, 2306, 2562, 3076, 3104, 3328, 6148, 6176, 6400] ++ [1044, 1096, 1216, 1282, 2096, 2116, 2192, 2320, 2688, 3080, 3136, 6146, 6152, 6208, 6656] ++ [800, 1042, 1090, 1288, 1296, 2084, 2308, 2312, 2336, 2816] ++ [1060, 1092, 1284, 1312, 2068, 2114, 2180, 2368, 2592, 3074, 3088, 3200, 6160, 6272, 7168]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 592] [1072, 1156, 1168, 1344, 2066, 2120, 2240, 2306, 2562, 3076, 3104, 3328, 6148, 6176, 6400])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 592] [1044, 1096, 1216, 1282, 2096, 2116, 2192, 2320, 2688, 3080, 3136, 6146, 6152, 6208, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 592] [800, 1042, 1090, 1288, 1296, 2084, 2308, 2312, 2336, 2816])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 592] [1060, 1092, 1284, 1312, 2068, 2114, 2180, 2368, 2592, 3074, 3088, 3200, 6160, 6272, 7168])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 3 [524, 592] ([1072, 1156, 1168, 1344, 2066, 2120, 2240, 2306, 2562, 3076, 3104, 3328, 6148, 6176, 6400] ++ [1044, 1096, 1216, 1282, 2096, 2116, 2192, 2320, 2688, 3080, 3136, 6146, 6152, 6208, 6656] ++ [800, 1042, 1090, 1288, 1296, 2084, 2308, 2312, 2336, 2816] ++ [1060, 1092, 1284, 1312, 2068, 2114, 2180, 2368, 2592, 3074, 3088, 3200, 6160, 6272, 7168])
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
