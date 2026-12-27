import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [578, 832, 1104, 1156, 1296, 2084, 2120, 2308, 2562, 2624, 6146, 6152, 6176, 6272, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [704, 1092, 1216, 1284, 1288, 2114, 2180, 2306, 2320, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [1042, 1090, 1096, 1282, 1312, 1344, 2192, 2312, 2336, 2816])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [1044, 1060, 1168, 2066, 2068, 2116, 2128, 2240, 2368, 2688, 6148, 6160, 6208, 6400, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [524] [560])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 3 [524, 560] ([578, 832, 1104, 1156, 1296, 2084, 2120, 2308, 2562, 2624, 6146, 6152, 6176, 6272, 6656] ++ [704, 1092, 1216, 1284, 1288, 2114, 2180, 2306, 2320, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328] ++ [1042, 1090, 1096, 1282, 1312, 1344, 2192, 2312, 2336, 2816] ++ [1044, 1060, 1168, 2066, 2068, 2116, 2128, 2240, 2368, 2688, 6148, 6160, 6208, 6400, 7168])) := by
    apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560] ([578, 832, 1104, 1156, 1296, 2084, 2120, 2308, 2562, 2624, 6146, 6152, 6176, 6272, 6656] ++ [704, 1092, 1216, 1284, 1288, 2114, 2180, 2306, 2320, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328] ++ [1042, 1090, 1096, 1282, 1312, 1344, 2192, 2312, 2336, 2816] ++ [1044, 1060, 1168, 2066, 2068, 2116, 2128, 2240, 2368, 2688, 6148, 6160, 6208, 6400, 7168]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [578, 832, 1104, 1156, 1296, 2084, 2120, 2308, 2562, 2624, 6146, 6152, 6176, 6272, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [704, 1092, 1216, 1284, 1288, 2114, 2180, 2306, 2320, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [1042, 1090, 1096, 1282, 1312, 1344, 2192, 2312, 2336, 2816])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [1044, 1060, 1168, 2066, 2068, 2116, 2128, 2240, 2368, 2688, 6148, 6160, 6208, 6400, 7168])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 3 [524, 560] ([578, 832, 1104, 1156, 1296, 2084, 2120, 2308, 2562, 2624, 6146, 6152, 6176, 6272, 6656] ++ [704, 1092, 1216, 1284, 1288, 2114, 2180, 2306, 2320, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328] ++ [1042, 1090, 1096, 1282, 1312, 1344, 2192, 2312, 2336, 2816] ++ [1044, 1060, 1168, 2066, 2068, 2116, 2128, 2240, 2368, 2688, 6148, 6160, 6208, 6400, 7168])
    [0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
