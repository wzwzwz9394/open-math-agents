import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [84, 770] [1296, 2180, 2312, 3074, 3076, 3080, 3088, 3200, 3328, 6146, 6148, 6152, 6160, 6272, 6400, 6656, 7168])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [84, 770] [1288, 2060, 2564, 2568])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [84, 770] [1284, 2066, 2308, 2576])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [84, 770] [2096, 2192, 2320, 2688])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [84] [770])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 3 [84, 770] ([1296, 2180, 2312, 3074, 3076, 3080, 3088, 3200, 3328, 6146, 6148, 6152, 6160, 6272, 6400, 6656, 7168] ++ [1288, 2060, 2564, 2568] ++ [1284, 2066, 2308, 2576] ++ [2096, 2192, 2320, 2688])) := by
    apply (Classical.choose_spec (cover_form_goal 0 3 [84, 770] ([1296, 2180, 2312, 3074, 3076, 3080, 3088, 3200, 3328, 6146, 6148, 6152, 6160, 6272, 6400, 6656, 7168] ++ [1288, 2060, 2564, 2568] ++ [1284, 2066, 2308, 2576] ++ [2096, 2192, 2320, 2688]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 770] [1296, 2180, 2312, 3074, 3076, 3080, 3088, 3200, 3328, 6146, 6148, 6152, 6160, 6272, 6400, 6656, 7168])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 770] [1288, 2060, 2564, 2568])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 770] [1284, 2066, 2308, 2576])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 770] [2096, 2192, 2320, 2688])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 3 [84, 770] ([1296, 2180, 2312, 3074, 3076, 3080, 3088, 3200, 3328, 6146, 6148, 6152, 6160, 6272, 6400, 6656, 7168] ++ [1288, 2060, 2564, 2568] ++ [1284, 2066, 2308, 2576] ++ [2096, 2192, 2320, 2688])
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 8, 8, 0, 0, 8, 0, 8, 8, 0, 0, 8, 0, 0, 0, 8, 8, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 8, 8, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 4 [84, 770])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1_H3_R1_H1_R1
