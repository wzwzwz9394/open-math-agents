import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [532] [2084, 2592, 3076, 6146, 6208])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [532] [1092, 2240, 2624])
def H3 : Prop := Classical.choose (cover_form_goal 0 4 [532] [2060, 2116, 2368, 2562, 3136, 6148, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 0 4 [532] [832, 1344, 2114, 3074, 3104, 6176, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [] [532])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 4 [532] ([2084, 2592, 3076, 6146, 6208] ++ [1092, 2240, 2624] ++ [2060, 2116, 2368, 2562, 3136, 6148, 6656] ++ [832, 1344, 2114, 3074, 3104, 6176, 7168])) := by
    apply (Classical.choose_spec (cover_form_goal 0 4 [532] ([2084, 2592, 3076, 6146, 6208] ++ [1092, 2240, 2624] ++ [2060, 2116, 2368, 2562, 3136, 6148, 6656] ++ [832, 1344, 2114, 3074, 3104, 6176, 7168]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532] [2084, 2592, 3076, 6146, 6208])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532] [1092, 2240, 2624])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532] [2060, 2116, 2368, 2562, 3136, 6148, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532] [832, 1344, 2114, 3074, 3104, 6176, 7168])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 4 [532] ([2084, 2592, 3076, 6146, 6208] ++ [1092, 2240, 2624] ++ [2060, 2116, 2368, 2562, 3136, 6148, 6656] ++ [832, 1344, 2114, 3074, 3104, 6176, 7168])
    [8, 24, 64, 4, 4, 4, 0, 2, 2, 10, 24, 10, 0, 24, 24, 4, 4, 66, 4, 4, 4, 4, 4, 0, 0, 24, 0, 24, 0, 0, 24, 24, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 24, 0, 0, 4, 4, 0, 0, 24, 24, 0, 0, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 0, 0, 4, 4, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 5 [532])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H2_R1
