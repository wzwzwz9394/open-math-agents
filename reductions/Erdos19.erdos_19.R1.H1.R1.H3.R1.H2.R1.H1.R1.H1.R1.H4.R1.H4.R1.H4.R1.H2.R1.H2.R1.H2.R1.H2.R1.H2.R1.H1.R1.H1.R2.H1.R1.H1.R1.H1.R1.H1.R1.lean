import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [52, 524] [578, 2240])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [52, 524] [832, 2180, 2688])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [52, 524] [1092, 1312, 2320])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [52, 524] [1104, 1288, 2592])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 3 [52, 524] [578, 832, 1092, 1104, 1288, 1312, 2180, 2240, 2320, 2592, 2688])).mpr
  intro m hm ht
  have hparts : ([578, 832, 1092, 1104, 1288, 1312, 2180, 2240, 2320, 2592, 2688] : List Nat).all (fun m => ([578, 2240] ++ [832, 2180, 2688] ++ [1092, 1312, 2320] ++ [1104, 1288, 2592]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 524] [578, 2240])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 524] [832, 2180, 2688])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 524] [1092, 1312, 2320])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [52, 524] [1104, 1288, 2592])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
