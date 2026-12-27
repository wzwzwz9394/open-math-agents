import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [524, 592] [1092, 2368, 2592, 3074, 3088, 3200, 7168])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [524, 592] [1060, 2180])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [524, 592] [1284, 2114, 6160, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [524, 592] [1312, 2068])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 3 [524, 592] [1060, 1092, 1284, 1312, 2068, 2114, 2180, 2368, 2592, 3074, 3088, 3200, 6160, 6272, 7168])).mpr
  intro m hm ht
  have hparts : ([1060, 1092, 1284, 1312, 2068, 2114, 2180, 2368, 2592, 3074, 3088, 3200, 6160, 6272, 7168] : List Nat).all (fun m => ([1092, 2368, 2592, 3074, 3088, 3200, 7168] ++ [1060, 2180] ++ [1284, 2114, 6160, 6272] ++ [1312, 2068]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 592] [1092, 2368, 2592, 3074, 3088, 3200, 7168])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 592] [1060, 2180])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 592] [1284, 2114, 6160, 6272])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 592] [1312, 2068])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1
