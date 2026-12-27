import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [832, 2308])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [578, 1104, 2624])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [1156, 2120, 2562, 6146, 6152, 6176, 6272, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [1296, 2084])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [578, 832, 1104, 1156, 1296, 2084, 2120, 2308, 2562, 2624, 6146, 6152, 6176, 6272, 6656])).mpr
  intro m hm ht
  have hparts : ([578, 832, 1104, 1156, 1296, 2084, 2120, 2308, 2562, 2624, 6146, 6152, 6176, 6272, 6656] : List Nat).all (fun m => ([832, 2308] ++ [578, 1104, 2624] ++ [1156, 2120, 2562, 6146, 6152, 6176, 6272, 6656] ++ [1296, 2084]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [832, 2308])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [578, 1104, 2624])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [1156, 2120, 2562, 6146, 6152, 6176, 6272, 6656])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [1296, 2084])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1
