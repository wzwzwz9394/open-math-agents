import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [704, 2306])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [1092, 2180, 2320])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [1216, 2114, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560] [1284, 1288])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [704, 1092, 1216, 1284, 1288, 2114, 2180, 2306, 2320, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328])).mpr
  intro m hm ht
  have hparts : ([704, 1092, 1216, 1284, 1288, 2114, 2180, 2306, 2320, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328] : List Nat).all (fun m => ([704, 2306] ++ [1092, 2180, 2320] ++ [1216, 2114, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328] ++ [1284, 1288]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [704, 2306])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [1092, 2180, 2320])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [1216, 2114, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560] [1284, 1288])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1
