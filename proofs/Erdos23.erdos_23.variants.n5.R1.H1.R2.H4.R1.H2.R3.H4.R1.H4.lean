import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H2_R3_H4_R1

-- Credit: @theSoenke

/-! The two finite ranges of the type-table check hold by kernel reduction. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H2_R3_H4_R1.H4 := by
  unfold OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2_H4_R1_H2_R3_H4_R1.H4
  constructor <;> decide +kernel

