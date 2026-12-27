import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Compare the nonedge neighborhood union with the degree sums on the two root edges. -/

open Set
open Fintype (card)

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G a t y
  dsimp only
  intro ha ht hunion hea het
  have hsize := Set.ncard_union_add_ncard_inter (G.neighborSet a) (G.neighborSet t)
  refine ⟨(Set.ncard_pos (toFinite _)).mpr ⟨y, ha.symm, ht.symm⟩, ?_⟩
  exact max_lt_iff.mpr ⟨by omega, by omega⟩
