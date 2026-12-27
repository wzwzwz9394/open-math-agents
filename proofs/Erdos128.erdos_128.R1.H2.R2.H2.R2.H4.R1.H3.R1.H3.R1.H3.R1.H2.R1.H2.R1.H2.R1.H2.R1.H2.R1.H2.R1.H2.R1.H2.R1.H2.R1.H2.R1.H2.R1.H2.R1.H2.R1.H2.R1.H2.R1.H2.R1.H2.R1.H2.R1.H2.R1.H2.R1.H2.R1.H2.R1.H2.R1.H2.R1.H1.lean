import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Pack the union of the endpoint neighborhoods with the neighbors of their common neighbors. -/

open Set

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G a t W
  dsimp only
  intro hTF
  let N := G.neighborSet
  let U := (N a ∪ N t) ∩ W
  let C := {x ∈ W | ∃ j ∈ N a ∩ N t, G.Adj j x}
  have hdis : Disjoint U C := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hC
    obtain ⟨_, j, ⟨hja, hjt⟩, hjx⟩ := hC
    rcases hx.1 with hx | hx
    · exact (G.isIndepSet_neighborSet_of_triangleFree hTF a hja hx)
        (SimpleGraph.Adj.ne hjx) hjx
    · exact (G.isIndepSet_neighborSet_of_triangleFree hTF t hjt hx)
        (SimpleGraph.Adj.ne hjx) hjx
  have hsub : U ∪ C ⊆ W := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.2
    · exact hx.1
  have hbound := Set.ncard_le_ncard hsub
  rwa [Set.ncard_union_eq hdis] at hbound
