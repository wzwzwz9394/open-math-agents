import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The three neighborhoods are disjoint inside the two independent sides. -/

open Set

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B C a t y
  dsimp only
  intro hTF hA hB hC ha ht hya hyt
  let U := G.neighborSet a ∩ C
  let W := G.neighborSet t ∩ C
  let Y := G.neighborSet y ∩ C
  change U.ncard + W.ncard + Y.ncard ≤ C.ncard
  have huw : Disjoint U W := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨hax, hx⟩ ⟨htx, _⟩
    rcases hC hx with hxA | hxB
    · exact hA ha hxA (SimpleGraph.Adj.ne hax) hax
    · exact hB ht hxB (SimpleGraph.Adj.ne htx) htx
  have hxy : ∀ {v}, G.Adj y v → Disjoint (G.neighborSet v ∩ C) Y := by
    intro v hv
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨hvx, _⟩ ⟨hyx, _⟩
    exact G.isIndepSet_neighborSet_of_triangleFree hTF y hv hyx (SimpleGraph.Adj.ne hvx) hvx
  have huwy : Disjoint (U ∪ W) Y := disjoint_union_left.mpr ⟨hxy hya, hxy hyt⟩
  rw [← Set.ncard_union_eq huw, ← Set.ncard_union_eq huwy]
  exact Set.ncard_le_ncard (union_subset (union_subset inter_subset_right inter_subset_right)
    inter_subset_right)
