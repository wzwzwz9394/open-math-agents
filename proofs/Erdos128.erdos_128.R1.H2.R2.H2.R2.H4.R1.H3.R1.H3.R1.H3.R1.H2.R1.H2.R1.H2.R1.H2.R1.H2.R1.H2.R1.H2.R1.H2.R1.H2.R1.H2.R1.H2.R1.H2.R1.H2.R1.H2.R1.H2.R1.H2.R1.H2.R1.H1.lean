import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count the reserve union and compare two disjoint independent neighborhoods. -/

open Set

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B
  dsimp only
  intro hTF hmax x a b hxa hxb
  let N := G.neighborSet
  let T := (A ∪ B)ᶜ
  let U := N a ∩ T
  let W := N b ∩ T
  let X := N x ∩ T
  have disjointNeighbors (y : V) (hxy : G.Adj x y) : Disjoint (N x) (N y) := by
    refine Set.disjoint_left.mpr ?_
    intro z hxz hyz
    have hyz' : G.Adj y z := hyz
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF x) hxy hxz hyz'.ne hyz'
  have ha := disjointNeighbors a hxa
  have hb := disjointNeighbors b hxb
  have hD : Disjoint (U ∪ W) X := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hx
    exact hz.elim (fun hu => Set.disjoint_left.mp ha hx.1 hu.1)
      (fun hw => Set.disjoint_left.mp hb hx.1 hw.1)
  have hcover : (U ∪ W) ∪ X ⊆ T :=
    Set.union_subset (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
      Set.inter_subset_right
  have hbudget := Set.ncard_le_ncard hcover T.toFinite
  rw [Set.ncard_union_eq hD (U ∪ W).toFinite X.toFinite] at hbudget
  have hsum := Set.ncard_union_add_ncard_inter U W U.toFinite W.toFinite
  have hinter : (U ∩ W).ncard ≤ (N a ∩ N b).ncard :=
    Set.ncard_le_ncard (fun _ hz => ⟨hz.1.1, hz.2.1⟩) (N a ∩ N b).toFinite
  constructor
  · change U.ncard + W.ncard + X.ncard ≤ T.ncard + (N a ∩ N b).ncard
    omega
  · have ix := G.isIndepSet_neighborSet_of_triangleFree hTF x
    have ia := G.isIndepSet_neighborSet_of_triangleFree hTF (a : V)
    have ib := G.isIndepSet_neighborSet_of_triangleFree hTF (b : V)
    have boundA := hmax (N x) (N a) ix ia ha
    have boundB := hmax (N x) (N b) ix ib hb
    change (N x).ncard + max (N a).ncard (N b).ncard ≤ (A ∪ B).ncard
    omega
