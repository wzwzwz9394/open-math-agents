import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count two disjoint sets in the reserve. Replacing either side with a
neighborhood also bounds the degree of every vertex of the opposite side. -/

open Set

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B
  dsimp only
  intro hTF hA hB hmax x a b hxa
  let T := (A ∪ B)ᶜ
  let C := G.neighborSet a ∩ G.neighborSet b
  let U := G.neighborSet x ∩ T
  have sideDisjoint (I : Set V) (hi : G.IsIndepSet I) (v : I) :
      Disjoint (G.neighborSet v) I := by
    refine Set.disjoint_left.mpr ?_
    intro y hvy hy
    exact hi v.property hy hvy.ne hvy
  have ha := sideDisjoint A hA a
  have hb := sideDisjoint B hB b
  have hCT : C ⊆ T := by
    intro y hy
    change y ∉ A ∪ B
    exact fun hy' => hy'.elim
      (fun h => Set.disjoint_left.mp ha hy.1 h)
      (fun h => Set.disjoint_left.mp hb hy.2 h)
  have hCU : Disjoint C U := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hu
    have hxy : G.Adj x y := hu.1
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF a) hxa.symm hy.1 hxy.ne hxy
  have hcover : C ∪ U ⊆ T :=
    Set.union_subset hCT Set.inter_subset_right
  have hcount := Set.ncard_le_ncard hcover T.toFinite
  rw [Set.ncard_union_eq hCU C.toFinite U.toFinite] at hcount
  have hdegA := hmax A (G.neighborSet a) hA
    (G.isIndepSet_neighborSet_of_triangleFree hTF a) ha.symm
  have hdegB := hmax (G.neighborSet b) B
    (G.isIndepSet_neighborSet_of_triangleFree hTF b) hB hb
  exact ⟨hcount, Nat.le_of_add_le_add_left hdegA, Nat.le_of_add_le_add_right hdegB⟩
