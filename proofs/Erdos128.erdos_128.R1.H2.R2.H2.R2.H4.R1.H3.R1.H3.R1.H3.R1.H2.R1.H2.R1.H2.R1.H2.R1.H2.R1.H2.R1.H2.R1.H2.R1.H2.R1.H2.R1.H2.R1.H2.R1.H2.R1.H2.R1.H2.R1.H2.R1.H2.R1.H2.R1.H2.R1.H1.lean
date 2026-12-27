import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! On each side, combine the common-neighbor budget with disjointness of the two cross neighborhoods. -/

open Set

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B
  dsimp only
  intro hTF hA hB hAB budget x a b hxa hxb hreserve
  let N := G.neighborSet
  let T := (A ∪ B)ᶜ
  let Z := N a ∩ N b
  let X : Set V := {↑a, ↑b}
  have nonempty : X ≠ ∅ := by
    intro h
    have ha : (a : V) ∈ X := by simp [X]
    simp [h] at ha
  have hdisjA : Disjoint (N a) A := by
    refine Set.disjoint_left.mpr ?_
    intro r hrN hrA
    exact hA a.2 hrA (G.ne_of_adj hrN) hrN
  have hdisjB : Disjoint (N b) B := by
    refine Set.disjoint_left.mpr ?_
    intro r hrN hrB
    exact hB b.2 hrB (G.ne_of_adj hrN) hrN
  have hcommon : {r ∈ T | ∀ y ∈ X, G.Adj y r} = Z := by
    ext r
    constructor
    · intro hr
      exact ⟨hr.2 a (by simp [X]), hr.2 b (by simp [X])⟩
    · intro hr
      refine ⟨?_, ?_⟩
      · exact fun hP => hP.elim (Set.disjoint_left.mp hdisjA hr.1)
          (Set.disjoint_left.mp hdisjB hr.2)
      · intro y hy
        simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact hr.1
        · exact hr.2
  have boundA := budget A (Or.inl rfl) X nonempty
  have boundB := budget B (Or.inr rfl) X nonempty
  rw [hcommon] at boundA boundB
  have setA : N b ∩ A ⊆ {r ∈ A | ∃ y ∈ X, G.Adj y r} := by
    intro r hr
    exact ⟨hr.2, b, by simp [X], hr.1⟩
  have setB : N a ∩ B ⊆ {r ∈ B | ∃ y ∈ X, G.Adj y r} := by
    intro r hr
    exact ⟨hr.2, a, by simp [X], hr.1⟩
  have countA := Set.ncard_le_ncard setA
  have countB := Set.ncard_le_ncard setB
  have disjointNeighbors {s t : V} (hst : G.Adj s t) : Disjoint (N s) (N t) := by
    refine Set.disjoint_left.mpr ?_
    intro r hrs hrt
    exact G.isIndepSet_neighborSet_of_triangleFree hTF r hrs.symm hrt.symm hst.ne hst
  have packSide (C : Set V) {s t : V} (hst : G.Adj s t) :
      (N s ∩ C).ncard + (N t ∩ C).ncard ≤ C.ncard := by
    have hd : Disjoint (N s ∩ C) (N t ∩ C) :=
      (disjointNeighbors hst).mono inter_subset_left inter_subset_left
    rw [← Set.ncard_union_eq hd]
    exact Set.ncard_le_ncard (union_subset inter_subset_right inter_subset_right)
  have packA := packSide A hxb.symm
  have packB := packSide B hxa.symm
  have addSupBound {a b c d : ℕ} (hb : a + b ≤ d) (hc : a + c ≤ d) :
      a + (b ⊔ c) ≤ d := by
    rw [← Nat.add_max_add_left]
    exact Nat.max_le_of_le_of_le hb hc
  have maxA : (N b ∩ A).ncard + (Z.ncard ⊔ (N x ∩ A).ncard) ≤ A.ncard := by
    exact addSupBound (by omega) packA
  have maxB : (N a ∩ B).ncard + (Z.ncard ⊔ (N x ∩ B).ncard) ≤ B.ncard := by
    exact addSupBound (by omega) packB
  have splitDegree (Y C D : Set V) (hd : Disjoint Y C) :
      Y.ncard ≤ (Y ∩ D).ncard + (Y ∩ (C ∪ D)ᶜ).ncard := by
    have hs : Y ⊆ (Y ∩ D) ∪ (Y ∩ (C ∪ D)ᶜ) := by
      intro r hr
      by_cases h : r ∈ D
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, fun hu => hu.elim (Set.disjoint_left.mp hd hr) h⟩
    exact (Set.ncard_le_ncard hs).trans (Set.ncard_union_le ..)
  have degA := splitDegree (N a) A B hdisjA
  have degB := splitDegree (N b) B A hdisjB
  rw [Set.union_comm B A] at degB
  change (N a).ncard ≤ (N a ∩ B).ncard + (N a ∩ T).ncard at degA
  change (N b).ncard ≤ (N b ∩ A).ncard + (N b ∩ T).ncard at degB
  have total := Set.ncard_add_ncard_compl (A ∪ B)
  rw [Set.ncard_union_eq hAB, Nat.card_eq_fintype_card] at total
  change A.ncard + B.ncard + T.ncard = Fintype.card V at total
  change (N a ∩ T).ncard + (N b ∩ T).ncard + (N x ∩ T).ncard ≤ T.ncard + Z.ncard at hreserve
  change (N a).ncard + (N b).ncard + (N x ∩ T).ncard +
    (Z.ncard ⊔ (N x ∩ A).ncard) + (Z.ncard ⊔ (N x ∩ B).ncard) ≤ Fintype.card V + Z.ncard
  omega
