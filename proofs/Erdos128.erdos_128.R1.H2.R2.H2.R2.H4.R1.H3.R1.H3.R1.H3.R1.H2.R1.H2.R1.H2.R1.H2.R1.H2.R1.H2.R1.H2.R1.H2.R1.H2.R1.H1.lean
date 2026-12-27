import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The two subsets of the side are disjoint by triangle freeness. -/

open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G P S b
  dsimp only
  intro hTF hHall
  let X : Set V := {x ∈ P | ∃ y ∈ S, G.Adj y x}
  let Z : Set V := {x ∈ P | ∃ z, S ⊆ G.neighborSet z ∧ G.Adj z x}
  let d := fun x => (G.neighborSet x).ncard
  let w := fun x => if b then (1 + ∑ y, d y) + d x else 1
  change ∑ x ∈ S.toFinite.toFinset, w x ≤ ∑ x ∈ X.toFinite.toFinset, w x at hHall
  change (∑ x ∈ S.toFinite.toFinset, w x) + (∑ x ∈ Z.toFinite.toFinset, w x) ≤
    ∑ x ∈ P.toFinite.toFinset, w x
  have hdisj : Disjoint X.toFinite.toFinset Z.toFinite.toFinset := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hz
    obtain ⟨_, y, hyS, hyx⟩ := (X.toFinite.mem_toFinset.mp hx)
    obtain ⟨_, z, hzS, hzx⟩ := (Z.toFinite.mem_toFinset.mp hz)
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF z) (hzS hyS) hzx hyx.ne hyx
  have hsub : X.toFinite.toFinset ∪ Z.toFinite.toFinset ⊆ P.toFinite.toFinset := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hz
    · exact P.toFinite.mem_toFinset.mpr (X.toFinite.mem_toFinset.mp hx).1
    · exact P.toFinite.mem_toFinset.mpr (Z.toFinite.mem_toFinset.mp hz).1
  calc
    _ ≤ (∑ x ∈ X.toFinite.toFinset, w x) + (∑ x ∈ Z.toFinite.toFinset, w x) :=
      Nat.add_le_add_right hHall _
    _ = ∑ x ∈ X.toFinite.toFinset ∪ Z.toFinite.toFinset, w x :=
      (Finset.sum_union hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub
