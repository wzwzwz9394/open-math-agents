import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the combined side neighbors of two vertices with a shared reserve. -/

open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G w A B
  let N := G.neighborSet
  let P := A ∪ B
  let T := Pᶜ
  let U := fun S : Set V => {x | ∃ z, S ⊆ N z ∧ G.Adj z x}
  let m := fun Q : Set V => ∑ a ∈ Q.toFinite.toFinset, w a
  change G.CliqueFree 3 → Disjoint A B →
    (∀ S, S ⊆ T → G.IsIndepSet S →
      m S + m (A ∩ U S) ≤ m A ∧ m S + m (B ∩ U S) ≤ m B) →
    ∀ x y, 2 * m (N x ∩ N y ∩ T) + m (P ∩ (N x ∪ N y)) ≤ m P
  intro hTF hAB hSide x y
  have add_union (X Y : Set V) (hXY : Disjoint X Y) : m (X ∪ Y) = m X + m Y := by
    have hd : Disjoint X.toFinite.toFinset Y.toFinite.toFinset := by
      exact Finset.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp hXY (X.toFinite.mem_toFinset.mp hx) (Y.toFinite.mem_toFinset.mp hy)
    dsimp only [m]
    rw [Set.Finite.toFinset_union X.toFinite Y.toFinite, Finset.sum_union hd]
  let S := N x ∩ N y ∩ T
  have hx : S ⊆ N x := inter_subset_left.trans inter_subset_left
  have hy : S ⊆ N y := inter_subset_left.trans inter_subset_right
  have hI : G.IsIndepSet S := by
    intro a ha c hc hac
    exact G.isIndepSet_neighborSet_of_triangleFree hTF x (hx ha) (hx hc) hac
  have hUnion : N x ∪ N y ⊆ U S :=
    union_subset (fun a ha => ⟨x, hx, ha⟩) (fun a ha => ⟨y, hy, ha⟩)
  have hMass : m (P ∩ (N x ∪ N y)) ≤ m (P ∩ U S) := by
    apply Finset.sum_le_sum_of_subset
    intro a ha
    exact (P ∩ U S).toFinite.mem_toFinset.mpr
      (inter_subset_inter_right P hUnion ((P ∩ (N x ∪ N y)).toFinite.mem_toFinset.mp ha))
  obtain ⟨hA, hB⟩ := hSide S inter_subset_right hI
  have hBudget : 2 * m S + m (P ∩ U S) ≤ m P := by
    change 2 * m S + m ((A ∪ B) ∩ U S) ≤ m (A ∪ B)
    rw [add_union A B hAB, union_inter_distrib_right,
      add_union (A ∩ U S) (B ∩ U S) (hAB.mono inter_subset_left inter_subset_left)]
    omega
  exact (Nat.add_le_add_left hMass _).trans hBudget
