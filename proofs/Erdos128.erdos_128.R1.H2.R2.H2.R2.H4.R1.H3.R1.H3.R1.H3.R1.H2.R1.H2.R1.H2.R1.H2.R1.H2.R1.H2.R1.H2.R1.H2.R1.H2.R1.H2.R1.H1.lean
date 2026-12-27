import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Partition the vertex weights over the two sides and their complement. -/

open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ w A B S U
  let m := fun P : Set V => ∑ x ∈ P.toFinite.toFinset, w x
  change Disjoint A B → m S + m (A ∩ U) ≤ m A → m S + m (B ∩ U) ≤ m B →
    2 * m S + m U ≤ m (A ∪ B) + m (U ∩ (A ∪ B)ᶜ)
  intro hAB hA hB
  have add_union (X Y : Set V) (hXY : Disjoint X Y) : m (X ∪ Y) = m X + m Y := by
    have hd : Disjoint X.toFinite.toFinset Y.toFinite.toFinset := by
      exact Finset.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp hXY (X.toFinite.mem_toFinset.mp hx) (Y.toFinite.mem_toFinset.mp hy)
    dsimp only [m]
    rw [Set.Finite.toFinset_union X.toFinite Y.toFinite, Finset.sum_union hd]
  have hab : m (A ∪ B) = m A + m B := add_union A B hAB
  have huab : m (U ∩ (A ∪ B)) = m (A ∩ U) + m (B ∩ U) := by
    rw [inter_comm U, union_inter_distrib_right]
    exact add_union (A ∩ U) (B ∩ U) (hAB.mono inter_subset_left inter_subset_left)
  have hu : m U = m (U ∩ (A ∪ B)) + m (U ∩ (A ∪ B)ᶜ) := by
    have hu' := add_union (U ∩ (A ∪ B)) (U ∩ (A ∪ B)ᶜ)
      (disjoint_compl_right.mono inter_subset_right inter_subset_right)
    simpa only [← inter_union_distrib_left, union_compl_self, inter_univ] using hu'
  omega
