import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Charge the common neighbors in the remainder against both sides. -/

open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
    ∀ X : Set V, X.Nonempty →
      2 * m {a ∈ T | ∀ x ∈ X, G.Adj x a} + m {a ∈ P | ∃ x ∈ X, G.Adj x a} ≤ m P
  intro hTF hAB hSide X ⟨x, hx⟩
  have add_union (Y Z : Set V) (hYZ : Disjoint Y Z) : m (Y ∪ Z) = m Y + m Z := by
    have hd : Disjoint Y.toFinite.toFinset Z.toFinite.toFinset := by
      exact Finset.disjoint_left.mpr fun a ha hb =>
        Set.disjoint_left.mp hYZ (Y.toFinite.mem_toFinset.mp ha) (Z.toFinite.mem_toFinset.mp hb)
    dsimp only [m]
    rw [Set.Finite.toFinset_union Y.toFinite Z.toFinite, Finset.sum_union hd]
  let S : Set V := {a ∈ T | ∀ y ∈ X, G.Adj y a}
  let W : Set V := {a ∈ P | ∃ y ∈ X, G.Adj y a}
  have hS (y : V) (hy : y ∈ X) : S ⊆ N y := fun _ ha => ha.2 y hy
  have hI : G.IsIndepSet S := by
    intro a ha b hb hab
    exact G.isIndepSet_neighborSet_of_triangleFree hTF x (hS x hx ha) (hS x hx hb) hab
  have hW : W ⊆ P ∩ U S := by
    rintro a ⟨ha, y, hy, hAdj⟩
    exact ⟨ha, y, hS y hy, hAdj⟩
  have hMass : m W ≤ m (P ∩ U S) := by
    apply Finset.sum_le_sum_of_subset
    intro a ha
    exact (P ∩ U S).toFinite.mem_toFinset.mpr (hW (W.toFinite.mem_toFinset.mp ha))
  obtain ⟨hA, hB⟩ := hSide S (fun _ ha => ha.1) hI
  have hBudget : 2 * m S + m (P ∩ U S) ≤ m P := by
    change 2 * m S + m ((A ∪ B) ∩ U S) ≤ m (A ∪ B)
    rw [add_union A B hAB, union_inter_distrib_right,
      add_union (A ∩ U S) (B ∩ U S) (hAB.mono inter_subset_left inter_subset_left)]
    omega
  exact (Nat.add_le_add_left hMass _).trans hBudget
