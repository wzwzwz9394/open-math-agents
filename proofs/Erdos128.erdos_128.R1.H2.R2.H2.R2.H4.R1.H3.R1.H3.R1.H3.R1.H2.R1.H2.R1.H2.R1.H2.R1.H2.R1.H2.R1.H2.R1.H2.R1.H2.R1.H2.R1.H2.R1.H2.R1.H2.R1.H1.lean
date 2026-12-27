import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use common neighbors and weighted Hall bounds to control each side. -/

open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G w T C
  let N := G.neighborSet
  let F := fun X : Set V => {a ∈ C | ∃ x ∈ X, G.Adj x a}
  let m := fun Q : Set V => ∑ a ∈ Q.toFinite.toFinset, w a
  change G.CliqueFree 3 →
    (∀ S, S ⊆ T → G.IsIndepSet S →
      m S ≤ m (F S) ∧ m S + m {a ∈ C | ∃ z, S ⊆ N z ∧ G.Adj z a} ≤ m C) →
    ∀ X : Set V, X.Nonempty →
      m {a ∈ T | ∀ x ∈ X, G.Adj x a} + m (F X) ≤ m C ∧
      ∀ Y, Y ⊆ X ∩ T → G.IsIndepSet Y → m Y ≤ m (F X)
  intro hTriangleFree hSide X ⟨x, hx⟩
  have mass_mono {U W : Set V} (h : U ⊆ W) : m U ≤ m W := by
    apply Finset.sum_le_sum_of_subset
    intro a ha
    exact W.toFinite.mem_toFinset.mpr (h (U.toFinite.mem_toFinset.mp ha))
  let S : Set V := {a ∈ T | ∀ z ∈ X, G.Adj z a}
  have hCommon (z : V) (hz : z ∈ X) : S ⊆ N z := fun _ ha => ha.2 z hz
  have hIndependent : G.IsIndepSet S := by
    intro a ha b hb hab
    exact G.isIndepSet_neighborSet_of_triangleFree hTriangleFree x
      (hCommon x hx ha) (hCommon x hx hb) hab
  constructor
  · have hExcluded : F X ⊆ {a ∈ C | ∃ z, S ⊆ N z ∧ G.Adj z a} := by
      rintro a ⟨ha, z, hz, hza⟩
      exact ⟨ha, z, hCommon z hz, hza⟩
    exact (Nat.add_le_add_left (mass_mono hExcluded) _).trans
      (hSide S (fun _ ha => ha.1) hIndependent).2
  · intro Y hY hIndependentY
    have hCovered : F Y ⊆ F X := by
      rintro a ⟨ha, y, hy, hya⟩
      exact ⟨ha, y, (hY hy).1, hya⟩
    exact (hSide Y (fun y hy => (hY hy).2) hIndependentY).1.trans (mass_mono hCovered)
