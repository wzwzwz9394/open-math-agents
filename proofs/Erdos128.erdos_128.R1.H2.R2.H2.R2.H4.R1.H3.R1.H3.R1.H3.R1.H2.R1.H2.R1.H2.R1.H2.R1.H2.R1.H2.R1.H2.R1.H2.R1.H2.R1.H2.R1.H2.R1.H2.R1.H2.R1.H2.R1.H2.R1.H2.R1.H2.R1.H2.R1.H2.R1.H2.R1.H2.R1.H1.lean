import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Triangle-freeness separates the two unions on each side. -/

open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B w
  dsimp only
  intro hTF budget C hC X hX
  let Y : Set V := {a ∈ C | ∃ y, G.Adj y a ∧ ∀ x ∈ X, G.Adj y x}
  let Z : Set V := {a ∈ C | ∃ x ∈ X, G.Adj x a}
  let R : Set V := {a ∈ (A ∪ B)ᶜ | ∀ x ∈ X, G.Adj x a}
  let m (Q : Set V) := ∑ a ∈ Q.toFinite.toFinset, w a
  change (m R ⊔ m Y) + m Z ≤ m C
  have hDisjoint : Disjoint Y Z := by
    refine Set.disjoint_left.mpr ?_
    rintro a ⟨_, y, hya, hy⟩ ⟨_, x, hx, hxa⟩
    exact G.isIndepSet_neighborSet_of_triangleFree hTF y
      (hy x hx) hya hxa.ne hxa
  have hUnion : Y ∪ Z ⊆ C := by
    intro a ha
    exact ha.elim (fun h => h.1) (fun h => h.1)
  have hDisjFin : Disjoint Y.toFinite.toFinset Z.toFinite.toFinset :=
    Finset.disjoint_left.mpr fun a ha hz =>
      Set.disjoint_left.mp hDisjoint (Y.toFinite.mem_toFinset.mp ha)
        (Z.toFinite.mem_toFinset.mp hz)
  have hAdd : m (Y ∪ Z) = m Y + m Z := by
    dsimp only [m]
    rw [Set.Finite.toFinset_union Y.toFinite Z.toFinite, Finset.sum_union hDisjFin]
  have hWeight : m (Y ∪ Z) ≤ m C := by
    apply Finset.sum_le_sum_of_subset
    intro a ha
    exact C.toFinite.mem_toFinset.mpr (hUnion ((Y ∪ Z).toFinite.mem_toFinset.mp ha))
  obtain ⟨x, _⟩ := Set.nonempty_iff_ne_empty.mpr hX
  have hReserve : m R + m Z ≤ m C :=
    le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) _) (budget C hC X hX x)
  rw [add_comm, ← Nat.add_max_add_left]
  exact Nat.max_le_of_le_of_le (by omega) (by omega)
