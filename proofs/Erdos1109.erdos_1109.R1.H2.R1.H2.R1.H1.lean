import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R1.H1 := by
  classical
  intro A
  let P (S : Finset ℕ) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → a = c ∨ a = d
  let F := A.powerset.filter P
  have hF : F.Nonempty := ⟨∅, by simp [F, P]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hsub, hsid⟩ := Finset.mem_filter.mp hB
  have hBA := Finset.mem_powerset.mp hsub
  refine ⟨B, hBA, ?_, hsid⟩
  let T := B ×ˢ B ×ˢ B
  let U := T.image (fun t => t.2.1 + t.2.2 - t.1)
  let V := T.image (fun t => (t.2.1 + t.2.2) / 2)
  have cover : A ⊆ U ∪ V := by
    intro x hx
    by_contra hout
    have hit (b c d : ℕ) (hb : b ∈ insert x B) (hc : c ∈ B) (hd : d ∈ B)
        (he : x + b = c + d) : False := by
      apply hout
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(c,c,d), by simp [T, hc, hd], by dsimp; omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(b,c,d), by simp [T, hb', hc, hd], by dsimp; omega⟩)
    have hn : x ∉ B := fun h => hit x x x (by simp) h h rfl
    have hp : P (insert x B) := by
      intro a ha b hb c hc d hd he
      by_contra bad
      have hab : a ∈ B ∧ b ∈ B := by
        have hc' : c ≠ a ∧ c ≠ b := by omega
        have hd' : d ≠ a ∧ d ≠ b := by omega
        constructor
        · rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact (hit b c d hb (Finset.mem_of_mem_insert_of_ne hc hc'.1)
              (Finset.mem_of_mem_insert_of_ne hd hd'.1) he).elim
          · exact ha'
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (hit a c d ha (Finset.mem_of_mem_insert_of_ne hc hc'.2)
              (Finset.mem_of_mem_insert_of_ne hd hd'.2) (by omega)).elim
          · exact hb'
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact hit d a b hd hab.1 hab.2 he.symm
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact hit c a b hc hab.1 hab.2 (by omega)
      exact bad (hsid a hab.1 b hab.2 c hc' d hd' he)
    have hle := hmax (insert x B) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hBA), hp⟩)
    rw [Finset.card_insert_of_notMem hn] at hle
    omega
  calc
    A.card ≤ (U ∪ V).card := Finset.card_le_card cover
    _ ≤ U.card + V.card := Finset.card_union_le _ _
    _ ≤ T.card + T.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by simp only [T, Finset.card_product]; ring
