import OMAReductions.R_Erdos627_erdos_627_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos627_erdos_627_R1_H2_R1.H2 := by
  classical
  intro n t D b G hD large
  have color : ∀ U : Finset (Fin n), ∃ c : ℕ, ∃ f : ↥U → Fin c,
      (∀ u v : ↥U, G.Adj u.val v.val → f u ≠ f v) ∧
      D * c ≤ b * U.card + D * t := by
    intro U
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases h : t < U.card
      · obtain ⟨B, sub, independent, cost⟩ := large U h
        have pos : 0 < B.card := Nat.pos_of_mul_pos_left (hD.trans_le cost)
        have cards : (U \ B).card + B.card = U.card := by
          rw [Finset.card_sdiff_of_subset sub, Nat.sub_add_cancel (Finset.card_le_card sub)]
        obtain ⟨c, f, proper, bound⟩ := ih (U \ B)
          ((Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr (by
            obtain ⟨x, hx⟩ := Finset.card_pos.mp pos
            exact ⟨x, sub hx, by simp [hx]⟩))
        refine ⟨c + 1, fun u => if hu : u.val ∈ B then 0 else
          (f ⟨u.val, Finset.mem_sdiff.mpr ⟨u.property, hu⟩⟩).succ, ?_, ?_⟩
        · intro u v adj
          dsimp only
          split <;> split
          · exact (independent _ ‹u.val ∈ B› _ ‹v.val ∈ B› adj).elim
          · exact (Fin.succ_ne_zero _).symm
          · exact Fin.succ_ne_zero _
          · intro eq
            exact proper _ _ adj (Fin.succ_injective _ eq)
        · rw [Nat.mul_succ, ← cards, Nat.mul_add]
          omega
      · refine ⟨Fintype.card ↥U, Fintype.equivFin ↥U, ?_, ?_⟩
        · intro u v adj eq
          exact adj.ne (congrArg Subtype.val ((Fintype.equivFin ↥U).injective eq))
        · rw [Fintype.card_coe]
          exact (Nat.mul_le_mul_left D (le_of_not_gt h)).trans (Nat.le_add_left _ _)
  obtain ⟨c, f, proper, bound⟩ := color Finset.univ
  exact ⟨c, ⟨fun u => f ⟨u, Finset.mem_univ _⟩, fun u v adj =>
    proper ⟨u, Finset.mem_univ _⟩ ⟨v, Finset.mem_univ _⟩ adj⟩, by simpa using bound⟩
