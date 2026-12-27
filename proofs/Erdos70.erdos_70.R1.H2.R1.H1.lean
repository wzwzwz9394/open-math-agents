import OMAReductions.R_Erdos70_erdos_70_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R1_H2_R1.H1 := by
  intro β hβ r symm
  by_cases red : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → r x y z
  · haveI : Countable β.ToType := Cardinal.mk_le_aleph0_iff.mp (by
      rw [Cardinal.mk_toType]
      exact hβ)
    obtain ⟨e⟩ := Order.embedding_from_countable_to_dense β.ToType ℝ
    exact Or.inl ⟨e, fun _ _ _ _ _ _ a b c => red _ _ _ a b c⟩
  push Not at red
  obtain ⟨x, y, z, xy, yz, xz, blue⟩ := red
  right
  refine ⟨{x, y, z}, ?_, ?_⟩
  · rw [Cardinal.mk_insert (by simp [xy, xz]), Cardinal.mk_insert (by simp [yz]),
        Cardinal.mk_singleton]
    norm_num
  · have h₁ := symm x y z xy yz xz
    have h₂ := symm y x z xy.symm xz yz
    have h₃ := symm x z y xz yz.symm xy
    have h₄ := symm z x y xz.symm xy yz.symm
    intro a ha b hb c hc ab bc ac
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    clear symm
    grind
