import OMAReductions.R_Erdos1035_erdos_1035_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1035_erdos_1035_R1_H2_R1.H1 := by
  classical
  intro A inst R t h
  obtain ⟨left, right, mix⟩ := h
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
  intro S
  by_cases small : S.card ≤ t
  · exact left S small
  let N := Finset.univ.filter fun y => ∃ x ∈ S, R x y
  change S.card ≤ N.card
  have miss : ∀ x ∈ S, ∀ y ∈ Nᶜ, ¬ R x y := by
    intro x hx y hy hxy
    exact (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x, hx, hxy⟩)
  have bound : Nᶜ.card ≤ t := by
    by_contra! large
    obtain ⟨x, hx, y, hy, hxy⟩ := mix S Nᶜ (lt_of_not_ge small) large
    exact miss x hx y hy hxy
  have size : Nᶜ.card ≤ Sᶜ.card := by
    refine (right Nᶜ bound).trans (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_compl.mpr fun hs => miss x hs y hy hxy
  have := S.card_add_card_compl
  have := N.card_add_card_compl
  omega
