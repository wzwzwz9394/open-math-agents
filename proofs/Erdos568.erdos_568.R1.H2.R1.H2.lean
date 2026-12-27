import OMAReductions.R_Erdos568_erdos_568_R1_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R1_H2_R1.H2 := by
  intro n N H C P pool core
  have embed (U : Finset (Fin n)) :
      ∃ g : U → Fin N, Function.Injective g ∧ (∀ x, g x ∈ P) ∧
        ∀ x y : U, H.Adj x y → ¬ C.Adj (g x) (g y) := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases hd : ∀ x ∈ U, 3 ≤ (U.filter (H.Adj x)).card
      · exact core U hd
      push_neg at hd
      obtain ⟨x, hx, low⟩ := hd
      let V := U.erase x
      obtain ⟨g, inj, inside, blue⟩ := ih V (Finset.erase_ssubset hx)
      let S := V.attach.filter fun y : V => H.Adj x y.val
      have small : S.card ≤ 2 := by
        have bound : S.card ≤ (U.filter (H.Adj x)).card := by
          apply Finset.card_le_card_of_injOn Subtype.val
          · intro y hy
            exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp y.property).2,
              (Finset.mem_filter.mp hy).2⟩
          · exact Subtype.val_injective.injOn
        omega
      have many := pool (S.image g) (by
        intro a ha
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha
        exact inside y) (Finset.card_image_le.trans small)
      have few : (V.attach.image g).card < n := by
        apply lt_of_le_of_lt Finset.card_image_le
        rw [Finset.card_attach]
        exact (Finset.card_lt_card (Finset.erase_ssubset hx)).trans_le
          (by simpa using Finset.card_le_univ U)
      obtain ⟨z, hz, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card (few.trans_le many)
      obtain ⟨zp, good⟩ := Finset.mem_filter.mp hz
      have ne (y : V) : z ≠ g y := fun e =>
        fresh (Finset.mem_image.mpr ⟨y, V.mem_attach y, e.symm⟩)
      have ok (y : V) (h : H.Adj x y) : ¬ C.Adj z (g y) :=
        good _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨V.mem_attach y, h⟩, rfl⟩)
      let f (y : U) := if h : y.val = x then z else
        g ⟨y, Finset.mem_erase.mpr ⟨h, y.property⟩⟩
      refine ⟨f, ?_, ?_, ?_⟩
      · intro a b
        unfold f
        split <;> split
        · intro _
          exact Subtype.ext (by grind)
        · exact fun e => (ne _ e).elim
        · exact fun e => (ne _ e.symm).elim
        · exact fun e => Subtype.ext (congrArg (fun y : V => y.val) (inj e))
      · intro a
        unfold f
        split
        · exact zp
        · exact inside _
      · intro a b h
        unfold f
        split <;> split
        · exact (h.ne (by grind)).elim
        · apply ok
          simpa only [← ‹a.val = x›] using h
        · intro e
          exact ok _ (by simpa only [← ‹b.val = x›] using h.symm) e.symm
        · exact blue _ _ h
  obtain ⟨g, inj, _, blue⟩ := embed Finset.univ
  exact ⟨fun x => g ⟨x, Finset.mem_univ _⟩,
    fun _ _ e => congrArg Subtype.val (inj e), fun _ _ h => blue _ _ h⟩
