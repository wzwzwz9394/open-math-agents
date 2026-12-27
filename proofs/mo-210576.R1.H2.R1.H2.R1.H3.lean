import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1

-- Credit: @amp2600. Hall matching for the doubled centers of @bigdegenenergy.
open Finset

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1.H3 := by
  intro V _ _ G _ C hC hall
  classical
  let t (i : ↥C × Fin 2) := (univ : Finset {u : V // u ∉ C}).filter
    fun u => G.Adj u.val i.1.val
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have onto : Function.Surjective f := by
    apply ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, ?_⟩).2
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl (· ∈ C)]
    simp only [Fintype.card_coe]
    omega
  let D (u v : V) := ∃ i, (f i).val = u ∧ i.1.val = v
  have src {u v : V} (h : D u v) : u ∉ C := by
    obtain ⟨i, rfl, _⟩ := h
    exact (f i).property
  have dst {u v : V} (h : D u v) : v ∈ C := by
    obtain ⟨i, _, rfl⟩ := h
    exact i.1.property
  have edge {u v : V} (h : D u v) : G.Adj u v := by
    obtain ⟨i, rfl, rfl⟩ := h
    exact (mem_filter.mp (hf i)).2
  let g (u v : V) : ZMod 3 := (if D u v then 1 else 0) - (if D v u then 1 else 0)
  have uniqueRow (i : ↥C × Fin 2) (v : V) :
      g (f i).val v = if i.1.val = v then 1 else 0 := by
    have back : ¬ D v (f i).val := fun h => (f i).property (dst h)
    have front : D (f i).val v ↔ i.1.val = v := by
      refine ⟨?_, fun h => ⟨i, rfl, h⟩⟩
      rintro ⟨j, hj, hv⟩
      have e := hinj (Subtype.ext hj)
      exact e ▸ hv
    simp [g, back, front]
  have skew (u v : V) : g v u = -g u v := by simp only [g, neg_sub]
  refine ⟨g, ⟨⟨?_, skew⟩, ?_⟩, ?_⟩
  · intro u v h
    by_cases a : D u v
    · exact edge a
    by_cases b : D v u
    · exact (edge b).symm
    simp [g, a, b] at h
  · intro v
    by_cases hv : v ∈ C
    · let c : ↥C := ⟨v, hv⟩
      let x := (f (c, 0)).val
      let y := (f (c, 1)).val
      have ne : x ≠ y := by
        intro e
        have h : (c, (0 : Fin 2)) = (c, 1) := hinj (Subtype.ext e)
        simp at h
      have col (u : V) : g u v = (if x = u then 1 else 0) + (if y = u then 1 else 0) := by
        have back : ¬ D v u := fun h => src h hv
        have front : D u v ↔ x = u ∨ y = u := by
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨w, j⟩, e, h⟩
            have hw : w = c := Subtype.ext h
            subst w
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
            · exact .inl e
            · exact .inr e
          · rintro (h | h)
            · exact ⟨(c,0), h, rfl⟩
            · exact ⟨(c,1), h, rfl⟩
        by_cases hx : x = u
        · subst u
          simp [g, back, front, Ne.symm ne]
        · simp [g, back, front, hx]
      simp_rw [col]
      simp [sum_add_distrib, one_add_one_eq_two]
    · obtain ⟨i, hi⟩ := onto ⟨v, hv⟩
      have e : (f i).val = v := congrArg Subtype.val hi
      rw [← e]
      simp_rw [skew (f i).val, uniqueRow]
      rw [sum_neg_distrib]
      simp
      decide
  · have cost (v : V) : (univ.filter fun u => g v u = 1).card = if v ∉ C then 1 else 0 := by
      by_cases hv : v ∈ C
      · have no (u : V) : g v u ≠ 1 := by
          have hn : ¬ D v u := fun h => src h hv
          by_cases h : D u v <;> simp [g, hn, h]
          decide
        simp [no, hv]
      · obtain ⟨i, hi⟩ := onto ⟨v, hv⟩
        have e : (f i).val = v := congrArg Subtype.val hi
        rw [if_pos hv, ← e]
        have row : (univ.filter fun u => g (f i).val u = 1) = {i.1.val} := by
          ext u
          by_cases h : i.1.val = u
          · subst u
            simp [uniqueRow]
          · simp [uniqueRow, h, Ne.symm h]
        rw [row, card_singleton]
    simp_rw [cost]
    rw [sum_boole, ← Fintype.card_subtype, Fintype.card_subtype_compl (· ∈ C)]
    simp only [Fintype.card_coe, Nat.cast_id]
    omega
