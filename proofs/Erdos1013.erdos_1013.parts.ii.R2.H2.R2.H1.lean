import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R2

open SimpleGraph Erdos1013

private def sizes (k : ℕ) : Set ℕ :=
  {n | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}

-- Delete the last color class. Any cheaper coloring of the remaining
-- vertices would extend to a cheaper coloring of the original graph.
private theorem descendSize {k n : ℕ} (hn : n ∈ sizes (k + 1)) :
    ∃ m ∈ sizes k, m ≤ n := by
  classical
  obtain ⟨G, ht, hg⟩ := hn
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hg.le
  let S := {x : Fin n // (c x).val < k}
  let m := Fintype.card S
  let e : S ≃ Fin m := Fintype.equivFin S
  let f : Fin m ↪ Fin n := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let H := G.comap f
  refine ⟨m, ⟨H, ht.comap (SimpleGraph.Embedding.comap f G).isContained, ?_⟩,
    by simpa using Fintype.card_le_of_injective f f.injective⟩
  apply le_antisymm
  · apply chromaticNumber_le_iff_colorable.mpr
    refine ⟨Coloring.mk (fun i => ⟨(c (f i)).val, (e.symm i).property⟩) ?_⟩
    intro i j hij he
    exact c.valid (show G.Adj (f i) (f j) from hij) (Fin.ext (congrArg (@Fin.val k) he))
  · apply le_chromaticNumber_iff_colorable.mpr
    rintro r ⟨d⟩
    let a : Fin n → Fin (r + 1) := fun x =>
      if h : (c x).val < k then (d (e ⟨x, h⟩)).succ else 0
    have ha : G.Colorable (r + 1) := by
      refine ⟨Coloring.mk a ?_⟩
      intro x y hxy
      dsimp [a]
      split <;> split
      · rename_i hx hy
        have h : H.Adj (e ⟨x, hx⟩) (e ⟨y, hy⟩) := by
          change G.Adj (e.symm (e ⟨x, hx⟩)).val (e.symm (e ⟨y, hy⟩)).val
          simpa using hxy
        exact fun he => d.valid h (Fin.succ_injective _ he)
      · exact Fin.succ_ne_zero _
      · exact Ne.symm (Fin.succ_ne_zero _)
      · exact False.elim (c.valid hxy (Fin.ext (by omega)))
    exact Nat.le_of_succ_le_succ (le_chromaticNumber_iff_colorable.mp hg.ge _ ha)

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R2.H1 := by
  classical
  by_cases h : ∀ k, (sizes k).Nonempty
  · refine ⟨0, fun k _ => ?_⟩
    obtain ⟨m, hm, hle⟩ := descendSize (Nat.sInf_mem (h (k + 1)))
    exact (Nat.sInf_le hm).trans hle
  · push Not at h
    obtain ⟨N, hN⟩ := h
    have empty : ∀ k, N ≤ k → ¬ (sizes k).Nonempty := by
      intro k hk
      induction hk with
      | refl => exact Set.not_nonempty_iff_eq_empty.mpr hN
      | step _ ih =>
        rintro ⟨n, hn⟩
        obtain ⟨m, hm, _⟩ := descendSize hn
        exact ih ⟨m, hm⟩
    refine ⟨N, fun k hk => ?_⟩
    change sInf (sizes k) ≤ h3 (k + 1)
    rw [Set.not_nonempty_iff_eq_empty.mp (empty k hk), Nat.sInf_empty]
    exact Nat.zero_le _
