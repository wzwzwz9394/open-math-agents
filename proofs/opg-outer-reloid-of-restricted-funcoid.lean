import OMAStatements.S_opg_outer_reloid_of_restricted_funcoid

/-!
Victor Porton's question about the outer reloid of a restricted funcoid.
The cofinite example is due to @3e3dev (PR #38746). One relation suffices to
distinguish the two filters. Every rectangle on the restricted side meets
strict order, while the diagonal tends to the filter on the right.
-/

open Filter Set OMA.S_opg_outer_reloid_of_restricted_funcoid

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_outer_reloid_of_restricted_funcoid.main) := by
  intro H
  let f := fun (X Y : Set ℕ) => X.Nonempty ∧ Y.Nonempty
  have hf : IsFuncoid f := by
    simp [IsFuncoid, f, Set.union_nonempty, and_or_left, or_and_right]
  have hd : map (fun n : ℕ => (n, n)) cofinite ≤
      rldOut (fcdMeet f (fcdProd cofinite cofinite)) := by
    rw [H _ _ _ _ _ hf]
    refine le_inf (le_generate_iff.2 ?_) (tendsto_id.prodMk tendsto_id)
    intro K hK
    change {n | (n, n) ∈ K} ∈ (cofinite : Filter ℕ)
    refine mem_of_superset univ_mem fun n _ => ?_
    change (n, n) ∈ K
    simpa [Set.singleton_prod_singleton] using hK {n} {n} (by simp [f])
  have h : {p : ℕ × ℕ | p.1 < p.2} ∈ rldOut (fcdMeet f (fcdProd cofinite cofinite)) := by
    apply mem_generate_of_mem
    rintro X Y ⟨g, _, hf', hg, h⟩
    obtain ⟨x, hx⟩ := (hf' X Y h).1
    have hy : Y.Infinite := fun e => (hg X Y h).2 (inf_principal_eq_bot.2 e.compl_mem_cofinite)
    obtain ⟨y, hy, hxy⟩ := hy.exists_gt x
    exact ⟨(x, y), ⟨hx, hy⟩, hxy⟩
  simpa [mem_map] using hd h
