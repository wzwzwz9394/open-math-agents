import OMAReductions.R_mo_492925_R1_H2_R2

-- Credit: @longvvy
-- Credit: @xterLeVrai (shortening)

open Set TopologicalSpace

theorem OMA.solution : OMA.R_mo_492925_R1_H2_R2.H1 := by
  intro n M _ _ _ _ A hcov
  have localCover (x : M) : ∃ e ∈ A, ∃ K : Set M,
      IsCompact K ∧ K ⊆ e.source ∧ x ∈ interior K := by
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ x)
    obtain ⟨L, hc, hi, hs⟩ := exists_compact_subset e.open_target (e.map_source hx)
    refine ⟨e, he, e.symm '' L, hc.image_of_continuousOn (e.continuousOn_invFun.mono hs),
      ?_, mem_interior_iff_mem_nhds.mpr ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact e.map_target (hs hy)
    · simpa only [e.left_inv hx] using
        e.symm.image_mem_nhds (e.map_source hx) (mem_interior_iff_mem_nhds.mp hi)
  choose e he K hc hs hi using localCover
  obtain ⟨s, hcount, hcov⟩ :=
    isOpen_iUnion_countable (fun x ↦ interior (K x)) (fun _ ↦ isOpen_interior)
  have cover (y : M) : ∃ x ∈ s, y ∈ interior (K x) := by
    have hy : y ∈ ⋃ x ∈ s, interior (K x) := by
      rw [hcov]
      exact mem_iUnion.mpr ⟨y, hi y⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    exact ⟨x, hx, hyx⟩
  obtain ⟨y⟩ := ‹Nonempty M›
  obtain ⟨x, hx, -⟩ := cover y
  obtain ⟨f, hf⟩ := hcount.exists_eq_range ⟨x, hx⟩
  refine ⟨e ∘ f, K ∘ f, fun i ↦ ⟨he _, hc _, hs _⟩, ?_⟩
  intro z
  obtain ⟨x, hx, hz⟩ := cover z
  rw [hf] at hx
  obtain ⟨i, rfl⟩ := hx
  exact ⟨i, hz⟩
