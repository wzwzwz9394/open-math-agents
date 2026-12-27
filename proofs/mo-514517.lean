import OMAStatements.S_mo_514517

-- One Borel function g extends f from a large Borel set A; on the saturation of A use g composed with the first enumerating map that lands in A (Borel by piecewise gluing over disjointed preimages).
open OMA.S_mo_514517 Filter MeasureTheory MeasurableSpace
theorem OMA.solution : type_of% @OMA.S_mo_514517.main := by
  intro X Y _ _ _ _ _ _ γ E F f ⟨⟨R, S, T⟩, c, e⟩ ⟨r, s, t⟩ hf
  have G (l : Filter X) [CountableInterFilter l] [l.IsMeasurablyGenerated] (h : MeasMod l f) : BorelOnLarge l E F f := by
    choose t p q using fun n => h _ (measurableSet_natGeneratingSequence (α := Y) n)
    have ⟨A, a, m, i⟩ := IsMeasurablyGenerated.exists_measurable_subset (eventually_countable_forall.2 q)
    have ⟨g, k, j⟩ := (MeasurableEmbedding.subtype_coe m).exists_measurable_extend (g := fun x => f x) (by
      rw [← generateFrom_natGeneratingSequence Y]
      exact measurable_generateFrom fun _ ⟨n, e⟩ => ⟨t n, p n, by ext x; simp [← e, i x.2 n]⟩) fun x => ⟨f x⟩
    have ⟨G, u, v⟩ := exists_measurable_piecewise _ (.disjointed fun n => c n m) _ (fun n => k.comp (c n)) fun i j h x y => (Set.disjoint_left.1 (disjoint_disjointed _ h) y.1 y.2).elim
    have w x : x ∈ ⋃ n, γ n ⁻¹' A ↔ ∃ a ∈ A, E x a := by simp [e]
    have o x (u : x ∈ ⋃ n, γ n ⁻¹' A) : F (G x) (f x) := by
      rw [← iUnion_disjointed] at u
      have ⟨n, z⟩ := Set.mem_iUnion.1 u
      grind [(v n z).trans (congrFun j ⟨γ n x, disjointed_subset _ n z⟩)]
    exact ⟨_, .iUnion fun n => c n m, mem_of_superset a (by grind), by grind, G, u, o, by grind⟩
  exact ⟨fun m => G _, @G _ _ ⟨fun s h => let ⟨t, a, b, c⟩ := mem_residual.1 h
    ⟨t, residual_of_dense_Gδ b c, b.measurableSet, a⟩⟩⟩
