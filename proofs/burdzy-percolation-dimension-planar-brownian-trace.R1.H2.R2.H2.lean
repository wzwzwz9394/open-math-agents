import OMAReductions.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R2

-- Step burdzy-percolation-dimension-planar-brownian-trace.R1.H2.R2.H2: hypothesis H2 of reduction burdzy-percolation-dimension-planar-brownian-trace.R1.H2.R2
-- Credit: @amp2600
-- H2 := ∀ (K : Set (Icc (0 : ℝ) 1 → Plane)) (w : Icc (0 : ℚ≥0) 1 → Plane),     IsCompact K →     (∀ m : ℕ, ∃ γ ∈ K, ∀ t, ∃ r, dist (γ t) (w r) ≤ 1 / ((m : ℝ) + 1)) →     ∃ γ ∈ K, range γ ⊆ closure (range w)

open Set Metric

/-- Compactness in the product topology suffices. No regularity of either map is needed. -/
private lemma compact_range_approx {I J X : Type} [MetricSpace X]
    (K : Set (I → X)) (w : J → X) (hK : IsCompact K)
    (h : ∀ m : ℕ, ∃ γ ∈ K, ∀ t, ∃ r, dist (γ t) (w r) ≤ 1 / ((m : ℝ) + 1)) :
    ∃ γ ∈ K, range γ ⊆ closure (range w) := by
  let F : ℕ → Set (I → X) := fun m =>
    K ∩ {γ | ∀ t, infDist (γ t) (range w) ≤ 1 / ((m : ℝ) + 1)}
  have closedF (m : ℕ) : IsClosed (F m) := by
    refine hK.isClosed.inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun t =>
      isClosed_le ((continuous_infDist_pt (range w)).comp (continuous_apply t)) continuous_const
  have inhabitedF (m : ℕ) : (F m).Nonempty := by
    obtain ⟨γ, hγ, close⟩ := h m
    refine ⟨γ, hγ, fun t => ?_⟩
    obtain ⟨r, hr⟩ := close t
    exact (infDist_le_dist_of_mem (mem_range_self r)).trans hr
  have nested (m : ℕ) : F (m+1) ⊆ F m := by
    intro γ hγ
    refine ⟨hγ.1, fun t => (hγ.2 t).trans ?_⟩
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast Nat.le_succ m) 1)
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F nested inhabitedF (hK.of_isClosed_subset (closedF 0) inter_subset_left) closedF
  have allF := mem_iInter.mp hγ
  refine ⟨γ, (allF 0).1, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨_, _, h0⟩ := h 0
  obtain ⟨r, _⟩ := h0 t
  by_contra hn
  have hw : (range w).Nonempty := ⟨w r, mem_range_self r⟩
  have hp := (infDist_pos_iff_notMem_closure hw).mp hn
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hp
  exact hm.not_ge ((allF m).2 t)

theorem OMA.solution : OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R2.H2 := by
  exact fun K w => compact_range_approx K w
