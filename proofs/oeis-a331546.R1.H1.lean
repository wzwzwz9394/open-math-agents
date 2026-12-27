import OMAReductions.R_oeis_a331546_R1

open OMA.S_oeis_a331546

private lemma c_bounds (p : ℕ) (hp1 : 1 ≤ p) : 1 ≤ c p ∧ c p ≤ p := by
  unfold c
  constructor
  · exact Finset.card_pos.mpr ((Finset.range p).image _ |>.nonempty_of_ne_empty
      (by simp [Finset.range_eq_empty_iff]; omega))
  · calc ((Finset.range p).image _).card ≤ (Finset.range p).card := Finset.card_image_le
      _ = p := Finset.card_range p

theorem OMA.solution : OMA.R_oeis_a331546_R1.H1 := by
  refine ⟨c_bounds, ⟨by decide, by decide, by decide, by decide⟩, fun h2 => ?_⟩
  rw [Asymptotics.isBigO_iff] at h2 ⊢
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, ?_⟩
  rw [Filter.eventually_atTop] at hC ⊢
  obtain ⟨M, hM⟩ := hC
  refine ⟨M + 4, fun n hn => ?_⟩
  have h := hM (n - 4) (by omega)
  have hsub : n - 4 + 4 = n := by omega
  simpa [hsub] using h
