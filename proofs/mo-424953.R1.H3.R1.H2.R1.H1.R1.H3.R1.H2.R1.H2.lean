import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

-- Step mo-424953.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction mo-424953.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1
-- Credit: @amp2600
-- H2 := ∀ (m : ℕ) (t : Finset (Fin m)) (v : Fin m), v ∈ t →     Pi.single v (1 : ℝ) ∈ closure       {x | (x ∈ stdSimplex ℝ (Fin m) ∧ ∀ w, x w ≠ 0 → w ∈ t) ∧ ∀ w ∈ t, 0 < x w}

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro m t v hv
  have ht : 0 < (t.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨v, hv⟩
  let c : Fin m → ℝ := fun w => if w ∈ t then (t.card : ℝ)⁻¹ else 0
  have hc : c ∈ stdSimplex ℝ (Fin m) := by
    constructor
    · intro w
      simp only [c]
      split <;> positivity
    · change (∑ w, if w ∈ t then (t.card : ℝ)⁻¹ else 0) = 1
      rw [← Finset.sum_filter]
      simp [ht.ne']
  have hvertex := single_mem_stdSimplex ℝ v
  refine closure_mono (s := openSegment ℝ (Pi.single v 1) c) ?_
    (segment_subset_closure_openSegment (left_mem_segment ..))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨⟨convex_stdSimplex ℝ _ hvertex hc ha.le hb.le hab, ?_⟩, ?_⟩
  · intro w hw
    by_contra hwt
    have hwv : w ≠ v := fun e => hwt (e.symm ▸ hv)
    exact hw (by simp [c, hwt, Pi.single_eq_of_ne hwv])
  · intro w hw
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hvertex.1 w))
      (mul_pos hb (by simpa [c, hw] using inv_pos.mpr ht))
