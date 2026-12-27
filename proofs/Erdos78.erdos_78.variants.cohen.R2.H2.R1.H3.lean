import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R2_H2_R1.H3 := by
  intro m I
  let w : Fin m → Bool → ℝ := fun i b => if i ∈ I ∧ b ≠ true then 0 else 1 / 2
  have factor (z : Fin m → Bool) :
      (if ∀ i ∈ I, z i = true then (1 / 2 : ℝ) ^ m else 0) = ∏ i, w i (z i) := by
    split
    · next h =>
        have hw (i : Fin m) : w i (z i) = 1 / 2 := by
          by_cases hi : i ∈ I
          · simp [w, h i hi]
          · simp [w, hi]
        simp [hw]
    · next h =>
        push Not at h
        obtain ⟨i, hi, hz⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hi, hz])).symm
  have single (i : Fin m) : (∑ b, w i b) = if i ∈ I then 1 / 2 else 1 := by
    by_cases hi : i ∈ I <;> norm_num [Fintype.sum_bool, w, hi]
  have dist := Finset.sum_prod_piFinset Finset.univ w
  simp only [Fintype.piFinset_univ] at dist
  simp only [factor, dist, single]
  rw [Finset.prod_ite_mem Finset.univ I (fun _ => (1 / 2 : ℝ))]
  simp
