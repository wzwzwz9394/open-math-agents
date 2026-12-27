import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R2_H1_R1.H3 := by
  intro m p hp I hI a
  let s := fun b : Bool => if b then (-1 : ℝ) else 1
  have expand (z : Fin m → Bool) :
      (if ∀ i ∈ I, z i = a i then p z else 0) =
        (1 / 2 : ℝ) ^ I.card * (p z * ∏ i ∈ I, (1 + s (z i) * s (a i))) := by
    split
    · next h =>
        have he : (∏ i ∈ I, (1 + s (z i) * s (a i))) = (2 : ℝ) ^ I.card := by
          rw [← Finset.prod_const]
          apply Finset.prod_congr rfl
          intro i hi
          rw [h i hi]
          cases a i <;> norm_num [s]
        rw [he, mul_left_comm, ← mul_pow]
        norm_num
    · next h =>
        push Not at h
        obtain ⟨i, hi, hne⟩ := h
        have hz : 1 + s (z i) * s (a i) = 0 := by
          revert hne
          cases z i <;> cases a i <;> norm_num [s]
        rw [Finset.prod_eq_zero hi hz, mul_zero, mul_zero]
  simp only [expand, ← Finset.mul_sum]
  suffices h : (∑ z : Fin m → Bool, p z * ∏ i ∈ I, (1 + s (z i) * s (a i))) = 1 by
    rw [h, mul_one]
  simp only [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.mul_sum,
    ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single (∅ : Finset (Fin m))]
  · simpa using hp
  · intro J hJ hn
    have hz : (∑ z : Fin m → Bool, p z * ∏ i ∈ J, s (z i)) = 0 :=
      hI J (Finset.mem_powerset.mp hJ) (Finset.nonempty_iff_ne_empty.mpr hn)
    rw [← Finset.sum_mul, hz, zero_mul]
  · simp
