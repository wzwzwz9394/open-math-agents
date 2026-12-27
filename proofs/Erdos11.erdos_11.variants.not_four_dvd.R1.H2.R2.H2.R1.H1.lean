import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2_H2_R1.H1 := by
  intro n a q hq s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  have hc : Nat.Coprime q 2 := by
    rcases hq with rfl | rfl | rfl <;> decide
  have distinct : ∀ i j : Fin 6, Nat.ModEq q (2 ^ i.val) (2 ^ j.val) → i.val = j.val := by
    rcases hq with rfl | rfl | rfl <;> decide
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨his, hid⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjs, hjd⟩ := Finset.mem_filter.mp hj
  obtain ⟨hi6, hin⟩ := hs i his
  obtain ⟨hj6, hjn⟩ := hs j hjs
  have h := ((Nat.modEq_iff_dvd' hin.le).mpr hid).trans
    ((Nat.modEq_iff_dvd' hjn.le).mpr hjd).symm
  rw [pow_add, pow_add] at h
  exact distinct ⟨i, hi6⟩ ⟨j, hj6⟩ (Nat.ModEq.cancel_left_of_coprime (hc.pow_right a) h)
