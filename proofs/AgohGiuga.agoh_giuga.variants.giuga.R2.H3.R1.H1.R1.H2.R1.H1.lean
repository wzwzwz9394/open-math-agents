import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H2_R1

-- Credit: @sdphadke
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro n k hn _ _ _ _ _ _ hbound _ _ _ _ _ hk2 _ _ _ _
  have hsub : n.primeFactors ⊆ Finset.Icc 2 300 := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    simp only [Finset.mem_Icc]
    exact ⟨hp.1.two_le, le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hp.2.2) hp.2.1) hn⟩
  have hcard := Finset.card_le_card hsub
  simp [Nat.card_Icc] at hcard
  omega
