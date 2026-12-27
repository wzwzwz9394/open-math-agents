import OMAReductions.R_oeis_a056851_R1_H2_R1_H1_R1

private theorem impossible :
    ∀ i : Fin 301, (i.val % 128 = 1 ∨ i.val % 128 = 63 ∨ i.val % 128 = 65 ∨ i.val % 128 = 127) →
      i.val % 9 = 0 → ¬ (i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 4) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a056851_R1_H2_R1_H1_R1.H1 := by
  intro n k hn _ _ h128 h9 h5 _
  exact (impossible ⟨n, Nat.lt_succ_of_le hn⟩ h128 h9 h5).elim
