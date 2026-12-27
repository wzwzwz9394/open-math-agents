import OMAReductions.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R1_H2_R1.H1 := by
  intro r lo hi ne
  interval_cases r <;> first
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩
    | exact ⟨5, by decide⟩
    | exact ⟨7, by decide⟩
    | exact (ne rfl).elim
