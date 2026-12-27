import OMAReductions.R_Erdos242_erdos_242_R2_H2_R1

-- Credit: @nilsonchang

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R2_H2_R1.H1 := by
  intro p hp hp3 h24
  have h2 : p % 2 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have h3 : p % 3 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  by_cases h3' : p % 3 = 2
  · obtain ⟨k, rfl⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by omega⟩
    refine ⟨k + 1, 3 * k + 2, (k + 1) * (3 * k + 2), by omega, by omega, by nlinarith, ?_⟩
    push_cast; field_simp; ring
  by_cases h4 : p % 4 = 3
  · obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    refine ⟨k + 1, (4 * k + 3) * (k + 1) + 1,
      ((4 * k + 3) * (k + 1)) * ((4 * k + 3) * (k + 1) + 1),
      by omega, by nlinarith, ?_, ?_⟩
    · have hN : 2 ≤ (4 * k + 3) * (k + 1) := by nlinarith
      generalize (4 * k + 3) * (k + 1) = N at hN ⊢
      nlinarith
    push_cast; field_simp; ring
  obtain ⟨k, rfl⟩ : ∃ k, p = 8 * k + 5 := ⟨p / 8, by omega⟩
  refine ⟨2 * k + 2, (8 * k + 5) * (k + 1), 2 * ((8 * k + 5) * (k + 1)),
    by omega, by nlinarith, by nlinarith, ?_⟩
  push_cast; field_simp; ring
