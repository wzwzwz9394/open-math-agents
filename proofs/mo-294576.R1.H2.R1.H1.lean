import OMAReductions.R_mo_294576_R1_H2_R1

open OMA.S_mo_294576

theorem OMA.solution : OMA.R_mo_294576_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro p hp
    have hp2 : 2 ≤ p := hp.two_le
    rcases eq_or_lt_of_le hp2 with rfl | hp3
    · refine ⟨1, by omega, ?_⟩
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> omega
    · rcases eq_or_lt_of_le (by omega : 3 ≤ p) with rfl | hp4
      · refine ⟨2, by omega, ?_⟩
        intro h hh
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl <;> omega
      · refine ⟨1, by omega, ?_⟩
        intro h hh
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro n hn2 hn6
    interval_cases n
    · exact ⟨0, by decide, by decide, by decide⟩
    · exact ⟨0, by decide, by decide, by decide⟩
    · exact ⟨1, by decide, by decide, by decide⟩
    · exact ⟨0, by decide, by decide, by decide⟩
    · exact ⟨1, by decide, by decide, by decide⟩
