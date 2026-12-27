import OMAReductions.R_oeis_a227010_R1

open OMA.S_oeis_a227010

theorem OMA.solution : OMA.R_oeis_a227010_R1.H1 := by
  have v6 : A225867 6 = 3 := by decide
  have v7 : A225867 7 = 2 := by decide
  have v8 : A225867 8 = 2 := by decide
  have v9 : A225867 9 = 3 := by decide
  have v10 : A225867 10 = 4 := by decide
  have ha0 : a 0 = 10 := by
    unfold a
    rw [Nat.nth_zero]
    have ht10 : IsTerm 10 := ⟨by omega, v10⟩
    refine le_antisymm (Nat.sInf_le ht10) (le_csInf ⟨10, ht10⟩ (fun n ⟨hn6, h4⟩ => ?_))
    by_contra hlt
    have hc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  refine ⟨⟨v6, v7, v8, v9, v10⟩, ⟨ha0, by rw [ha0]; norm_num⟩, ?_⟩
  intro h2
  exact (Filter.tendsto_add_atTop_iff_nat 2).mp h2
