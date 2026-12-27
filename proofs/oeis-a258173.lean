import OMAStatements.S_oeis_a258173

open OMA.S_oeis_a258173 Finset

lemma z (h) : walk 0 h false = 1 := by induction h <;> simp [walk, *]

lemma s (u h) : walk (u+1) h false = ∑ j ∈ range (h+1), walk u (j+1) true := by
  induction h <;> simp [walk, sum_range_succ_comm, *]

lemma t (u) : ∀ h, walk u (h+1) true = table u h := by
  induction u <;> simp [walk, table, z, s, *]

theorem OMA.solution : type_of% @OMA.S_oeis_a258173.main :=
  ⟨by simp [a, walk], fun | n+1, _ => by simp [a, walk, ← t]⟩
