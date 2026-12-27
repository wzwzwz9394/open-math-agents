import OMAStatements.S_oeis_a287381

open OMA.S_oeis_a287381

-- A leading 00 persists, and synchronizes the next three passes.
theorem OMA.solution : type_of% @OMA.S_oeis_a287381.main := by
  intro n
  induction n using reference.induct <;> try rfl
  rename_i n a b c
  rw [reference, ← a, ← b, ← c]
  have p (k) : ∃ w, word k = false :: false :: w := by
    induction k with
    | zero => exact ⟨[], rfl⟩
    | succ k ih =>
      obtain ⟨w, h⟩ := ih
      rw [word, h, rewrite]
      exact ⟨_, rfl⟩
  obtain ⟨w, h⟩ := p n
  simp only [word, h]
  clear h
  induction w using rewrite.induct <;> simp [rewrite] at * <;> omega
