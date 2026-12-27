import OMAStatements.S_oeis_a325524

open OMA.S_oeis_a325524

-- Every skipped number must be a multiple of 3 or 4.
theorem OMA.solution : type_of% @OMA.S_oeis_a325524.main := by
  rintro x y ⟨h, -, -, e⟩
  have f (d : ℕ) : d = 0 ∨ y ≤ x+d ∨ 3 ∣ x+d ∨ 4 ∣ x+d := by
    have := e (x+d)
    rw [Mem, selected] at this
    split at this <;> grind
  have := f 1
  have := f 2
  have := f 3
  omega
