import OMAStatements.S_oeis_a325498

open OMA.S_oeis_a325498

-- Every skipped number must be a multiple of 2 or 3.
theorem OMA.solution : type_of% @OMA.S_oeis_a325498.main := by
  rintro x y ⟨h, -, -, e⟩
  have f (d : ℕ) : d = 0 ∨ y ≤ x+d ∨ 2 ∣ x+d ∨ 3 ∣ x+d := by
    have := e (x+d)
    rw [Mem, selected] at this
    split at this <;> grind
  have := f 1
  have := f 2
  have := f 3
  have := f 4
  omega
