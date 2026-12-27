import OMAStatements.S_oeis_a121696

open OMA.S_oeis_a121696 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121696.main := by
  rintro (_|_|_|_|k) h <;> try omega
  have T (m : ℕ) : a (m+2) + a (m+1) = (m+1).factorial * (((m+1)/2 : ℕ) + 1) := by
    induction m with
    | zero => simp [a]
    | succ m ih =>
      have e : (((m+1)/2 : ℕ) : ℤ) + ((m+2)/2 : ℕ) = m+1 := by omega
      rw [a]
      simp [Nat.factorial_succ, Nat.add_assoc] at e ih ⊢
      grind
  have t := T k
  simp [a, Nat.factorial_succ] at t ⊢
  grind
