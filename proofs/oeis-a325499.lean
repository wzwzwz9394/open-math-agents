import OMAStatements.S_oeis_a325499

open OMA.S_oeis_a325499

-- A multiple of 2 or 3 whose quotient is prime to 6 must be skipped.
-- These witnesses repeat modulo 36, with gaps of at most seven.
theorem OMA.solution : type_of% @OMA.S_oeis_a325499.main := by
  rintro x y ⟨h, -, -, e⟩
  refine ⟨by omega, not_lt.1 fun l => ?_⟩
  obtain ⟨d, _, _, q⟩ := (by decide : ∀ r < 36, ∃ d < 8, 0 < d ∧
    ((r+d)%4 = 2 ∧ ¬ 3 ∣ r+d ∨ (r+d)%6 = 3 ∧ ¬ 9 ∣ r+d)) (x%36) (by omega)
  apply e (x+d) (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  rw [selected, dif_pos (by omega)]
  rintro ⟨a, b⟩
  rcases q with (_ | _)
  case' inl => apply a
  case' inr => apply b
  all_goals
    refine ⟨by omega, ?_⟩
    rw [selected, dif_pos (by omega)]
    exact ⟨fun ⟨_, _⟩ => by omega, fun ⟨_, _⟩ => by omega⟩
