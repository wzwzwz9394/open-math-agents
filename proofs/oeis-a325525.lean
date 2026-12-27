import OMAStatements.S_oeis_a325525

open OMA.S_oeis_a325525

-- If two skipped numbers differ by 8 then both are multiples of 4.
-- From such a starting point the modular witness occurs before offset 8.
theorem OMA.solution : type_of% @OMA.S_oeis_a325525.main := by
  rintro x y ⟨h, hx, hy, e⟩
  have s (z) (a : 0 < z) (b : ¬ 3 ∣ z) (c : ¬ 4 ∣ z) : selected z := by
    rw [selected, dif_pos a]
    grind
  have m {z} (a : Mem z) : 3 ∣ z ∨ 4 ∣ z := by
    unfold Mem at a
    grind
  have := m hx
  have := m hy
  obtain ⟨d, _, _, hd, q⟩ := (by decide +kernel : ∀ r < 144, ∃ d < 10, 0 < d ∧
    (4 ∣ r → d < 8) ∧ (3 ∣ r+d ∧ ¬ 9 ∣ r+d ∧ ¬ 4 ∣ r+d ∨
                        4 ∣ r+d ∧ ¬ 16 ∣ r+d ∧ ¬ 3 ∣ r+d)) (x%144) (by omega)
  suffices y ≤ x + d by omega
  apply not_lt.1
  intro l
  apply e (x+d) (by omega) l
  refine ⟨by omega, ?_⟩
  rw [selected, dif_pos (by omega)]
  rintro ⟨a, b⟩
  rcases q with (_ | _)
  · exact a ⟨by omega, s _ (by omega) (by omega) (by omega)⟩
  · exact b ⟨by omega, s _ (by omega) (by omega) (by omega)⟩
