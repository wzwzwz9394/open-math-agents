import OMAReductions.R_mo_468771_R1_H2_R1

-- Credit: @jacobtop-tcg
-- Credit: @xterLeVrai (shortening)

theorem OMA.solution : OMA.R_mo_468771_R1_H2_R1.H1 := by
  intro n h hn ⟨h₀, h₁, _⟩
  -- Check the original prime witnesses in one certificate.
  let p (i : ℕ) := [7,7,11,5,19,23,61,31].getD i 0
  have htest : ∀ i : Fin 8, let m := 36 * i.val + 27; let q := p i
      q.Prime ∧ ((q ∣ m ∧ ¬ q ^ 2 ∣ m) ∨ (q ∣ m + 1 ∧ ¬ q ^ 2 ∣ m + 1)) := by
    unfold p
    decide +kernel
  obtain ⟨hp, hd⟩ := htest ⟨n / 36, by omega⟩
  dsimp only at hd
  rw [show 36 * (n / 36) + 27 = n by omega] at hd
  rcases hd with ⟨hd, hnd⟩ | ⟨hd, hnd⟩
  · exact hnd (h₀.2 _ hp hd)
  · exact hnd (h₁.2 _ hp hd)
