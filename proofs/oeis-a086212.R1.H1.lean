import OMAReductions.R_oeis_a086212_R1

-- Proof of oeis-a086212.R1.H1: every zero-one decimal number m yields a value
-- Nat.ofDigits 10 (Nat.digits 2 m) of a n, by taking n = Nat.ofDigits 2 (Nat.digits 10 m).

theorem OMA.solution : OMA.R_oeis_a086212_R1.H1 := by
  intro m hm
  refine ⟨Nat.ofDigits 2 (Nat.digits 10 m), ?_⟩
  have hlt : ∀ d ∈ Nat.digits 10 m, d < 2 := by
    intro d hd
    rcases hm d hd with rfl | rfl <;> decide
  have hne : ∀ h : Nat.digits 10 m ≠ [], (Nat.digits 10 m).getLast h ≠ 0 :=
    fun h => Nat.getLast_digit_ne_zero 10 (by intro hm0; subst hm0; exact h rfl)
  have hd : Nat.digits 2 (Nat.ofDigits 2 (Nat.digits 10 m)) = Nat.digits 10 m :=
    Nat.digits_ofDigits 2 (by decide) (Nat.digits 10 m) hlt hne
  simp only [OMA.S_oeis_a086212.a, hd, Nat.ofDigits_digits]
