import OMAReductions.R_mo_516513_R1_H2_R1_H1_R1

-- Step mo-516513.R1.H2.R1.H1.R1.H1
-- Credit: @TurtlesMaster1
-- Credit: @xterLeVrai (shortening)

private abbrev Bound (m : ℕ) : Prop :=
  (∑ d ∈ m.divisors, d) ≤ 3 * (2 * m - ∑ d ∈ m.divisors, d)

-- Only the two units modulo six need checking.
private lemma residues : ∀ k < 50, Bound (6*k+1) ∧ Bound (6*k+5) := by decide +kernel

theorem OMA.solution : OMA.R_mo_516513_R1_H2_R1_H1_R1.H1 := by
  intro m hm hodd _ h3 _ hsig _ _ _
  rw [Nat.odd_iff] at hodd
  have h := residues (m / 6) (by omega)
  have hb : Bound m := by
    rcases (show m = 6*(m/6)+1 ∨ m = 6*(m/6)+5 by omega) with e | e
    · rw [e]; exact h.1
    · rw [e]; exact h.2
  simp only [ArithmeticFunction.sigma_apply, pow_one] at hsig
  exact (not_lt_of_ge hb hsig).elim
