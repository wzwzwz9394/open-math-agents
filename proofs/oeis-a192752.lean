import OMAStatements.S_oeis_a192752

-- A192752. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a192752.lean#L3-L19 (via LTS Wiki)
open Polynomial OMA.S_oeis_a192752 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192752.main := fun n => by
  -- Both coefficients of the remainder use the same Fibonacci combination.
  let c (i : ℕ) : ℤ := 6 * (Nat.fib (i + 2) : ℤ) - Nat.fib (i + 1)
  obtain ⟨s, hs⟩ : ∃ s, p n = C (c n - 4) +
      C (c (n + 1) - 4 * n - 11) * X + (X ^ 2 - X - 1) * s := by
    induction n with
    | zero => exact ⟨0, by norm_num [p, c, Nat.fib_add_two]⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨X * s + C (c (n + 1) - 4 * n - 11),
        by simp [p, hs, c, Nat.fib_add_two]; ring⟩
  rw [a, (div_modByMonic_unique _ _ (by monicity!) ⟨hs.symm, by
    rw [show (X ^ 2 - X - 1 : ℤ[X]).degree = 2 by compute_degree!]
    compute_degree!⟩).2]
  simp [-eq_intCast, coeff_C, c, Nat.fib_add_two]
  ring
