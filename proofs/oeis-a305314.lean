import OMAStatements.S_oeis_a305314

-- A305314. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a305314.lean#L3-L24 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_oeis_a305314.main := by
  intro n
  refine ⟨Nat.fib_pos.mpr (by omega), Nat.fib_mono (by omega), ?_⟩
  induction n with
  | zero => decide
  | succ n ih =>
    -- Two Fibonacci steps preserve the quadratic form.
    rw [Nat.mul_succ]
    simp only [Nat.fib_add_two] at ih ⊢
    nlinarith
