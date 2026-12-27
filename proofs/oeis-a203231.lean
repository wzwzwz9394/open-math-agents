import OMAStatements.S_oeis_a203231

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a203231.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a203232.lean

open OMA.S_oeis_a203231 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a203231.main := by
  have h (n : ℕ) : a (n+4) = 6 * a (n+2) - 9 * a n := by
    rcases hr : n % 2 with _|_|m <;> try omega
    all_goals
      simp [a, products, digit, Nat.add_mod n, hr]
      ring
  constructor
  · grind
  · ext (_|_|_|_|n) <;>
    simp [-eq_intCast, pow_succ, sub_mul, mul_assoc, coeff_X] <;>
    first | linarith [h n] | simp [a, products, digit]
