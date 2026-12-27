import OMAStatements.S_oeis_a203164

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a203164.lean (via LTS Wiki)
-- Based on the existing coefficient argument, with the phase split used in
-- https://github.com/lefttosolve2/open-math-agents/pull/284729 (A203234).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a203234.lean (via LTS Wiki)
-- Work directly from products n and split only on the current phase of the period.
open OMA.S_oeis_a203164 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a203164.main := by
  have h (n : ℕ) : a (n+8) = 48 * a (n+4) - 576 * a n := by
    rcases hr : n % 4 with _|_|_|_|m <;> try omega
    all_goals
      simp [a, products, digit, Nat.add_mod n, hr]
      ring
  constructor
  · grind
  · ext (_|_|_|_|_|_|_|_|n) <;>
    simp [-eq_intCast, pow_succ, sub_mul, mul_assoc, coeff_X] <;>
    first | linarith [h n] | simp [a, products, digit]
