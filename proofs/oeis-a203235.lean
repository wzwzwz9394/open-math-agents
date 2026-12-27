import OMAStatements.S_oeis_a203235

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a203235.lean (via LTS Wiki)

/-!
# A203235: Mathar's recurrence and generating function

For each residue of n mod 4, expand eight steps of the product recurrence.
The generating function then follows coefficientwise from the recurrence
and the first eight coefficients.
-/

open OMA.S_oeis_a203235 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a203235.main := by
  have h (n : ℕ) : a (n + 8) = 6 * a (n + 4) - 9 * a n := by
    rcases hr : n % 4 with _|_|_|_|m <;> try omega
    all_goals
      simp [a, products, digit, Nat.add_mod n, hr]
      ring
  constructor
  · grind
  · ext (_|_|_|_|_|_|_|_|n) <;>
    simp [-eq_intCast, pow_succ, sub_mul, mul_assoc, coeff_X] <;>
    first | linarith [h n] | simp [a, products, digit]
