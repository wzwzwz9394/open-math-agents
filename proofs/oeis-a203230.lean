import OMAStatements.S_oeis_a203230

open OMA.S_oeis_a203230 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a203230.main := by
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
