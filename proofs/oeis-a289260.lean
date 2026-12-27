import OMAStatements.S_oeis_a289260

-- Original proof by @eliayousf.
open OMA.S_oeis_a289260 PowerSeries

-- Two shifts eliminate the linear drift in each residue class modulo 5.
-- The resulting recurrence has nonnegative forcing on first differences.
theorem OMA.solution : type_of% @OMA.S_oeis_a289260.main := by
  have w n : signedFloor (n+5) = -signedFloor n - 8 * (-1)^n := by
    have d : 8 * (n + 5 + 1) / 5 = 8 * (n + 1) / 5 + 8 := by omega
    simp only [signedFloor, d, Nat.cast_add, Nat.cast_ofNat, pow_add]
    ring
  have K : (1+X^1+X^5+X^6) * denominator =
      1-X^1-X^1+X^2-X^3-X^3+X^4+X^4 := by
    ext n
    rcases n with _|_|_|_|_|_|m <;>
      simp [-pow_one, denominator, add_mul, coeff_X_pow_mul', w] <;>
      norm_num [signedFloor]
    ring
  have inv : denominator * generatingSeries = 1 := by
    apply mul_invOfUnit
    norm_num [denominator, signedFloor]
  have e n := congrArg (coeff n) (congrArg (· * generatingSeries) K)
  simp [-pow_one, mul_assoc, inv, add_mul, sub_mul, coeff_X_pow_mul', ← a.eq_1] at e
  have h n : a n < a (n+1) ∧ a (n+1) < a (n+2) ∧ a (n+2) < a (n+3) := by
    induction n with
    | zero => have := e 0; have := e 1; have := e 2; have := e 3; grind
    | succ n ih => grind [e (n+4)]
  exact strictMono_nat_of_lt_succ fun n => (h n).1
