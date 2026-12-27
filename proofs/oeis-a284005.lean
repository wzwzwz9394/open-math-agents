import OMAStatements.S_oeis_a284005
import Mathlib.Data.Nat.Choose.Sum

-- Based on @caa1982 (#22012) and @hamehrabi (#230578). Propagate both invariants together
-- after splitting off the low bit, including the case n = 0.
open OMA.S_oeis_a284005 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a284005.main := by
  intro m n
  have bit (x : ℕ) : weight x = x%2 + weight (x/2) := by
    obtain _|x := x
    · rfl
    unfold weight
    rw [Nat.digits_def' (by decide) (by omega)]
    simp
  have step (x : ℕ) : a x = (1+weight x) * a (x/2) := by
    obtain _|x := x
    · simp [weight]
    rw [a, if_neg (by omega)]
  have scale (k x : ℕ) : weight (2^k*x) = weight x ∧
      a (2^k*x) = (1+weight x)^k * a x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, step (2*(2^k*x)), bit (2*(2^k*x))]
      simp [ih.1, ih.2, pow_succ', mul_assoc]
  simp_rw [fun k x => (scale k x).2]
  rw [step (2*n+1), bit (2*n+1), show (2*n+1)%2=1 by omega,
    show (2*n+1)/2=n by omega, add_comm 1 (weight n), ← add_assoc,
    ← mul_assoc, ← pow_succ, add_pow, sum_mul]
  refine sum_congr rfl fun k _ => by push_cast; ring
