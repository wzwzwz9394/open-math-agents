import OMAReductions.R_oeis_a389835_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_oeis_a389835

private def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => n % 2 + weight k (n / 2)

private lemma weight_eq (k n : ℕ) (h : n < 2^k) : wt n = weight k n := by
  induction k generalizing n with
  | zero =>
    rw [show n = 0 by simpa using h]
    simp [wt, weight]
  | succ k ih =>
    rw [weight, ← ih (n/2) (by rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact h)]
    by_cases hn : n = 0
    · simp [hn]
    · rw [wt, Nat.digits_eq_cons_digits_div (by decide) hn, List.sum_cons]
      rfl

set_option maxRecDepth 10000 in
private lemma value : wt (Nat.fib 4367) = 1525 := by
  norm_num
  rw [weight_eq 3031 _ (by decide +kernel)]
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a389835_R1_H2_R1_H1_R1.H1 := by
  intro k _ _ hk
  rw [hk, value]
  decide
