import OMAStatements.S_oeis_a152601
import Mathlib

-- Original Lean proof: @grp06.

open OMA.S_oeis_a152601 Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a152601.main := by
  rintro (_ | _ | m) h
  any_goals omega
  let S n N : ℚ := ∑ k ∈ range N, (n+k).choose (2*k) * catalan k * (3/2)^k*2^n
  have s n : a n = S n (n+1) := by
    simp [a]
    congr! 1 with k h
    rw [pow_sub₀ _ two_ne_zero (by grind), div_pow]
    ring
  have t N : (m+3) * S (m+2) (N+1) + 4 * m * S m (N+1) = (4*m+6) * (S (m+1) (N+1) + 3 * S (m+1) N) := by
    induction' N with k
    · simp [S]; ring
    have := Nat.succ_mul_centralBinom_succ k
    have := Nat.add_one_mul_choose_eq (m+k+1) (2*k)
    simp [S, sum_range_succ, ← add_assoc, add_right_comm m, Nat.choose_succ_succ, mul_add, ← succ_mul_catalan_eq_centralBinom] at *
    have := k.succ_ne_zero
    qify at *
    grind
  have := t (m+2)
  qify
  simp (disch:=omega) [s, S, sum_range_succ, Nat.choose_eq_zero_of_lt] at *
  grind
