import OMAStatements.S_oeis_a186390
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Proof of `oeis-a186390`

`a n = n + (g n - 1) / 6`. For the recurrence write `n = 12 q + r + 8`: in each residue class every
term is an explicit quadratic in `q`, and `omega` checks the identity. The generating function
follows coefficientwise: the first eight coefficients are computed, the others vanish by the
recurrence.
-/

open OMA.S_oeis_a186390 Finset PowerSeries in
set_option maxHeartbeats 500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a186390.main := by
  have ha (n : ℕ) : a n = n + ((g n - 1) / 6 : ℕ) := by
    rw [a, ← Nat.add_sub_cancel ((g n - 1) / 6) 1, ← Nat.card_Icc]
    congr; ext; unfold f; simp; omega
  rw [and_iff_left_of_imp]
  · intro n hn
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ n = 12 * q + r + 8 :=
      ⟨(n - 8) / 12, (n - 8) % 12, by omega, by omega⟩
    interval_cases r <;> simp [ha, g, Nat.reduceSubDiff] <;> ring_nf <;> omega
  intro hr
  let T (i) := mk a * X ^ i
  ext k
  rw [show (X - 1) ^ 3 * (X ^ 2 + 1) * (X ^ 2 + X + 1) * mk a =
    T 7 - 2 • T 6 + 2 • T 5 - 3 • T 4 + 3 • T 3 - 2 • T 2 + 2 • T 1 - mk a by
    simp [T]; ring, show (X * (X ^ 6 - X ^ 2 - 1) : ℤ⟦X⟧) = X ^ 7 - X ^ 3 - X by ring]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals
    simp [T,coeff_mul_X_pow',coeff_X_pow,coeff_X,-nsmul_eq_mul]
    try (simp [ha,g]; done)
  have := hr (k+8) (by omega)
  simp [Nat.add_assoc] at this ⊢
  omega
