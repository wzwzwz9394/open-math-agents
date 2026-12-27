import OMAStatements.S_oeis_a192430

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 1, 1)
  | n+1 => let (a, b, c, d) := u n; (c, d, 2 * d + a, 2 * (d + c) + b)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/oeis-a192755.lean
open Polynomial OMA OMA.S_oeis_a192430 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192430.main := by
  have A (n : ℕ) : a n = (u n).1 := by
    have ⟨s, t, hs, ht⟩ : ∃ s t, p n = C (u n).2.1 * X + C (u n).1 + (X^2-X-1)*s ∧
        p (n+1) = C (u n).2.2.2 * X + C (u n).2.2.1 + (X^2-X-1)*t := by
      induction n with
      | zero => exact ⟨0, 0, by simp [p, u], by simp [p, u, add_comm]⟩
      | succ n ih =>
        obtain ⟨s, t, hs, ht⟩ := ih
        exact ⟨t, 2*X*t + C (2*(u n).2.2.2) - p n + s, ht,
          by simp [p, u, hs, ht]; ring⟩
    rw [a, reduce, (div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
      degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp [-eq_intCast, coeff_C]
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [A, u]
    ring
  · rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), A, u]
      <;> ring
