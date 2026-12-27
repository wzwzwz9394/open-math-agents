import OMAStatements.S_oeis_a192758

def OMA.w : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((w n).2 + (((n + 1 + 4) / 4 : ℕ) : ℤ), (w n).1 + (w n).2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/oeis-a192755.lean
open Polynomial OMA OMA.S_oeis_a192758 in
theorem OMA.A (n : ℕ) : b n = (w n).2 := by
  have ⟨s, hs⟩ : ∃ s, p n = C (w n).2 * X + C (w n).1 + (X^2-X-1)*s := by
    induction n with
    | zero => exact ⟨0, by simp [p, w]⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨X * s + C (w n).2, by simp [p, w, hs]; ring⟩
  rw [b, (div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
      degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
  simp [-eq_intCast, coeff_C]

open PowerSeries OMA in
theorem OMA.solution : type_of% @OMA.S_oeis_a192758.main := by
  rw [show ((1 + X) * (X ^ 2 + 1) * (X ^ 2 + X - 1) * (X - 1) ^ 2 : ℤ⟦X⟧) =
    X ^ 7 - 2 * X ^ 5 + X ^ 4 - X ^ 3 + 2 * X - 1 by ring]
  ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_succ_X_mul, coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast, A, w]; omega
