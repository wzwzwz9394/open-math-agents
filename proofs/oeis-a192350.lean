import OMAStatements.S_oeis_a192350

def OMA.w : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | n + 2 => (2 * (w (n + 1)).2 + 4 * (w n).1, 2 * (w (n + 1)).1 + 2 * (w (n + 1)).2 + 4 * (w n).2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/oeis-a192755.lean
open Polynomial OMA OMA.S_oeis_a192350 in
theorem OMA.A (n : ℕ) : a (n + 1) = (w n).1 := by
  have ⟨s, hs⟩ : ∃ s, p n = C (w n).2 * X + C (w n).1 + (X^2-X-1)*s := by
    induction n using Nat.twoStepInduction with
    | zero | one => exact ⟨0, by simp [p, w]⟩
    | more n i j =>
      obtain ⟨s,hs⟩ := i
      obtain ⟨t,ht⟩ := j
      exact ⟨2 * X * t + 2 * C (w (n + 1)).2 - p n + 4 * s, by simp [p, w, hs, ht]; ring⟩
  rw [a, reduce, Nat.add_sub_cancel, (div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
      degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
  simp [-eq_intCast, coeff_C]

open PowerSeries OMA in
theorem OMA.solution : type_of% @OMA.S_oeis_a192350.main := by
  constructor
  · rintro (_|_|_|_|_|j) hn <;> try omega
    simp [A, w]
    ring
  rw [S_oeis_a192350.G, eq_mul_inv_iff_mul_eq (by simp)]
  ext (_ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X,
    coeff_mul_C, ← map_ofNat (C : ℚ →+* _), A, w] <;> ring
