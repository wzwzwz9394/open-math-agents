import OMAStatements.S_oeis_a192349

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | n+1 => ((u n).2.1 + (u n).2.2.2 + 3*(u n).2.2.1,
      (u n).1 + (u n).2.1 + (u n).2.2.1 + 4*(u n).2.2.2,
      (u n).1 + (u n).2.2.2, (u n).2.1 + (u n).2.2.1 + (u n).2.2.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/oeis-a192755.lean
open Polynomial OMA OMA.S_oeis_a192349 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192349.main := by
  have A (n : ℕ) : a (n+1) = (u n).2.1 := by
    have ⟨s, t, hs, ht⟩ : ∃ s t, (pq n).1 = C (u n).2.1 * X + C (u n).1 + (X^2-X-1)*s ∧
        (pq n).2 = (X^2-X-1)*t + (C (u n).2.2.1 + C (u n).2.2.2 * X) := by
      induction n with
      | zero => exact ⟨0, 0, by simp [pq, u]⟩
      | succ n ih =>
        obtain ⟨s, t, hs, ht⟩ := ih
        exact ⟨X*s + C (u n).2.1 + (X+3)*t + C (u n).2.2.2, s + X*t + C (u n).2.2.2,
          by simp [pq, u, hs, ht]; ring, by simp [pq, u, hs, ht]; ring⟩
    rw [a, p, Nat.add_sub_cancel, (div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
      degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp [-eq_intCast, coeff_C]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [A, u]
  ring
