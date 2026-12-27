import OMAStatements.S_oeis_a192753

namespace OMA.P192753
open OMA.S_oeis_a192753 Polynomial

def w : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((w n).2 + (4 * ((n : ℤ) + 1) + 3), (w n).1 + (w n).2)

lemma A (n : ℕ) : a n = (w n).2 := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ[X], p n = C (w n).2 * X + C (w n).1 + (X ^ 2 - X - 1) * s := by
    induction n with
    | zero => exact ⟨0, by simp [w, p]⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨X * s + C (w n).2, by simp [p,w,hs]; ring⟩
  rw [a, (div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
    degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
  simp [-eq_intCast, coeff_C]

end OMA.P192753

open OMA.S_oeis_a192753 OMA.P192753 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a192753.main := by
  ext (_|_|_|_|n) <;>
  simp [pow_succ, mul_sub, sub_mul, add_mul, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_X, A, w, ← map_ofNat (C : ℤ →+* _), coeff_mul_C, -eq_intCast]
