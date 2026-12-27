import OMAStatements.S_oeis_a320097

-- Previous proof credited @colorcatalyst (#52169); shortened by @cgaray using Claude Code.

open Finset Matrix

namespace OpenMath.A320097

open OMA.S_oeis_a320097

theorem state_succ (n : ℕ) : state (n+1) = transfer *ᵥ state n := rfl

theorem state_recurrence (k : ℕ) :
    state (k + 7) = (36 : ℤ) • state (k + 6) - (7 : ℤ) • state (k + 5) - (201 : ℤ) • state (k + 4)
      + (49 : ℤ) • state (k + 3) + (20 : ℤ) • state (k + 2) - (5 : ℤ) • state (k + 1) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have h := congrArg (fun v : Fin 16 → ℤ => transfer *ᵥ v) ih
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      ← state_succ] at h
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem recurrence (n : ℕ) (hn : 7 ≤ n) :
    a n = 36 * a (n - 1) - 7 * a (n - 2) - 201 * a (n - 3)
      + 49 * a (n - 4) + 20 * a (n - 5) - 5 * a (n - 6) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k + 7 := ⟨n - 7, by omega⟩
  simpa [a, zsmul_eq_mul] using congrFun (state_recurrence k) (0 : Fin 16)

end OpenMath.A320097

open OMA.S_oeis_a320097 OpenMath.A320097 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a320097.main := by
  refine ⟨recurrence,?_⟩
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 7
  · rcases n with _|_|_|_|_|_|_|m <;> first | omega | decide +kernel
  · simp (disch := omega) only [if_pos, if_neg, series]
    have h := recurrence n (by omega)
    omega
