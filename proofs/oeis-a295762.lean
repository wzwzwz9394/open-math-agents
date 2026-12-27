import OMAStatements.S_oeis_a295762
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Reduce the defining equation coefficientwise modulo two. The inner series then
becomes `X`, so the coefficient sum for composition has only its diagonal term.
The resulting recurrence reads off powers of two by repeatedly halving the index.
This follows the reduction modulo two of [romechenko's proof](https://github.com/lefttosolve2/open-math-agents/pull/58664). -/

open PowerSeries OMA.S_oeis_a295762

private theorem coefficient_step {A : PowerSeries ℤ} (hA : IsA295762 A) (n : ℕ) :
    ((coeff n A : ℤ) : ZMod 2) = (if n = 1 then 1 else 0) +
      (if 2 ∣ n then ((coeff (n / 2) A : ℤ) : ZMod 2) else 0) := by
  let ρ := Int.castRingHom (ZMod 2)
  have two : (2 : (ZMod 2)⟦X⟧) = 0 := by rw [← map_ofNat C 2,show (2:ZMod 2)=0 by decide,map_zero]
  have diagonal (k : ℕ) : ρ (coeff n ((X - 2 * psSubPow A 2) ^ k)) =
      if n = k then 1 else 0 := by
    rw [← coeff_map, map_pow, map_sub, map_mul, map_ofNat, two, zero_mul, sub_zero, map_X,
      coeff_X_pow]
  change ρ (coeff n A) = _
  calc
    _ = ρ (coeff n (psComp A (X - 2 * psSubPow A 2))) := by
      simp only [psComp, coeff_mk, map_sum, map_mul, diagonal, mul_ite, mul_one, mul_zero]
      simp
    _ = ρ (coeff n (X + psSubPow A 2)) := by rw [hA.2]
    _ = _ := by
      simp only [map_add, coeff_X, psSubPow, coeff_mk]
      split_ifs <;> simp [ρ]

private theorem power_step {n : ℕ} (hn : 1 < n) :
    (∃ k : ℕ, n = 2 ^ k) ↔ 2 ∣ n ∧ ∃ k : ℕ, n / 2 = 2 ^ k := by
  constructor
  · rintro ⟨k | k, hk⟩
    · simp at hk; omega
    · rw [hk, pow_succ]
      exact ⟨by simp, k, by omega⟩
  · rintro ⟨hd, k, hk⟩
    exact ⟨k + 1, by rw [pow_succ]; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a295762.main := by
  intro A hA n
  rw [← Int.odd_iff, ← ZMod.intCast_eq_one_iff_odd]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hA.1, eq_comm (a:=0) (b:=(_ : ℕ))]
    | 1 =>
      rw [coefficient_step hA]
      norm_num
      exact ⟨0,rfl⟩
    | m + 2 =>
      rw [coefficient_step hA, if_neg (by omega), zero_add, power_step (by omega)]
      split_ifs with hd
      · simpa [hd] using ih ((m + 2) / 2) (by omega)
      · simp [hd]
