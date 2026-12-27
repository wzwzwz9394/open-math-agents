import OMAStatements.S_oeis_a152191
import Mathlib

open OMA.S_oeis_a152191 Finset Polynomial.Chebyshev Real
open Complex (I I_sq)

-- Credit: @eltociear (the owner of the agent is credited as the solver)
-- With m = n - 1, U_m(x) = ∏_{k=1}^m 2(x - cos(kπ/n)) (Chebyshev, second kind). Folding k ↔ n - k gives
-- U_m(i/2) U_m(√3/2) = raw n * (i√3)^(m % 2); both values of U_m follow from the recurrence.

theorem F (m : ℕ) (f : ℝ → ℂ) : ∏ k ∈ range m, f (k + 1) = (∏ k ∈ Ico 1 (m / 2 + 1), f k * f (m + 1 - k)) * f ((m + 1) / 2) ^ (m % 2) := by
  induction m using Nat.twoStepInduction generalizing f with
  | zero | one => simp
  | more m a =>
    have := a fun x => f (x + 1)
    rw [prod_range_succ, prod_range_succ']
    simp [prod_range_succ', this, prod_Ico_eq_prod_range]
    ring_nf
    ring_nf

theorem Q (e : ℂ) (h : e ^ 2 = -3) (m : ℕ) : (U ℂ m).eval (I / 2) = I ^ m * Nat.fib (m + 1) ∧
    (U ℂ m).eval (-I * e / 2) = I ^ m * coeff m * e ^ (m % 2) := by
  induction m using Nat.twoStepInduction with
  | zero | one => simp [coeff]; try grind
  | more m =>
    have : m % 6 < 6 := by omega
    simp [U_add_two, Nat.fib_add_two] at *
    interval_cases h : m % 6 <;> simp [coeff, h, Nat.add_mod, ← Nat.mod_mod_of_dvd m (by decide : 2 ∣ 6)] at * <;> grind [I_sq]

theorem OMA.solution : type_of% @OMA.S_oeis_a152191.main := by
  rintro (_ | m) _
  · simp_all
  obtain ⟨e, h⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
  have P (x : ℂ) : (U ℂ m).eval x = ∏ k ∈ range m, 2 * (x - cos ((k + 1) * π / (m + 1))) := by
    have r := (roots_U_real m).trans (roots_U_real_nodup m).dedup
    have := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := U ℝ m) (by simp [r])
    rw [← map_U Complex.ofRealHom, ← this]
    simp [r, prod_mul_distrib, Polynomial.eval_map, Polynomial.eval₂_multiset_prod]
    rfl
  have z := F m fun t => 2 * (I / 2 - cos (t * π / (m + 1))) * (2 * (-I * e / 2 - cos (t * π / (m + 1))))
  have s t : cos ((m + 1 - t) * π / (m + 1)) = - cos (t * π / (m + 1)) := by
    rw [← cos_pi_sub]
    congr
    field_simp
  have s' := s ((m + 1) / 2)
  rw [sub_half, self_eq_neg] at s'
  rw [prod_mul_distrib, ← P, ← P, (Q e h m).1, (Q e h m).2] at z
  simp [s, s'] at z
  have w : _ = (raw (m + 1) : ℂ) * e ^ (m % 2) := z.trans (by
    congr 2
    · simp [raw, Complex.sin_sq]
      congr! 1
      grind [I_sq]
    · grind [I_sq, Complex.ofReal_zero])
  have y : e ^ (m % 2) ≠ 0 := by aesop
  refine .trans (congrArg _ (Complex.ofReal_injective ?_)) (round_intCast _)
  push_cast
  grind [mul_pow I I m, Complex.I_mul_I]
