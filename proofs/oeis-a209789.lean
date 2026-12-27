import OMAStatements.S_oeis_a209789
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_oeis_a209789 PowerSeries Finset

abbrev Row := Fin 2 → Fin 3
abbrev R (u v : Row) := validBlock (u 0) (u 1) (v 0) (v 1)

-- Give each valid array the weight of its first row. Summing over
-- that row replaces the weight function by its transfer T.
def F (n : ℕ) (f : Row → ℕ) :=
  ∑ u : Fin (n+1) → Row, if ∀ i : Fin n, R (u i.castSucc) (u i.succ) then f (u 0) else 0

def T (f : Row → ℕ) (v : Row) := ∑ u : Row, if R u v then f u else 0

theorem transfer (n f) : F (n+1) f = F n (T f) := by
  unfold F
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+2) => Row),
    Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro u _
  by_cases h : ∀ i : Fin n, R (u i.castSucc) (u i.succ) <;>
    simp [Fin.forall_fin_succ, h, T]

theorem count (n) : A209789 n = F n 1 / 2 := by
  unfold F A209789
  rw [← Equiv.sum_comp (Equiv.curry _ _ _)]
  simp [R]
  rfl

-- The nine rows have just two possible degrees. This yields the
-- recurrence before division by two, including the nine one-row arrays.
def deg (v : Row) := if v 0 = v 1 then 8 else 6
theorem degree : T 1 = deg := by
  funext v
  exact (by decide +kernel : ∀ u : Row, T 1 u=deg u) v

theorem raw (n) : F (n+2) 1 = 5 * F (n+1) 1 + 12 * F n 1 := by
  have e : ∀ v, T deg v = 5 * deg v + 12 := by decide +kernel
  simp only [transfer, degree]
  unfold F
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by simp [e]; split <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a209789.main := by
  have z : F 0 1 = 9 := by decide +kernel
  have o : F 1 1 = 60 := by rw [transfer,degree]; decide +kernel
  have even (n) : F (n+1) 1 % 2=0 := by
    induction n with
    | zero => simp [o]
    | succ n ih => change F (n+2) 1 % 2=0; rw [raw]; omega
  have r (n) : A209789 (n+3) = 5*A209789 (n+2) + 12*A209789 (n+1) := by
    simp only [count]
    have e : F (n+2) 1 % 2=0 := even (n+1)
    have l : F (n+3) 1 = 5*F (n+2) 1 + 12*F (n+1) 1 := raw (n+1)
    have := even n
    omega
  constructor
  · have a : A209789 1 = 30 := by rw [count,o]
    have b : A209789 2 = 204 := by rw [count,raw 0,o,z]
    let f : PowerSeries ℤ := mk fun n => if n=0 then 0 else (A209789 n : ℤ)
    change (1-5*X-12*X^2)*f = _
    rw [show (1-5*X-12*X^2)*f = f-C 5*(X*f)-C 12*(X^2*f) by
          change _ = f-5*(X*f)-12*(X^2*f); ring,
        show 6*(X : PowerSeries ℤ)*(5+9*X) = C 30*X+C 54*X^2 by
          change _ = 30*X+54*X^2; ring]
    ext (_|_|_|k) <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow] <;>
      simp [f, a, b, r]
  · have hs : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
    have formula (n : ℕ) : (F n 1 : ℝ) =
        2 * ((2 : ℝ) ^ (-2 - (n : ℤ)) *
          (3 * (5 + Real.sqrt 73) ^ n * (25 + 3 * Real.sqrt 73) +
           (5 - Real.sqrt 73) ^ n * (-75 + 9 * Real.sqrt 73)) / Real.sqrt 73) := by
      induction n using Nat.twoStepInduction with
      | zero => norm_num [z]; field_simp; ring
      | one => norm_num [o]; field_simp; ring
      | more n i j =>
        have l : (5 - Real.sqrt 73)^2 = 10*(5 - Real.sqrt 73)+48 := by nlinarith
        have r : (5 + Real.sqrt 73)^2 = 10*(5 + Real.sqrt 73)+48 := by nlinarith
        rw [raw, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, i, j]
        simp only [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast, pow_add, l, r]
        field_simp
        ring
    rintro (_|n) h
    · omega
    have t : (F (n+1) 1 : ℝ) = 2*A209789 (n+1) := by
      rw [count]
      exact_mod_cast (show F (n+1) 1=2*(F (n+1) 1/2) by have := even n; omega)
    exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) (t.symm.trans (formula _))
