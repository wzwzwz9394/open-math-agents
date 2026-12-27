import OMAStatements.S_oeis_a184145
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_oeis_a184145 PowerSeries Finset

abbrev Row := Fin 2 → Fin 4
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

theorem count (n) : A184145 n = F n 1 / 4 := by
  unfold F A184145
  rw [← Equiv.sum_comp (Equiv.curry _ _ _)]
  simp [R]
  rfl

theorem raw (n) : F (n+2) 1 = 9 * F (n+1) 1 + 28 * F n 1 := by
  have e : ∀ v, T (T 1) v = 9 * T 1 v + 28 := by decide +kernel
  simp only [transfer]
  unfold F
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by simp [e]; split <;> simp

theorem recurrence (n) : A184145 (n+2) = 9 * A184145 (n+1) + 28 * A184145 n := by
  have d (k) : F k 1 % 4 = 0 := by
    induction k using Nat.twoStepInduction with
    | zero | one => decide +kernel
    | more k i j => rw [raw]; omega
  rw [count, count, count, raw]
  have := d n
  have := d (n+1)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a184145.main := by
  have z : A184145 0 = 4 := by decide +kernel
  have o : A184145 1 = 43 := by decide +kernel
  constructor
  · let f : PowerSeries ℤ := mk fun n => if n=0 then 0 else (A184145 n : ℤ)
    change (1-9*X-28*X^2)*f = _
    rw [show (1-9*X-28*X^2)*f = f-C 9*(X*f)-C 28*(X^2*f) by change _ = f-9*(X*f)-28*(X^2*f); ring,
      show (X : PowerSeries ℤ)*(43+112*X) = C 43*X+C 112*X^2 by change _ = 43*X+112*X^2; ring]
    ext (_|_|_|k) <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow] <;>
      simp [f, o, z, recurrence]
  · intro n hn
    clear hn
    have hs : Real.sqrt 193 ^ 2 = 193 := Real.sq_sqrt (by norm_num)
    induction n using Nat.twoStepInduction with
    | zero => norm_num [z]; field_simp; ring
    | one => norm_num [o]; field_simp; ring
    | more n i j =>
      have l : (9 - Real.sqrt 193)^2 = 18*(9 - Real.sqrt 193)+112 := by nlinarith only [hs]
      have r : (9 + Real.sqrt 193)^2 = 18*(9 + Real.sqrt 193)+112 := by nlinarith only [hs]
      rw [recurrence, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, i, j]
      simp only [zpow_neg, zpow_natCast, pow_add, l, r]
      field_simp
      ring
