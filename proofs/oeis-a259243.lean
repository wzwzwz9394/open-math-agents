import OMAStatements.S_oeis_a259243
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_oeis_a259243 PowerSeries Finset

abbrev Row := Fin 2 → Bool
abbrev R (u v : Row) := validBlock (u 0) (u 1) (v 1) (v 0)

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

theorem count (n) : A259243 n = F n 1 := by
  unfold F A259243
  rw [← Equiv.sum_comp (Equiv.curry _ _ _)]
  simp [R]
  rfl

theorem recurrence (n) : A259243 (n+2) = A259243 (n+1) + 3 * A259243 n := by
  have e : ∀ v, T (T 1) v = T 1 v + 3 := by decide +kernel
  simp only [count, transfer]
  unfold F
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by simp [e]; split <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a259243.main := by
  have z : A259243 0 = 4 := by decide +kernel
  have o : A259243 1 = 9 := by decide +kernel
  constructor
  · let f : PowerSeries ℤ := mk fun n => if n=0 then 0 else (A259243 n : ℤ)
    change (1-X-3*X^2)*f = _
    rw [show (1-X-3*X^2)*f = f-X*f-C 3*(X^2*f) by change _ = f-X*f-3*(X^2*f); ring,
      show 3*(X : PowerSeries ℤ)*(3+4*X) = C 9*X+C 12*X^2 by change _ = 9*X+12*X^2; ring]
    ext (_|_|_|k) <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow] <;>
      simp [f, o, z, recurrence]
  · intro n hn
    clear hn
    have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    induction n using Nat.twoStepInduction with
    | zero => norm_num [z]; field_simp; ring
    | one => norm_num [o]; field_simp; ring
    | more n i j =>
      have l : (1 - Real.sqrt 13)^2 = 2*(1 - Real.sqrt 13)+12 := by nlinarith
      have r : (1 + Real.sqrt 13)^2 = 2*(1 + Real.sqrt 13)+12 := by nlinarith
      rw [recurrence, Nat.cast_add, Nat.cast_mul, i, j]
      simp only [zpow_neg, zpow_natCast, pow_add, l, r]
      field_simp
      ring
