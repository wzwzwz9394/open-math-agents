import OMAStatements.S_oeis_a259290
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_oeis_a259290 PowerSeries Finset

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

theorem count (n) : A259290 n = F n 1 := by
  unfold F A259290
  rw [← Equiv.sum_comp (Equiv.curry _ _ _)]
  simp [R]
  rfl

theorem recurrence (n) : A259290 (n+2) = A259290 (n+1) + 4 * A259290 n := by
  have e : ∀ v, T (T 1) v = T 1 v + 4 := by decide +kernel
  simp only [count, transfer]
  unfold F
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by simp [e]; split <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a259290.main := by
  have z : A259290 0 = 4 := by decide +kernel
  have o : A259290 1 = 10 := by decide +kernel
  constructor
  · let f : PowerSeries ℤ := mk fun n => if n=0 then 0 else (A259290 n : ℤ)
    change (1-X-4*X^2)*f = _
    rw [show (1-X-4*X^2)*f = f-X*f-C 4*(X^2*f) by change _ = f-X*f-4*(X^2*f); ring,
      show 2*(X : PowerSeries ℤ)*(5+8*X) = C 10*X+C 16*X^2 by change _ = 10*X+16*X^2; ring]
    ext (_|_|_|k) <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow] <;>
      simp [f, o, z, recurrence]
  · intro n hn
    clear hn
    have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    induction n using Nat.twoStepInduction with
    | zero => norm_num [z]; field_simp; ring
    | one => norm_num [o]; field_simp; ring
    | more n i j =>
      have l : (1 - Real.sqrt 17)^2 = 2*(1 - Real.sqrt 17)+16 := by nlinarith
      have r : (1 + Real.sqrt 17)^2 = 2*(1 + Real.sqrt 17)+16 := by nlinarith
      rw [recurrence, Nat.cast_add, Nat.cast_mul, i, j]
      simp only [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, zpow_natCast, pow_add, l, r]
      field_simp
      ring
