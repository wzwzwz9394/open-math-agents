import OMAStatements.S_oeis_a185761
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_oeis_a185761 PowerSeries Finset

abbrev Row := Fin 2 → Bool
abbrev R (u v w : Row) := blockTrace (u 0) (v 1) ≠ blockTrace (v 0) (w 1)

-- Give each valid array the weight of its first two rows. Summing over
-- the first row replaces the weight function by its transfer T.
def F (n : ℕ) (f : Row → Row → ℕ) :=
  ∑ u : Fin (n+2) → Row, if ∀ i : Fin n, R (u i.castSucc.castSucc) (u i.castSucc.succ) (u i.succ.succ) then f (u 0) (u 1) else 0

def T (f : Row → Row → ℕ) (v w : Row) := ∑ u : Row, if R u v w then f u v else 0

theorem transfer (n f) : F (n+1) f = F n (T f) := by
  unfold F
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+3) => Row),
    Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro u _
  by_cases h : ∀ i : Fin n, R (u i.castSucc.castSucc) (u i.castSucc.succ) (u i.succ.succ) <;>
    simp [Fin.forall_fin_succ, h, T]

theorem count (n) : A185761 (n+1) = F n 1 := by
  unfold F A185761
  rw [← Equiv.sum_comp (Equiv.curry _ _ _)]
  simp [R]
  rfl

theorem recurrence (n) : A185761 (n+3) = A185761 (n+2) + 4 * A185761 (n+1) := by
  cases n with
  | zero => decide +kernel
  | succ k =>
    have e : ∀ v w, T (T (T 1)) v w = T (T 1) v w + 4 * T 1 v w := by decide +kernel
    simp only [count, transfer]
    unfold F
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by simp [e]; split <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a185761.main := by
  have z : A185761 1 = 16 := by decide +kernel
  have o : A185761 2 = 40 := by decide +kernel
  constructor
  · let f : PowerSeries ℤ := mk fun n => if n=0 then 0 else (A185761 n : ℤ)
    change (1-X-4*X^2)*f = _
    rw [show (1-X-4*X^2)*f = f-X*f-C 4*(X^2*f) by change _ = f-X*f-4*(X^2*f); ring,
      show 8*(X : PowerSeries ℤ)*(2+3*X) = C 16*X+C 24*X^2 by change _ = 16*X+24*X^2; ring]
    ext (_|_|_|k) <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow] <;>
      simp [f, o, z, recurrence]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    induction n using Nat.twoStepInduction with
    | zero => norm_num [z]; field_simp; ring
    | one => norm_num [o]; field_simp; nlinarith [congrArg (· * Real.sqrt 17) hs]
    | more n i j =>
      have l : (1 - Real.sqrt 17)^2 = 2*(1 - Real.sqrt 17)+16 := by nlinarith
      have r : (1 + Real.sqrt 17)^2 = 2*(1 + Real.sqrt 17)+16 := by nlinarith
      rw [show n+2+1 = n+3 by rfl, recurrence, Nat.cast_add, Nat.cast_mul, i, j]
      rw [show n+3 = n+1+2 by rfl]
      simp only [zpow_neg, zpow_natCast, pow_add, l, r]
      field_simp
      ring
