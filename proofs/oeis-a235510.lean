import OMAStatements.S_oeis_a235510
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_oeis_a235510 PowerSeries Finset

abbrev Row := Fin 2 → Bool
abbrev M (u v : Row) := blockMaxMin (u 0) (u 1) (v 0) (v 1)
abbrev R (u v w : Row) := M u v ≤ M v w

-- Give each valid array the weight of its first two rows. Summing over
-- the first row replaces the weight function by its transfer T.
def F (n : ℕ) (f : Row → Row → ℤ) :=
  ∑ u : Fin (n+2) → Row, if ∀ i : Fin n, R (u i.castSucc.castSucc) (u i.castSucc.succ) (u i.succ.succ) then f (u 0) (u 1) else 0

def T (f : Row → Row → ℤ) (v w : Row) := ∑ u : Row, if R u v w then f u v else 0

theorem transfer (n f) : F (n+1) f = F n (T f) := by
  unfold F
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+3) => Row),
    Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro u _
  by_cases h : ∀ i : Fin n, R (u i.castSucc.castSucc) (u i.castSucc.succ) (u i.succ.succ) <;>
    simp [Fin.forall_fin_succ, h, T]

theorem count (n) : (A235510 (n+1) : ℤ) = F n 1 := by
  unfold F A235510
  rw [← Equiv.sum_comp (Equiv.curry _ _ _)]
  simp [R, M]
  rfl


-- Subtract the quadratic recurrence. Its remainder increases by one
-- every two steps, coming solely from the all-ones array.
def U (v w : Row) := T (T 1) v w - 3 * T 1 v w - 2
def H (v w : Row) : ℤ := if M v w = 2 then 1 else 0

theorem recurrence (n : ℕ) : 4*(A235510 (n+3) : ℤ) =
    12*A235510 (n+2) + 8*A235510 (n+1) + 2*(n : ℤ) + 11 + (-1:ℤ)^n := by
  have q (k) : F k H = 1 := by
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      have e : ∀ v w, T H v w = H v w := by decide +kernel
      rw [transfer, show T H = H from funext fun v => funext (e v), ih]
  have step (k) : F (k+2) U = F k U + 1 := by
    have e : ∀ v w, T (T U) v w = U v w + H v w := by decide +kernel
    rw [transfer, transfer, ← q k]
    unfold F
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => by simp [e]; split <;> simp
  have h : 4*F n U = 2*(n:ℤ) + 11 + (-1:ℤ)^n := by
    induction n using Nat.twoStepInduction with
    | zero => decide +kernel
    | one => rw [transfer]; decide +kernel
    | more k i j => rw [step, pow_add]; norm_num; omega
  have d : F n U = (A235510 (n+3) : ℤ) - 3*A235510 (n+2) - 2*A235510 (n+1) := by
    simp only [count, transfer]
    unfold F
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by simp [U]; split <;> simp
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a235510.main := by
  have z : A235510 1 = 16 := by decide +kernel
  have o : A235510 2 = 58 := by decide +kernel
  constructor
  · let f : PowerSeries ℤ := mk fun n => if n=0 then 0 else (A235510 n : ℤ)
    rw [show (1-X)^2*(1+X)*(1-3*X-2*X^2)*f =
          f-C 4*(X*f)+C 6*(X^3*f)-X^4*f-C 2*(X^5*f) by
          change _ = f-4*(X*f)+6*(X^3*f)-X^4*f-2*(X^5*f); ring,
        show (X : PowerSeries ℤ)*(16-6*X-23*X^2+6*X^3+8*X^4) =
          C 16*X-C 6*X^2-C 23*X^3+C 6*X^4+C 8*X^5 by
          change _ = 16*X-6*X^2-23*X^3+6*X^4+8*X^5; ring]
    have a := recurrence 0
    have b := recurrence 1
    have c := recurrence 2
    norm_num [z, o] at a b c
    ext (_|_|_|_|_|_|k) <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow] <;>
      simp [f, o, z] <;> try omega
    have d := recurrence k
    have e := recurrence (k+1)
    have g := recurrence (k+2)
    have h := recurrence (k+3)
    simp only [pow_add] at e g h
    norm_num at e g h
    linarith only [d,e,g,h]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    induction n using Nat.twoStepInduction with
    | zero => norm_num [z]; field_simp; nlinarith
    | one => norm_num [o]; field_simp; nlinarith [congrArg (· * Real.sqrt 17) hs]
    | more n i j =>
      have l : (3 - Real.sqrt 17)^2 = 6*(3 - Real.sqrt 17)+8 := by nlinarith only [hs]
      have r : (3 + Real.sqrt 17)^2 = 6*(3 + Real.sqrt 17)+8 := by nlinarith only [hs]
      have eq : 4*(A235510 (n+3) : ℝ) =
          12*A235510 (n+2) + 8*A235510 (n+1) + 2*(n : ℝ) + 11 + (-1:ℝ)^n := by
        exact_mod_cast recurrence n
      rw [show n+2+1 = n+3 by rfl, (eq_div_iff (by norm_num : (4:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans eq), i, j, show n+3 = n+1+2 by rfl]
      simp only [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_neg_one, zpow_natCast, pow_add, l, r]
      push_cast
      field_simp
      ring
