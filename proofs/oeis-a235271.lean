import OMAStatements.S_oeis_a235271
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_oeis_a235271 PowerSeries Finset

abbrev Row := Fin 2 → Fin 5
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

theorem count (n) : A235271 n = F n 1 := by
  unfold F A235271
  rw [← Equiv.sum_comp (Equiv.curry _ _ _)]
  simp [R]
  rfl


-- The absolute difference of adjacent entries alternates between d and
-- 5-d, giving d*(5-d) extensions by two rows. Isolate the 1,4 class.
def G (u : Row) := if T 1 u = 1 ∨ T 1 u = 4 then T 1 u else 0

theorem pair (n) : F (n+2) G = 4 * F n G := by
  have e : ∀ v, T (T G) v = 4 * G v := by decide +kernel
  rw [transfer, transfer]
  unfold F
  rw [mul_sum]
  exact sum_congr rfl fun u _ => by simp [e]

theorem step (n) : A235271 (n+3) + 2 * F n G = 6 * A235271 (n+1) := by
  have e : ∀ v, T (T (T 1)) v + 2 * G v = 6 * T 1 v := by decide +kernel
  simp only [count, transfer]
  unfold F
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by split <;> simp [e]

theorem OMA.solution : type_of% @OMA.S_oeis_a235271.main := by
  have z : A235271 1 = 40 := by decide +kernel
  have o : A235271 2 = 100 := by rw [count, transfer, transfer]; decide +kernel
  have u : F 0 G = 16 := by decide +kernel
  have v : F 1 G = 40 := by rw [transfer]; decide +kernel
  constructor
  · let f : PowerSeries ℤ := mk fun n => if n=0 then 0 else (A235271 n : ℤ)
    rw [show (1-2*X)*(1+2*X)*(1-6*X^2)*f = f-C 10*(X^2*f)+C 24*(X^4*f) by
          change _ = f-10*(X^2*f)+24*(X^4*f); ring,
        show 4*(X : PowerSeries ℤ)*(2+5*X)*(5-24*X^2) =
          C 40*X+C 100*X^2-C 192*X^3-C 480*X^4 by
          change _ = 40*X+100*X^2-192*X^3-480*X^4; ring]
    have a := step 0
    have b := step 1
    norm_num [z, o, u, v] at a b
    have a₃ : A235271 3 = 208 := by omega
    have a₄ : A235271 4 = 520 := by omega
    ext (_|_|_|_|_|k) <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow] <;>
      simp [f, o, z, a₃, a₄]
    have h : A235271 (k+5) + 24*A235271 (k+1) = 10*A235271 (k+3) := by
      linarith only [step k, step (k+2), pair k]
    linarith only [h]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    have g (k : ℕ) : (F k G : ℝ) = (-2:ℝ)^(k+1) + 9*2^(k+1) := by
      induction k using Nat.twoStepInduction with
      | zero | one => norm_num [u, v]
      | more k i j => rw [pair, Nat.cast_mul, i]; push_cast; ring
    induction n using Nat.twoStepInduction with
    | zero => norm_num [z]
    | one => norm_num [o]; rw [← Real.sqrt_eq_rpow]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    | more n i j =>
      have h : (A235271 (n+3):ℝ) + 2*F n G = 6*A235271 (n+1) := by exact_mod_cast step n
      rw [i, g] at h
      rw [show n+2+1 = n+3 by rfl, eq_sub_of_add_eq h]
      push_cast
      rw [show (1/2:ℝ)*(-1+(n+3:ℝ)) = 1/2*(-1+(n+1:ℝ))+1 by ring, Real.rpow_add (by norm_num : (0:ℝ)<6), Real.rpow_one]
      ring
