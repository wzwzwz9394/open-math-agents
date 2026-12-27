import OMAStatements.S_oeis_a183979
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Parity

open OMA.S_oeis_a183979 PowerSeries Finset

abbrev Row := Fin 3 → Bool
abbrev B (u v : Row) (j : Fin 2) := blockSum (u j.castSucc) (u j.succ) (v j.castSucc) (v j.succ)
def R (s : Fin 5) (u v : Row) := ∀ j, B u v j = s.val
instance (s u v) : Decidable (R s u v) := by unfold R; infer_instance

-- Track the common sum as well as the first row.
def F (n : ℕ) (f : Fin 5 → Row → ℕ) :=
  ∑ s, ∑ u : Fin (n+1) → Row, if ∀ i : Fin n, R s (u i.castSucc) (u i.succ) then f s (u 0) else 0

def T (f : Fin 5 → Row → ℕ) (s : Fin 5) (v : Row) :=
  ∑ u : Row, if R s u v then f s u else 0

theorem transfer (n f) : F (n+1) f = F n (T f) := by
  unfold F
  apply sum_congr rfl
  intro s _
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+2) => Row),
    Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro u _
  by_cases h : ∀ i : Fin n, R s (u i.castSucc) (u i.succ) <;>
    simp [Fin.forall_fin_succ, h, T]

theorem count (n) : A183979 (n+1) = F (n+1) 1 / 4 := by
  classical
  unfold A183979 F
  rw [card_filter, sum_comm, ← Equiv.sum_comp (Equiv.curry _ _ _)]
  congr 1
  apply sum_congr rfl
  intro A _
  let W (i : Fin (n+1)) := B (A.curry i.castSucc) (A.curry i.succ)
  change (if ∃ s : ℕ, ∀ i j, W i j = s then 1 else 0) =
    ∑ s : Fin 5, if ∀ i j, W i j = s.val then 1 else 0
  rw [sum_ite_zero]
  · simp only [mem_univ, true_and]
    congr 1
    apply propext
    constructor
    · rintro ⟨s, h⟩
      have b : ∀ u v j, B u v j < 5 := by decide +kernel
      exact ⟨⟨s, (h 0 0) ▸ b _ _ _⟩, h⟩
    · exact fun ⟨s, h⟩ => ⟨s, h⟩
  · exact fun i _ j _ h k => Fin.ext ((h 0 0).symm.trans (k 0 0))

-- The components with one or two continuations at every step account
-- for the correction to the two-step doubling rule.
def C₁ (s v) := if T 1 s v = 1 ∧ T (T 1) s v = 1 then 1 else 0
def C₂ (s v) := if s = 2 ∧ T 1 s v = 2 then 1 else 0

theorem raw (n : ℕ) : F (n+3) 1 + 12 = 2*F (n+1) 1 + 8*2^n := by
  have a : F n C₁ = 12 := by
    induction n with
    | zero => decide +kernel
    | succ k ih =>
      have e : ∀ s v, T C₁ s v = C₁ s v := by decide +kernel
      rw [transfer, show T C₁ = C₁ from funext fun s => funext (e s), ih]
  have b : F n C₂ = 2*2^n := by
    clear a
    induction n with
    | zero => decide +kernel
    | succ k ih =>
      have e : ∀ s v, T C₂ s v = 2*C₂ s v := by decide +kernel
      rw [transfer, pow_succ, ← mul_assoc, ← ih]
      unfold F
      rw [mul_comm _ 2]
      simp only [mul_sum, e, mul_ite, mul_zero]
  have e : ∀ s v, T (T (T 1)) s v + C₁ s v = 2*T 1 s v + 4*C₂ s v := by decide +kernel
  rw [← a, show 8*2^n = 4 * F n C₂ by rw [b]; ring, transfer, transfer, transfer, transfer]
  unfold F
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun u _ => ?_
  split <;> simp [e]

theorem OMA.solution : type_of% @OMA.S_oeis_a183979.main := by
  have a : F 1 1 = 24 := by rw [transfer]; decide +kernel
  have b : F 2 1 = 32 := by rw [transfer, transfer]; decide +kernel
  have z : A183979 1 = 6 := by rw [count 0, a]
  have o : A183979 2 = 8 := by rw [count 1, b]
  have step (n) : A183979 (n+3) + 3 = 2*A183979 (n+1) + 2*2^n := by
    have d : F (n+1) 1 % 4 = 0 := by
      induction n using Nat.twoStepInduction with
      | zero | one => norm_num [a,b]
      | more k i j =>
        change F (k+3) 1 % 4 = 0
        have := raw k
        omega
    rw [count, count]
    have := raw n
    change F (n+3) 1 / 4 + 3 = 2 * (F (n+1) 1 / 4) + 2*2^n
    omega
  constructor
  · let f : PowerSeries ℤ := mk fun n => if n=0 then 0 else (A183979 n : ℤ)
    rw [show (1-X)*(1-2*X)*(1-2*X^2)*f = f-C 3*(X*f)+C 6*(X^3*f)-C 4*(X^4*f) by
          change _ = f-3*(X*f)+6*(X^3*f)-4*(X^4*f); ring,
        show (X : PowerSeries ℤ)*(6-10*X-13*X^2+20*X^3) =
          C 6*X-C 10*X^2-C 13*X^3+C 20*X^4 by
          change _ = 6*X-10*X^2-13*X^3+20*X^4; ring]
    have h := step 0
    have g := step 1
    norm_num [z,o] at h g
    ext (_|_|_|_|_|k) <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow] <;>
      simp [f, o, z] <;> try omega
    have p := step (k+1)
    have q := step (k+2)
    simp only [pow_add] at p q
    have r : A183979 (k+5) + 6*A183979 (k+2) = 3*A183979 (k+4) + 4*A183979 (k+1) := by
      linarith only [step k, p, q]
    linarith only [r]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction n using Nat.twoStepInduction with
    | zero | one => norm_num [Nat.even_iff, z, o]
    | more n i j =>
      have h := step n
      rw [show n+2+1 = n+3 by rfl, show (n+3)/2 = (n+1)/2+1 by omega,
        show (n+3+1)/2 = (n+1+1)/2+1 by omega, show n+3-1 = n+2 by omega]
      simp only [Nat.add_sub_cancel, Nat.even_iff, pow_succ] at i ⊢
      split at i <;> split <;> omega
