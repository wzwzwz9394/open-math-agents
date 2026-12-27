import OMAStatements.S_oeis_a303930
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

open Finset Matrix PowerSeries

namespace OpenMath.A303930

open OMA.S_oeis_a303930

def entries : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,0,0,1; 0,1,1,1; 0,1,1,1; 1,1,1,2]

lemma entries_eq : entries = transfer := by decide +kernel

lemma vector_step (n : ℕ) : v (n+1) = transfer *ᵥ v n := rfl

lemma vector_rec (k : ℕ) :
    v (k+3) = (5 : ℤ) • v (k+2) - (5 : ℤ) • v (k+1) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add]
    simp only [vector_step, ← entries_eq]
    decide +kernel
  | succ k ih =>
    have h := congrArg (fun z : Fin 4 → ℤ => transfer *ᵥ z) ih
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, ← vector_step] at h
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

lemma unrestr_rec (k : ℕ) :
    unrestricted (k+3) = 5 * unrestricted (k+2) - 5 * unrestricted (k+1) := by
  have h := congrFun (vector_rec k) (0 : Fin 4)
  simp only [Pi.sub_apply,Pi.smul_apply] at h
  simpa [unrestricted,zsmul_eq_mul] using h

lemma horiz_rec (k : ℕ) :
    horizontal (k+2) = 3 * horizontal (k+1) - horizontal k := by
  simp only [horizontal, symmetricState]
  omega

lemma refl_rec (k : ℕ) :
    reflected (k+5) = 5 * reflected (k+3) - 5 * reflected (k+1) := by
  by_cases h : k = 0
  · subst k
    simp only [Nat.zero_add, reflected, vector_step, ← entries_eq]
    decide +kernel
  · let j := (k+5)/2 - 3
    have hv := vector_rec j
    have ha : j + 3 = (k+5)/2 := by omega
    have hb : j + 2 = (k+3)/2 := by omega
    have hc : j + 1 = (k+1)/2 := by omega
    rw [ha,hb,hc] at hv
    simp only [reflected, show (k+5)%2 = (k+1)%2 by omega,
      show (k+3)%2 = (k+1)%2 by omega]
    have f (i : Fin 4) := congrFun hv i
    simp only [Pi.sub_apply,Pi.smul_apply] at f
    simp at f
    have := f 0
    have := f 1
    have := f 2
    have := f 3
    split <;> omega

lemma numerator_residual (k : ℕ) :
    numerator (k+9) - 8 * numerator (k+8) + 16 * numerator (k+7) + 20 * numerator (k+6) - 95 * numerator (k+5) + 60 * numerator (k+4) + 80 * numerator (k+3) - 100 * numerator (k+2) + 25 * numerator (k+1) = 0 := by
  unfold numerator
  linarith [unrestr_rec (k+6),unrestr_rec (k+5),unrestr_rec (k+4),unrestr_rec (k+3),unrestr_rec (k+1),unrestr_rec k,
    horiz_rec (k+7),horiz_rec (k+6),horiz_rec (k+4),horiz_rec (k+3),horiz_rec (k+2),horiz_rec (k+1),
    refl_rec (k+4),refl_rec (k+3),refl_rec (k+2),refl_rec (k+1),refl_rec k]

theorem recurrence (n : ℕ) (hn : 9 ≤ n) :
    a n = 8 * a (n-1) - 16 * a (n-2) - 20 * a (n-3) + 95 * a (n-4) - 60 * a (n-5) - 80 * a (n-6) + 100 * a (n-7) - 25 * a (n-8) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+9 := ⟨n-9, by omega⟩
  have h := congrArg (fun n : ℤ => (n : ℚ)) (numerator_residual k)
  push_cast at h
  simp (disch := decide) only [a,Nat.add_sub_assoc,Nat.reduceSub]
  linear_combination h / 4

end OpenMath.A303930

open OpenMath.A303930 OMA.S_oeis_a303930 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a303930.main := by
  refine ⟨recurrence,?_⟩
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 9
  · interval_cases n <;> decide +kernel
  · simp (disch := omega) only [series,if_pos,if_neg]
    linarith [recurrence n (by omega)]
