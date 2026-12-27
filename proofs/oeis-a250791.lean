import OMAStatements.S_oeis_a250791
import Mathlib

open OMA.S_oeis_a250791 Fin Matrix Finset PowerSeries
theorem P {S} [Fintype S] [DecidableEq S] (M : Matrix S S ℕ) (n) (u : S → ℕ) : ∑ t : Fin (n+1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ (M.mulVecLin^n) 1 := by
  induction n generalizing u with
  | zero => simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | succ n ih =>
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← ih]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl
def M : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℕ := .of fun s t => if ∀ j : Fin 2, okBlock (s j.castSucc) (s j.succ) (t j.castSucc) (t j.succ) then 1 else 0
abbrev L := M.mulVecLin
theorem A (n) : a (n+1) = 1 ⬝ᵥ (L^(n+1)) 1 := by
  rw [← P, a, card_filter]
  congr with t
  simp [isValid, M, prod_boole]
theorem OMA.solution : type_of% @OMA.S_oeis_a250791.main := by
  have h (m : ℕ) := congrArg (1 ⬝ᵥ (L^(m+1)) ·) (show (L^4) 1 + 3 • (L^2) 1 + 2 • (L^1) 1 = 4 • (L^3) 1 + 2 • (L^0) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, add_right_comm _ 1, ← A] at h
  have : a 0 = 0 ∧ a 1 = 24 ∧ a 2 = 66 ∧ a 3 = 180 ∧ a 4 = 490 := by simp only [A]; decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro n; grind [h (n-5)]
  · ring_nf
    ext (_ | _ | _ | _ | _ | n) <;> simp [this, coeff_X, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> norm_num
    have := h n
    qify at this
    grind
  · intro n k
    have r := Real.sq_sqrt (show (0:ℝ) ≤ 3 by simp)
    induction n using Nat.strong_induction_on with | h n ih =>
    rcases n with _ | _ | _ | _ | _ | n
    iterate 5 simp_all; try grind
    have := h n
    rify at this
    simp [ih, pow_succ] at this ⊢
    grind only
