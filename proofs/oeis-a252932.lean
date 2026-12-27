import OMAStatements.S_oeis_a252932
import Mathlib

open OMA.S_oeis_a252932 Fin Matrix Finset PowerSeries
theorem P {S} [Fintype S] [DecidableEq S] (M : Matrix S S ℕ) (n) (u : S → ℕ) : ∑ t : Fin (n+1) → S, u (t 0) * ∏ i : Fin n, M (t i.castSucc) (t i.succ) = u ⬝ᵥ M^n *ᵥ 1 := by
  induction n generalizing u with
  | zero => simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | succ n ih =>
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', ← mulVec_mulVec, dotProduct_mulVec, ← ih]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl
abbrev S := Fin 4 × Fin 2
def Q : S → S → Bool := fun (i, c) (e, a) => e ≤ i.val + 1 ∧ i + a.val ≤ e ∧ c + e.val ≤ i + 1 + a
def M : Matrix S S ℕ := .of fun s t => if Q s t then 1 else 0
def w (n : ℕ) (s : S) := ![n - s.1.val, n - s.1 + s.2]
theorem A (n) : a (n+1) = (fun s => 0^s.1.val) ⬝ᵥ M^n *ᵥ 1 := by
  have b (t : Fin (n+1) → S) (h : (t 0).1 = 0 ∧ ∀ i, Q (t (castSucc i)) (t (succ i))) i : (t i).1.val ≤ i := by
    induction i using Fin.induction <;> grind [Q]
  rw [← P, a, ← Set.ncard_congr (s := {t : Fin (n+1) → S | (t 0).1 = 0 ∧ ∀ i : Fin n, Q (t i.castSucc) (t i.succ)}) fun t _ i => w i.1 (t i), Set.ncard_eq_toFinset_card', Set.toFinset_setOf, card_filter]
  · congr with t
    simp [M, prod_boole, zero_pow_eq]
    grind
  · intro t h
    have := b t h
    have k i i' (e : i'.val = i.val + 1) : Q (t i) (t i') := by convert h.2 ⟨i, by grind⟩ <;> grind
    simp [good, w, step01, h.1]
    and_intros <;> grind [Q]
  · intro t t' h h' k
    have := b t h
    have := b t' h'
    ext i <;> have := congrFun k i <;> simp [w] at this <;> grind
  · intro x h
    have b i : x i 0 ≤ i := by
      induction i using Fin.induction <;> grind [good, step01]
    simp [good, step01] at h
    use fun i => (⟨i - x i 0, by grind⟩, ⟨x i 1 - x i 0, by grind⟩), ⟨by simp, fun i => ?_⟩, ?_
    · simp [Q]
      and_intros <;> grind [h.2.2.2.1 i.castSucc i.succ, h.2.2.2.2 i.castSucc i.succ]
    · simp [w, funext_iff]
      grind
theorem OMA.solution : type_of% @OMA.S_oeis_a252932.main := by
  have h (m : ℕ) := congrArg ((fun s => 0^s.1.val) ⬝ᵥ M^m *ᵥ ·) (show M^6 *ᵥ 1 + 6 • M^4 *ᵥ 1 + M^2 *ᵥ 1 = 4 • M^5 *ᵥ 1 + 4 • M^3 *ᵥ 1 by decide +kernel)
  simp only [mulVec_add, mulVec_smul, mulVec_mulVec, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> first | grind | simp only [A]; decide
  · intro n; grind [h (n-7)]
