import OMAStatements.S_oeis_a252978
import Mathlib

open OMA.S_oeis_a252978 Fin Matrix Finset PowerSeries
theorem P {S} [Fintype S] [DecidableEq S] (M : Matrix S S ℕ) (n) (v u : S → ℕ) : ∑ t : Fin (n+1) → S, u (t 0) * ((∏ i : Fin n, M (t i.castSucc) (t i.succ)) * v (t (last n))) = u ⬝ᵥ (M.mulVecLin^n) v := by
  induction n generalizing u with
  | zero => simp [← (Equiv.funUnique (Fin 1) S).symm.sum_comp, dotProduct]
  | succ n ih =>
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← ih]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    rfl
abbrev S := Fin 5 × Fin 2 × Fin 2
def Q : S → S → Bool := fun (i, c, d) (e, a, b) => e ≤ i.val + 1 ∧ i + a.val ≤ e ∧ c + e.val ≤ i + 1 + a ∧ i + a.val + b ≤ c + e ∧ c.val + d + e ≤ i + 1 + a + b
def M : Matrix S S ℕ := .of fun s t => if Q s t then 1 else 0
abbrev L := M.mulVecLin
def v (s : S) := if s.1.val = s.2.1 + s.2.2 + 2 then 1 else 0
def w (n : ℕ) (s : S) := ![n - s.1.val, n - s.1 + s.2.1, n - s.1 + s.2.1 + s.2.2]
theorem K (p : Fin 3 → Prop) : (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 := by simp [forall_fin_succ]
def W (n) : Set (Fin (n+1) → S) := {t | (t 0).1 = 0 ∧ (∀ i : Fin n, Q (t i.castSucc) (t i.succ)) ∧ v (t (last n)) = 1 ∧ ∀ i, (t i).1 ≤ i.val}
theorem H (n) : ∀ x ∈ {x | good (n+3) x}, ∃ t, ∃ _ : t ∈ W (n+2), (fun i => w i.1 (t i)) = x := by
  intro x h
  have b i : x i 0 ≤ i := by
    induction i using Fin.induction <;> grind [good, step01]
  simp [good, K, step01] at h
  obtain ⟨_, l, r, d, e⟩ := h
  have l := l (last (n+2)) rfl
  have m := r (last (n+2))
  have c : ∀ i : Fin (n+3), x (last (n+2)) 0 + i ≤ x i 0 + (n + 2) := Fin.reverseInduction (by simp) fun i _ => by
    have := d i.castSucc i.succ
    simp at *
    omega
  simp at l
  use fun i => (⟨i - x i 0, by grind⟩, ⟨x i 1 - x i 0, by grind⟩, ⟨x i 2 - x i 1, by grind⟩), ⟨by simpa, fun i => ?_, by simp [v]; omega, by simp⟩
  · simp [w, K, funext_iff]
    clear d e
    grind
  · have := r i.castSucc
    have := r i.succ
    have := d i.castSucc i.succ
    have := e i.castSucc i.succ
    have := b i.castSucc
    have := b i.succ
    simp [Q] at *
    omega
theorem A (n) : a (n+3) = (fun s => 0^s.1.val) ⬝ᵥ (L^(n+2)) v := by
  rw [← P, a, ← Set.ncard_congr (s := W (n+2)) (fun t _ i => w i.1 (t i)) ?_ ?_ (H n), W, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, card_filter]
  · congr with t
    simp [M, v, prod_boole, zero_pow_eq]
    have (h : (t 0).1 = 0) (q : ∀ i : Fin (n+2), Q (t i.castSucc) (t i.succ)) i : (t i).1.val ≤ i := by induction i using Fin.induction <;> grind [Q]
    grind
  · intro t ⟨h, q, l, b⟩
    have k i i' (e : i'.val = i.val + 1) : Q (t i) (t i') := by convert q ⟨i, by grind⟩ <;> grind
    simp [good, K, w, step01, h]
    have l i (e : i.val = n + 2) : v (t i) = 1 := by convert l; grind
    and_intros <;> grind [Q, v]
  · intro t t' h h' k
    ext i <;> have := congrFun k i <;> simp [w] at this <;> grind [W]
theorem OMA.solution : type_of% @OMA.S_oeis_a252978.main := by
  have : a 1 = 1 ∧ a 2 = 1 := by
    constructor <;> exact Set.ncard_eq_one.2 ⟨0, by ext; simp [good, K, step01, funext_iff, forall_fin_succ]; omega⟩
  have h (m : ℕ) := congrArg ((fun s => 0^s.1.val) ⬝ᵥ (L^m) ·) (show (L^7) v + 3 • (L^5) v = 3 • (L^6) v + (L^4) v by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [coeff_X, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> first | simp only [A, this]; decide +kernel | grind
  · intro n; grind [h (n-8)]
