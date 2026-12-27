import OMAStatements.S_oeis_a184063
import Mathlib

-- Credit: @ceejcake
open OMA.S_oeis_a184063 Fin Matrix Finset
theorem P {S} [Fintype S] [DecidableEq S] (M : Matrix (S × S) (S × S) ℕ) (h : ∀ s t, s.2 ≠ t.1 → M s t = 0) (n) (u : S × S → ℕ) : ∑ t : Fin (n+2) → S, u (t 0, t 1) * ∏ i : Fin n, M (t i.castSucc.castSucc, t i.succ.castSucc) (t i.succ.castSucc, t i.succ.succ) = u ⬝ᵥ (M.mulVecLin^n) 1 := by
  induction n generalizing u with
  | zero => 
    simp [dotProduct, ← (finTwoArrowEquiv S).symm.sum_comp]
  | succ n ih =>
    rw [← (consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, sum_comm, pow_succ', Module.End.mul_apply, mulVecLin_apply, dotProduct_mulVec, ← ih]
    simp [consEquiv, prod_univ_succ, ← mul_assoc, ← sum_mul]
    congr with t
    simp [vecMul, dotProduct, Fintype.sum_prod_type]
    left
    congr with s
    rw [Fintype.sum_eq_single (t 0)]
    grind
theorem C {n} {x : Fin (n+1) → Fin 2 → Bool} (h : rowsNondecreasing x) : colsNondecreasing x ↔ ¬(x 0 0 ∧ ¬x 0 1) ∧ ∀ i : Fin n, ¬(¬x i.castSucc 0 ∧ ¬x i.castSucc 1 ∧ x i.succ 0 ∧ ¬x i.succ 1) := by
  have m : Monotone fun i => 2 * (x i 0).toNat + (x i 1).toNat := monotone_iff_le_succ.2 fun i => by have := h i; grind [Bool.toNat]
  constructor
  · rintro (k | ⟨w, a, b⟩)
    · grind
    refine ⟨by grind, fun i => ?_⟩
    have := @m w i.castSucc
    have := a i.succ
    grind [Bool.toNat]
  · intro ⟨k, l⟩
    by_cases e : ∀ r, x r 0 = x r 1
    · exact .inl e
    · push_neg at e
      obtain ⟨r, a, b⟩ := WellFounded.has_min wellFounded_lt {r | x r 0 ≠ x r 1} e
      refine .inr ⟨r, by grind, ?_⟩
      cases r using Fin.cases with
      | zero => grind
      | succ i => 
        have := b i.castSucc
        have := h i
        grind
abbrev S := (Fin 2 → Bool) × (Fin 2 → Bool)
def K : S → Bool := fun (r, s) => (!r 0 && s 0 || r 0 == s 0 && (!r 1 || s 1)) && !(!r 0 && !r 1 && s 0 && !s 1)
def w : S → ℕ := fun (r, s) => (r 0).toNat + (r 1).toNat + (s 0).toNat + (s 1).toNat
def M : Matrix S S ℕ := .of fun s t => if s.2 = t.1 ∧ K t ∧ w s ≤ w t + 1 ∧ w t ≤ w s + 1 then 1 else 0
abbrev L := M.mulVecLin
def u (s : S) := if !(s.1 0 && !s.1 1) && K s then 1 else 0
theorem A (n) : a (n+1) = u ⬝ᵥ (L^n) 1 := by
  classical
  rw [← P _ (by simp +contextual [M]), a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  congr with t
  simp [u, M, prod_boole, ← ite_and]
  congr 1
  apply propext
  constructor
  · intro ⟨r, c, s⟩
    have q := (C r).1 c
    have a := r 0
    have b := q.2 0
    simp at a b
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · have := r i.succ
      have := q.2 i.succ
      grind [K]
    · have := s i.castSucc i.succ rfl
      grind [w, subblockSum]
    · grind [K]
  · intro ⟨s, r⟩
    have p : rowsNondecreasing t := Fin.cases (by simp; grind [K]) (fun i => by have := s i; grind [K])
    refine ⟨p, (C p).2 ⟨by grind, Fin.cases (by simp; grind [K]) (fun i => by have := s i; grind [K])⟩, ?_⟩
    rintro ⟨i, _⟩ ⟨_, _⟩ rfl
    have := s ⟨i, by grind⟩
    simp [w, subblockSum] at *
    grind
theorem OMA.solution : type_of% @OMA.S_oeis_a184063.main := by
  have h (m : ℕ) := congrArg (u ⬝ᵥ (L^m) ·) (show (L^6) 1 + 6 • (L^4) 1 + (L^2) 1 = 4 • (L^5) 1 + 4 • (L^3) 1 by decide +kernel)
  simp only [map_add, map_smul, ← Module.End.mul_apply, ← pow_add, dotProduct_add, dotProduct_smul, ← A] at h
  constructor
  · intro n k
    induction n using Nat.strong_induction_on with | _ n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | _ | n
    any_goals simp only [A]; decide +kernel
    any_goals simp at k
    grind [h n, ih (n+3), ih (n+4), ih (n+5), ih (n+6)]
  · rintro (_ | _ | _ | _ | _ | _ | _ | n) k
    any_goals simp only [A]; decide +kernel
    any_goals grind
