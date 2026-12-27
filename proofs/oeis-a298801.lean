import OMAStatements.S_oeis_a298801
import Mathlib

open OMA.S_oeis_a298801 PowerSeries

-- Closed forms of the first four columns, by induction in the order of filling: every value below the
-- closed form sits at one of the listed earlier cells, and the closed form repeats none of them.
theorem k (s c : ℕ) : c ≤ 3 → c ≤ s → T s c = if c < 1 then s else if c < 3 then if s % 3 = 1 then s + 6 - 5 * c else s + c - 3 else
    if s % 3 = 2 ∧ s ≠ 8 then s + 1 else if s < 5 then 7 - s else if s < 9 then s - 6 else if s < 11 then 4 * s - 31 else s - 5 := by
  fun_induction T s c with | _ s c i
  intros
  refine IsLeast.csInf_eq ⟨fun u v a b d => i u v b d (by omega) a ▸ by clear i; grind (splits := 40), fun w h => ?_⟩
  replace h u v a b d := i u v b d (by omega) a ▸ h u v a b d
  have j x := h (w + x - 1) c
  have := (⟨j 0, j 1, j 2, j 3, j 5, j 6, j 7, h s 0, h s 2, h (s - 1) (c - 1), h (s - 2) (c - 2), h (s - 3) 0⟩ :
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear h i j
  grind (splits := 40)

theorem OMA.solution : type_of% @OMA.S_oeis_a298801.main := by
  refine ⟨?_, by grind [a, k]⟩
  ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_X, ← map_ofNat C, a, k] <;> grind
