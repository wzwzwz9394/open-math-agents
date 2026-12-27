import OMAStatements.S_oeis_a293312
import Mathlib

open Finset Fin Matrix OMA.S_oeis_a293312
theorem L {n : ℕ} (N : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) (a b : Fin n) : (N ^ k) a b = ∑ y : Fin k → Fin n, (∏ i, N ((cons a y : Fin (k + 1) → Fin n) i.castSucc) (y i)) * if (cons a y : Fin (k + 1) → Fin n) (last k) = b then 1 else 0 := by
  induction k generalizing a with
  | zero => simp [one_apply]
  | succ k ih =>
    rw [pow_succ', mul_apply, ← (consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
    simp [ih, prod_univ_succ, mul_sum, mul_assoc, ← succ_last, -cons_last, ← succ_castSucc]
theorem T (n k : ℕ) : A n (k + 1) = Set.ncard {y : Fin (k + 1) → Fin n | ∀ j, n - 1 ≤ (y j : ℕ) + y (finRotate _ j)} := by
  simp only [A, trace, Matrix.diag, L]
  rw [sum_comm]
  simp only [← succ_last, cons_succ, M, prod_boole]
  simp [Set.ncard_eq_toFinset_card']
  congr! 2 with x
  rw [forall_fin_succ, forall_fin_succ', and_comm]
  simp [← succ_castSucc]
theorem OMA.solution : type_of% @OMA.S_oeis_a293312.main := by
  intro n k hn hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [T, ← Set.ncard_image_of_injective (f := fun y => (fun j => n - 1 - y j, fun j => y j + y (finRotate _ j) - (n - 1)))]
  · congr
    ext ⟨e, l⟩
    constructor
    · rintro ⟨y, h, h2⟩ j
      grind
    · intro h
      refine ⟨fun j => ⟨n - 1 - e j, by omega⟩, fun j => ?_, ?_⟩
      on_goal 2 => ext j
      all_goals grind [h j, h (finRotate _ j)]
  · intro x y h
    ext j
    have := congrFun (congrArg Prod.fst h) j
    grind
