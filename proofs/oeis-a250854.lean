import OMAStatements.S_oeis_a250854

namespace OMAA250854Helpers
open OMA.S_oeis_a250854 Finset
abbrev R := Fin 3 → Fin 4
abbrev cell (a b c e : Fin 4) : Prop := Blk a b c e

instance (a b c e : Fin 4) : Decidable (cell a b c e) := by unfold cell Blk; infer_instance
abbrev Edge (u v : R) : Prop := ∀ i : Fin 2, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
instance (u v : R) : Decidable (Edge u v) := by unfold Edge; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a n = count n (fun _ => 1) := by
  let e : (Fin 3 → Fin (n+1) → Fin 4) ≃ (Fin (n+1) → R) :=
    ⟨fun f i j => f j i, fun f i j => f j i, fun _ => rfl, fun _ => rfl⟩
  have same := e.subtypeEquiv (p := fun f => ∀ i : Fin 2, ∀ j : Fin n,
      cell (f i.castSucc j.castSucc) (f i.castSucc j.succ) (f i.succ j.castSucc) (f i.succ j.succ))
    (q := Walk) (fun _ => forall_comm)
  unfold a Good count
  rw [Nat.card_congr same, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

-- Weights after successively prepending columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => push (tab i)

lemma tally (i n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih, count_succ, tab]

lemma small (i : ℕ) : a i = ∑ r, tab i r := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply]
  rfl

lemma rel : ∀ r : R, tab 7 r + 21 * tab 5 r + 35 * tab 3 r + 7 * tab 1 r = 7 * tab 6 r + 35 * tab 4 r + 21 * tab 2 r + tab 0 r := by decide +kernel

lemma recN (n : ℕ) : a (n + 7) + 21 * a (n + 5) + 35 * a (n + 3) + 7 * a (n + 1) = 7 * a (n + 6) + 35 * a (n + 4) + 21 * a (n + 2) + a n := by
  rw [tally 7, tally 6, tally 5, tally 4, tally 3, tally 2, tally 1, start n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 543 := (small 1).trans (by decide +kernel)
lemma v2 : a 2 = 2457 := (small 2).trans (by decide +kernel)
lemma v3 : a 3 = 8037 := (small 3).trans (by decide +kernel)
lemma v4 : a 4 = 21436 := (small 4).trans (by decide +kernel)
lemma v5 : a 5 = 49599 := (small 5).trans (by decide +kernel)
lemma v6 : a 6 = 103293 := (small 6).trans (by decide +kernel)
lemma v7 : a 7 = 198297 := (small 7).trans (by decide +kernel)

theorem rec0 : ∀ n : ℕ, 1 ≤ n → (a (n + 7) : ℤ) = 7 * a (n + 6) - 21 * a (n + 5) + 35 * a (n + 4) - 35 * a (n + 3) + 21 * a (n + 2) - 7 * a (n + 1) + a n := by
  intro n _
  have := recN n
  omega

set_option maxHeartbeats 1800000 in
theorem closed : ∀ n : ℕ, 1 ≤ n → 36 * (a n : ℤ) = 8 * (n : ℤ) ^ 6 + 141 * n ^ 5 + 953 * n ^ 4 + 3423 * n ^ 3 + 6527 * n ^ 2 + 6192 * n + 2304 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 8
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (n+1) (by omega)
      rw [h]
      push_cast
      linear_combination (norm := (push_cast; ring)) 7 * ih (n+7) (by omega) (by omega) - 21 * ih (n+6) (by omega) (by omega) + 35 * ih (n+5) (by omega) (by omega) - 35 * ih (n+4) (by omega) (by omega) + 21 * ih (n+3) (by omega) (by omega) - 7 * ih (n+2) (by omega) (by omega) + 1 * ih (n+1) (by omega) (by omega)

end OMAA250854Helpers

open OMA.S_oeis_a250854 OMAA250854Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250854.main :=
  ⟨v1, v2, v3, v4, v5, v6, v7, rec0, closed⟩
