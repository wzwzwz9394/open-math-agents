import OMAStatements.S_oeis_a250814
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
namespace OMAA250814Helpers
open OMA.S_oeis_a250814 Finset
abbrev R := Fin 3 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := Blk a b c e

instance (a b c e : Fin 3) : Decidable (cell a b c e) := by unfold cell Blk; infer_instance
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
  let e : (Fin 3 → Fin (n+1) → Fin 3) ≃ (Fin (n+1) → R) :=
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

lemma rel : ∀ r : R, tab 5 r + 10 * tab 3 r + 5 * tab 1 r = 5 * tab 4 r + 10 * tab 2 r + tab 0 r := by decide +kernel

lemma recN (n : ℕ) : a (n + 5) + 10 * a (n + 3) + 5 * a (n + 1) = 5 * a (n + 4) + 10 * a (n + 2) + a n := by
  rw [tally 5, tally 4, tally 3, tally 2, tally 1, start n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 129 := (small 1).trans (by decide +kernel)
lemma v2 : a 2 = 379 := (small 2).trans (by decide +kernel)
lemma v3 : a 3 = 873 := (small 3).trans (by decide +kernel)
lemma v4 : a 4 = 1731 := (small 4).trans (by decide +kernel)
lemma v5 : a 5 = 3097 := (small 5).trans (by decide +kernel)

theorem rec0 : ∀ n : ℕ, 1 ≤ n → (a (n + 5) : ℤ) = 5 * a (n + 4) - 10 * a (n + 3) + 10 * a (n + 2) - 5 * a (n + 1) + a n := by
  intro n _
  have := recN n
  omega

set_option maxHeartbeats 1800000 in
theorem closed : ∀ n : ℕ, 1 ≤ n → 1 * (a n : ℤ) = (n : ℤ) ^ 4 + 10 * n ^ 3 + 37 * n ^ 2 + 54 * n + 27 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 6
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (n+1) (by omega)
      rw [h]
      push_cast
      linear_combination (norm := (push_cast; ring)) 5 * ih (n+5) (by omega) (by omega) - 10 * ih (n+4) (by omega) (by omega) + 10 * ih (n+3) (by omega) (by omega) - 5 * ih (n+2) (by omega) (by omega) + 1 * ih (n+1) (by omega) (by omega)

end OMAA250814Helpers

open OMA.S_oeis_a250814 OMAA250814Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250814.main :=
  ⟨v1, v2, v3, v4, v5, rec0, closed⟩
