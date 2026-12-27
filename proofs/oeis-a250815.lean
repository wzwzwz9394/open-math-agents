import OMAStatements.S_oeis_a250815

namespace OMAA250815Helpers
open OMA.S_oeis_a250815 Finset
abbrev R := Fin 4 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := CellOK a b c e

instance (a b c e : Fin 3) : Decidable (cell a b c e) := by unfold cell CellOK; infer_instance
abbrev Edge (u v : R) : Prop := ∀ i : Fin 3, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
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
  let e : (Fin 4 → Fin (n+1) → Fin 3) ≃ (Fin (n+1) → R) :=
    ⟨fun f i j => f j i, fun f i j => f j i, fun _ => rfl, fun _ => rfl⟩
  have same := e.subtypeEquiv (p := fun f => ∀ i : Fin 3, ∀ j : Fin n,
      cell (f i.castSucc j.castSucc) (f i.castSucc j.succ) (f i.succ j.castSucc) (f i.succ j.succ))
    (q := Walk) (fun _ => forall_comm)
  unfold a count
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

lemma v1 : a 1 = 432 := (small 1).trans (by decide +kernel)
lemma v2 : a 2 = 1315 := (small 2).trans (by decide +kernel)
lemma v3 : a 3 = 3081 := (small 3).trans (by decide +kernel)
lemma v4 : a 4 = 6171 := (small 4).trans (by decide +kernel)
lemma v5 : a 5 = 11116 := (small 5).trans (by decide +kernel)

theorem rec0 : ∀ n : ℕ, 6 ≤ n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  rintro (_|_|_|_|_|_|n) h <;> try omega
  have h := recN (n+1)
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 1800000 in
theorem closed : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (15 / 4) * (n : ℚ) ^ 4 + 36 * (n : ℚ) ^ 3 + (527 / 4) * (n : ℚ) ^ 2 + (359 / 2) * (n : ℚ) + 81 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 6
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (n+6) (by omega)
      simp at h
      qify at h
      rw [h, ih (n+5) (by omega) (by omega), ih (n+4) (by omega) (by omega), ih (n+3) (by omega) (by omega), ih (n+2) (by omega) (by omega), ih (n+1) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gen : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have den : (1-X : PowerSeries ℚ) ^ 5 = 1 - 5 * X + 10 * X ^ 2 - 10 * X ^ 3 + 5 * X ^ 4 - X ^ 5 := by ring
  rw [G, eq_mul_inv_iff_mul_eq (by simp), den]
  ext (_|_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, v5, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (n+6) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250815Helpers

open OMA.S_oeis_a250815 OMAA250815Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250815.main :=
  ⟨rec0, gen, closed⟩
