import OMAStatements.S_oeis_a250780

namespace OMAA250780Helpers
open OMA.S_oeis_a250780 Finset
abbrev R := Fin 6 → Fin 2
abbrev cell (a b c e : Fin 2) : Prop := Blk a c b e

instance (a b c e : Fin 2) : Decidable (cell a b c e) := by unfold cell Blk; infer_instance
abbrev Edge (u v : R) : Prop := ∀ i : Fin 5, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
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
  unfold a count
  change Nat.card {x : Fin (n+1) → R // Walk x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 2) → ℕ) :
    ∑ v, f v = ∑ x : Fin 2, ∑ w : Fin m → Fin 2, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, f ![x0, x1, x2, x3, x4, x5] := by
  have last (g : (Fin 0 → Fin 2) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4, r 5] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def tot (f : Fin 2 → ℕ) := f 0 + f 1

lemma tot_eq (f : Fin 2 → ℕ) : tot f = ∑ x, f x := (Fin.sum_univ_two f).symm

def transfer (f : R → ℕ) (r : R) := tot (fun x0 =>
  tot (fun x1 => if cell x0 (r 0) x1 (r 1) then
  tot (fun x2 => if cell x1 (r 1) x2 (r 2) then
  tot (fun x3 => if cell x2 (r 2) x3 (r 3) then
  tot (fun x4 => if cell x3 (r 3) x4 (r 4) then
  tot (fun x5 => if cell x4 (r 4) x5 (r 5) then
  f ![x0, x1, x2, x3, x4, x5] else 0) else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) then f ![x0, x1, x2, x3, x4, x5] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- The weight at a column after prepending i columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => transfer (tab i)

lemma tally (i n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih, count_succ, tab, funext (eval_push (tab i))]

def total (i : ℕ) := ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, tab i ![x0, x1, x2, x3, x4, x5]

set_option maxHeartbeats 3600000 in
lemma cert : (∀ x0 x1 x2 x3 x4 x5 : Fin 2,
      let r : R := ![x0, x1, x2, x3, x4, x5]
      tab 10 r + 44 * tab 8 r + 182 * tab 6 r + 140 * tab 4 r + 17 * tab 2 r = 10 * tab 9 r + 112 * tab 7 r + 196 * tab 5 r + 64 * tab 3 r + 2 * tab 1 r) ∧
    (∀ j < 9, total (j+1) = [209, 518, 1194, 2640, 5688, 12036, 25126, 51904, 106344].getD j 0) := by decide +kernel

lemma small (i : ℕ) : a i = total i := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, total, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 10 r + 44 * tab 8 r + 182 * tab 6 r + 140 * tab 4 r + 17 * tab 2 r = 10 * tab 9 r + 112 * tab 7 r + 196 * tab 5 r + 64 * tab 3 r + 2 * tab 1 r := by
  rw [eta r]
  exact cert.1 (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)

lemma recN (n : ℕ) : a (n + 10) + 44 * a (n + 8) + 182 * a (n + 6) + 140 * a (n + 4) + 17 * a (n + 2) = 10 * a (n + 9) + 112 * a (n + 7) + 196 * a (n + 5) + 64 * a (n + 3) + 2 * a (n + 1) := by
  rw [tally 10, tally 9, tally 8, tally 7, tally 6, tally 5, tally 4, tally 3, tally 2, tally 1]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 209 := (small 1).trans (cert.2 0 (by decide))
lemma v2 : a 2 = 518 := (small 2).trans (cert.2 1 (by decide))
lemma v3 : a 3 = 1194 := (small 3).trans (cert.2 2 (by decide))
lemma v4 : a 4 = 2640 := (small 4).trans (cert.2 3 (by decide))
lemma v5 : a 5 = 5688 := (small 5).trans (cert.2 4 (by decide))
lemma v6 : a 6 = 12036 := (small 6).trans (cert.2 5 (by decide))
lemma v7 : a 7 = 25126 := (small 7).trans (cert.2 6 (by decide))
lemma v8 : a 8 = 51904 := (small 8).trans (cert.2 7 (by decide))
lemma v9 : a 9 = 106344 := (small 9).trans (cert.2 8 (by decide))

set_option maxHeartbeats 1500000 in
theorem rec0 : ∀ n : ℕ, 8 ≤ n → (a n : ℤ) = 8 * a (n - 1) - 27 * a (n - 2) + 50 * a (n - 3) - 55 * a (n - 4) + 36 * a (n - 5) - 13 * a (n - 6) + 2 * a (n - 7) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 10
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := recN n
      have u := ih (n+8) (by omega) (by omega)
      have v := ih (n+9) (by omega) (by omega)
      simp at h u v ⊢
      omega

set_option maxHeartbeats 3200000 in
theorem closed : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 9 / 2 * (49 * 2 ^ n - 32) - 374 * (n : ℚ) / 5 - 9 * (n : ℚ) ^ 2 - 25 * (n : ℚ) ^ 3 / 6 - (n : ℚ) ^ 5 / 30 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 8
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (n+8) (by omega)
      simp at h
      qify at h
      rw [h, ih (n+7) (by omega) (by omega), ih (n+6) (by omega) (by omega), ih (n+5) (by omega) (by omega), ih (n+4) (by omega) (by omega), ih (n+3) (by omega) (by omega), ih (n+2) (by omega) (by omega), ih (n+1) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gen : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have den : (1-X : PowerSeries ℚ) ^ 6 * (1-2*X) = 1 - 8 * X + 27 * X ^ 2 - 50 * X ^ 3 + 55 * X ^ 4 - 36 * X ^ 5 + 13 * X ^ 6 - 2 * X ^ 7 := by ring
  rw [G, eq_mul_inv_iff_mul_eq (by simp), den]
  ext (_|_|_|_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, v5, v6, v7, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (n+8) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250780Helpers

open OMA.S_oeis_a250780 OMAA250780Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250780.main :=
  ⟨rec0, gen, closed⟩
