import OMAStatements.S_oeis_a250880

namespace OMAA250880Helpers
open OMA.S_oeis_a250880 Finset
abbrev R := Fin 4 → Fin 4
abbrev cell (a b c e : Fin 4) : Prop := Blk a b c e

instance (a b c e : Fin 4) : Decidable (cell a b c e) := by unfold cell Blk; infer_instance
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
  let e : (Fin 4 → Fin (n+1) → Fin 4) ≃ (Fin (n+1) → R) :=
    ⟨fun f i j => f j i, fun f i j => f j i, fun _ => rfl, fun _ => rfl⟩
  have same := e.subtypeEquiv (p := fun f => ∀ i : Fin 3, ∀ j : Fin n,
      cell (f i.castSucc j.castSucc) (f i.castSucc j.succ) (f i.succ j.castSucc) (f i.succ j.succ))
    (q := Walk) (fun _ => forall_comm)
  unfold a count
  rw [Nat.card_congr same, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 4) → ℕ) :
    ∑ v, f v = ∑ x : Fin 4, ∑ w : Fin m → Fin 4, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 4) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, f ![x0, x1, x2, x3] := by
  have last (g : (Fin 0 → Fin 4) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def transfer (f : R → ℕ) (r : R) := ∑ x0 : Fin 4,
  ∑ x1 : Fin 4, if cell x0 (r 0) x1 (r 1) then
  ∑ x2 : Fin 4, if cell x1 (r 1) x2 (r 2) then
  ∑ x3 : Fin 4, if cell x2 (r 2) x3 (r 3) then
  f ![x0, x1, x2, x3] else 0 else 0 else 0

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) then f ![x0, x1, x2, x3] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- Each field gives one vector of counts, with equal vectors sharing an index.
def field (p b : ℕ) (r : R) :=
  let i := (0xdc4a0bc4a07a8a020c20cc4a0bc4a07a8a020c20ab8a0a38a07a8a020c20620405a0404984020c20ecce0d4ce0934e020c20e4ce0d4ce0934e020c20c40e0b40e0934e020c20620405a0404984020c20ecce0d4ce0934e020c20e4ce0d4ce0934e020c20c40e0b40e0934e020c20620405a0404984020c20dc4a0bc4a07a8a020c20cc4a0bc4a07a8a020c20ab8a0a38a07a8a020c20620405a0404984020c20 >>> (5 * ((((r 0).val*4+(r 1).val)*4+(r 2).val)*4+(r 3).val))) % 32
  (p >>> (b*i)) % 2^b

def tab (i : ℕ) : R → ℕ :=
  [(fun _ => 1), field 0xb288e07dc6585934d03cf34c2ca2491c61851440c3081 6, field 0xeacdad97967d70675f4f3d3a2e2d2e231e231f18160f0b0c090a06050301 8, field 0xab24c7a9a0691504b9103f0ce1fc8c1785b1b8460e8541282e0c81c04016034140280701001 10, field 0x2f1d0184add5c3ac14f68d5069a91b244c4f8991ae1d42f8a512212c2f82d02a08c0882301e02402801 11].getD i (fun _ => 0)

set_option maxHeartbeats 2000000 in
lemma steps : ∀ i < 4, ∀ x0 x1 x2 x3 : Fin 4,
    transfer (tab i) ![x0, x1, x2, x3] = tab (i+1) ![x0, x1, x2, x3] := by decide +kernel

lemma step (i : ℕ) (hi : i < 4) : push (tab i) = tab (i+1) := by
  funext r
  rw [eval_push, eta r]
  exact steps i hi (r 0) (r 1) (r 2) (r 3)

lemma tally (i : ℕ) (hi : i ≤ 4) (n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih (by omega), count_succ, step i hi]

lemma small (i : ℕ) (hi : i ≤ 4) : a i = ∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, tab i ![x0, x1, x2, x3] := by
  have h := tally i hi 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 4 r + 6 * tab 2 r + tab 0 r = 4 * tab 3 r + 4 * tab 1 r := by
  have h : ∀ x0 x1 x2 x3 : Fin 4,
      let r : R := ![x0, x1, x2, x3]
      tab 4 r + 6 * tab 2 r + tab 0 r = 4 * tab 3 r + 4 * tab 1 r := by decide +kernel
  rw [eta r]
  exact h (r 0) (r 1) (r 2) (r 3)

lemma recN (n : ℕ) : a (n + 4) + 6 * a (n + 2) + a n = 4 * a (n + 3) + 4 * a (n + 1) := by
  rw [tally 4 (by decide), tally 3 (by decide), tally 2 (by decide), tally 1 (by decide), start n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 2002 := (small 1 (by decide)).trans (by decide +kernel)
lemma v2 : a 2 = 6812 := (small 2 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 16262 := (small 3 (by decide)).trans (by decide +kernel)
lemma v4 : a 4 = 31928 := (small 4 (by decide)).trans (by decide +kernel)

theorem rec0 (n : ℕ) : (a (n + 4) : ℤ) = 4 * (a (n + 3) : ℤ) - 6 * (a (n + 2) : ℤ) + 4 * (a (n + 1) : ℤ) - (a (n) : ℤ) := by
  have := recN n
  omega

theorem conj1 : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 788 / 3 * (n : ℚ) ^ 3 + 744 * (n : ℚ) ^ 2 + 2218 / 3 * (n : ℚ) + 256 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 5
    · interval_cases n <;> norm_num [v1, v2, v3, v4]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (k+1)
      qify at h
      rw [h, ih (k+4) (by omega) (by omega), ih (k+3) (by omega) (by omega), ih (k+2) (by omega) (by omega), ih (k+1) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 1500000 in
open PowerSeries in
theorem conj2 : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G, eq_mul_inv_iff_mul_eq (by simp)]
  ext (_|_|_|_|_|k) <;>
    simp [v1, v2, v3, v4, pow_succ,mul_add,mul_sub,sub_mul,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (k+1)
  qify at h
  linear_combination h

theorem conj3 : ∀ n : ℕ, 4 < n → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  rintro (_|_|_|_|_|k) h <;> try omega
  exact rec0 (k+1)

end OMAA250880Helpers

open OMA.S_oeis_a250880 OMAA250880Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250880.main :=
  ⟨conj1, conj2, conj3⟩
