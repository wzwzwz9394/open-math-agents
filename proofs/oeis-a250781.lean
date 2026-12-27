import OMAStatements.S_oeis_a250781

namespace OMAA250781Helpers
open OMA.S_oeis_a250781 Finset
abbrev R := Fin 7 → Fin 2
abbrev cell (a b c e : Fin 2) : Prop := (c : ℕ) + a ≤ (e : ℕ) + b ∧ |(b : ℤ) - a| ≤ |(e : ℤ) - c|

instance (a b c e : Fin 2) : Decidable (cell a b c e) := by unfold cell; infer_instance
abbrev Edge (u v : R) : Prop := BlockOK u v
instance (u v : R) : Decidable (Edge u v) := by unfold Edge BlockOK; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

lemma adjacent {n : ℕ} (P : Fin (n+1) → Fin (n+1) → Prop) :
    (∀ i j, j.val = i.val + 1 → P i j) ↔ ∀ i : Fin n, P i.castSucc i.succ := by
  refine ⟨fun h i => h _ _ rfl, ?_⟩
  intro h i j e
  have a : i.val < n := by omega
  have := h ⟨i.val,a⟩
  rwa [show (⟨i.val,a⟩ : Fin n).castSucc = i from Fin.ext rfl,
    show (⟨i.val,a⟩ : Fin n).succ = j from Fin.ext e.symm] at this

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
  have same : {f : Fin (n+1) → R // Good f} ≃ {f : Fin (n+1) → R // Walk f} :=
    (Equiv.refl _).subtypeEquiv (fun f => by
      change (∀ i j, j.val = i.val + 1 → BlockOK (f i) (f j)) ↔ _
      exact adjacent (fun i j => BlockOK (f i) (f j)))
  unfold a count
  rw [Nat.card_congr same, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 2) → ℕ) :
    ∑ v, f v = ∑ x : Fin 2, ∑ w : Fin m → Fin 2, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, ∑ x6 : Fin 2, f ![x0, x1, x2, x3, x4, x5, x6] := by
  have last (g : (Fin 0 → Fin 2) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] := by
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
  tot (fun x6 => if cell x5 (r 5) x6 (r 6) then
  f ![x0, x1, x2, x3, x4, x5, x6] else 0) else 0) else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  have eq (u v : R) : Edge u v ↔
      ∀ i : Fin 6, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ) :=
    adjacent (fun i j => cell (u i) (v i) (u j) (v j))
  simp only [eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, ∑ x6 : Fin 2, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) ∧ cell x5 (r 5) x6 (r 6) then f ![x0, x1, x2, x3, x4, x5, x6] else 0) = _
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

def total (i : ℕ) := ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, ∑ x6 : Fin 2, tab i ![x0, x1, x2, x3, x4, x5, x6]

set_option maxHeartbeats 3600000 in
lemma cert : (∀ x0 x1 x2 x3 x4 x5 x6 : Fin 2,
      let r : R := ![x0, x1, x2, x3, x4, x5, x6]
      tab 12 r + 65 * tab 10 r + 450 * tab 8 r + 714 * tab 6 r + 285 * tab 4 r + 21 * tab 2 r = 12 * tab 11 r + 210 * tab 9 r + 672 * tab 7 r + 540 * tab 5 r + 100 * tab 3 r + 2 * tab 1 r) ∧
    (∀ j < 11, total (j+1) = [436, 1106, 2604, 5882, 12950, 27986, 59590, 125334, 260916, 538538, 1103752].getD j 0) := by decide +kernel

lemma small (i : ℕ) : a i = total i := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, total, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 12 r + 65 * tab 10 r + 450 * tab 8 r + 714 * tab 6 r + 285 * tab 4 r + 21 * tab 2 r = 12 * tab 11 r + 210 * tab 9 r + 672 * tab 7 r + 540 * tab 5 r + 100 * tab 3 r + 2 * tab 1 r := by
  rw [eta r]
  exact cert.1 (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)

lemma recN (n : ℕ) : a (n + 12) + 65 * a (n + 10) + 450 * a (n + 8) + 714 * a (n + 6) + 285 * a (n + 4) + 21 * a (n + 2) = 12 * a (n + 11) + 210 * a (n + 9) + 672 * a (n + 7) + 540 * a (n + 5) + 100 * a (n + 3) + 2 * a (n + 1) := by
  rw [tally 12, tally 11, tally 10, tally 9, tally 8, tally 7, tally 6, tally 5, tally 4, tally 3, tally 2, tally 1]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 436 := (small 1).trans (cert.2 0 (by decide))
lemma v2 : a 2 = 1106 := (small 2).trans (cert.2 1 (by decide))
lemma v3 : a 3 = 2604 := (small 3).trans (cert.2 2 (by decide))
lemma v4 : a 4 = 5882 := (small 4).trans (cert.2 3 (by decide))
lemma v5 : a 5 = 12950 := (small 5).trans (cert.2 4 (by decide))
lemma v6 : a 6 = 27986 := (small 6).trans (cert.2 5 (by decide))
lemma v7 : a 7 = 59590 := (small 7).trans (cert.2 6 (by decide))
lemma v8 : a 8 = 125334 := (small 8).trans (cert.2 7 (by decide))
lemma v9 : a 9 = 260916 := (small 9).trans (cert.2 8 (by decide))
lemma v10 : a 10 = 538538 := (small 10).trans (cert.2 9 (by decide))
lemma v11 : a 11 = 1103752 := (small 11).trans (cert.2 10 (by decide))

set_option maxHeartbeats 1500000 in
theorem rec0 : ∀ n : ℕ, 10 ≤ n → (a n : ℤ) = 10 * (a (n - 1) : ℤ) - 44 * (a (n - 2) : ℤ) + 112 * (a (n - 3) : ℤ) - 182 * (a (n - 4) : ℤ) + 196 * (a (n - 5) : ℤ) - 140 * (a (n - 6) : ℤ) + 64 * (a (n - 7) : ℤ) - 17 * (a (n - 8) : ℤ) + 2 * (a (n - 9) : ℤ) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 12
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := recN n
      have u := ih (n+10) (by omega) (by omega)
      have v := ih (n+11) (by omega) (by omega)
      simp at h u v ⊢
      omega

set_option maxHeartbeats 3200000 in
theorem closed : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (2520 * (289 * (2 : ℚ) ^ n - 209) - 314796 * (n : ℚ) - 41972 * (n : ℚ) ^ 2 - 23779 * (n : ℚ) ^ 3 + 385 * (n : ℚ) ^ 4 - 364 * (n : ℚ) ^ 5 + 7 * (n : ℚ) ^ 6 - (n : ℚ) ^ 7) / 1260 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 10
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (n+10) (by omega)
      simp at h
      qify at h
      rw [h, ih (n+9) (by omega) (by omega), ih (n+8) (by omega) (by omega), ih (n+7) (by omega) (by omega), ih (n+6) (by omega) (by omega), ih (n+5) (by omega) (by omega), ih (n+4) (by omega) (by omega), ih (n+3) (by omega) (by omega), ih (n+2) (by omega) (by omega), ih (n+1) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gen : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have den : (1-X : PowerSeries ℚ) ^ 8 * (1-2*X) = 1 - 10 * X + 44 * X ^ 2 - 112 * X ^ 3 + 182 * X ^ 4 - 196 * X ^ 5 + 140 * X ^ 6 - 64 * X ^ 7 + 17 * X ^ 8 - 2 * X ^ 9 := by ring
  rw [G, eq_mul_inv_iff_mul_eq (by simp), den]
  ext (_|_|_|_|_|_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (n+10) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250781Helpers

open OMA.S_oeis_a250781 OMAA250781Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250781.main :=
  ⟨rec0, gen, closed⟩
