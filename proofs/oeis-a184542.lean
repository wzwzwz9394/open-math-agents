import OMAStatements.S_oeis_a184542

-- Proof of the formulas of OEIS A184542 (statement by @ivillar).
namespace OMAA184542Helpers

open OMA.S_oeis_a184542

/-- The lines of the array (the states of the transfer matrix are pairs of consecutive lines). -/
abbrev R := Fin 5 → Fin 2

instance (a b c a' b' c' : Fin 2) : Decidable (Lex3 a b c a' b' c') := by unfold Lex3; infer_instance

open Finset

-- Only three consecutive rows and columns enter a comparison.
abbrev block (u v w : R) (i j k : Fin 5) :=
  Lex3 (u i) (u j) (u k) (v i) (v j) (v k) ∧
  Lex3 (v i) (v j) (v k) (w i) (w j) (w k) ∧
  Lex3 (u i) (v i) (w i) (u j) (v j) (w j) ∧
  Lex3 (u j) (v j) (w j) (u k) (v k) (w k)

abbrev valid (u v w : R) := block u v w 0 1 2 ∧ block u v w 1 2 3 ∧ block u v w 2 3 4

lemma triple (u v w : R) : TriOK u v w ↔ valid u v w := by
  constructor
  · intro h
    exact ⟨h 0 1 2 rfl rfl,h 1 2 3 rfl rfl,h 2 3 4 rfl rfl⟩
  · intro h i j k hij hjk
    have : i=0 ∧ j=1 ∧ k=2 ∨ i=1 ∧ j=2 ∧ k=3 ∨ i=2 ∧ j=3 ∧ k=4 := by omega
    rcases this with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact h.1
    · exact h.2.1
    · exact h.2.2

abbrev Walk {n : ℕ} (x : Fin (n+2) → R) :=
  ∀ i : Fin n, valid (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ)

lemma walk (n : ℕ) (x : Fin (n+2) → R) : Good x ↔ Walk x := by
  unfold Good
  simp only [triple]
  constructor
  · exact fun h i => h _ _ _ rfl rfl
  · intro h i j k hij hjk
    let l : Fin n := ⟨i,by omega⟩
    rw [show j = l.succ.castSucc from Fin.ext hij,show k = l.succ.succ from Fin.ext (by simp [l];omega)]
    exact h l

-- Weight each walk by the value at its last two rows.
def count (n : ℕ) (f : R → R → ℕ) :=
  ∑ x : Fin (n+2) → R, if Walk x then f (x (Fin.last n).castSucc) (x (Fin.last (n+1))) else 0

def push (f : R → R → ℕ) (r s : R) :=
  ∑ u, if valid r s u then f s u else 0

lemma start (n : ℕ) : a n = count n (fun _ _ => 1) := by
  rw [a,Nat.card_congr (Equiv.subtypeEquivRight (walk n)), Nat.card_eq_fintype_card,
    Fintype.card_subtype,card_filter,count]

lemma count_succ (n : ℕ) (f : R → R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.snocEquiv (fun _ : Fin (n+3) => R)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [Fin.snocEquiv_apply,Fin.snoc_last,Fin.snoc_castSucc]
  have e (u : R) : Walk (Fin.snocEquiv (fun _ : Fin (n+3) => R) (u,x)) ↔
      Walk x ∧ valid (x (Fin.last n).castSucc) (x (Fin.last (n+1))) u := by
    simp only [Walk,Fin.snocEquiv_apply,Fin.forall_fin_succ' (n := n),Fin.snoc_castSucc,
      Fin.succ_castSucc, Fin.succ_last,Fin.snoc_last]
  by_cases h : Walk x
  · simp [e,iff_true_intro h,push]
  · simp [e,h]

-- Projecting the column comparisons onto the first two bits leaves only
-- 31 possible initial pairs. Filter the pairs before testing the third row.
abbrev ord (r s : R) (i j : Fin 5) :=
  r i < r j ∨ (r i = r j ∧ s i ≤ s j)

abbrev possible (r s : R) :=
  ord r s 0 1 ∧ ord r s 1 2 ∧ ord r s 2 3 ∧ ord r s 3 4 ∧
  Lex3 (r 0) (r 1) (r 2) (s 0) (s 1) (s 2) ∧
  Lex3 (r 1) (r 2) (r 3) (s 1) (s 2) (s 3) ∧
  Lex3 (r 2) (r 3) (r 4) (s 2) (s 3) (s 4)

lemma necessary (r s u : R) (h : valid r s u) : possible r s := by
  have e (i j : Fin 5) (h : Lex3 (r i) (s i) (u i) (r j) (s j) (u j)) : ord r s i j := by
    unfold Lex3 at h
    unfold ord
    rcases h with h|⟨a,b|⟨b,-⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,le_of_lt b⟩
    · exact Or.inr ⟨a,le_of_eq b⟩
  exact ⟨e _ _ h.1.2.2.1,e _ _ h.1.2.2.2,e _ _ h.2.1.2.2.2,e _ _ h.2.2.2.2.2,
    h.1.1,h.2.1.1,h.2.2.1⟩

def t : ℕ → R → R → ℕ
  | 0 => fun _ _ => 1
  | k+1 => fun r s => if possible r s then push (t k) r s else 0

lemma grow (k : ℕ) : t (k+1) = push (t k) := by
  funext r s
  rw [t]
  dsimp only
  split_ifs with h
  · rfl
  · simp [push,show ∀ u, ¬valid r s u from fun u H => h (necessary _ _ _ H)]

lemma tally (i n : ℕ) : a (n+i) = count n (t i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih => rw [show n+i.succ = n+1+i by omega,ih,count_succ,grow]

def vals (i : ℕ) := ∑ r, ∑ s, t i r s

lemma a_eq (i : ℕ) : a i = vals i := by
  rw [← zero_add i,tally,count,vals,← (Fin.consEquiv (fun _ : Fin 2 => R)).sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl (fun r _ => ?_)
  rw [← (Fin.consEquiv (fun _ : Fin 1 => R)).sum_comp, Fintype.sum_prod_type]
  simp [Walk,Fin.last,Fin.consEquiv,Fin.cons]
  rfl

set_option maxHeartbeats 2500000 in
theorem tab :
    (∀ r s, t 8 r s + 15*t 6 r s + 15*t 4 r s + t 2 r s =
      6*t 7 r s + 20*t 5 r s + 6*t 3 r s) ∧
    vals 1 = 147 ∧ vals 2 = 340 ∧ vals 3 = 631 ∧ vals 4 = 1048 ∧ vals 5 = 1627 ∧
    vals 6 = 2413 ∧ vals 7 = 3461 := by
  decide +kernel

lemma recNat (n : ℕ) : a (n+8)+15*a (n+6)+15*a (n+4)+a (n+2) =
    6*a (n+7) + 20*a (n+5) + 6*a (n+3) := by
  rw [tally 8,tally 6,tally 4,tally 2,tally 7,tally 5,tally 3]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact tab.1 _ _
  · simp

theorem a_v1 : a 1 = 147 := (a_eq 1).trans tab.2.1
theorem a_v2 : a 2 = 340 := (a_eq 2).trans tab.2.2.1
theorem a_v3 : a 3 = 631 := (a_eq 3).trans tab.2.2.2.1
theorem a_v4 : a 4 = 1048 := (a_eq 4).trans tab.2.2.2.2.1
theorem a_v5 : a 5 = 1627 := (a_eq 5).trans tab.2.2.2.2.2.1
theorem a_v6 : a 6 = 2413 := (a_eq 6).trans tab.2.2.2.2.2.2.1
theorem a_v7 : a 7 = 3461 := (a_eq 7).trans tab.2.2.2.2.2.2.2

theorem a_rec : ∀ m : ℕ, 7 ≤ m → (a m : ℤ) = 6 * (a (m - 1) : ℤ) - 15 * (a (m - 2) : ℤ) + 20 * (a (m - 3) : ℤ) - 15 * (a (m - 4) : ℤ) + 6 * (a (m - 5) : ℤ) - (a (m - 6) : ℤ) := by
  intro m hm
  obtain ⟨_|k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  · norm_num [a_v1,a_v2,a_v3,a_v4,a_v5,a_v6,a_v7]
  simp only [Nat.reduceSubDiff]
  have h := congrArg (Nat.cast : ℕ → ℤ) (recNat k)
  push_cast at h
  linarith only [h]

open PowerSeries in
set_option maxHeartbeats 1200000 in
theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G,eq_mul_inv_iff_mul_eq (by simp)]
  ext (_|_|_|_|_|_|_|m) <;>
    simp [a_v1,a_v2,a_v3,a_v4,a_v5,a_v6,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
      coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := congrArg (Int.cast : ℤ → ℚ) (a_rec (m+7) (by omega))
  simp only [Nat.reduceSubDiff] at h
  push_cast at h
  linear_combination h

theorem closed0 : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (1 / 120) * (n : ℚ) ^ 5 + (5 / 24) * (n : ℚ) ^ 4 + (49 / 24) * (n : ℚ) ^ 3 + (739 / 24) * (n : ℚ) ^ 2 + (1659 / 20) * (n : ℚ) + 31 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 7
    · interval_cases n <;> norm_num [a_v1, a_v2, a_v3, a_v4, a_v5, a_v6]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      have hr := congrArg (Int.cast : ℤ → ℚ) (a_rec (k+7) (by omega))
      simp only [Nat.reduceSubDiff] at hr
      push_cast at hr
      rw [hr]
      simp (disch := omega) only [ih]
      push_cast
      ring

end OMAA184542Helpers

open OMA.S_oeis_a184542 OMAA184542Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a184542.main :=
  ⟨a_rec, gf_eq, closed0⟩
