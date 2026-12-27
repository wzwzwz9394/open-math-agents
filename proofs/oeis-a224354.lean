import OMAStatements.S_oeis_a224354

-- Proof of the formulas of OEIS A224354 (statement by @ivillar).
namespace OMAA224354Helpers

open OMA.S_oeis_a224354

/-- The lines of the array (the states of the transfer matrix are pairs of consecutive lines). -/
abbrev R := Fin 3 → Fin 3

instance (u v w : R) : Decidable (TriOK u v w) := by unfold TriOK; infer_instance

instance (u v : R) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance

/-- Count paths from right to left. This orientation gives a seventh
difference of zero immediately for every pair of end columns. -/
def D : ℕ → R → R → ℕ
  | 0,i,j => if BlockOK j i then 1 else 0
  | n+1,i,j => if BlockOK j i then ∑ k : R, if TriOK k j i then D n j k else 0 else 0


def ok {n : ℕ} (s : Fin (n+2) → R) : Prop :=
  (∀ i : Fin (n+1), BlockOK (s i.succ) (s i.castSucc)) ∧
    ∀ i : Fin n, TriOK (s i.succ.succ) (s i.succ.castSucc) (s i.castSucc.castSucc)

instance {n : ℕ} (s : Fin (n+2) → R) : Decidable (ok s) := by
  unfold ok; infer_instance

lemma rev_ok {n : ℕ} (s : Fin (n+2) → R) : Good s ↔ ok (fun i => s i.rev) := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨fun i => h _ _ (by simp; omega),fun i => g _ _ _ (by simp; omega) (by simp; omega)⟩
  · rintro ⟨h,g⟩
    constructor
    · intro i j hij
      have v := h ⟨n+1-j.val,by omega⟩
      convert v using 2 <;> apply Fin.ext <;> simp <;> omega
    · intro i j k hij hjk
      have v := g ⟨n+1-k.val,by omega⟩
      convert v using 2 <;> apply Fin.ext <;> simp <;> omega

theorem ok_cons {n : ℕ} (i : R) (s : Fin (n+2) → R) :
    ok (Fin.cons i s : Fin (n+3) → R) ↔
      BlockOK (s 0) i ∧ TriOK (s 1) (s 0) i ∧ ok s := by
  unfold ok
  conv_lhs => arg 1; rw [Fin.forall_fin_succ]
  conv_lhs => arg 2; rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_zero,Fin.cons_succ]
  simp only [Fin.succ_zero_eq_one]
  tauto

theorem paths (n : ℕ) (i j : R) :
    (∑ s : Fin n → R, if ok (Fin.cons i (Fin.cons j s) : Fin (n+2) → R) then 1 else 0) =
      D n i j := by
  induction n generalizing i j with
  | zero => simp [ok,D,Fin.forall_fin_succ]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type,D]
    by_cases b : BlockOK j i
    · rw [if_pos b]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ih]
      by_cases h : TriOK k j i <;>
        simp only [Fin.consEquiv,Equiv.coe_fn_mk,ok_cons,Fin.cons_zero,
          show (1 : Fin (n+2)) = Fin.succ 0 from rfl,Fin.cons_succ,
          b,h,if_true,if_false,true_and,false_and,Finset.sum_const_zero]
    · simp only [Fin.consEquiv,Equiv.coe_fn_mk,ok_cons,Fin.cons_zero,
        b,false_and,if_false,Finset.sum_const_zero]

theorem total (n : ℕ) : a (n+2) = ∑ i : R, ∑ j : R, D n i j := by
  let f := fun (s : Fin (n+2) → R) (i : Fin (n+2)) => s i.rev
  have h : Function.Involutive f := by intro s; funext i; simp [f]
  let e : (Fin (n+2) → R) ≃ (Fin (n+2) → R) := ⟨f,f,h,h⟩
  rw [a,Nat.card_congr (Equiv.subtypeEquiv e (p:=Good) (q:=ok) rev_ok),
    Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
    ← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ s : Fin (n+1) → R, if ok (Fin.cons i s : Fin (n+2) → R) then 1 else 0) = _
  rw [← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => paths n i j

set_option maxHeartbeats 2000000 in
theorem base : ∀ i j : R,
    D (0+7) i j + 21 * D (0+5) i j + 35 * D (0+3) i j + 7 * D (0+1) i j =
      7 * D (0+6) i j + 35 * D (0+4) i j + 21 * D (0+2) i j + D (0+0) i j := by
  decide +kernel


theorem step (m : ℕ) : ∀ i j : R,
    D (m+7) i j + 21 * D (m+5) i j + 35 * D (m+3) i j + 7 * D (m+1) i j =
      7 * D (m+6) i j + 35 * D (m+4) i j + 21 * D (m+2) i j + D (m+0) i j := by
  induction m with
  | zero => exact base
  | succ m ih =>
    intro i j
    have h (k : ℕ) : D (k+1) i j = if BlockOK j i then
      ∑ r : R, if TriOK r j i then D k j r else 0 else 0 := rfl
    rw [h (m+7),h (m+5),h (m+3),h (m+1),h (m+6),h (m+4),h (m+2),h m]
    by_cases b : BlockOK j i
    · simp only [b,if_true,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases g : TriOK k j i
      · simp only [g,if_true]; exact ih j k
      · simp [g]
    · simp [b]

theorem recurrence (m : ℕ) :
    a (m+9) + 21*a (m+7) + 35*a (m+5) + 7*a (m+3) =
      7*a (m+8) + 35*a (m+6) + 21*a (m+4) + a (m+2) := by
  rw [total (m+7),total (m+5),total (m+3),total (m+1),total (m+6),total (m+4),total (m+2),total m]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => step m i j

theorem a_rec : ∀ m : ℕ, 9 ≤ m → (a m : ℤ) = 7 * (a (m - 1) : ℤ) - 21 * (a (m - 2) : ℤ) + 35 * (a (m - 3) : ℤ) - 35 * (a (m - 4) : ℤ) + 21 * (a (m - 5) : ℤ) - 7 * (a (m - 6) : ℤ) + (a (m - 7) : ℤ) := by
  intro m hm
  obtain ⟨n,rfl⟩ : ∃ n, m=n+9 := ⟨m-9,by omega⟩
  simp only [Nat.reduceSubDiff]
  have h := recurrence n
  omega

theorem a_v1 : a 1 = 27 := by
  have h : ∀ s : Fin 1 → R, Good s := by
    intro s
    constructor <;> intros <;> exfalso <;> omega
  simp [a,h,Nat.card_eq_fintype_card]

theorem a_v2 : a 2 = 216 := by rw [total 0]; decide +kernel
theorem a_v3 : a 3 = 788 := by rw [total 1]; decide +kernel
theorem a_v4 : a 4 = 2321 := by rw [total 2]; decide +kernel
theorem a_v5 : a 5 = 5840 := by rw [total 3]; decide +kernel
theorem a_v6 : a 6 = 13052 := by rw [total 4]; decide +kernel
theorem a_v7 : a 7 = 26610 := by rw [total 5]; decide +kernel
theorem a_v8 : a 8 = 50423 := by rw [total 6]; decide +kernel

open PowerSeries in
set_option maxHeartbeats 1200000 in
theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G,eq_mul_inv_iff_mul_eq (by simp)]
  ext (_|_|_|_|_|_|_|_|_|m) <;>
    simp [a_v1,a_v2,a_v3,a_v4,a_v5,a_v6,a_v7,a_v8,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
      coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := congrArg (Int.cast : ℤ → ℚ) (a_rec (m+9) (by omega))
  simp only [Nat.reduceSubDiff] at h
  push_cast at h
  linear_combination h

theorem closed0 : ∀ n : ℕ, 2 ≤ n → (a n : ℚ) = (23 / 360) * (n : ℚ) ^ 6 + (19 / 40) * (n : ℚ) ^ 5 + (235 / 72) * (n : ℚ) ^ 4 + (61 / 8) * (n : ℚ) ^ 3 + (1921 / 180) * (n : ℚ) ^ 2 + (189 / 10) * (n : ℚ) + 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 9
    · interval_cases n <;> norm_num [a_v2, a_v3, a_v4, a_v5, a_v6, a_v7, a_v8]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
      have h := congrArg (Int.cast : ℤ → ℚ) (a_rec (k+9) (by omega))
      simp only [Nat.reduceSubDiff] at h
      push_cast at h
      rw [h]
      simp (disch := omega) only [ih]
      push_cast
      ring

end OMAA224354Helpers

open OMA.S_oeis_a224354 OMAA224354Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a224354.main :=
  ⟨a_rec, gf_eq, closed0⟩
