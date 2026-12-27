import OMAStatements.S_oeis_a202048

namespace OMA.P_oeis_a202048

open OMA.S_oeis_a202048

private instance (b0 b1 b2 : Fin 2) : Decidable (avoids3 b0 b1 b2) := by
  unfold avoids3; infer_instance

/- Encode the twelve admissible rows by their binary values. Count
   extensions of their ordered pairs, then propagate a seventh difference. -/
private abbrev R := Fin 12
private def rowCode (i : R) : ℕ := [0,1,2,5,10,21,42,53,58,61,62,63].getD i.val 0

private def bitsOf (m : ℕ) (c : Fin 6) : Fin 2 :=
  ⟨(m / 2 ^ c.1) % 2, Nat.mod_lt _ (by omega)⟩

private def rowBit (i : Fin 12) (c : Fin 6) : Fin 2 :=
  bitsOf (rowCode i) c

private def rowValid (r : Fin 6 → Fin 2) : Prop :=
  ∀ c : Fin 4, avoids3 (r ⟨c.1, by omega⟩) (r ⟨c.1 + 1, by omega⟩) (r ⟨c.1 + 2, by omega⟩)

private instance (r : Fin 6 → Fin 2) : Decidable (rowValid r) := by
  unfold rowValid avoids3; infer_instance

private lemma rowBit_valid (i : Fin 12) : rowValid (rowBit i) := by
  revert i; decide


private noncomputable def enc : R ≃ {r : Fin 6 → Fin 2 // rowValid r} :=
  Equiv.ofBijective (fun i => ⟨rowBit i,rowBit_valid i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      refine ⟨fun i j h => ?_, by decide +kernel⟩
      exact (by decide +kernel : ∀ i j : R, rowBit i = rowBit j → i=j) i j (congrArg Subtype.val h)))

private def colOk (i j k : Fin 12) : Bool :=
  ((rowCode i ^^^ rowCode j ^^^ 63) &&& (rowCode j ^^^ rowCode k)) == 0

private lemma colOk_iff (i j k : Fin 12) :
    colOk i j k = true ↔ ∀ c : Fin 6, avoids3 (rowBit i c) (rowBit j c) (rowBit k c) := by
  revert j k; fin_cases i <;> decide


private def ok {n : ℕ} (s : Fin (n+2) → R) : Prop :=
  ∀ r : Fin n, colOk (s r.castSucc.castSucc) (s r.castSucc.succ) (s r.succ.succ) = true

private instance {n : ℕ} (s : Fin (n+2) → R) : Decidable (ok s) := by
  unfold ok; infer_instance

private theorem ok_cons {n : ℕ} (i : R) (s : Fin (n+2) → R) :
    ok (Fin.cons i s : Fin (n+3) → R) ↔ colOk i (s 0) (s 1) = true ∧ ok s := by
  rw [ok,Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_zero,Fin.cons_succ]
  rfl

private def dp : ℕ → R → R → ℕ
  | 0,_,_ => 1
  | k+1,i,j => ∑ r : R, if colOk i j r then dp k j r else 0

private theorem paths (n : ℕ) (i j : R) :
    (∑ s : Fin n → R, if ok (Fin.cons i (Fin.cons j s) : Fin (n+2) → R) then 1 else 0) =
      dp n i j := by
  induction n generalizing i j with
  | zero => simp [ok,dp]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type,dp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← ih]
    by_cases h : colOk i j r = true <;>
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,ok_cons,Fin.cons_zero,
        show (1 : Fin (n+2)) = Fin.succ 0 from rfl, Fin.cons_succ,
        h,Bool.false_eq_true,if_true,if_false,true_and,false_and,Finset.sum_const_zero]

private lemma a_eq_sum_dp (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ i : R, ∑ j : R, dp n i j := by
  let f : {s : Fin (n+2) → R // ok s} → {A : Fin (n + 2) → Fin 6 → Fin 2 // isValid n A} :=
    fun s => ⟨fun r => rowBit (s.val r),fun r => rowBit_valid _,fun c r => (colOk_iff _ _ _).mp (s.property r) c⟩
  have b : Function.Bijective f := by
    constructor
    · intro s t e
      apply Subtype.ext
      funext r
      exact enc.injective (Subtype.ext (congrFun (congrArg Subtype.val e) r))
    · rintro ⟨A,h,v⟩
      let s : Fin (n+2) → R := fun i => enc.symm ⟨A i,h i⟩
      have eq (i) : rowBit (s i) = A i := congrArg Subtype.val (enc.apply_symm_apply ⟨A i,h i⟩)
      have hs : ok s := by
        intro r
        rw [colOk_iff,eq,eq,eq]
        exact fun c => v c r
      exact ⟨⟨s,hs⟩,Subtype.ext (funext eq)⟩
  rw [a,if_neg (by omega),← Fintype.card_congr (Equiv.ofBijective f b),Fintype.card_subtype,
    Finset.card_filter,← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ s : Fin (n+1) → R, if ok (Fin.cons i s : Fin (n+2) → R) then 1 else 0) = _
  rw [← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => paths n i j

private lemma dp_rec_base :
    ∀ j k : Fin 12, dp 7 j k + 21 * dp 5 j k + 35 * dp 3 j k + 7 * dp 1 j k = 7 * dp 6 j k + 35 * dp 4 j k + 21 * dp 2 j k + dp 0 j k := by
  decide +kernel

private lemma dp_rec (m : ℕ) :
    ∀ j k : Fin 12, dp (m + 7) j k + 21 * dp (m + 5) j k + 35 * dp (m + 3) j k + 7 * dp (m + 1) j k = 7 * dp (m + 6) j k + 35 * dp (m + 4) j k + 21 * dp (m + 2) j k + dp m j k := by
  induction m with
  | zero => exact dp_rec_base
  | succ m ih =>
    intro j k
    have h (w : ℕ) : dp (w + 1) j k = ∑ r : R, if colOk j k r then dp w k r else 0 := rfl
    rw [h (m+7),h (m+6),h (m+5),h (m+4),h (m+3),h (m+2),h (m+1),h m]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : colOk j k i = true
    · simpa only [h,↓reduceIte] using ih k i
    · simp [h]

private lemma a_rec_d (m : ℕ) (hm : 1 ≤ m) :
    a (m + 7) + 21 * a (m + 5) + 35 * a (m + 3) + 7 * a (m + 1) = 7 * a (m + 6) + 35 * a (m + 4) + 21 * a (m + 2) + a m := by
  simp (disch := omega) only [a_eq_sum_dp]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  exact dp_rec m j k

private lemma a_zero : a 0 = 0 := by unfold a; simp
private lemma a_val_1 : a 1 = 636 := by
  rw [a_eq_sum_dp 1 (by omega)]
  decide +kernel
private lemma a_val_2 : a 2 = 1968 := by
  rw [a_eq_sum_dp 2 (by omega)]
  decide +kernel
private lemma a_val_3 : a 3 = 4980 := by
  rw [a_eq_sum_dp 3 (by omega)]
  decide +kernel
private lemma a_val_4 : a 4 = 11016 := by
  rw [a_eq_sum_dp 4 (by omega)]
  decide +kernel
private lemma a_val_5 : a 5 = 22092 := by
  rw [a_eq_sum_dp 5 (by omega)]
  decide +kernel
private lemma a_val_6 : a 6 = 41088 := by
  rw [a_eq_sum_dp 6 (by omega)]
  decide +kernel
private lemma a_val_7 : a 7 = 71964 := by
  rw [a_eq_sum_dp 7 (by omega)]
  decide +kernel

open PowerSeries in
set_option maxHeartbeats 2000000 in
theorem solution : type_of% @OMA.S_oeis_a202048.main := by
  refine ⟨?_,?_⟩
  · rw [show ((1-X)^7 : ℚ⟦X⟧) = 1 - 7*X + 21*X^2 - 35*X^3 + 35*X^4 - 21*X^5 + 7*X^6 - X^7 by ring]
    ext (_|_|_|_|_|_|_|_|m) <;>
      simp [a_zero,a_val_1,a_val_2,a_val_3,a_val_4,a_val_5,a_val_6,a_val_7,pow_succ,mul_add,mul_sub,← mul_assoc,
        coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat C] <;> try norm_num
    have h := a_rec_d (m+1) (by omega)
    have g := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast at g
    linarith only [g]
  · rintro (_|_|_|_|_|_|_|_|_|m) h <;> try omega
    have j := a_rec_d (m+1) (by omega)
    have k := a_rec_d (m+2) (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd] at j k
    simp [Nat.add_assoc]
    omega

end OMA.P_oeis_a202048

theorem OMA.solution : type_of% @OMA.S_oeis_a202048.main := OMA.P_oeis_a202048.solution
