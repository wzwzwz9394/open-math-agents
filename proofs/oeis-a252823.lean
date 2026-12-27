import OMAStatements.S_oeis_a252823

namespace OMA.S_oeis_a252823

open PowerSeries Finset



/-! ## The arrays y = (city block distance) - x -/

/-- Consecutive entries of a row of y stay or increase by 1. -/
def hrow (r : Fin 3 → Fin 4) : Prop := ∀ j j' : Fin 3, j'.val = j.val + 1 → r j' = r j ∨ (r j').val = (r j).val + 1

/-- Every entry of the row s below r stays or increases by 1. -/
def ok (r s : Fin 3 → Fin 4) : Prop := ∀ j, s j = r j ∨ (s j).val = (r j).val + 1

instance (r : Fin 3 → Fin 4) : Decidable (hrow r) := by unfold hrow; infer_instance

instance (r s : Fin 3 → Fin 4) : Decidable (ok r s) := by unfold ok; infer_instance

/-! ## Counting by the first row -/

/-- Every row is allowed and consecutive rows are compatible. -/
def Valid {n : ℕ} (g : Fin n → Fin 3 → Fin 4) : Prop :=
  (∀ i, hrow (g i)) ∧ ∀ i i' : Fin n, i'.val = i.val + 1 → ok (g i) (g i')

instance {n : ℕ} : DecidablePred (@Valid n) := fun g => by unfold Valid; infer_instance

lemma x_le {R : ℕ} (x : Fin R → Fin 3 → ℕ) (h : Cond x) (i : Fin R) (j : Fin 3) : x i j ≤ i.val + j.val := by
  obtain ⟨h0, -, hh, hv⟩ := h
  cases R with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rw [h0 0 0 rfl rfl]; exact le_rfl
      | succ j ih =>
        have := hh 0 j.castSucc j.succ rfl
        simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
        omega
    | succ i ih =>
      have := hv i.castSucc i.succ j rfl
      simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
      omega

/-- The arrays y: y(0,0) = 0, every row allowed, consecutive rows compatible. -/
def YCond {R : ℕ} (y : Fin R → Fin 3 → Fin 4) : Prop :=
  Valid y ∧ ∀ i j, i.val = 0 → j.val = 0 → y i j = 0

instance {R : ℕ} : DecidablePred (@YCond R) := fun y => by unfold YCond; infer_instance

lemma y_le {R : ℕ} (y : Fin R → Fin 3 → Fin 4) (hy : YCond y) (i : Fin R) (j : Fin 3) : (y i j).val ≤ i.val + j.val := by
  obtain ⟨⟨hh, hv⟩, h0⟩ := hy
  cases R with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rw [h0 0 0 rfl rfl]; exact le_rfl
      | succ j ih =>
        have := hh 0 j.castSucc j.succ rfl
        simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
        omega
    | succ i ih =>
      have := hv i.castSucc i.succ rfl j
      simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
      omega

/-- x and y = i + j - x determine each other. -/
lemma card_eq (R : ℕ) : {x : Fin R → Fin 3 → ℕ | Cond x}.ncard =
    ((univ : Finset (Fin R → Fin 3 → Fin 4)).filter YCond).card := by
  have himg : {x : Fin R → Fin 3 → ℕ | Cond x} =
      (fun y : Fin R → Fin 3 → Fin 4 => fun i j => i.val + j.val - (y i j).val) ''
        ↑((univ : Finset (Fin R → Fin 3 → Fin 4)).filter YCond) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, coe_filter, mem_univ, true_and]
    constructor
    · intro hx
      have hle := x_le x hx
      obtain ⟨h0, hw, hh, hv⟩ := hx
      refine ⟨fun i j => ⟨i.val + j.val - x i j, by have := (hw i j).2; omega⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i j j' hj
        have h1 := hle i j
        have h2 := hle i j'
        rcases hh i j j' hj with e | e
        · right; simp only; omega
        · left; ext; simp only; omega
      · intro i i' hi j
        have h1 := hle i j
        have h2 := hle i' j
        rcases hv i i' j hi with e | e
        · right; simp only; omega
        · left; ext; simp only; omega
      · intro i j hi hj
        ext; simp only [Fin.val_zero]; rw [h0 i j hi hj]; omega
      · funext i j
        have := hle i j
        simp only
        omega
    · rintro ⟨y, hy, rfl⟩
      have hle := y_le y hy
      obtain ⟨⟨hh, hv⟩, h0⟩ := hy
      refine ⟨fun i j hi hj => ?_, fun i j => ?_, ?_, ?_⟩
      · dsimp only
        rw [h0 i j hi hj, hi, hj]; rfl
      · dsimp only
        have := (y i j).isLt
        omega
      · intro i j j' hj
        dsimp only
        have h1 := hle i j
        have h2 := hle i j'
        rcases hh i j j' hj with e | e
        · right; rw [e]; omega
        · left; omega
      · intro i i' j hi
        dsimp only
        have h1 := hle i j
        have h2 := hle i' j
        rcases hv i i' hi j with e | e
        · right; rw [e]; omega
        · left; omega
  have hinj : Set.InjOn (fun y : Fin R → Fin 3 → Fin 4 => fun i j => i.val + j.val - (y i j).val)
      ↑((univ : Finset (Fin R → Fin 3 → Fin 4)).filter YCond) := by
    intro y hy y' hy' e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
    funext i j
    have h1 := y_le y hy i j
    have h2 := y_le y' hy' i j
    have := congrFun (congrFun e i) j
    simp only at this
    ext; omega
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset]

abbrev Row := Fin 3 → Fin 4

-- Only horizontally admissible rows enter the transition sum.
def W : ℕ → Row → ℕ
  | 0,_ => 1
  | n+1,r => ∑ s ∈ univ.filter hrow, if ok r s then W n s else 0

lemma count (n : ℕ) (r : Row) :
    (∑ x : Fin n → Row, if Valid (Fin.cons r x : Fin (n+1) → Row) then 1 else 0) =
      if hrow r then W n r else 0 := by
  induction n generalizing r with
  | zero => simp [Valid,W]
  | succ n ih =>
    have f (s : Row) (x : Fin n → Row) :
        Valid (Fin.cons r (Fin.cons s x) : Fin (n+2) → Row) ↔
        hrow r ∧ ok r s ∧ Valid (Fin.cons s x : Fin (n+1) → Row) := by
      simp [Valid,Fin.forall_fin_succ]
      tauto
    rw [← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type,W,sum_filter]
    by_cases h : hrow r
    · rw [if_pos h]
      refine sum_congr rfl fun s _ => ?_
      by_cases k : ok r s
      · simp only [Fin.consEquiv,Equiv.coe_fn_mk,f,h,k,true_and,↓reduceIte]
        exact ih s
      · simp [Fin.consEquiv,f,k]
    · simp [Fin.consEquiv,f,h]

lemma a_eq (n : ℕ) : a (n + 1) = ∑ r : Row, if r 0 = 0 ∧ hrow r then W n r else 0 := by
  rw [a,card_eq,card_filter,← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  have e (g : Fin (n+1) → Row) : YCond g ↔ Valid g ∧ g 0 0 = 0 := by
    unfold YCond
    apply and_congr_right
    intro _
    exact ⟨fun h => h 0 0 rfl rfl,fun h i j hi hj => by rw [show i=0 from Fin.ext hi,show j=0 from Fin.ext hj,h]⟩
  rw [ite_and]
  by_cases h : r 0 = 0
  · simp only [Fin.consEquiv,Equiv.coe_fn_mk,e,Fin.cons_zero,h,and_true,↓reduceIte]
    exact count n r
  · simp [Fin.consEquiv,e,h]

lemma base : ∀ r : Row, hrow r → W 10 r + 45 * W 8 r + 210 * W 6 r + 210 * W 4 r + 45 * W 2 r + W 0 r = 10 * W 9 r + 120 * W 7 r + 252 * W 5 r + 120 * W 3 r + 10 * W 1 r := by decide +kernel

lemma W_rec (n : ℕ) : ∀ r : Fin 3 → Fin 4, hrow r → W (n + 10) r + 45 * W (n + 8) r + 210 * W (n + 6) r + 210 * W (n + 4) r + 45 * W (n + 2) r + W n r = 10 * W (n + 9) r + 120 * W (n + 7) r + 252 * W (n + 5) r + 120 * W (n + 3) r + 10 * W (n + 1) r := by
  intro r hr
  induction n generalizing r with
  | zero => exact base r hr
  | succ n ih =>
    rw [W.eq_2 r (n+10),W.eq_2 r (n+9),W.eq_2 r (n+8),W.eq_2 r (n+7),W.eq_2 r (n+6),W.eq_2 r (n+5),W.eq_2 r (n+4),W.eq_2 r (n+3),W.eq_2 r (n+2),W.eq_2 r (n+1),W.eq_2 r n]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    split
    · exact ih s (mem_filter.mp hs).2
    · simp

lemma a_rec (n : ℕ) : a (n + 11) + 45 * a (n + 9) + 210 * a (n + 7) + 210 * a (n + 5) + 45 * a (n + 3) + a (n + 1) = 10 * a (n + 10) + 120 * a (n + 8) + 252 * a (n + 6) + 120 * a (n + 4) + 10 * a (n + 2) := by
  simp only [a_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs with h
  · exact W_rec n r h.2
  · simp

lemma a_1 : a 1 = 4 := by rw [a_eq]; decide +kernel
lemma a_2 : a 2 = 18 := by rw [a_eq]; decide +kernel
lemma a_3 : a 3 = 81 := by rw [a_eq]; decide +kernel
lemma a_4 : a 4 = 340 := by rw [a_eq]; decide +kernel
lemma a_5 : a 5 = 1238 := by rw [a_eq]; decide +kernel
lemma a_6 : a 6 = 3891 := by rw [a_eq]; decide +kernel
lemma a_7 : a 7 = 10761 := by rw [a_eq]; decide +kernel
lemma a_8 : a 8 = 26764 := by rw [a_eq]; decide +kernel
lemma a_9 : a 9 = 60988 := by rw [a_eq]; decide +kernel
lemma a_10 : a 10 = 129236 := by rw [a_eq]; decide +kernel

end OMA.S_oeis_a252823

open PowerSeries OMA.S_oeis_a252823 in
theorem OMA.solution : type_of% @OMA.S_oeis_a252823.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_1,a_2,a_3,a_4,a_5,a_6,a_7,a_8,a_9,a_10] <;> try norm_num
    have h := a_rec m
    qify at h
    linear_combination h
  · rintro (_|_|_|_|_|_|_|_|_|_|_|m) hn <;> try omega
    have h := a_rec m
    zify at h
    simp [Nat.add_assoc]
    linear_combination h
