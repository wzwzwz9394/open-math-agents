import OMAStatements.S_oeis_a205354

namespace OMA.S_oeis_a205354

open PowerSeries Finset


instance {R C K : ℕ} : DecidablePred (@RowMajorNew R C K) := fun x => by
  unfold RowMajorNew; infer_instance



instance {R C K : ℕ} : DecidablePred (@Cond R C K) := fun x => by
  unfold Cond; infer_instance


/-! ## Rows -/

/-- blockNum for the rows r above t. -/
def bnum (r t : Fin 2 → Fin 3) (j j' : Fin 2) : ℕ :=
  (if r j = t j' then 1 else 0) + (if r j' = t j then 1 else 0)

/-- The subblocks between r and the row s below it, if any, compared with their horizontal
neighbors. -/
def okBelow (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Prop :=
  match s with
  | none => True
  | some t => ∀ j j' j'' : Fin 2, j'.val = j.val + 1 → j''.val = j'.val + 1 →
      bnum r t j j' = bnum r t j' j''

/-- The subblocks between q and r compared with the ones below them, between r and s. -/
def okVert (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Prop :=
  match q, s with
  | some p, some t => ∀ j j' : Fin 2, j'.val = j.val + 1 → bnum p r j j' = bnum r t j j'
  | _, _ => True

/-- The condition on the row r with the row q above it and the row s below it. -/
def rowCond (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Prop :=
  okBelow r s ∧ okVert q r s

instance (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Decidable (okBelow r s) := by
  unfold okBelow; split <;> infer_instance

instance (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Decidable (okVert q r s) := by
  unfold okVert; split <;> infer_instance

instance (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (s : Option (Fin 2 → Fin 3)) : Decidable (rowCond q r s) := by
  unfold rowCond; infer_instance

/-! ## Values introduced in row major order, after the values below c -/

/-- The values below c count as introduced before the array; every other value below an entry
occurs at an earlier position in row major order. -/
def RGSfrom {R C K : ℕ} (c : ℕ) (x : Fin R → Fin C → Fin K) : Prop :=
  ∀ i j, ∀ u : Fin K, u < x i j → u.val < c ∨ ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ x i' j' = u

instance {R C K : ℕ} (c : ℕ) : DecidablePred (@RGSfrom R C K c) := fun x => by
  unfold RGSfrom; infer_instance

/-- The same for one row. -/
def rowRgs {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : Prop :=
  ∀ j, ∀ u : Fin K, u < r j → u.val < c ∨ ∃ j', j' < j ∧ r j' = u

instance {C K : ℕ} (c : ℕ) : DecidablePred (@rowRgs C K c) := fun r => by
  unfold rowRgs; infer_instance

/-- The number of values introduced after the row r, when c were introduced before it. -/
def newc {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : ℕ := max c (univ.sup fun j => (r j).val + 1)

lemma lt_newc {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (u : ℕ) :
    u < newc c r ↔ u < c ∨ ∃ j, u ≤ (r j).val := by
  unfold newc
  rw [lt_max_iff, Finset.lt_sup_iff]
  simp

lemma newc_le {C K : ℕ} (c : ℕ) (hc : c ≤ K) (r : Fin C → Fin K) : newc c r ≤ K :=
  max_le hc (Finset.sup_le fun j _ => (r j).isLt)

lemma rmn_iff {R C K : ℕ} (x : Fin R → Fin C → Fin K) : RowMajorNew x ↔ RGSfrom 0 x := by
  unfold RowMajorNew RGSfrom
  simp only [Nat.not_lt_zero, false_or]

lemma RGSfrom_one {C K : ℕ} (c : ℕ) (f : Fin 1 → Fin C → Fin K) : RGSfrom c f ↔ rowRgs c (f 0) := by
  constructor
  · intro H j u hu
    rcases H 0 j u hu with h | ⟨i', j', hb, he⟩
    · exact Or.inl h
    · right
      have hi : i' = 0 := Fin.fin_one_eq_zero i'
      subst hi
      rcases hb with hb | ⟨_, hj⟩
      · exact absurd hb (lt_irrefl _)
      · exact ⟨j', hj, he⟩
  · intro H i j u hu
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rcases H j u hu with h | ⟨j', hj, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨0, j', Or.inr ⟨rfl, hj⟩, he⟩

lemma RGSfrom_cons {n C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (h : Fin (n + 1) → Fin C → Fin K) :
    RGSfrom c (Fin.cons r h : Fin (n + 2) → Fin C → Fin K) ↔
      rowRgs c r ∧ RGSfrom (newc c r) h := by
  rw [RGSfrom, Fin.forall_fin_succ]
  simp [Fin.exists_fin_succ (n := n+1), rowRgs, RGSfrom]
  intro H
  have prior (u : Fin K) : u.val < newc c r ↔ u.val < c ∨ ∃ j, r j = u := by
    rw [lt_newc]
    refine ⟨?_, ?_⟩
    · rintro (h|⟨j,h⟩)
      · exact Or.inl h
      rcases Nat.lt_or_eq_of_le h with lt|eq
      · rcases H j u lt with h|⟨i,_,hi⟩
        · exact Or.inl h
        · exact Or.inr ⟨i,hi⟩
      · exact Or.inr ⟨j,(Fin.ext eq).symm⟩
    · rintro (h|⟨j,rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j,le_rfl⟩
  simp only [prior,or_assoc]



/-! ## Rows with the row above and the row below -/

/-- The row above row i of g: q for the first row, g (i - 1) otherwise. -/
def prevRow {n : ℕ} (q : Option (Fin 2 → Fin 3)) (g : Fin n → Fin 2 → Fin 3) (i : Fin n) : Option (Fin 2 → Fin 3) :=
  match i with
  | ⟨0, _⟩ => q
  | ⟨k + 1, h⟩ => some (g ⟨k, Nat.lt_of_succ_lt h⟩)

/-- The row below row i of g, none for the last row. -/
def nextRow {n : ℕ} (g : Fin n → Fin 2 → Fin 3) (i : Fin n) : Option (Fin 2 → Fin 3) :=
  if h : i.val + 1 < n then some (g ⟨i.val + 1, h⟩) else none

/-- Every row of g satisfies the condition with the rows above and below it; q is the row above
the first row. -/
def ValidFrom {n : ℕ} (q : Option (Fin 2 → Fin 3)) (g : Fin n → Fin 2 → Fin 3) : Prop :=
  ∀ i, rowCond (prevRow q g i) (g i) (nextRow g i)

instance {n : ℕ} (q : Option (Fin 2 → Fin 3)) : DecidablePred (@ValidFrom n q) := fun g => by
  unfold ValidFrom; infer_instance

lemma validFrom_one (q : Option (Fin 2 → Fin 3)) (g : Fin 1 → Fin 2 → Fin 3) :
    ValidFrom q g ↔ rowCond q (g 0) none := by
  constructor
  · intro h
    exact h 0
  · intro h i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    exact h

lemma prevRow_cons_zero {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    prevRow q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) 0 = q := rfl

lemma prevRow_cons_succ {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3)
    (k : Fin (n + 1)) :
    prevRow q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) k.succ = prevRow (some r) h k := by
  rcases k with ⟨_ | j, hk⟩ <;> rfl

lemma nextRow_cons_zero {n : ℕ} (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    nextRow (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) 0 = some (h 0) := by
  unfold nextRow
  rw [dif_pos (by simp)]
  rfl

lemma nextRow_cons_succ {n : ℕ} (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) (k : Fin (n + 1)) :
    nextRow (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) k.succ = nextRow h k := by
  unfold nextRow
  by_cases hk : k.val + 1 < n + 1
  · rw [dif_pos (by simp; omega), dif_pos hk]
    rfl
  · rw [dif_neg (by simp; omega), dif_neg hk]

lemma validFrom_cons {n : ℕ} (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (h : Fin (n + 1) → Fin 2 → Fin 3) :
    ValidFrom q (Fin.cons r h : Fin (n + 2) → Fin 2 → Fin 3) ↔
      rowCond q r (some (h 0)) ∧ ValidFrom (some r) h := by
  unfold ValidFrom
  rw [Fin.forall_fin_succ]
  simp only [prevRow_cons_zero, prevRow_cons_succ, nextRow_cons_zero, nextRow_cons_succ,
    Fin.cons_zero, Fin.cons_succ]

/-! ## Counting by the first row -/

/-- W(n, q, r, c): arrays with n + 1 rows, first row r with the row q above it, every row
satisfying the condition, values introduced in row major order after the values below c. -/
def W (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 2 → Fin 3)).filter
    (fun g => ValidFrom q g ∧ RGSfrom c g ∧ g 0 = r)).card

lemma W_zero (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) :
    W 0 q r c = if rowCond q r none ∧ rowRgs c r then 1 else 0 := by
  simp only [W,card_filter]
  rw [← (Fin.consEquiv fun _ => Fin 2 → Fin 3).sum_comp,Fintype.sum_prod_type]
  change (∑ s : Fin 2 → Fin 3, ∑ y : Fin 0 → Fin 2 → Fin 3,
    if ValidFrom q (Fin.cons s y : Fin 1 → Fin 2 → Fin 3) ∧ RGSfrom c (Fin.cons s y : Fin 1 → Fin 2 → Fin 3) ∧ (Fin.cons s y : Fin 1 → Fin 2 → Fin 3) 0 = r then 1 else 0) = _
  simp only [Fintype.sum_unique,validFrom_one,RGSfrom_one,Fin.cons_zero]
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · simp
  · intro b _ h
    simp [h]

lemma W_succ (n : ℕ) (q : Option (Fin 2 → Fin 3)) (r : Fin 2 → Fin 3) (c : ℕ) :
    W (n + 1) q r c = if rowRgs c r then
      ∑ s : Fin 2 → Fin 3, (if rowCond q r (some s) then W n (some r) s (newc c r) else 0) else 0 := by
  rw [W,card_filter,← (Fin.consEquiv fun _ => Fin 2 → Fin 3).sum_comp,Fintype.sum_prod_type]
  change (∑ s : Fin 2 → Fin 3, ∑ g : Fin (n+1) → Fin 2 → Fin 3,
    if ValidFrom q (Fin.cons s g : Fin (n+2) → Fin 2 → Fin 3) ∧ RGSfrom c (Fin.cons s g : Fin (n+2) → Fin 2 → Fin 3) ∧ (Fin.cons s g : Fin (n+2) → Fin 2 → Fin 3) 0 = r then 1 else 0) = _
  simp only [Fin.cons_zero,validFrom_cons,RGSfrom_cons]
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · by_cases h : rowRgs c r
    · simp only [h,true_and,and_true,if_true]
      rw [← card_filter,card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
      refine sum_congr rfl fun u _ => ?_
      rw [filter_filter]
      by_cases e : rowCond q r (some u)
      · rw [if_pos e]
        unfold W
        congr 1
        ext x
        simp only [mem_filter,mem_univ,true_and]
        by_cases p : x 0 = u <;> simp [p,e]
      · rw [if_neg e,card_eq_zero,filter_eq_empty_iff]
        rintro g _ ⟨⟨⟨hr,_⟩,_⟩,rfl⟩
        exact e hr
    · simp [h]
  · intro s _ h
    simp [h]

lemma nextRow_eq {R : ℕ} (x : Fin R → Fin 2 → Fin 3) (i i' : Fin R) (h : i'.val = i.val + 1) :
    nextRow x i = some (x i') := by
  unfold nextRow
  rw [dif_pos (by omega)]
  have e : (⟨i.val + 1, by omega⟩ : Fin R) = i' := Fin.ext h.symm
  rw [e]

lemma nextRow_none {R : ℕ} (x : Fin R → Fin 2 → Fin 3) (i : Fin R) (h : ¬ i.val + 1 < R) :
    nextRow x i = none := by
  unfold nextRow
  rw [dif_neg h]

lemma prevRow_eq {R : ℕ} (q : Option (Fin 2 → Fin 3)) (x : Fin R → Fin 2 → Fin 3) (i i' : Fin R)
    (h : i.val = i'.val + 1) : prevRow q x i = some (x i') := by
  rcases i with ⟨_ | k, hi⟩
  · simp at h
  · have e : (⟨k, Nat.lt_of_succ_lt hi⟩ : Fin R) = i' := Fin.ext (by simp only at h ⊢; omega)
    show some (x ⟨k, Nat.lt_of_succ_lt hi⟩) = some (x i')
    rw [e]

lemma fin2_pair (j j' : Fin 2) (h : j'.val = j.val + 1) : j = 0 ∧ j' = 1 := by
  have := j.isLt
  have := j'.isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp <;> omega

lemma cond_iff {R : ℕ} (x : Fin R → Fin 2 → Fin 3) : Cond x ↔ ValidFrom none x := by
  unfold Cond ValidFrom rowCond
  constructor
  · intro H i
    refine ⟨?_, ?_⟩
    · by_cases hlt : i.val + 1 < R
      · rw [nextRow_eq x i ⟨i.val + 1, hlt⟩ rfl]
        intro j j' j'' h1 h2
        exact absurd j''.isLt (by omega)
      · rw [nextRow_none x i hlt]
        trivial
    · rcases i with ⟨_ | k, hi⟩
      · trivial
      · by_cases hlt : k + 1 + 1 < R
        · rw [prevRow_eq none x ⟨k + 1, hi⟩ ⟨k, by omega⟩ rfl,
            nextRow_eq x ⟨k + 1, hi⟩ ⟨k + 1 + 1, hlt⟩ rfl]
          intro j j' h1
          exact H ⟨k, by omega⟩ ⟨k + 1, hi⟩ ⟨k + 1, hi⟩ ⟨k + 1 + 1, hlt⟩ j j' j j' rfl h1 rfl h1
        · rw [nextRow_none x ⟨k + 1, hi⟩ hlt]
          cases prevRow none x ⟨k + 1, hi⟩ <;> trivial
  · intro V
    -- consecutive subblocks have the same number, hence all do
    have step : ∀ u u' u'' : Fin R, u'.val = u.val + 1 → u''.val = u'.val + 1 →
        bnum (x u) (x u') 0 1 = bnum (x u') (x u'') 0 1 := by
      intro u u' u'' h1 h2
      have hb := (V u').2
      rw [prevRow_eq none x u' u h1, nextRow_eq x u' u'' h2] at hb
      exact hb 0 1 rfl
    have chain : ∀ d (a a' b b' : Fin R), a'.val = a.val + 1 → b.val = a.val + d →
        b'.val = b.val + 1 → bnum (x a) (x a') 0 1 = bnum (x b) (x b') 0 1 := by
      intro d
      induction d with
      | zero =>
        intro a a' b b' ha hb hb'
        have e1 : b = a := Fin.ext (by omega)
        have e2 : b' = a' := Fin.ext (by omega)
        rw [e1, e2]
      | succ d ih =>
        intro a a' b b' ha hb hb'
        have hc : a.val + d < R := by omega
        rw [ih a a' ⟨a.val + d, hc⟩ b ha rfl (by show b.val = a.val + d + 1; omega)]
        exact step ⟨a.val + d, hc⟩ b b' (by show b.val = a.val + d + 1; omega) hb'
    intro i i' k k' j j' l l' hi hj hk hl
    obtain ⟨rfl, rfl⟩ := fin2_pair j j' hj
    obtain ⟨rfl, rfl⟩ := fin2_pair l l' hl
    show bnum (x i) (x i') 0 1 = bnum (x k) (x k') 0 1
    rcases le_total i.val k.val with hik | hik
    · exact chain (k.val - i.val) i i' k k' hi (by omega) hk
    · exact (chain (i.val - k.val) k k' i i' hk (by omega) hi).symm

/-! ## Kernel form of the transfer -/


abbrev Row := Fin 2 → Fin 3

def V : ℕ → Option Row → Row → ℕ → ℕ
  | 0,q,r,c => if rowCond q r none ∧ rowRgs c r then 1 else 0
  | n+1,q,r,c => if rowRgs c r then ∑ s ∈ univ.filter (fun s => rowCond q r (some s)),
        V n (some r) s (newc c r) else 0

lemma wv (n : ℕ) : W n = V n := by
  induction n with
  | zero => exact funext fun q => funext fun r => funext fun c => W_zero q r c
  | succ n ih =>
    funext q r c
    rw [W_succ,V,ih,sum_filter]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
lemma rel : ∀ (q : Option Row) (r : Row) (c : Fin 4),
    (∀ p, q = some p → ∀ j, (p j).val < c.val) →
    V 3 q r c + 4 * V 1 q r c = 5 * V 2 q r c := by
  decide +kernel

lemma W_rec (n : ℕ) : ∀ (q : Option Row) (r : Row) (c : ℕ), c ≤ 3 →
    (∀ p, q = some p → ∀ j, (p j).val < c) →
    W (n + 3) q r c + 4 * W (n + 1) q r c = 5 * W (n + 2) q r c := by
  induction n with
  | zero =>
    intro q r c hc hq
    simp only [wv]
    exact rel q r ⟨c,by omega⟩ hq
  | succ n ih =>
    intro q r c hc _
    simp only [Nat.succ_add]
    rw [W_succ (n+1), W_succ (n+2), W_succ (n+3)]
    by_cases h : rowRgs c r
    · simp only [h,if_true,← sum_filter,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun s _ => ih _ _ _ (newc_le c hc r) ?_
      rintro _ e j
      rw [← Option.some.inj e]
      exact (lt_newc c r _).2 (Or.inr ⟨j,le_refl _⟩)
    · simp [h]

lemma a_eq (n : ℕ) : a n = ∑ r : Fin 2 → Fin 3, W (n) none r 0 := by
  unfold a W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr (fun f _ => ?_))
  rw [cond_iff, rmn_iff, and_assoc]

lemma a_rec (n : ℕ) : a (n + 3) + 4 * a (n + 1) = 5 * a (n + 2) := by
  rw [a_eq, a_eq, a_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact W_rec n none r 0 (by norm_num) (fun _ h => by cases h)

lemma a_one : a 1 = 14 := by rw [a_eq,wv]; decide +kernel
lemma a_two : a 2 = 50 := by rw [a_eq,wv]; decide +kernel

theorem cf (b : ℕ → ℕ) (h1 : b 1 = 14) (h2 : b 2 = 50)
    (hr : ∀ n, b (n + 3) + 4 * b (n + 1) = 5 * b (n + 2)) :
    ∀ n : ℕ, 1 ≤ n → b n = 2 + 3 * 4 ^ n := by
  have key : ∀ k, b (k + 1) = 2 + 3 * 4 ^ (k + 1) ∧ b (k + 2) = 2 + 3 * 4 ^ (k + 2) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h := hr k
      rw [ih.1, ih.2] at h
      have e1 : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      rw [e1] at h
      rw [show k + 1 + 2 = k + 3 from rfl, show 4 ^ (k + 3) = 16 * 4 ^ (k + 1) by ring]
      omega
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (key k).1

end OMA.S_oeis_a205354

open PowerSeries OMA.S_oeis_a205354 in
theorem OMA.solution : type_of% @OMA.S_oeis_a205354.main := by
  refine ⟨?_, cf a a_one a_two a_rec⟩
  ring_nf
  ext (_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_one,a_two] <;> try norm_num
  have h := a_rec m
  qify at h
  linear_combination h
