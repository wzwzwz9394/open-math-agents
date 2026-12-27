import OMAStatements.S_oeis_a278357

namespace OMA.S_oeis_a278357

open PowerSeries Finset



/-!  Row and column mistakes, row by row -/

/-- The number of rows of y followed by a lexicographically smaller row. -/
def rowCnt {m : ℕ} (y : Fin m → Fin 2 → Fin 2) : ℕ :=
  ∑ i : Fin m, if ∃ i' : Fin m, i'.val = i.val + 1 ∧ List.ofFn (y i') < List.ofFn (y i) then 1 else 0

/-- Column 1 of y is lexicographically less than column 0. -/
def colLt {m : ℕ} (y : Fin m → Fin 2 → Fin 2) : Prop :=
  List.ofFn (fun i => y i 1) < List.ofFn (fun i => y i 0)

instance {m : ℕ} (y : Fin m → Fin 2 → Fin 2) : Decidable (colLt y) := by
  unfold colLt
  infer_instance

/-- The first row of y is lexicographically less than the row r. -/
def firstLt {m : ℕ} (r : Fin 2 → Fin 2) (y : Fin m → Fin 2 → Fin 2) : Prop :=
  ∃ i' : Fin m, i'.val = 0 ∧ List.ofFn (y i') < List.ofFn r

instance {m : ℕ} (r : Fin 2 → Fin 2) (y : Fin m → Fin 2 → Fin 2) : Decidable (firstLt r y) := by
  unfold firstLt
  infer_instance

theorem mistakes_eq (n : ℕ) (x : Fin n → Fin 2 → Fin 2) :
    mistakes n x = rowCnt x + (if colLt x then 1 else 0) := by
  have count {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
      Set.ncard {i | p i} = ∑ i, if p i then 1 else 0 := by
    rw [← card_filter,← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  unfold mistakes
  rw [count,count]
  rw [Fin.sum_univ_two]
  simp [rowCnt,Fin.exists_fin_two,colLt]

theorem rowCnt_cons {m : ℕ} (r : Fin 2 → Fin 2) (y : Fin m → Fin 2 → Fin 2) :
    rowCnt (Fin.cons r y : Fin (m + 1) → Fin 2 → Fin 2) = (if firstLt r y then 1 else 0) + rowCnt y := by
  unfold rowCnt
  rw [Fin.sum_univ_succ]
  simp [Fin.exists_fin_succ,firstLt]

theorem colLt_cons {m : ℕ} (r : Fin 2 → Fin 2) (y : Fin m → Fin 2 → Fin 2) :
    colLt (Fin.cons r y : Fin (m + 1) → Fin 2 → Fin 2) ↔ r 1 < r 0 ∨ (r 1 = r 0 ∧ colLt y) := by
  unfold colLt
  rw [List.ofFn_succ, List.ofFn_succ, List.cons_lt_cons_iff]
  simp

theorem firstLt_cons {m : ℕ} (r q : Fin 2 → Fin 2) (y : Fin m → Fin 2 → Fin 2) :
    firstLt r (Fin.cons q y : Fin (m + 1) → Fin 2 → Fin 2) ↔ List.ofFn q < List.ofFn r := by
  unfold firstLt
  rw [Fin.exists_fin_succ]
  simp

/-- The column status after the row q: 0 while the columns are equal so far, 1 once column 1 is
below column 0 at the first difference, 2 once it is above. -/
def stNext (st : Fin 3) (q : Fin 2 → Fin 2) : Fin 3 :=
  if st = 0 then (if q 1 < q 0 then 1 else if q 1 = q 0 then 0 else 2) else st

/-- The column mistake of y under the status st. -/
def colC {m : ℕ} (st : Fin 3) (y : Fin m → Fin 2 → Fin 2) : ℕ :=
  if st = 0 then (if colLt y then 1 else 0) else if st = 1 then 1 else 0

theorem colC_cons {m : ℕ} (st : Fin 3) (q : Fin 2 → Fin 2) (y : Fin m → Fin 2 → Fin 2) :
    colC st (Fin.cons q y : Fin (m + 1) → Fin 2 → Fin 2) = colC (stNext st q) y := by
  unfold colC stNext
  by_cases h : st = 0
  · subst st
    by_cases u : q 1 < q 0 <;> by_cases v : q 1 = q 0 <;> simp [colLt_cons,u,v]
  · simp [h]

/-- The ways to put m more rows below the row r, with the column status st and e mistakes so
far, so that there are exactly 1 mistakes in all. -/
noncomputable def N (r : Fin 2 → Fin 2) (st : Fin 3) (e m : ℕ) : ℕ :=
  ∑ y : Fin m → Fin 2 → Fin 2,
    if (if firstLt r y then 1 else 0) + rowCnt y + colC st y + e = 1 then 1 else 0

theorem sum_cons {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) (f : (Fin (m + 1) → α) → ℕ) :
    ∑ y : Fin (m + 1) → α, f y = ∑ r : α, ∑ y : Fin m → α, f (Fin.cons r y) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem N_zero (r : Fin 2 → Fin 2) (st : Fin 3) (e : ℕ) :
    N r st e 0 = if (if st = 1 then 1 else 0) + e = 1 then 1 else 0 := by
  fin_cases st <;> simp [N,firstLt,rowCnt,colC,colLt]

theorem N_succ (r : Fin 2 → Fin 2) (st : Fin 3) (e m : ℕ) :
    N r st e (m + 1) = ∑ q : Fin 2 → Fin 2,
      N q (stNext st q) (e + if List.ofFn q < List.ofFn r then 1 else 0) m := by
  unfold N
  rw [sum_cons]
  refine sum_congr rfl (fun q _ => ?_)
  refine sum_congr rfl (fun y _ => ?_)
  rw [rowCnt_cons, colC_cons st]
  simp only [firstLt_cons,add_assoc,add_comm]

theorem N_over (r : Fin 2 → Fin 2) (st : Fin 3) (e m : ℕ) (h : 1 < e) : N r st e m = 0 := by
  unfold N
  refine sum_eq_zero (fun y _ => ?_)
  rw [if_neg (by omega)]

theorem a_succ (n : ℕ) : a (n + 1) = ∑ r : Fin 2 → Fin 2, N r (stNext 0 r) 0 n := by
  have ha : a (n + 1) = ∑ x : Fin (n + 1) → Fin 2 → Fin 2,
      if rowCnt x + colC 0 x = 1 then 1 else 0 := by
    rw [← card_filter]
    unfold a
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mistakes_eq, colC, if_true]
  rw [ha, sum_cons]
  refine sum_congr rfl (fun r _ => ?_)
  unfold N
  refine sum_congr rfl (fun y _ => ?_)
  rw [rowCnt_cons, colC_cons 0, add_zero, add_assoc]


abbrev R := Fin 2 → Fin 2

def errors (r q : R) (e : Fin 2) : ℕ :=
  e.val + if List.ofFn q < List.ofFn r then 1 else 0

-- Case splitting makes recursive calls on equal states share the same arguments.
def step (s : Fin 3) (e : ℕ) (f : Fin 3 → Fin 2 → ℕ) : ℕ :=
  let g := fun i => if e = 0 then f i 0 else f i 1
  if s = 0 then g 0 else if s = 1 then g 1 else g 2

lemma step_eq (s : Fin 3) (e : ℕ) (f : Fin 3 → Fin 2 → ℕ) :
    step s e f = f s (if e = 0 then 0 else 1) := by
  fin_cases s <;> by_cases h : e = 0 <;> simp [step,h]

def V : ℕ → R → Fin 3 → Fin 2 → ℕ
  | 0,_,s,e => if (if s = 1 then 1 else 0) + e.val = 1 then 1 else 0
  | n+1,r,s,e => ∑ q ∈ univ.filter (fun q => errors r q e ≤ 1),
      step (stNext s q) (errors r q e) (V n q)

lemma nv (n : ℕ) : ∀ r s (e : Fin 2), N r s e.val n = V n r s e := by
  induction n with
  | zero => exact fun r s e => N_zero r s e.val
  | succ n ih =>
    intro r s e
    rw [N_succ,V,sum_filter]
    refine sum_congr rfl fun q _ => ?_
    rw [step_eq,← ih]
    by_cases h : errors r q e ≤ 1
    · rw [if_pos h]
      congr 1
      unfold errors at *
      split_ifs <;> simp_all
      omega
    · rw [if_neg h]
      apply N_over
      exact Nat.lt_of_not_ge h

lemma av (n : ℕ) : a (n+1) = ∑ r, V n r (stNext 0 r) 0 := by
  rw [a_succ]
  exact sum_congr rfl fun r _ => nv n r _ 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma vr (n : ℕ) : ∀ r s e,
    V (n+8) r s e + 28*V (n+6) r s e + 70*V (n+4) r s e + 28*V (n+2) r s e + V n r s e =
    8*V (n+7) r s e + 56*V (n+5) r s e + 56*V (n+3) r s e + 8*V (n+1) r s e := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro r s e
    simp only [Nat.succ_add]
    rw [V.eq_2 (n := n), V.eq_2 (n := n+1), V.eq_2 (n := n+2), V.eq_2 (n := n+3),
        V.eq_2 (n := n+4), V.eq_2 (n := n+5), V.eq_2 (n := n+6), V.eq_2 (n := n+7),
        V.eq_2 (n := n+8)]
    simp only [step_eq,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun q _ => ih q _ _

lemma ar (n : ℕ) :
    a ((n+8)+1) + 28*a ((n+6)+1) + 70*a ((n+4)+1) + 28*a ((n+2)+1) + a (n+1) =
    8*a ((n+7)+1) + 56*a ((n+5)+1) + 56*a ((n+3)+1) + 8*a ((n+1)+1) := by
  simp only [av,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun r _ => vr n r _ _

set_option maxHeartbeats 2000000 in
lemma init : a 1 = 1 ∧ a 2 = 6 ∧ a 3 = 27 ∧ a 4 = 96 ∧ a 5 = 281 ∧ a 6 = 708 ∧
    a 7 = 1590 ∧ a 8 = 3264 := by
  rw [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]
  decide +kernel

end OMA.S_oeis_a278357

open PowerSeries OMA.S_oeis_a278357 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a278357.main := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := init
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|_|m) <;>
      simp [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,h1,h2,h3,h4,h5,h6,h7,h8]
    have h := ar m
    zify at h
    linear_combination h
  · rintro (_|_|_|_|_|_|_|_|_|m) hn <;> try omega
    have h := ar m
    zify at h
    simp [Nat.add_assoc]
    linear_combination h
