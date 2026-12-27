import OMAStatements.S_oeis_a229750

namespace OMA.P_oeis_a229750

open OMA.S_oeis_a229750 PowerSeries Finset

abbrev R := Fin 3 → Fin 4
def H (x : R) : ℕ := ∑ c : Fin 2, if x c.castSucc = x c.succ then 1 else 0
def J (x y : R) : ℕ :=
  (∑ c : Fin 3, if x c = y c then 1 else 0) +
  (∑ c : Fin 2, if x c.castSucc = y c.succ then 1 else 0) +
  (∑ c : Fin 2, if x c.succ = y c.castSucc then 1 else 0)

def tail : (n : ℕ) → R → (Fin n → R) → ℕ
  | 0,_,_ => 0
  | n+1,x,f => J x (f 0) + H (f 0) + tail n (f 0) (Fin.tail f)

lemma splitRow (n : ℕ) (x : R) (f : Fin n → R) :
    mistakes (n+1) (Fin.cons x f) = H x + tail n x f := by
  induction n generalizing x with
  | zero =>
    change (∑ r : Fin 1, H ((Fin.cons x f : Fin 1 → R) r)) + (∑ r : Fin 0, _) = _
    simp [tail]
  | succ n ih =>
    obtain ⟨⟨y,g⟩,rfl⟩ := (Fin.consEquiv fun _ => R).surjective f
    change mistakes (n+2) (Fin.cons x (Fin.cons y g)) = H x + tail (n+1) x (Fin.cons y g)
    rw [tail,Fin.cons_zero,Fin.tail_cons,add_assoc (J x y),← ih y g]
    let f := (Fin.cons y g : Fin (n+1) → R)
    let z := (Fin.cons x f : Fin (n+2) → R)
    change (∑ r, H (z r)) + (∑ r : Fin (n+1), J (z r.castSucc) (z r.succ)) =
      H x + (J x y + ((∑ r, H (f r)) + ∑ r : Fin n, J (f r.castSucc) (f r.succ)))
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun r : Fin (n+1) => J (z r.castSucc) (z r.succ))]
    change (H x + ∑ r, H (f r)) + (J x y + ∑ r : Fin n, J (f r.castSucc) (f r.succ)) = _
    ac_rfl

def color {n : ℕ} (f : Fin n → R) (i : Fin (3 * n)) : Fin 4 :=
  f ⟨i.val / 3,by omega⟩ ⟨i.val % 3,by omega⟩

def D (x y : R) := H x + (J x y + H y)

-- The first two rows must already contain each of colors 0, 1 and 2.
set_option maxHeartbeats 2500000 in
lemma early : ∀ x y : R, isRowMajor 2 ![x,y] → D x y ≤ 2 →
    ∀ v : Fin 3, ∃ i : Fin (3*2), (color ![x,y] i).val = v.val := by
  decide +kernel

lemma major (n : ℕ) (x y : R) (g : Fin n → R) (h : D x y ≤ 2) :
    isRowMajor (n+2) (Fin.cons x (Fin.cons y g)) ↔ isRowMajor 2 ![x,y] := by
  let f := (Fin.cons x (Fin.cons y g) : Fin (n+2) → R)
  let emb := fun i : Fin (3*2) => (⟨i.val,by omega⟩ : Fin (3*(n+2)))
  have eq (i : Fin (3*2)) : color f (emb i) = color ![x,y] i := by
    fin_cases i <;> simp [color,emb,f,Fin.cons,Fin.cases]
  change (∀ i, ∀ v, v < (color f i).val → ∃ j, j.val < i.val ∧ (color f j).val = v) ↔ _
  constructor
  · intro m i v hv
    obtain ⟨j,hj,hv⟩ := m (emb i) v (by rw [eq]; exact hv)
    change j.val < i.val at hj
    refine ⟨⟨j.val,by omega⟩,hj,?_⟩
    exact (congrArg Fin.val (eq ⟨j.val,by omega⟩).symm).trans hv
  · intro m i v hv
    by_cases hi : i.val < 3*2
    · obtain ⟨j,hj,hv⟩ := m ⟨i.val,hi⟩ v (by
        change v < (color ![x,y] ⟨i.val,hi⟩).val
        rw [← eq]; exact hv)
      exact ⟨emb j,hj,(congrArg Fin.val (eq j)).trans hv⟩
    · obtain ⟨j,hj⟩ := early x y m h ⟨v,by omega⟩
      exact ⟨emb j,show j.val < i.val by omega,(congrArg Fin.val (eq j)).trans hj⟩

def W (n : ℕ) (x : R) (e : ℕ) := (univ.filter fun f : Fin n → R => tail n x f = e).card

def atErr (k : ℕ) (f : ℕ → ℕ) : ℕ :=
  match k with
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | i+3 => f (i+3)

lemma atErr_eq (k : ℕ) (f : ℕ → ℕ) : atErr k f = f k := by
  rcases k with _|_|_|k <;> rfl

def V : ℕ → R → ℕ → ℕ
  | 0,_,e => if e = 0 then 1 else 0
  | n+1,x,e => ∑ y : R, if J x y + H y ≤ e then atErr (e - (J x y + H y)) (V n y) else 0

lemma wt (n : ℕ) (x : R) (e : ℕ) : W n x e = V n x e := by
  induction n generalizing x e with
  | zero => by_cases h : e = 0 <;> simp [W,V,tail,h,eq_comm]
  | succ n ih =>
    rw [W,card_filter,← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type,V]
    refine sum_congr rfl fun y _ => ?_
    change (∑ f : Fin n → R, if tail (n+1) x (Fin.cons y f) = e then 1 else 0) = _
    rw [atErr_eq,← ih,W,card_filter]
    simp only [tail,Fin.cons_zero,Fin.tail_cons]
    split
    · exact sum_congr rfl fun g _ => if_congr (by omega) rfl rfl
    · exact sum_eq_zero fun g _ => if_neg (by omega)

def start (n : ℕ) := ∑ x : R, ∑ y : R,
  if isRowMajor 2 ![x,y] ∧ D x y ≤ 2 then V n y (2-D x y) else 0

lemma count (n : ℕ) : a (n+2) = start n := by
  rw [a,if_neg (by omega),Fintype.card_subtype,card_filter,
    ← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type,start]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  change (∑ g : Fin n → R, if mistakes (n+2) (Fin.cons x (Fin.cons y g)) = 2 ∧
    isRowMajor (n+2) (Fin.cons x (Fin.cons y g)) then 1 else 0) = _
  have hm (g : Fin n → R) : mistakes (n+2) (Fin.cons x (Fin.cons y g)) =
      D x y + tail n y g := by
    rw [splitRow,tail,Fin.cons_zero,Fin.tail_cons,D]
    omega
  simp only [hm]
  split
  next h =>
    rw [← wt,W,card_filter]
    simp only [major n x y _ h.2,h.1,and_true]
    exact sum_congr rfl fun g _ => if_congr (by omega) rfl rfl
  next h =>
    refine sum_eq_zero fun g _ => if_neg ?_
    rintro ⟨he,hr⟩
    exact h ⟨(major n x y g (by omega)).mp hr,by omega⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
lemma recur (n : ℕ) (x : R) (e : ℕ) (h : e ≤ 2) :
    V (n+9) x e + 33 * V (n+7) x e + 66 * V (n+5) x e + 8 * V (n+3) x e = 9 * V (n+8) x e + 63 * V (n+6) x e + 36 * V (n+4) x e := by
  induction n generalizing x e with
  | zero =>
    revert x e
    decide +kernel
  | succ n ih =>
    rw [V.eq_2 x e (n+9),V.eq_2 x e (n+8),V.eq_2 x e (n+7),V.eq_2 x e (n+6),V.eq_2 x e (n+5),V.eq_2 x e (n+4),V.eq_2 x e (n+3)]
    simp only [atErr_eq,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split
    · exact ih _ _ (by omega)
    · simp

lemma rel (n : ℕ) : a (n+11) + 33 * a (n+9) + 66 * a (n+7) + 8 * a (n+5) = 9 * a (n+10) + 63 * a (n+8) + 36 * a (n+6) := by
  rw [count (n+9),count (n+8),count (n+7),count (n+6),count (n+5),count (n+4),count (n+3)]
  simp only [start,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  refine sum_congr rfl fun y _ => ?_
  split
  · exact recur _ _ _ (by omega)
  · simp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
lemma vals : a 2 = 60 ∧ a 3 = 598 ∧ a 4 = 2347 ∧ a 5 = 6809 ∧ a 6 = 17404 ∧ a 7 = 41872 ∧ a 8 = 97565 ∧ a 9 = 223075 ∧ a 10 = 503650 := by
  simp only [count]
  decide +kernel

lemma a_zero : a 0 = 0 := rfl
lemma a_val_1 : a 1 = 1 := by decide +kernel

def B (n : ℕ) : ℚ := (2 * (1732 + 117 * (2 : ℚ) ^ n) + (-4084 + 279 * (2 : ℚ) ^ n) * (n : ℚ) +
      (484 + 9 * (2 : ℚ) ^ n) * (n : ℚ) ^ 2) / 8

set_option maxHeartbeats 1200000 in
lemma closed (n : ℕ) : 2 < n → (a n : ℚ) = B n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.lt_or_ge n 11 with hn|hn
    · interval_cases n <;> norm_num [B,vals]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := rel m
    qify at h
    simp (disch := omega) only [ih] at h
    simp only [B,pow_add] at h ⊢
    push_cast at h ⊢
    linear_combination h

end OMA.P_oeis_a229750

open PowerSeries OMA.P_oeis_a229750 OMA.S_oeis_a229750 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229750.main := by
  refine ⟨?_,closed⟩
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|_|_|m) <;>
    simp [vals,← map_ofNat C,coeff_X,coeff_mul_X_pow',coeff_X_pow,a_zero,a_val_1] <;> try norm_num
  have h := rel m
  qify at h
  linear_combination h
