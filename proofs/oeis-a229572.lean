import OMAStatements.S_oeis_a229572

namespace OMA.P_oeis_a229572

open OMA.S_oeis_a229572 PowerSeries Finset

abbrev R := Fin 2 → Fin 4
def H (x : R) : ℕ := if x 0 = x 1 then 1 else 0
def J (x y : R) : ℕ :=
  (if x 0 = y 0 then 1 else 0) + (if x 1 = y 1 then 1 else 0) +
  (if x 0 = y 1 then 1 else 0) + (if x 1 = y 0 then 1 else 0)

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

def color {n : ℕ} (f : Fin n → R) (i : Fin (2 * n)) : Fin 4 :=
  f ⟨i.val / 2,by omega⟩ ⟨i.val % 2,by omega⟩

def D (x y : R) := H x + (J x y + H y)

-- The first two rows must already contain each of colors 0, 1 and 2.
set_option maxHeartbeats 2500000 in
lemma early : ∀ x y : R, isRowMajor 2 ![x,y] → D x y ≤ 1 →
    ∀ v : Fin 3, ∃ i : Fin (2*2), (color ![x,y] i).val = v.val := by
  decide +kernel

lemma major (n : ℕ) (x y : R) (g : Fin n → R) (h : D x y ≤ 1) :
    isRowMajor (n+2) (Fin.cons x (Fin.cons y g)) ↔ isRowMajor 2 ![x,y] := by
  let f := (Fin.cons x (Fin.cons y g) : Fin (n+2) → R)
  let emb := fun i : Fin (2*2) => (⟨i.val,by omega⟩ : Fin (2*(n+2)))
  have eq (i : Fin (2*2)) : color f (emb i) = color ![x,y] i := by
    fin_cases i <;> simp [color,emb,f,Fin.cons,Fin.cases]
  change (∀ i, ∀ v, v < (color f i).val → ∃ j, j.val < i.val ∧ (color f j).val = v) ↔ _
  constructor
  · intro m i v hv
    obtain ⟨j,hj,hv⟩ := m (emb i) v (by rw [eq]; exact hv)
    change j.val < i.val at hj
    refine ⟨⟨j.val,by omega⟩,hj,?_⟩
    exact (congrArg Fin.val (eq ⟨j.val,by omega⟩).symm).trans hv
  · intro m i v hv
    by_cases hi : i.val < 2*2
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
  if isRowMajor 2 ![x,y] ∧ D x y ≤ 1 then V n y (1-D x y) else 0

lemma count (n : ℕ) : a (n+2) = start n := by
  rw [a,if_neg (by omega),Fintype.card_subtype,card_filter,
    ← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type,start]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv fun _ => R).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  change (∑ g : Fin n → R, if mistakes (n+2) (Fin.cons x (Fin.cons y g)) = 1 ∧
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
lemma recur (n : ℕ) (x : R) (e : ℕ) (h : e ≤ 1) :
    V (n+4) x e + 4 * V (n+2) x e = 4 * V (n+3) x e := by
  induction n generalizing x e with
  | zero =>
    revert x e
    decide +kernel
  | succ n ih =>
    rw [V.eq_2 x e (n+4),V.eq_2 x e (n+3),V.eq_2 x e (n+2)]
    simp only [atErr_eq,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split
    · exact ih _ _ (by omega)
    · simp

lemma rel (n : ℕ) : a (n+6) + 4 * a (n+4) = 4 * a (n+5) := by
  rw [count (n+4),count (n+3),count (n+2)]
  simp only [start,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  refine sum_congr rfl fun y _ => ?_
  split
  · exact recur _ _ _ (by omega)
  · simp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
lemma vals : a 2 = 6 ∧ a 3 = 26 ∧ a 4 = 80 ∧ a 5 = 216 := by
  simp only [count]
  decide +kernel

lemma a_zero : a 0 = 0 := rfl
lemma a_val_1 : a 1 = 1 := by decide +kernel

lemma a_closed_m (m : ℕ) : a (m+2) = (7*m+6)*2^m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _|_|_|_|m
    all_goals try (norm_num [vals]; done)
    have h := rel m
    rw [ih (m+2) (by omega),ih (m+3) (by omega)] at h
    simp only [pow_add] at h ⊢
    linear_combination h

end OMA.P_oeis_a229572

open PowerSeries OMA.P_oeis_a229572 OMA.S_oeis_a229572 in
set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229572.main := by
  refine ⟨?_,?_,?_⟩
  · ext (_|_|_|_|m) <;>
      simp [a_zero,a_val_1,a_closed_m,pow_succ,mul_add,mul_sub,sub_mul,add_mul,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> ring
  · rintro (_|_|m) h <;> try omega
    rw [a_closed_m]
    push_cast
    ring
  · ext n
    have hR : (2 + C (1 / 2 : ℚ) * (3 * X + rescale 2 (exp ℚ) * (7 * X - 4)) : PowerSeries ℚ) =
        C 2 + C (3 / 2 : ℚ) * X + C (7 / 2 : ℚ) * (X * rescale 2 (exp ℚ)) - C 2 * rescale 2 (exp ℚ) := by
      rw [← map_ofNat C 3,← map_ofNat C 7,← map_ofNat C 4,← map_ofNat C 2]
      have e (r : ℚ) : (C (1/2) * C r : ℚ⟦X⟧) = C (r/2) := by rw [← map_mul]; congr 1; ring
      have h4 := e 4
      rw [show (4:ℚ)/2 = 2 by norm_num] at h4
      linear_combination X * e 3 + X * rescale 2 (exp ℚ) * e 7 - rescale 2 (exp ℚ) * h4

    rw [hR]
    simp only [coeff_mk, map_add, map_sub, coeff_C_mul, coeff_C, coeff_X]
    rcases n with _ | _ | m
    · simp [a_zero, coeff_rescale, coeff_exp]
    · simp [a_val_1, coeff_succ_X_mul, coeff_rescale, coeff_exp]
      norm_num
    · have ha : (a (m + 2) : ℚ) = (7 * (m : ℚ) + 6) * 2 ^ m := by
        have h := a_closed_m m; exact_mod_cast h
      simp only [Nat.succ_ne_zero, ↓reduceIte, coeff_succ_X_mul, coeff_rescale, coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
      have hne : m + 1 + 1 ≠ 1 := by omega
      rw [if_neg hne, show m + 1 + 1 = m + 2 by omega, ha, Nat.factorial_succ (m + 1)]
      have hfac1 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
