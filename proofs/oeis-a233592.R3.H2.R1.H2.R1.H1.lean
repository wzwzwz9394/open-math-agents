import OMAReductions.R_oeis_a233592_R3_H2_R1_H2_R1
-- Step oeis-a233592.R3.H2.R1.H2.R1.H1
-- Credit: @SNHazelMak

namespace A233592OddSingleton

open OMA.S_oeis_a233592 Sykora A233592Astra

abbrev State := (ℤ × ℤ × ℤ) × Finset ℤ

def stopped (q : ℕ) (P : ℤ × ℤ × ℤ) : Prop :=
  P.1*((q:ℤ)+1)^2 + P.2.1*((q:ℤ)+1) + P.2.2 ≤ 0

def step (q : ℕ) (T : State) : State :=
  let P := T.1
  let m : ℤ := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
  if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then T else
    ((-(m*(m*P.1)+m*P.2.1+(m*P.2.2)/m), -(2*m*(m*P.1)+m*P.2.1), -m*(m*P.1)),
     if m < (q:ℤ) then (if m ∈ T.2 then T.2.erase m else insert m T.2) else T.2)

noncomputable def scan (k q : ℕ) : ℕ → State :=
  Nat.rec (motive := fun _ => State) ((1,0,-(k:ℤ)),∅) (fun _ => step q)

def good (P : ℤ × ℤ × ℤ) (x : ℝ) : Prop :=
  ∃ h : ℤ, 0 ≤ h ∧ 0 < P.1 ∧ P.2.2 < 0 ∧
    (P.1:ℝ)*x^2+P.2.1*x+P.2.2 = 0 ∧ P.2.1^2-4*P.1*P.2.2 ≤ h^2

lemma bounds {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (i : ℕ) :
    (b k i:ℝ) < r k i ∧ r k i < (b k i:ℝ)+1 :=
  ⟨lt_of_le_of_ne (Int.floor_le _) ((orbit hk hs i).1.ne_int _).symm, Int.lt_floor_add_one _⟩

lemma recurrence {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (i : ℕ) :
    r k i = (b k i:ℝ) + b k i / r k (i+1) := by
  have p : (0:ℝ) < b k i := by exact_mod_cast digit_pos hk hs i
  change r k i = (b k i:ℝ) + b k i / ((b k i:ℝ) / (r k i - b k i))
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ p.ne']
  ring

lemma overshoot {q : ℕ} {P : ℤ × ℤ × ℤ} {x : ℝ} (ok : good P x)
    (high : (q:ℝ)+1 ≤ x) : stopped q P := by
  obtain ⟨_,_,ap,cn,root,_⟩ := ok
  have a : (0:ℝ) < P.1 := by exact_mod_cast ap
  have aux : 0 < (P.1:ℝ)*x+P.2.1 := by
    apply pos_of_mul_pos_left _ (show 0 ≤ x by linarith)
    nlinarith only [root,show (P.2.2:ℝ)<0 by exact_mod_cast cn]
  have sign := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr high)
    (add_pos aux (mul_pos a (show (0:ℝ)<q+1 by positivity))).le
  unfold stopped
  rw [← Int.cast_nonpos (R:=ℝ)]
  push_cast
  linear_combination sign + root

lemma freeze {q : ℕ} {T : State} (h : stopped q T.1) : step q T = T := by
  unfold step
  exact if_pos h

lemma invariant {k : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (q i : ℕ) :
    good (scan k q i).1 (r k i) ∨
      (0 < (scan k q i).1.1 ∧ stopped q (scan k q i).1) := by
  induction i with
  | zero =>
    left
    change good (1,0,-(k:ℤ)) (r k 0)
    have sq : r k 0 ^ 2 = (k:ℝ) := Real.sq_sqrt (by positivity)
    refine ⟨4*(k:ℤ),by omega,by simp,?_,?_,?_⟩
    · dsimp; omega
    · simp [sq]
    · dsimp; nlinarith
  | succ i ih =>
    change good (step q (scan k q i)).1 (r k (i+1)) ∨
      (0 < (step q (scan k q i)).1.1 ∧ stopped q (step q (scan k q i)).1)
    rcases ih with ok | frozen
    · by_cases le : b k i ≤ (q:ℤ)
      · left
        exact (ZTime.scan_step (T:=scan k q i) (q:=q) ok (digit_pos hk hs i) le
          (bounds hk hs i) (zero_lt_one.trans_le (orbit hk hs (i+1)).2)
          (recurrence hk hs i)).1
      · have high : (q:ℝ)+1 ≤ b k i := by exact_mod_cast (show (q:ℤ)+1 ≤ b k i by omega)
        have h := overshoot ok (high.trans (bounds hk hs i).1.le)
        rw [freeze h]
        exact Or.inr ⟨(Classical.choose_spec ok).2.1,h⟩
    · rw [freeze frozen.2]
      exact Or.inr frozen

lemma hit {k q N : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (e₁ : (scan k q N).1.2.1+q*(scan k q N).1.1=0)
    (e₂ : (scan k q N).1.2.2+q*(scan k q N).1.1=0) :
    r k N ^ 2 = (q:ℝ)*(r k N+1) := by
  rcases invariant hk hs q N with ok | ⟨ap,bad⟩
  · obtain ⟨_,_,ap,_,root,_⟩ := ok
    have a : (0:ℝ) < (scan k q N).1.1 := by exact_mod_cast ap
    apply mul_left_cancel₀ a.ne'
    have u := congrArg (Int.cast (R:=ℝ)) e₁
    have v := congrArg (Int.cast (R:=ℝ)) e₂
    push_cast at u v
    linear_combination root - r k N * u - v
  · unfold stopped at bad
    exfalso
    apply ap.not_ge
    linear_combination bad - ((q:ℤ)+1)*e₁ - e₂

lemma constant_tail {k q n : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (hq : 0 < q)
    (eqn : r k n ^ 2 = (q:ℝ)*(r k n+1)) : ∀ i ≥ n, b k i = (q:ℤ) := by
  obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs n).2 (by exact_mod_cast hq : (0:ℝ)<q) eqn
  have d : b k n = q := Int.floor_eq_iff.mpr (by push_cast; exact ⟨lo.le,hi⟩)
  intro i hi
  have same : r k i = r k n := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i _ ih =>
      have db : b k i = q := by unfold b; rw [ih]; exact d
      change (b k i:ℝ)/(r k i-b k i) = _
      rw [db,ih,Int.cast_natCast]
      apply (div_eq_iff (sub_ne_zero.mpr lo.ne')).mpr
      nlinarith only [eqn]
  unfold b
  rw [same]
  exact d

-- An initial repeated digit forces the radicand to be one below a square.
lemma first_gap {k m n : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (mp : 0 < m)
    (ku : k < (m+1)^2) (d : b k 0 = (m:ℤ)) (dn : b k n < b k (n+1)) (hn : 2 ≤ n) :
    b k 0 < b k 1 := by
  apply lt_of_le_of_ne (digit_mono hk hs (by decide : 0 ≤ 1))
  intro same
  have d₁ := same.symm.trans d
  have win := (SykoraSplitAux.digit_window hk hs (by omega : 1 < m+1)
    (by simp [d])).2
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,d₁] at win
  have rad : k = m^2+2*m := by
    have h : (k:ℤ) ≤ (m:ℤ)^2+2*m := by
      exact_mod_cast (show k ≤ m^2+2*m by nlinarith only [ku])
    have e : (k:ℤ) = (m:ℤ)^2+2*m := by
      by_contra ne
      have le : (k:ℤ) ≤ (m:ℤ)^2+2*m-1 := by omega
      nlinarith only [win, mul_le_mul_of_nonneg_right le (sq_nonneg ((m:ℤ)+1))]
    exact_mod_cast e
  have sq : r k 0 ^ 2 = (m:ℝ)^2+2*m := by
    rw [show r k 0 ^ 2 = (k:ℝ) from Real.sq_sqrt (by positivity), rad]
    push_cast
    rfl
  have step0 : r k 1 * (r k 0 - m) = (m:ℝ) := by
    have h := (orbit hk hs 0).1.ne_int (b k 0)
    change (b k 0:ℝ)/(r k 0-b k 0)*(r k 0-m) = _
    rw [d, Int.cast_natCast] at h ⊢
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have r₁ : 2*r k 1 = r k 0 + m := by
    have h := (orbit hk hs 0).1.ne_int (b k 0)
    rw [d, Int.cast_natCast] at h
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    linear_combination 2*step0 - sq
  have r₂ : r k 2 = r k 0 + m := by
    change (b k 1:ℝ)/(r k 1-b k 1) = _
    apply (div_eq_iff (sub_ne_zero.mpr ((orbit hk hs 1).1.ne_int (b k 1)))).mpr
    rw [d₁,Int.cast_natCast]
    linear_combination -((r k 0 + m)/2)*r₁ - sq/2
  have eqn : r k 2 ^ 2 = ((2*m:ℕ):ℝ)*(r k 2+1) := by
    rw [r₂]
    push_cast
    linear_combination sq
  have tail := constant_tail hk hs (by omega : 0 < 2*m) eqn
  exact dn.ne ((tail n hn).trans (tail (n+1) (by omega)).symm)

lemma last_gap {k q : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (hq : 0 < q) (i : ℕ)
    (prev : r k (i+2) ^ 2 ≠ (q:ℝ)*(r k (i+2)+1))
    (eqn : r k (i+3) ^ 2 = (q:ℝ)*(r k (i+3)+1)) :
    b k (i+1) < b k (i+2) ∧ b k (i+2) < (q:ℤ) := by
  let y (a : ℕ) (n : ℕ) : ℝ := Nat.rec (motive := fun _ => ℝ) (r a 0)
    (fun l z => (b a l : ℝ) / (b a l + z)) n
  have ys (a n : ℕ) : y a (n+1) = (b a n:ℝ)/(b a n+y a n) := rfl
  obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2 (by exact_mod_cast hq : (0:ℝ)<q) eqn
  obtain ⟨lt,eq⟩ := predecessor y (fun _ => rfl) ys hk hs prev eqn lo hi
  have zp := y_pos y (fun _ => rfl) ys hk hs (i+1)
  have zu := y_lt_one y (fun _ => rfl) ys hk hs i
  have ap : (0:ℝ) < b k (i+1) := by exact_mod_cast digit_pos hk hs _
  have tp : (0:ℝ) < b k (i+2) := by exact_mod_cast digit_pos hk hs _
  have diff : (b k (i+2):ℝ)+1 ≤ q := by
    exact_mod_cast (show b k (i+2)+1 ≤ (q:ℤ) by omega)
  rw [ys k (i+1),← mul_div_assoc] at eq
  have rel := (eq_div_iff (by positivity : (b k (i+1):ℝ)+y k (i+1) ≠ 0)).mp eq
  refine ⟨?_,lt⟩
  have gap : (b k (i+1):ℝ) < b k (i+2) := by
    nlinarith only [rel,mul_lt_mul_of_pos_left zu tp,mul_lt_mul_of_pos_left (diff.trans_lt lo) ap]
  exact_mod_cast gap

lemma endpoints (u : ℕ → ℤ) (mono : Monotone u) (S : ℕ → Finset ℤ) (empty : S 0 = ∅)
    (tog : ∀ i, S (i+1) = if u i ∈ S i then (S i).erase (u i) else insert (u i) (S i))
    (i : ℕ) (first : u 0 < u 1) (last : u (i+1) < u (i+2)) : (S (i+3)).card ≠ 1 := by
  have start (j : ℕ) : u 0 ∈ S (j+1) := by
    induction j with
    | zero => simp [tog,empty]
    | succ j ih =>
      have ne := (first.trans_le (mono (show 1 ≤ j+1 by omega))).ne
      rw [tog (j+1)]
      split
      · exact Finset.mem_erase.mpr ⟨ne,ih⟩
      · exact Finset.mem_insert_of_mem ih
  have fresh : u (i+2) ∉ S (i+2) := by
    intro h
    obtain ⟨j,hj,e⟩ := SPPairs.occurred u S empty tog _ _ h
    exact ((mono (show j ≤ i+1 by omega)).trans_lt last).ne e
  rw [tog (i+2),if_neg fresh,Finset.card_insert_of_notMem fresh]
  have h : 0 < (S (i+2)).card := Finset.card_pos.mpr ⟨_,start (i+1)⟩
  omega

lemma not_singleton {k q m N : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (hq : 0 < q)
    (mp : 0 < m) (ku : k < (m+1)^2) (d : b k 0 = (m:ℤ))
    (noM : ¬ ∃ M : ℕ, k*q=M^2*(q+4)) (eqn : r k N ^ 2 = (q:ℝ)*(r k N+1)) :
    (scan k q N).2.card ≠ 1 := by
  classical
  have existsHit : ∃ n : ℕ, r k n ^ 2 = (q:ℝ)*(r k n+1) := ⟨N,eqn⟩
  let n := Nat.find existsHit
  have len : n ≤ N := Nat.find_min' existsHit eqn
  have fixed : r k n ^ 2 = (q:ℝ)*(r k n+1) := Nat.find_spec existsHit
  have tail := constant_tail hk hs hq fixed
  have hn : 5 ≤ n := by
    by_contra! small
    exact noM (SykoraSplitAux.early_tail hk hs fun j hj => tail j (by omega))
  obtain ⟨i,e⟩ : ∃ i, n = i+3 := ⟨n-3,by omega⟩
  have prev := Nat.find_min existsHit (show i+2 < Nat.find existsHit by change i+2 < n; omega)
  rw [e] at fixed len tail
  obtain ⟨last,lt⟩ := last_gap hk hs hq i prev fixed
  have dn : b k (i+2) < b k (i+3) := lt.trans_eq (tail _ le_rfl).symm
  have first := first_gap hk hs mp ku d dn (by omega)
  obtain ⟨S,empty,tog⟩ := OMA.R_oeis_a233592_R3_H2_R1_H2_R1.sequence (b k)
  have digs (j : ℕ) (hj : j < i+3) : 0 < b k j ∧ b k j < (q:ℤ) :=
    ⟨digit_pos hk hs j,(digit_mono hk hs (show j ≤ i+2 by omega)).trans_lt lt⟩
  obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2 (by exact_mod_cast hq : (0:ℝ)<q) fixed
  have sq : r k 0 ^ 2 = (k:ℝ) := Real.sq_sqrt (by positivity)
  have same : (scan k q N).2 = S (i+3) :=
    (ZTime.reaches (r k) (b k) S empty tog hk hq digs (fun j _ => bounds hk hs j)
      (fun j _ => recurrence hk hs j) sq ⟨lo,hi⟩ fixed len).2.2
  rw [same]
  exact endpoints (b k) (digit_mono hk hs) S empty tog i first last

end A233592OddSingleton

open A233592OddSingleton

theorem OMA.solution : OMA.R_oeis_a233592_R3_H2_R1_H2_R1.H1 := by
  intro q c j D m s hq _jp cp _ns fac nq _nq' gap su rel _avoid _test k mp kl ku N T e₁ e₂ card
  have hk : 1 ≤ k := by omega
  have hs : ¬ IsSquare k := by
    rintro ⟨a,ha⟩
    rcases le_or_gt a m with h | h
    · nlinarith only [ha,kl,Nat.pow_le_pow_left h 2]
    · nlinarith only [ha,ku,Nat.pow_le_pow_left (show m+1 ≤ a from h) 2]
  have rad : c^2*k=j^2*(q*(q+4)) := by rw [fac]; unfold k; ring
  have noM := SykoraSplit.excludes_ratio (by omega : 0 < c) cp rad nq
  have d := (SykoraSplit.initial_digit (by omega : 2*j < s) su rel rad).2.2
  have eqn := hit (N:=N) (q:=q) hk hs e₁ e₂
  exact (not_singleton hk hs (by omega : 0 < q) mp ku d noM eqn card).elim
