import OMAStatements.S_oeis_a229449

namespace OMA.S_oeis_a229449

open PowerSeries Finset

lemma lexLE_cons {m q : ℕ} (a b : Fin q) (u v : Fin m → Fin q) :
    lexLE (Fin.cons a u : Fin (m + 1) → Fin q) (Fin.cons b v) ↔ a < b ∨ (a = b ∧ lexLE u v) := by
  unfold lexLE
  rw [Fin.cons_inj, Fin.exists_fin_succ]
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.not_lt_zero, Fin.succ_pos, Fin.succ_lt_succ_iff, false_implies,
    true_implies, implies_true, true_and, exists_and_left, and_assoc]
  tauto

/-! ## The status of a pair of columns -/

-- A true flag means that all earlier entries of this pair agreed.
abbrev R := Fin 6 → Fin 3
abbrev M := Fin 5 → Bool
abbrev PT {m : ℕ} (t : Bool) (u v : Fin m → Fin 3) : Prop := t = true → lexLE u v

/-- The entries (x, y) of the next row in the two columns are allowed after the status t. -/
abbrev okT (t : Bool) (x y : Fin 3) : Prop := t = true → x ≤ y

/-- The status after the entries (x, y). -/
def stpT (t : Bool) (x y : Fin 3) : Bool := if x = y then t else false

lemma PT_cons {m : ℕ} (t : Bool) (x y : Fin 3) (u v : Fin m → Fin 3) :
    PT t (Fin.cons x u : Fin (m + 1) → Fin 3) (Fin.cons y v) ↔ okT t x y ∧ PT (stpT t x y) u v := by
  cases t <;> by_cases h : x = y <;> simp [PT,okT,stpT,lexLE_cons,h]
  omega

lemma PT_nil (t : Bool) (u v : Fin 0 → Fin 3) : PT t u v := by
  exact fun _ => Or.inl (funext fun i => i.elim0)

/-! ## The arrays the proof counts -/

/-- The condition inside a row. -/
def hrow (r : R) : Prop :=
  ∀ j : Fin 5, ¬ ((r j.succ : ℤ) - r j.castSucc ≡ -1 [ZMOD 3])

instance (r : R) : Decidable (hrow r) := by unfold hrow; infer_instance

/-- The conditions between a row r and the row s below it. -/
def vcond (r s : R) : Prop :=
  (∀ j : Fin 6, ¬ ((s j : ℤ) - r j ≡ 1 [ZMOD 3])) ∧ lexLE r s

instance (r s : R) : Decidable (vcond r s) := by unfold vcond; infer_instance

/-- Column j of the array f. -/
def col {m : ℕ} (f : Fin m → R) (j : Fin 6) : Fin m → Fin 3 := fun i => f i j

/-- Consecutive rows satisfy the conditions between rows. -/
abbrev chain {m : ℕ} (y : Fin m → R) : Prop :=
  ∀ i i' : Fin m, i.val + 1 = i'.val → vcond (y i) (y i')

/-- The arrays counted by the proof. -/
def core {m : ℕ} (y : Fin m → R) : Prop :=
  (∀ i, hrow (y i)) ∧ chain y ∧ ∀ j : Fin 5, PT true (col y j.castSucc) (col y j.succ)

/-- The rows f continue the row r validly, when the column pairs have statuses τ after r. -/
def Cont {m : ℕ} (τ : M) (r : R) (f : Fin m → R) : Prop :=
  chain (Fin.cons r f : Fin (m + 1) → R) ∧
    (∀ i, hrow (f i)) ∧ ∀ j : Fin 5, PT (τ j) (col f j.castSucc) (col f j.succ)

/-- The next row s is allowed by the statuses τ. -/
def okR (τ : M) (s : R) : Prop :=
  ∀ j : Fin 5, okT (τ j) (s j.castSucc) (s j.succ)

instance (τ : M) (r : R) : Decidable (okR τ r) := by unfold okR; infer_instance

/-- The statuses after the row s. -/
def stpR (τ : M) (s : R) : M :=
  fun j => stpT (τ j) (s j.castSucc) (s j.succ)

lemma col_cons {m : ℕ} (s : R) (g : Fin m → R) (j : Fin 6) :
    col (Fin.cons s g : Fin (m + 1) → R) j = Fin.cons (s j) (col g j) := by
  funext i
  induction i using Fin.cases <;> rfl

lemma chain_cons2 {m : ℕ} (r s : R) (g : Fin m → R) :
    chain (Fin.cons r (Fin.cons s g) : Fin (m + 2) → R) ↔
      vcond r s ∧ chain (Fin.cons s g : Fin (m + 1) → R) := by
  unfold chain
  rw [Fin.forall_fin_succ]
  simp only [Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,
    Nat.succ_ne_zero,Nat.succ.injEq,zero_add,false_implies,true_implies,true_and]
  grind

lemma all_hrow_cons {m : ℕ} (s : R) (g : Fin m → R) :
    (∀ i, hrow ((Fin.cons s g : Fin (m + 1) → R) i)) ↔ hrow s ∧ ∀ i, hrow (g i) := by
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma Cont_cons {m : ℕ} (τ : M) (r s : R) (g : Fin m → R) :
    Cont τ r (Fin.cons s g) ↔ (hrow s ∧ vcond r s) ∧ okR τ s ∧ Cont (stpR τ s) s g := by
  unfold Cont okR stpR
  rw [chain_cons2, all_hrow_cons]
  simp only [col_cons, PT_cons]
  simp only [forall_and]
  tauto

lemma Cont_nil (τ : M) (r : R) (f : Fin 0 → R) :
    Cont τ r f := by
  refine ⟨fun i i' h => ?_, fun i => i.elim0, fun j => PT_nil _ _ _⟩
  have := i'.isLt
  have := i.isLt
  omega

lemma core_cons {m : ℕ} (s : R) (g : Fin m → R) :
    core (Fin.cons s g : Fin (m + 1) → R) ↔
      (hrow s ∧ okR (fun _ => true) s) ∧ Cont (stpR (fun _ => true) s) s g := by
  unfold core Cont okR stpR
  rw [all_hrow_cons]
  simp only [col_cons, PT_cons]
  simp only [forall_and]
  tauto

/-! ## Counting by the first row -/

lemma card_by_head {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (Q : (Fin (m + 1) → α) → Prop) [DecidablePred Q] :
    (univ.filter Q).card = ∑ v : α, (univ.filter (fun h : Fin m → α => Q (Fin.cons v h))).card := by
  have e := natCast_card_filter (R := ℕ) Q univ
  rw [Nat.cast_id,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => α)),
    Fintype.sum_prod_type] at e
  refine e.trans (sum_congr rfl fun v _ => ?_)
  exact (sum_boole (R := ℕ) (fun h => Q (Fin.cons v h)) univ).trans (Nat.cast_id _)

open Classical

/-- F(m, τ, r): the number of ways to continue the row r by m more rows, statuses τ after r. -/
noncomputable def F (m : ℕ) (τ : M) (r : R) : ℕ :=
  (univ.filter (fun f : Fin m → R => Cont τ r f)).card

lemma F_succ (m : ℕ) (τ : M) (r : R) :
    F (m + 1) τ r = ∑ s : R,
      if (hrow s ∧ vcond r s) ∧ okR τ s then F m (stpR τ s) s else 0 := by
  unfold F
  rw [card_by_head]
  refine sum_congr rfl fun s _ => ?_
  simp only [Cont_cons,← and_assoc]
  split_ifs with h <;> simp [h]

lemma F_zero (τ : M) (r : R) : F 0 τ r = 1 := by
  simp [F, Cont_nil]

lemma good_iff_core {n : ℕ} (x : Fin 6 → Fin n → Fin 3) :
    good x ↔ core (fun j i => x i j) := by
  unfold good core chain hrow vcond col
  simp only [PT,true_implies]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun j i => h2 i.castSucc i.succ j (by simp), fun j j' hj => ⟨fun i => h1 i j j' hj, h4 j j' hj⟩,
      fun i => h3 i.castSucc i.succ (by simp)⟩
  · rintro ⟨h1, h2, h4⟩
    refine ⟨fun i j j' hj => (h2 j j' hj).1 i, fun i i' j hi => ?_, fun i i' hi => ?_,
      fun j j' hj => (h2 j j' hj).2⟩
    · have hj3 : i.val < 5 := by have := i'.isLt; omega
      have e1 : i = (⟨i.val, hj3⟩ : Fin 5).castSucc := Fin.ext rfl
      have e2 : i' = (⟨i.val, hj3⟩ : Fin 5).succ := Fin.ext (by simp; omega)
      rw [e1, e2]
      exact h1 j _
    · have hj3 : i.val < 5 := by have := i'.isLt; omega
      have e1 : i = (⟨i.val, hj3⟩ : Fin 5).castSucc := Fin.ext rfl
      have e2 : i' = (⟨i.val, hj3⟩ : Fin 5).succ := Fin.ext (by simp; omega)
      rw [e1, e2]
      exact h4 _

lemma a_eq (n : ℕ) : a n = (univ.filter (fun y : Fin n → R => core y)).card := by
  unfold a
  apply Finset.card_bij (fun x _ => (fun j i => x i j : Fin n → R))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (good_iff_core x).1 hx
  · intro x₁ _ x₂ _ e
    funext i j
    exact congrFun (congrFun e j) i
  · intro y hy
    refine ⟨fun i j => y j i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (good_iff_core _).2 hy

lemma a_succ (m : ℕ) : a (m + 1) = ∑ s : R,
    if hrow s ∧ okR (fun _ => true) s then F m (stpR (fun _ => true) s) s else 0 := by
  rw [a_eq,card_by_head]
  refine sum_congr rfl fun s _ => ?_
  simp only [core_cons]
  split_ifs with h <;> simp [F,h]

-- Count strictly increasing steps separately from repeated rows.
def rows (r : R) := (univ.filter hrow).filter fun s => vcond r s ∧ s ≠ r

def paths (f : M → R → ℕ) : ℕ → M → R → ℕ
  | 0, t, r => f t r
  | i+1, t, r => ∑ s ∈ rows r, if okR t s then paths f i (stpR t s) s else 0

def tot (f : M → R → ℕ) (i : ℕ) := ∑ s ∈ univ.filter hrow,
  if okR (fun _ => true) s then paths f i (stpR (fun _ => true) s) s else 0

lemma next_paths (n i : ℕ) (w : M) (r : R) (hr : hrow r) :
    paths (F (n+1)) i (stpR w r) r =
    paths (F n) i (stpR w r) r + paths (F n) (i+1) (stpR w r) r := by
  induction i generalizing w r with
  | zero =>
    have hv : vcond r r := ⟨fun j => by rw [sub_self]; decide, Or.inl rfl⟩
    have ho : okR (stpR w r) r := by
      intro j
      simp only [okT,stpR,stpT]
      split <;> simp_all
    have he : stpR (stpR w r) r = stpR w r := by
      ext j
      unfold stpR stpT; split <;> simp_all
    simp only [paths,F_succ,rows,sum_filter]
    rw [← sum_ite_eq' univ r (fun _ => F n (stpR w r) r) |>.trans (if_pos (mem_univ r)),
      ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : s = r
    · subst s; simp [hr,hv,ho,he]
    · split_ifs <;> simp_all
  | succ i ih =>
    simp only [paths,← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    split
    · exact ih _ s (mem_filter.mp (mem_filter.mp hs).1).2
    · simp

lemma zero_paths (n i : ℕ) (w : M) (r : R) (h : paths (F 0) i w r = 0) :
    paths (F n) i w r = 0 := by
  induction i generalizing w r with
  | zero => simp [paths,F_zero] at h
  | succ i ih =>
    rw [paths,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h ⊢
    intro s hs
    specialize h s hs
    split_ifs at h ⊢
    · exact ih _ _ h
    · rfl

def dif : ℕ → ℕ → ℤ
  | 0, n => a (n+1)
  | i+1, n => dif i (n+1) - dif i n

lemma dt (i n : ℕ) : dif i n = tot (F n) i := by
  induction i generalizing n with
  | zero =>
    rw [dif,a_succ]
    simp only [tot,sum_filter,paths,ite_and]
  | succ i ih =>
    have h : tot (F (n+1)) i = tot (F n) i + tot (F n) (i+1) := by
      unfold tot
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      split
      · exact next_paths n i _ s (mem_filter.mp hs).2
      · simp
    rw [dif,ih,ih,h,Nat.cast_add]
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma first : tot (F 0) 0 = 23 ∧
    tot (F 0) 1 = 61 ∧
    tot (F 0) 2 = 148 ∧
    tot (F 0) 3 = 265 ∧
    tot (F 0) 4 = 331 ∧
    tot (F 0) 5 = 261 ∧
    tot (F 0) 6 = 96 ∧
    tot (F 0) 7 = 0 := by
  rw [show F 0 = fun _ _ => 1 from funext fun t => funext (F_zero t)]
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma a_rel (n : ℕ) : a (n + 8) + 21 * a (n + 6) + 35 * a (n + 4) + 7 * a (n + 2) =
    7 * a (n + 7) + 35 * a (n + 5) + 21 * a (n + 3) + a (n + 1) := by
  have z : tot (F n) 7 = 0 := by
    have h := first.2.2.2.2.2.2.2
    unfold tot at h ⊢
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h ⊢
    intro s hs
    specialize h s hs
    split_ifs at h ⊢
    · exact zero_paths _ _ _ _ h
    · rfl
  have h := dt 7 n
  rw [z] at h
  simp only [dif,Nat.add_assoc,Nat.reduceAdd] at h
  omega

set_option maxHeartbeats 2000000 in
lemma vals : a 1 = 23 ∧ a 2 = 84 ∧ a 3 = 293 ∧ a 4 = 915 ∧ a 5 = 2546 ∧ a 6 = 6374 ∧ a 7 = 14536 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := first
  have v0 := (dt 0 0).trans (congrArg (Nat.cast : ℕ → ℤ) h0)
  have v1 := (dt 1 0).trans (congrArg (Nat.cast : ℕ → ℤ) h1)
  have v2 := (dt 2 0).trans (congrArg (Nat.cast : ℕ → ℤ) h2)
  have v3 := (dt 3 0).trans (congrArg (Nat.cast : ℕ → ℤ) h3)
  have v4 := (dt 4 0).trans (congrArg (Nat.cast : ℕ → ℤ) h4)
  have v5 := (dt 5 0).trans (congrArg (Nat.cast : ℕ → ℤ) h5)
  have v6 := (dt 6 0).trans (congrArg (Nat.cast : ℕ → ℤ) h6)
  simp only [dif,Nat.reduceAdd] at v0 v1 v2 v3 v4 v5 v6
  omega

end OMA.S_oeis_a229449

open PowerSeries OMA.S_oeis_a229449 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229449.main := by
  obtain ⟨a_v1,a_v2,a_v3,a_v4,a_v5,a_v6,a_v7⟩ := vals
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_v1,a_v2,a_v3,a_v4,a_v5,a_v6,a_v7] <;> try norm_num
    have h := a_rel m
    qify at h
    linear_combination h
  · rintro (_|_|_|_|_|_|_|_|m) hn <;> try omega
    have h := a_rel m
    zify at h
    simp [Nat.add_assoc]
    linear_combination h
