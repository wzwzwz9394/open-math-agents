import OMAStatements.S_oeis_a201348

namespace OMA.S_oeis_a201348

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

/-- z: the two columns have not differed yet; d: they have, in the right order. -/
inductive T2
  | z
  | d
  deriving DecidableEq

instance : Fintype T2 := ⟨{.z, .d}, fun t => by cases t <;> simp⟩

def PT {m : ℕ} : T2 → (Fin m → Fin 2) → (Fin m → Fin 2) → Prop
  | .z, u, v => lexLE u v
  | .d, _, _ => True

instance {m : ℕ} (t : T2) (u v : Fin m → Fin 2) : Decidable (PT t u v) := by
  cases t <;> unfold PT <;> infer_instance

def okT (t : T2) (x y : Fin 2) : Prop := t = .z → x ≤ y

instance (t : T2) (x y : Fin 2) : Decidable (okT t x y) := by
  unfold okT; infer_instance

def stpT (t : T2) (x y : Fin 2) : T2 := if x = y then t else .d

lemma PT_cons {m : ℕ} (t : T2) (x y : Fin 2) (u v : Fin m → Fin 2) :
    PT t (Fin.cons x u : Fin (m + 1) → Fin 2) (Fin.cons y v) ↔ okT t x y ∧ PT (stpT t x y) u v := by
  by_cases hxy : x = y
  · subst hxy
    rw [show stpT t x x = t from if_pos rfl]
    cases t <;> simp [PT, okT, lexLE_cons]
  · rw [show stpT t x y = .d from if_neg hxy]
    cases t
    · simp only [PT, okT, lexLE_cons, hxy, false_and, or_false, true_implies, and_true]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hxy⟩
    · simp [PT, okT]

lemma PT_nil (t : T2) (u v : Fin 0 → Fin 2) : PT t u v := by
  cases t
  · exact Or.inl (funext fun i => i.elim0)
  · trivial

abbrev R := Fin 3 → Fin 2
abbrev M := Fin 2 → T2
abbrev B := Fin 3 → Bool

/-! ## Neighbors -/

/-- The element in column j of the row r has an equal horizontal neighbor. -/
def hnb (r : R) (j : Fin 3) : Prop := ∃ j' : Fin 3, adj j j' ∧ r j' = r j

/-- The element in row i, column j of y has an equal vertical neighbor. -/
def vnb {m : ℕ} (y : Fin m → R) (i : Fin m) (j : Fin 3) : Prop :=
  ∃ i' : Fin m, adj i i' ∧ y i' j = y i j

instance (r : R) (j : Fin 3) : Decidable (hnb r j) := by unfold hnb; infer_instance

instance {m : ℕ} (y : Fin m → R) (i : Fin m) (j : Fin 3) : Decidable (vnb y i j) := by
  unfold vnb; infer_instance

lemma vnb_cons_zero {m : ℕ} (s : R) (g : Fin m → R) (j : Fin 3) :
    vnb (Fin.cons s g : Fin (m + 1) → R) 0 j ↔ ∃ h : 0 < m, g ⟨0, h⟩ j = s j := by
  cases m <;> simp [vnb,adj,Fin.exists_fin_succ]

lemma vnb_cons_one {m : ℕ} (r s : R) (g : Fin m → R) (j : Fin 3) :
    vnb (Fin.cons r (Fin.cons s g) : Fin (m + 2) → R) (Fin.succ 0) j ↔
      r j = s j ∨ ∃ h : 0 < m, g ⟨0, h⟩ j = s j := by
  rw [← vnb_cons_zero]
  unfold vnb
  rw [Fin.exists_fin_succ]
  simp [adj,eq_comm]

lemma vnb_cons_ss {m : ℕ} (r : R) (y : Fin (m + 1) → R) (i : Fin m)
    (j : Fin 3) :
    vnb (Fin.cons r y : Fin (m + 2) → R) i.succ.succ j ↔ vnb y i.succ j := by
  unfold vnb
  rw [Fin.exists_fin_succ]
  simp [adj]

/-! ## The arrays the proof counts -/

/-- Consecutive rows are lexicographically nondecreasing. -/
def chain {m : ℕ} (y : Fin m → R) : Prop :=
  ∀ i i' : Fin m, i.val + 1 = i'.val → lexLE (y i) (y i')

instance {m : ℕ} : DecidablePred (@chain m) := fun y => by unfold chain; infer_instance

def col {m : ℕ} (f : Fin m → R) (j : Fin 3) : Fin m → Fin 2 := fun i => f i j

/-- Every element has an equal horizontal or vertical neighbor. -/
def nbr {m : ℕ} (y : Fin m → R) : Prop := ∀ i j, hnb (y i) j ∨ vnb y i j

def core {m : ℕ} (y : Fin m → R) : Prop :=
  chain y ∧ (∀ j : Fin 2, PT .z (col y j.castSucc) (col y j.succ)) ∧ nbr y

instance {m : ℕ} : DecidablePred (@core m) := fun y => by
  unfold core nbr; infer_instance

/-- The neighbor condition for the rows f below the row r, whose elements have an equal neighbor
in their row or above exactly where the flag fl is true. -/
def NBc {m : ℕ} (fl : B) (r : R) (f : Fin m → R) : Prop :=
  (∀ j, fl j = false → ∃ h : 0 < m, f ⟨0, h⟩ j = r j) ∧
    ∀ i : Fin m, ∀ j, hnb (f i) j ∨ vnb (Fin.cons r f : Fin (m + 1) → R) i.succ j

def Cont {m : ℕ} (τ : M) (fl : B) (r : R)
    (f : Fin m → R) : Prop :=
  chain (Fin.cons r f : Fin (m + 1) → R) ∧
    (∀ j : Fin 2, PT (τ j) (col f j.castSucc) (col f j.succ)) ∧ NBc fl r f

instance {m : ℕ} (τ : M) (fl : B) (r : R) :
    DecidablePred (@Cont m τ fl r) := fun f => by unfold Cont NBc; infer_instance

def okR (τ : M) (s : R) : Prop :=
  ∀ j : Fin 2, okT (τ j) (s j.castSucc) (s j.succ)

/-- Elements of r without a neighbor yet keep their value in the next row s. -/
def okF (fl : B) (r s : R) : Prop := ∀ j, fl j = true ∨ s j = r j

instance (τ : M) : DecidablePred (okR τ) := fun s => by unfold okR; infer_instance

instance (fl : B) (r : R) : DecidablePred (okF fl r) := fun s => by
  unfold okF; infer_instance

def stpR (τ : M) (s : R) : M :=
  fun j => stpT (τ j) (s j.castSucc) (s j.succ)

/-- The flags of the next row s below r. -/
def flR (r s : R) : B := fun j => decide (hnb s j ∨ r j = s j)

def flH (s : R) : B := fun j => decide (hnb s j)

lemma col_cons {m : ℕ} (s : R) (g : Fin m → R) (j : Fin 3) :
    col (Fin.cons s g : Fin (m + 1) → R) j = Fin.cons (s j) (col g j) := by
  funext i
  induction i using Fin.cases <;> rfl

lemma chain_cons2 {m : ℕ} (r s : R) (g : Fin m → R) :
    chain (Fin.cons r (Fin.cons s g) : Fin (m + 2) → R) ↔
      lexLE r s ∧ chain (Fin.cons s g : Fin (m + 1) → R) := by
  unfold chain
  rw [Fin.forall_fin_succ]
  simp only [Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,
    Nat.succ_ne_zero,Nat.succ.injEq,zero_add,false_implies,true_implies,true_and]
  grind

lemma chain_one (f : Fin 1 → R) : chain f := by
  intro i j hij
  have := j.isLt
  have := i.isLt
  omega

lemma NBc_cons {m : ℕ} (fl : B) (r s : R) (g : Fin m → R) :
    NBc fl r (Fin.cons s g) ↔ okF fl r s ∧ NBc (flR r s) s g := by
  unfold NBc okF flR
  conv_lhs =>
    rhs
    rw [Fin.forall_fin_succ]
  simp only [vnb_cons_one,vnb_cons_ss]
  simp
  grind

lemma NBc_nil (fl : B) (r : R) (f : Fin 0 → R) :
    NBc fl r f ↔ ∀ j, fl j = true := by
  simp [NBc]

lemma Cont_cons {m : ℕ} (τ : M) (fl : B) (r s : R)
    (g : Fin m → R) :
    Cont τ fl r (Fin.cons s g) ↔ lexLE r s ∧ (okR τ s ∧ okF fl r s) ∧
      Cont (stpR τ s) (flR r s) s g := by
  unfold Cont okR stpR
  rw [chain_cons2, NBc_cons]
  simp only [col_cons, PT_cons]
  simp only [forall_and]
  tauto

lemma Cont_nil (τ : M) (fl : B) (r : R)
    (f : Fin 0 → R) : Cont τ fl r f ↔ ∀ j, fl j = true := by
  unfold Cont
  rw [NBc_nil]
  exact ⟨fun h => h.2.2, fun h => ⟨chain_one _, fun j => PT_nil _ _ _, h⟩⟩

lemma nbr_cons {m : ℕ} (s : R) (g : Fin m → R) :
    nbr (Fin.cons s g : Fin (m + 1) → R) ↔ NBc (flH s) s g := by
  unfold nbr NBc flH
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, vnb_cons_zero, decide_eq_false_iff_not]
  grind

lemma core_cons {m : ℕ} (s : R) (g : Fin m → R) :
    core (Fin.cons s g : Fin (m + 1) → R) ↔
      okR (fun _ => .z) s ∧ Cont (stpR (fun _ => .z) s) (flH s) s g := by
  unfold core Cont okR stpR
  rw [nbr_cons]
  simp only [col_cons, PT_cons]
  simp only [forall_and]
  tauto

lemma good_iff_core {n : ℕ} (x : Fin n → R) : good x ↔ core x := by
  unfold good core chain nbr hnb vnb col
  refine and_congr Iff.rfl (and_congr ⟨fun h j => h j.castSucc j.succ (by simp), fun h j j' hj => ?_⟩ ?_)
  · have hj3 : j.val < 2 := by have := j'.isLt; omega
    have e1 : j = (⟨j.val, hj3⟩ : Fin 2).castSucc := Fin.ext rfl
    have e2 : j' = (⟨j.val, hj3⟩ : Fin 2).succ := Fin.ext (by simp; omega)
    rw [e1, e2]
    exact h _
  · refine forall_congr' (fun i => forall_congr' (fun j => ?_))
    constructor
    · rintro ⟨i', j', (⟨rfl, h⟩ | ⟨h, rfl⟩), he⟩
      · exact Or.inl ⟨j', h, he⟩
      · exact Or.inr ⟨i', h, he⟩
    · rintro (⟨j', h, he⟩ | ⟨i', h, he⟩)
      · exact ⟨i, j', Or.inl ⟨rfl, h⟩, he⟩
      · exact ⟨i', j, Or.inr ⟨h, rfl⟩, he⟩

/-! ## Counting by the first row -/

lemma card_by_head {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (Q : (Fin (m + 1) → α) → Prop) [DecidablePred Q] :
    (univ.filter Q).card = ∑ v : α, (univ.filter (fun h : Fin m → α => Q (Fin.cons v h))).card := by
  have e := natCast_card_filter (R := ℕ) Q univ
  rw [Nat.cast_id,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => α)),
    Fintype.sum_prod_type] at e
  refine e.trans (sum_congr rfl fun v _ => ?_)
  exact (sum_boole (R := ℕ) (fun h => Q (Fin.cons v h)) univ).trans (Nat.cast_id _)

def F (m : ℕ) (τ : M) (fl : B) (r : R) : ℕ :=
  (univ.filter (fun f : Fin m → R => Cont τ fl r f)).card

lemma F_succ (m : ℕ) (τ : M) (fl : B) (r : R) :
    F (m + 1) τ fl r = ∑ s : R,
      if lexLE r s ∧ (okR τ s ∧ okF fl r s) then F m (stpR τ s) (flR r s) s else 0 := by
  unfold F
  rw [card_by_head]
  refine sum_congr rfl fun s _ => ?_
  simp only [Cont_cons, ← and_assoc]
  split_ifs with h <;> simp [h]

lemma F_zero (τ : M) (fl : B) (r : R) :
    F 0 τ fl r = if ∀ j, fl j = true then 1 else 0 := by
  simp only [F,Cont_nil]
  by_cases h : ∀ j, fl j = true <;> simp [h]

lemma a_succ (m : ℕ) : a (m + 1) = ∑ s : R,
    if okR (fun _ => .z) s then F m (stpR (fun _ => .z) s) (flH s) s else 0 := by
  unfold a
  rw [card_by_head]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [good_iff_core, core_cons]
  split_ifs with h <;> simp [h,F]

def mk2 (t : T2) (f : T2 → ℕ) : ℕ :=
  match t with
  | .z => f .z
  | .d => f .d

lemma mk2_eq (t : T2) (f : T2 → ℕ) : mk2 t f = f t := by cases t <;> rfl

-- Only the order flags persist. Force the two flags before taking the next
-- step, so equal states share a computation in the kernel.
def V : ℕ → M → B → R → ℕ
  | 0,_,b,_ => if ∀ j, b j = true then 1 else 0
  | n+1,t,b,r => ∑ s ∈ univ.filter (fun s => lexLE r s ∧ okR t s ∧ okF b r s),
      mk2 (stpR t s 0) fun i => mk2 (stpR t s 1) fun j => V n ![i,j] (flR r s) s

lemma pair (u : M) : (![u 0,u 1] : M) = u := by ext i; fin_cases i <;> rfl

lemma eqV (n : ℕ) : ∀ t b r, F n t b r = V n t b r := by
  induction n with
  | zero => exact F_zero
  | succ n ih =>
    intro t b r
    rw [F_succ,V,sum_filter]
    simp only [ih,mk2_eq,pair]

lemma av (n : ℕ) : a (n+1) = ∑ s ∈ univ.filter (okR (fun _ => .z)),
    V n (stpR (fun _ => .z) s) (flH s) s := by
  simp only [a_succ,sum_filter,eqV]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
lemma vr (n : ℕ) : ∀ t b r, V (n+11) t b r + 28*V (n+9) t b r + 70*V (n+7) t b r + 28*V (n+5) t b r + V (n+3) t b r =
    8*V (n+10) t b r + 56*V (n+8) t b r + 56*V (n+6) t b r + 8*V (n+4) t b r := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro t b r
    simp only [Nat.succ_add]
    rw [V.eq_2 (n := n+3), V.eq_2 (n := n+4), V.eq_2 (n := n+5), V.eq_2 (n := n+6), V.eq_2 (n := n+7), V.eq_2 (n := n+8), V.eq_2 (n := n+9), V.eq_2 (n := n+10), V.eq_2 (n := n+11)]
    simp only [mk2_eq,pair,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun p _ => ih _ _ p

lemma ar (n : ℕ) : a ((n+11)+1) + 28*a ((n+9)+1) + 70*a ((n+7)+1) + 28*a ((n+5)+1) + a ((n+3)+1) =
    8*a ((n+10)+1) + 56*a ((n+8)+1) + 56*a ((n+6)+1) + 8*a ((n+4)+1) := by
  simp only [av,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun p _ => vr n _ _ p

set_option maxHeartbeats 2000000 in
lemma init : a 1 = 2 ∧ a 2 = 8 ∧ a 3 = 18 ∧ a 4 = 47 ∧ a 5 = 118 ∧ a 6 = 273 ∧ a 7 = 585 ∧ a 8 = 1174 ∧ a 9 = 2228 ∧ a 10 = 4030 ∧ a 11 = 6992 := by
  rw [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9, av 10]
  decide +kernel

end OMA.S_oeis_a201348

open PowerSeries OMA.S_oeis_a201348 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a201348.main := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := init
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> try norm_num
    have h := ar m
    qify at h
    linear_combination h
  · rintro (_|_|_|_|_|_|_|_|_|_|_|_|m) hn <;> try omega
    all_goals try norm_num [h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
    have h := ar m
    zify at h
    simp [Nat.add_assoc]
    linear_combination h
