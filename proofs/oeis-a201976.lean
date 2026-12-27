import OMAStatements.S_oeis_a201976

namespace OMA.S_oeis_a201976

open PowerSeries Finset

instance {m q : ℕ} : DecidableRel (@lexLE m q) := fun u v => by unfold lexLE; infer_instance

instance {n : ℕ} : DecidablePred (@good n) := fun x => by unfold good; infer_instance

/-! ## Lexicographic orders on `Fin.cons` -/

/-- Strict lexicographic order. -/
def lexLT {m q : ℕ} (u v : Fin m → Fin q) : Prop :=
  ∃ i : Fin m, (∀ j : Fin m, j < i → u j = v j) ∧ u i < v i

/-- Strict lexicographic order comparing from the last entry. -/
def revLT {m q : ℕ} (u v : Fin m → Fin q) : Prop :=
  ∃ i : Fin m, (∀ j : Fin m, i < j → u j = v j) ∧ u i < v i

instance {m q : ℕ} : DecidableRel (@revLT m q) := fun u v => by unfold revLT; infer_instance

lemma lexLE_cons {m q : ℕ} (a b : Fin q) (u v : Fin m → Fin q) :
    lexLE (Fin.cons a u : Fin (m + 1) → Fin q) (Fin.cons b v) ↔ a < b ∨ (a = b ∧ lexLE u v) := by
  simp [lexLE,funext_iff,Fin.exists_fin_succ,Fin.forall_fin_succ]
  tauto

lemma revLT_cons {m q : ℕ} (a b : Fin q) (u v : Fin m → Fin q) :
    revLT (Fin.cons a u : Fin (m + 1) → Fin q) (Fin.cons b v) ↔ revLT u v ∨ (u = v ∧ a < b) := by
  simp [revLT,funext_iff,Fin.exists_fin_succ,Fin.forall_fin_succ]
  exact or_comm

lemma bwd_inj {m q : ℕ} (u v : Fin m → Fin q) : bwd u = bwd v ↔ u = v := by
  constructor
  · intro h
    funext i
    have := congrFun h (Fin.rev i)
    simpa [bwd] using this
  · rintro rfl
    rfl

lemma lexLT_bwd {m q : ℕ} (u v : Fin m → Fin q) : lexLT (bwd u) (bwd v) ↔ revLT u v := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    refine ⟨Fin.rev i, fun j hj => ?_, by simpa [bwd] using hlt⟩
    have hj' : Fin.rev j < i := by
      have := (Fin.rev_lt_rev (i := j) (j := Fin.rev i)).2 hj
      simpa using this
    have := hi (Fin.rev j) hj'
    simpa [bwd] using this
  · rintro ⟨i, hi, hlt⟩
    refine ⟨Fin.rev i, fun j hj => ?_, by simpa [bwd] using hlt⟩
    have hj' : i < Fin.rev j := by
      have := (Fin.rev_lt_rev (i := Fin.rev i) (j := j)).2 hj
      simpa using this
    have := hi (Fin.rev j) hj'
    simpa [bwd] using this

lemma lexLE_bwd {m q : ℕ} (u v : Fin m → Fin q) : lexLE (bwd u) (bwd v) ↔ u = v ∨ revLT u v := by
  unfold lexLE
  rw [bwd_inj]
  exact or_congr Iff.rfl (lexLT_bwd u v)

/-! ## The status of a pair of columns -/

/-- z: no difference yet; l: the last difference had the left column smaller; g: the last
difference had the left column larger (the first one had it smaller). -/
inductive T3
  | z
  | l
  | g
  deriving DecidableEq

instance : Fintype T3 := ⟨{.z, .l, .g}, fun t => by cases t <;> simp⟩

/-- The condition that the rest (u, v) of a pair of columns must satisfy after the status t. -/
def PT {m q : ℕ} : T3 → (Fin m → Fin q) → (Fin m → Fin q) → Prop
  | .z, u, v => lexLE u v ∧ lexLE (bwd v) (bwd u)
  | .l, u, v => revLT v u
  | .g, u, v => v = u ∨ revLT v u

instance {m q : ℕ} (t : T3) (u v : Fin m → Fin q) : Decidable (PT t u v) := by
  cases t <;> unfold PT <;> infer_instance

/-- The entries (x, y) of the next row in the two columns are allowed after the status t. -/
def okT {q : ℕ} (t : T3) (x y : Fin q) : Prop := t = .z → x ≤ y

/-- The status after the entries (x, y). -/
def stpT {q : ℕ} (t : T3) (x y : Fin q) : T3 := if x = y then t else if x < y then .l else .g

/-- The status t is acceptable at the end of the array. -/
def accT (t : T3) : Prop := t ≠ .l

lemma PT_cons {m q : ℕ} (t : T3) (x y : Fin q) (u v : Fin m → Fin q) :
    PT t (Fin.cons x u : Fin (m + 1) → Fin q) (Fin.cons y v) ↔ okT t x y ∧ PT (stpT t x y) u v := by
  have e : (Fin.cons y v : Fin (m+1) → Fin q) = Fin.cons x u ↔ y = x ∧ v = u := by
    simp [funext_iff,Fin.forall_fin_succ]
  cases t <;> simp only [PT,lexLE_bwd,lexLE_cons,revLT_cons,e,okT,stpT]
  all_goals split_ifs <;> simp <;> grind

instance {q : ℕ} (t : T3) (x y : Fin q) : Decidable (okT t x y) := by
  unfold okT; infer_instance

instance (t : T3) : Decidable (accT t) := by
  unfold accT; infer_instance

lemma PT_nil {q : ℕ} (t : T3) (u v : Fin 0 → Fin q) : PT t u v ↔ accT t := by
  cases t <;> simp [PT,accT,revLT,lexLE,funext_iff]

def chain {m : ℕ} (f : Fin m → Fin 3 → Fin 4) : Prop :=
  ∀ i i' : Fin m, i.val + 1 = i'.val → PT .z (f i) (f i')

instance {m : ℕ} : DecidablePred (@chain m) := fun f => by unfold chain; infer_instance

lemma chain_cons2 {m : ℕ} (r s : Fin 3 → Fin 4) (g : Fin m → Fin 3 → Fin 4) :
    chain (Fin.cons r (Fin.cons s g) : Fin (m + 2) → Fin 3 → Fin 4) ↔
      PT .z r s ∧ chain (Fin.cons s g : Fin (m + 1) → Fin 3 → Fin 4) := by
  simp [chain,Fin.forall_fin_succ]

lemma chain_one (f : Fin 1 → Fin 3 → Fin 4) : chain f := by
  simp [chain]

def col {m : ℕ} (f : Fin m → Fin 3 → Fin 4) (j : Fin 3) : Fin m → Fin 4 := fun i => f i j

/-- The rows f continue the row r validly, when the column pairs have statuses τ after r. -/
def Cont {m : ℕ} (τ : Fin 2 → T3) (r : Fin 3 → Fin 4) (f : Fin m → Fin 3 → Fin 4) : Prop :=
  chain (Fin.cons r f : Fin (m + 1) → Fin 3 → Fin 4) ∧
    ∀ j : Fin 2, PT (τ j) (col f j.castSucc) (col f j.succ)

instance {m : ℕ} (τ : Fin 2 → T3) (r : Fin 3 → Fin 4) : DecidablePred (@Cont m τ r) :=
  fun f => by unfold Cont; infer_instance

/-- The next row s is allowed by the statuses τ. -/
def okR (τ : Fin 2 → T3) (s : Fin 3 → Fin 4) : Prop :=
  ∀ j : Fin 2, okT (τ j) (s j.castSucc) (s j.succ)

instance (τ : Fin 2 → T3) : DecidablePred (okR τ) := fun s => by unfold okR; infer_instance

/-- The statuses after the row s. -/
def stpR (τ : Fin 2 → T3) (s : Fin 3 → Fin 4) : Fin 2 → T3 :=
  fun j => stpT (τ j) (s j.castSucc) (s j.succ)

lemma col_cons {m : ℕ} (s : Fin 3 → Fin 4) (g : Fin m → Fin 3 → Fin 4) (j : Fin 3) :
    col (Fin.cons s g : Fin (m + 1) → Fin 3 → Fin 4) j = Fin.cons (s j) (col g j) := by
  funext i
  induction i using Fin.cases <;> rfl

lemma Cont_cons {m : ℕ} (τ : Fin 2 → T3) (r s : Fin 3 → Fin 4) (g : Fin m → Fin 3 → Fin 4) :
    Cont τ r (Fin.cons s g) ↔ PT .z r s ∧ okR τ s ∧ Cont (stpR τ s) s g := by
  unfold Cont okR stpR
  simp only [chain_cons2, col_cons, PT_cons]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun j => (h3 j).1, h2, fun j => (h3 j).2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h3⟩, fun j => ⟨h2 j, h4 j⟩⟩

lemma Cont_nil (τ : Fin 2 → T3) (r : Fin 3 → Fin 4) (f : Fin 0 → Fin 3 → Fin 4) :
    Cont τ r f ↔ ∀ j, accT (τ j) := by
  unfold Cont
  simp only [PT_nil]
  exact ⟨fun h => h.2, fun h => ⟨chain_one _, h⟩⟩

lemma good_iff {n : ℕ} (x : Fin n → Fin 3 → Fin 4) :
    good x ↔ chain x ∧ ∀ j : Fin 2, PT .z (col x j.castSucc) (col x j.succ) := by
  unfold good chain
  refine and_congr Iff.rfl ⟨fun h j => h j.castSucc j.succ (by simp), fun h j j' hj => ?_⟩
  have hj3 : j.val < 2 := by have := j'.isLt; omega
  have e1 : j = (⟨j.val, hj3⟩ : Fin 2).castSucc := Fin.ext rfl
  have e2 : j' = (⟨j.val, hj3⟩ : Fin 2).succ := Fin.ext (by simp; omega)
  rw [e1, e2]
  exact h _

lemma good_cons {m : ℕ} (s : Fin 3 → Fin 4) (g : Fin m → Fin 3 → Fin 4) :
    good (Fin.cons s g : Fin (m + 1) → Fin 3 → Fin 4) ↔
      okR (fun _ => .z) s ∧ Cont (stpR (fun _ => .z) s) s g := by
  rw [good_iff]
  unfold Cont okR stpR
  simp only [col_cons, PT_cons]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => (h2 j).1, h1, fun j => (h2 j).2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, fun j => ⟨h1 j, h3 j⟩⟩

/-! ## Counting by the first row -/

lemma card_by_head {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (Q : (Fin (m + 1) → α) → Prop) [DecidablePred Q] :
    (univ.filter Q).card = ∑ v : α, (univ.filter (fun h : Fin m → α => Q (Fin.cons v h))).card := by
  simp_rw [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => α).sum_comp,Fintype.sum_prod_type]
  rfl

abbrev S := Fin 2 → T3
abbrev R := Fin 3 → Fin 4

def mk3 (t : T3) (f : T3 → ℕ) : ℕ :=
  match t with
  | .z => f .z
  | .l => f .l
  | .g => f .g

lemma mk3_eq (t : T3) (f : T3 → ℕ) : mk3 t f = f t := by cases t <;> rfl

-- Normalize each updated state before the recursive call.
def squash (τ : S) (f : S → ℕ) : ℕ :=
  mk3 (τ 0) fun x0 => mk3 (τ 1) fun x1 =>
  f ![x0,x1]

lemma squash_eq (τ : S) (f : S → ℕ) : squash τ f = f τ := by
  simp only [squash,mk3_eq]
  congr 1
  funext j
  fin_cases j <;> rfl

abbrev Key := Fin (4^3)
def dg (c j : ℕ) : ℕ := c / 4 ^ j % 4

def okB (t : T3) (x y : ℕ) : Bool :=
  match t with
  | .z => decide (x ≤ y)
  | .l => true
  | .g => true

def stpB (t : T3) (x y : ℕ) : T3 := if x = y then t else if x < y then .l else .g

def accB (t : T3) : Bool :=
  match t with
  | .z => true
  | .l => false
  | .g => true

/-- The status machine run along two rows given by digit lists. -/
def ptB : T3 → List ℕ → List ℕ → Bool
  | t, x :: xs, y :: ys => okB t x y && ptB (stpB t x y) xs ys
  | t, [], _ => accB t
  | t, _ :: _, [] => accB t

/-- PT .z between the rows with codes r and s. -/
def rowB (r s : ℕ) : Bool :=
  ptB .z (List.ofFn (fun i : Fin 3 => dg r i)) (List.ofFn (fun i : Fin 3 => dg s i))

def sumL {α : Type} : List α → (α → ℕ) → ℕ
  | [], _ => 0
  | x :: l, f => f x + sumL l f

lemma sumL_eq {α : Type} (l : List α) (f : α → ℕ) : sumL l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [sumL, ih]

lemma sumL_filter {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    sumL (l.filter p) f = sumL l (fun x => if p x = true then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : p x = true
    · simp [h, sumL, ih]
    · simp [h, sumL, ih]

/-- All row codes. -/
def allRows : List (Key) := List.finRange _

lemma sumL_allRows (g : Key → ℕ) : sumL allRows g = ∑ s, g s := by
  rw [sumL_eq, allRows, Fin.sum_univ_def]

def dec : Fin (4 ^ 3) ≃ (Fin 3 → Fin 4) := finFunctionFinEquiv.symm

lemma dec_val (c : Fin (4 ^ 3)) (j : Fin 3) : (dec c j : ℕ) = dg c j :=
  finFunctionFinEquiv_symm_apply_val c j

lemma okB_iff {q : ℕ} (t : T3) (x y : Fin q) : okB t x y = true ↔ okT t x y := by
  cases t <;> simp [okB,okT]

lemma stpB_eq {q : ℕ} (t : T3) (x y : Fin q) : stpB t x y = stpT t x y := by
  unfold stpB stpT
  simp only [Fin.ext_iff, Fin.lt_def]

lemma accB_iff (t : T3) : accB t = true ↔ accT t := by
  cases t <;> simp [accB, accT]

lemma ptB_iff {q : ℕ} : ∀ (m : ℕ) (t : T3) (u v : Fin m → Fin q),
    ptB t (List.ofFn (fun i => (u i : ℕ))) (List.ofFn (fun i => (v i : ℕ))) = true ↔ PT t u v
  | 0, t, u, v => by
    simp only [List.ofFn_zero, ptB, accB_iff]
    exact (PT_nil t u v).symm
  | m + 1, t, u, v => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [ptB, Bool.and_eq_true, okB_iff, stpB_eq]
    rw [ptB_iff m (stpT t (u 0) (v 0)) (fun i => u i.succ) (fun i => v i.succ)]
    conv_rhs => rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v]
    rw [PT_cons]
    rfl

lemma rowB_iff (r s : Fin (4 ^ 3)) : rowB r s = true ↔ PT .z (dec r) (dec s) := by
  have e : ∀ c : Fin (4 ^ 3), List.ofFn (fun i : Fin 3 => dg c i) =
      List.ofFn (fun i => (dec c i : ℕ)) := fun c =>
    congrArg List.ofFn (funext fun i => (dec_val c i).symm)
  rw [rowB, e, e, ptB_iff]

def W : ℕ → S → Key → ℕ
  | 0,τ,_ => if ∀ j, accT (τ j) then 1 else 0
  | n+1,τ,r => sumL (allRows.filter fun s : Key => rowB r s) fun s : Key =>
      if okR τ (dec s) then squash (stpR τ (dec s)) (fun σ => W n σ s) else 0

lemma next (n : ℕ) (τ : S) (r : Key) :
    W (n+1) τ r = ∑ s : Key, if PT .z (dec r) (dec s) ∧ okR τ (dec s)
      then W n (stpR τ (dec s)) s else 0 := by
  rw [W,sumL_filter,sumL_allRows]
  simp only [rowB_iff,squash_eq,ite_and]

lemma count (m : ℕ) (τ : S) (r : Key) :
    (univ.filter (fun g : Fin m → R => Cont τ (dec r) g)).card = W m τ r := by
  induction m generalizing τ r with
  | zero => simp [W,Cont_nil]; split <;> simp
  | succ m ih =>
    rw [card_by_head,← Equiv.sum_comp dec,next]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : PT .z (dec r) (dec s) <;> by_cases k : okR τ (dec s) <;>
      simp [Cont_cons,h,k,← ih]

lemma a_succ (m : ℕ) : a (m+1) = ∑ s : Key,
    if okR (fun _ => .z) (dec s) then W m (stpR (fun _ => .z) (dec s)) s else 0 := by
  rw [a,card_by_head,← Equiv.sum_comp dec]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : okR (fun _ => .z) (dec s) <;> simp [good_cons,h,← count]

lemma valid (τ : S) (r : R) : stpR (stpR τ r) r = stpR τ r := by
  funext j
  simp only [stpR,stpT]
  split_ifs <;> rfl

lemma base : ∀ (τ : S) (r : Key), stpR τ (dec r) = τ →
    W (0+7) τ r + 21 * W (0+5) τ r + 35 * W (0+3) τ r + 7 * W (0+1) τ r =
    7 * W (0+6) τ r + 35 * W (0+4) τ r + 21 * W (0+2) τ r + W 0 τ r := by decide +kernel

lemma step (n : ℕ) (τ : S) (r : Key) (h : stpR τ (dec r) = τ) :
    W (n+7) τ r + 21 * W (n+5) τ r + 35 * W (n+3) τ r + 7 * W (n+1) τ r =
    7 * W (n+6) τ r + 35 * W (n+4) τ r + 21 * W (n+2) τ r + W n τ r := by
  induction n generalizing τ r with
  | zero => exact base τ r h
  | succ n ih =>
    rw [next (n+7),next (n+6),next (n+5),next (n+4),next (n+3),next (n+2),next (n+1),next n]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split
    · exact ih _ _ (valid τ (dec s))
    · simp

lemma a_rel (n : ℕ) : a (n + 8) + 21 * a (n + 6) + 35 * a (n + 4) + 7 * a (n + 2) =
    7 * a (n + 7) + 35 * a (n + 5) + 21 * a (n + 3) + a (n + 1) := by
  rw [a_succ (n+7),a_succ (n+6),a_succ (n+5),a_succ (n+4),a_succ (n+3),a_succ (n+2),a_succ (n+1),a_succ n]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  split
  · exact step n _ _ (valid _ (dec s))
  · simp

lemma a_v1 : a 1 = 4 := by rw [a_succ]; decide +kernel
lemma a_v2 : a 2 = 72 := by rw [a_succ]; decide +kernel
lemma a_v3 : a 3 = 1372 := by rw [a_succ]; decide +kernel
lemma a_v4 : a 4 = 9260 := by rw [a_succ]; decide +kernel
lemma a_v5 : a 5 = 38112 := by rw [a_succ]; decide +kernel
lemma a_v6 : a 6 = 117744 := by rw [a_succ]; decide +kernel
lemma a_v7 : a 7 = 301612 := by rw [a_succ]; decide +kernel

end OMA.S_oeis_a201976

open PowerSeries OMA.S_oeis_a201976 in
theorem OMA.solution : type_of% @OMA.S_oeis_a201976.main := by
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
