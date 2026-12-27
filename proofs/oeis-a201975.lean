import OMAStatements.S_oeis_a201975

namespace OMA.S_oeis_a201975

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

def chain {m : ℕ} (f : Fin m → Fin 2 → Fin 4) : Prop :=
  ∀ i i' : Fin m, i.val + 1 = i'.val → PT .z (f i) (f i')

instance {m : ℕ} : DecidablePred (@chain m) := fun f => by unfold chain; infer_instance

lemma chain_cons2 {m : ℕ} (r s : Fin 2 → Fin 4) (g : Fin m → Fin 2 → Fin 4) :
    chain (Fin.cons r (Fin.cons s g) : Fin (m + 2) → Fin 2 → Fin 4) ↔
      PT .z r s ∧ chain (Fin.cons s g : Fin (m + 1) → Fin 2 → Fin 4) := by
  simp [chain,Fin.forall_fin_succ]

lemma chain_one (f : Fin 1 → Fin 2 → Fin 4) : chain f := by
  simp [chain]

def col {m : ℕ} (f : Fin m → Fin 2 → Fin 4) (j : Fin 2) : Fin m → Fin 4 := fun i => f i j

/-- The rows f continue the row r validly, when the column pairs have statuses τ after r. -/
def Cont {m : ℕ} (τ : Fin 1 → T3) (r : Fin 2 → Fin 4) (f : Fin m → Fin 2 → Fin 4) : Prop :=
  chain (Fin.cons r f : Fin (m + 1) → Fin 2 → Fin 4) ∧
    ∀ j : Fin 1, PT (τ j) (col f j.castSucc) (col f j.succ)

instance {m : ℕ} (τ : Fin 1 → T3) (r : Fin 2 → Fin 4) : DecidablePred (@Cont m τ r) :=
  fun f => by unfold Cont; infer_instance

/-- The next row s is allowed by the statuses τ. -/
def okR (τ : Fin 1 → T3) (s : Fin 2 → Fin 4) : Prop :=
  ∀ j : Fin 1, okT (τ j) (s j.castSucc) (s j.succ)

instance (τ : Fin 1 → T3) : DecidablePred (okR τ) := fun s => by unfold okR; infer_instance

/-- The statuses after the row s. -/
def stpR (τ : Fin 1 → T3) (s : Fin 2 → Fin 4) : Fin 1 → T3 :=
  fun j => stpT (τ j) (s j.castSucc) (s j.succ)

lemma col_cons {m : ℕ} (s : Fin 2 → Fin 4) (g : Fin m → Fin 2 → Fin 4) (j : Fin 2) :
    col (Fin.cons s g : Fin (m + 1) → Fin 2 → Fin 4) j = Fin.cons (s j) (col g j) := by
  funext i
  induction i using Fin.cases <;> rfl

lemma Cont_cons {m : ℕ} (τ : Fin 1 → T3) (r s : Fin 2 → Fin 4) (g : Fin m → Fin 2 → Fin 4) :
    Cont τ r (Fin.cons s g) ↔ PT .z r s ∧ okR τ s ∧ Cont (stpR τ s) s g := by
  unfold Cont okR stpR
  simp only [chain_cons2, col_cons, PT_cons]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun j => (h3 j).1, h2, fun j => (h3 j).2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h3⟩, fun j => ⟨h2 j, h4 j⟩⟩

lemma Cont_nil (τ : Fin 1 → T3) (r : Fin 2 → Fin 4) (f : Fin 0 → Fin 2 → Fin 4) :
    Cont τ r f ↔ ∀ j, accT (τ j) := by
  unfold Cont
  simp only [PT_nil]
  exact ⟨fun h => h.2, fun h => ⟨chain_one _, h⟩⟩

lemma good_iff {n : ℕ} (x : Fin n → Fin 2 → Fin 4) :
    good x ↔ chain x ∧ ∀ j : Fin 1, PT .z (col x j.castSucc) (col x j.succ) := by
  unfold good chain
  refine and_congr Iff.rfl ⟨fun h j => h j.castSucc j.succ (by simp), fun h j j' hj => ?_⟩
  have hj3 : j.val < 1 := by have := j'.isLt; omega
  have e1 : j = (⟨j.val, hj3⟩ : Fin 1).castSucc := Fin.ext rfl
  have e2 : j' = (⟨j.val, hj3⟩ : Fin 1).succ := Fin.ext (by simp; omega)
  rw [e1, e2]
  exact h _

lemma good_cons {m : ℕ} (s : Fin 2 → Fin 4) (g : Fin m → Fin 2 → Fin 4) :
    good (Fin.cons s g : Fin (m + 1) → Fin 2 → Fin 4) ↔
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

abbrev S := Fin 1 → T3
abbrev R := Fin 2 → Fin 4

def W : ℕ → S → R → ℕ
  | 0,τ,_ => if ∀ j, accT (τ j) then 1 else 0
  | n+1,τ,r => ∑ s : R, if PT .z r s ∧ okR τ s then W n (stpR τ s) s else 0

lemma count (m : ℕ) (τ : S) (r : R) :
    (univ.filter (fun g : Fin m → R => Cont τ r g)).card = W m τ r := by
  induction m generalizing τ r with
  | zero => simp [W,Cont_nil]; split <;> simp
  | succ m ih =>
    rw [card_by_head,W]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : PT .z r s <;> by_cases k : okR τ s <;>
      simp [Cont_cons,h,k,← ih]

lemma a_succ (m : ℕ) : a (m+1) = ∑ s : R,
    if okR (fun _ => .z) s then W m (stpR (fun _ => .z) s) s else 0 := by
  rw [a,card_by_head]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : okR (fun _ => .z) s <;> simp [good_cons,h,← count]

lemma valid (τ : S) (r : R) : stpR (stpR τ r) r = stpR τ r := by
  funext j
  simp only [stpR,stpT]
  split_ifs <;> rfl

lemma base : ∀ (τ : S) (r : R), stpR τ r = τ →
    W (0+4) τ r + 6 * W (0+2) τ r + W 0 τ r =
    4 * W (0+3) τ r + 4 * W (0+1) τ r := by decide +kernel

lemma step (n : ℕ) (τ : S) (r : R) (h : stpR τ r = τ) :
    W (n+4) τ r + 6 * W (n+2) τ r + W n τ r =
    4 * W (n+3) τ r + 4 * W (n+1) τ r := by
  induction n generalizing τ r with
  | zero => exact base τ r h
  | succ n ih =>
    rw [W.eq_2 τ r (n+4),W.eq_2 τ r (n+3),W.eq_2 τ r (n+2),W.eq_2 τ r (n+1),W.eq_2 τ r n]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split
    · exact ih _ _ (valid τ s)
    · simp

lemma a_rel (n : ℕ) : a (n + 5) + 6 * a (n + 3) + a (n + 1) =
    4 * a (n + 4) + 4 * a (n + 2) := by
  rw [a_succ (n+4),a_succ (n+3),a_succ (n+2),a_succ (n+1),a_succ n]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  split
  · exact step n _ _ (valid _ s)
  · simp

lemma a_v1 : a 1 = 4 := by rw [a_succ]; decide +kernel
lemma a_v2 : a 2 = 30 := by rw [a_succ]; decide +kernel
lemma a_v3 : a 3 = 72 := by rw [a_succ]; decide +kernel
lemma a_v4 : a 4 = 131 := by rw [a_succ]; decide +kernel

end OMA.S_oeis_a201975

open PowerSeries OMA.S_oeis_a201975 in
theorem OMA.solution : type_of% @OMA.S_oeis_a201975.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_v1,a_v2,a_v3,a_v4] <;> try norm_num
    have h := a_rel m
    qify at h
    linear_combination h
  · rintro (_|_|_|_|_|m) hn <;> try omega
    have h := a_rel m
    zify at h
    simp [Nat.add_assoc]
    linear_combination h
