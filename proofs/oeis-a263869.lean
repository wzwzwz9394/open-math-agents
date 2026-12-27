import OMAStatements.S_oeis_a263869

namespace OMA.S_oeis_a263869

open PowerSeries Finset


instance {m q : ℕ} : DecidableRel (@lexLE m q) := fun u v => by unfold lexLE; infer_instance




instance {m : ℕ} : DecidablePred (@good m) := fun x => by unfold good; infer_instance


/-! ## Lexicographic order on `Fin.cons` -/

/-- Strict lexicographic order. -/
lemma lexLE_cons {m q : ℕ} (a b : Fin q) (u v : Fin m → Fin q) :
    lexLE (Fin.cons a u : Fin (m + 1) → Fin q) (Fin.cons b v) ↔ a < b ∨ (a = b ∧ lexLE u v) := by
  simp [lexLE,Fin.cons_inj,Fin.exists_fin_succ,Fin.forall_fin_succ]
  aesop

inductive T2
  | z
  | d
  deriving DecidableEq

instance : Fintype T2 := ⟨{.z, .d}, fun t => by cases t <;> simp⟩

/-- The condition that the rest (u, v) of a pair of columns must satisfy after the status t. -/
def PT {m : ℕ} : T2 → (Fin m → Fin 2) → (Fin m → Fin 2) → Prop
  | .z, u, v => lexLE u v
  | .d, _, _ => True

instance {m : ℕ} (t : T2) (u v : Fin m → Fin 2) : Decidable (PT t u v) := by
  cases t <;> unfold PT <;> infer_instance

/-- The entries (x, y) of the next row in the two columns are allowed after the status t. -/
def okT (t : T2) (x y : Fin 2) : Prop := t = .z → x ≤ y

instance (t : T2) (x y : Fin 2) : Decidable (okT t x y) := by
  unfold okT; infer_instance

/-- The status after the entries (x, y). -/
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

/-! ## Column residues -/

/-- A residue mod 3, as a constructor the kernel can match on. -/
inductive R3
  | q0
  | q1
  | q2
  deriving DecidableEq

instance : Fintype R3 := ⟨{.q0, .q1, .q2}, fun t => by cases t <;> simp⟩

def rf : R3 → Fin 3
  | .q0 => 0
  | .q1 => 1
  | .q2 => 2

/-! ## The arrays the proof counts -/

/-- The condition on a single row. -/
def hrow (r : Fin 5 → Fin 2) : Prop := 3 ∣ rowVal r

/-- The condition between a row r and the row s below it. -/
def vcond (r s : Fin 5 → Fin 2) : Prop := lexLE r s

instance (r : Fin 5 → Fin 2) : Decidable (hrow r) := by unfold hrow; infer_instance

instance (r s : Fin 5 → Fin 2) : Decidable (vcond r s) := by unfold vcond; infer_instance

/-- Consecutive rows satisfy the condition between rows. -/
def chain {m : ℕ} (y : Fin m → Fin 5 → Fin 2) : Prop :=
  ∀ i i' : Fin m, i.val + 1 = i'.val → vcond (y i) (y i')

instance {m : ℕ} : DecidablePred (@chain m) := fun y => by unfold chain; infer_instance

/-- Column j of the array f. -/
def col {m : ℕ} (f : Fin m → Fin 5 → Fin 2) (j : Fin 5) : Fin m → Fin 2 := fun i => f i j

lemma colVal_cons {m : ℕ} (s : Fin 5 → Fin 2) (g : Fin m → Fin 5 → Fin 2) (j : Fin 5) :
    colVal (Fin.cons s g : Fin (m + 1) → Fin 5 → Fin 2) j = (s j : ℕ) * 2 ^ m + colVal g j := by
  unfold colVal
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.sub_zero,
    Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 2
  omega

lemma colVal_nil (g : Fin 0 → Fin 5 → Fin 2) (j : Fin 5) : colVal g j = 0 := by
  simp [colVal]

lemma dvd_res (c b v m : ℕ) :
    3 ∣ c * 2 ^ (m + 1) + (b * 2 ^ m + v) ↔ 3 ∣ ((2 * c + b) % 3) * 2 ^ m + v := by
  rw [show c * 2 ^ (m+1) + (b * 2^m + v) = (2*c+b) * 2^m + v by ring,
    Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod]
  simp only [Nat.add_mod _ v 3,Nat.mul_mod ((2*c+b)%3) (2^m) 3,Nat.mod_mod]

def core {m : ℕ} (y : Fin m → Fin 5 → Fin 2) : Prop :=
  (∀ i, hrow (y i)) ∧ chain y ∧ (∀ j : Fin 4, PT .z (col y j.castSucc) (col y j.succ)) ∧
    ∀ j : Fin 5, 3 ∣ colVal y j

instance {m : ℕ} : DecidablePred (@core m) := fun y => by unfold core; infer_instance

/-- The rows f continue the row r validly, the column pairs having statuses τ and the columns
residues c after r. -/
def Cont {m : ℕ} (τ : Fin 4 → T2) (c : Fin 5 → Fin 3) (r : Fin 5 → Fin 2)
    (f : Fin m → Fin 5 → Fin 2) : Prop :=
  chain (Fin.cons r f : Fin (m + 1) → Fin 5 → Fin 2) ∧ (∀ i, hrow (f i)) ∧
    (∀ j : Fin 4, PT (τ j) (col f j.castSucc) (col f j.succ)) ∧
    ∀ j : Fin 5, 3 ∣ (c j : ℕ) * 2 ^ m + colVal f j

instance {m : ℕ} (τ : Fin 4 → T2) (c : Fin 5 → Fin 3) (r : Fin 5 → Fin 2) :
    DecidablePred (@Cont m τ c r) := fun f => by unfold Cont; infer_instance

/-- The next row s is allowed by the statuses τ. -/
def okR (τ : Fin 4 → T2) (s : Fin 5 → Fin 2) : Prop :=
  ∀ j : Fin 4, okT (τ j) (s j.castSucc) (s j.succ)

instance (τ : Fin 4 → T2) : DecidablePred (okR τ) := fun s => by unfold okR; infer_instance

/-- The statuses after the row s. -/
def stpR (τ : Fin 4 → T2) (s : Fin 5 → Fin 2) : Fin 4 → T2 :=
  fun j => stpT (τ j) (s j.castSucc) (s j.succ)

/-- The column residues after the row s. -/
def resR (c : Fin 5 → Fin 3) (s : Fin 5 → Fin 2) : Fin 5 → Fin 3 :=
  fun j => ⟨(2 * (c j : ℕ) + s j) % 3, Nat.mod_lt _ (by norm_num)⟩

lemma col_cons {m : ℕ} (s : Fin 5 → Fin 2) (g : Fin m → Fin 5 → Fin 2) (j : Fin 5) :
    col (Fin.cons s g : Fin (m + 1) → Fin 5 → Fin 2) j = Fin.cons (s j) (col g j) := by
  funext i
  induction i using Fin.cases <;> rfl

lemma chain_cons2 {m : ℕ} (r s : Fin 5 → Fin 2) (g : Fin m → Fin 5 → Fin 2) :
    chain (Fin.cons r (Fin.cons s g) : Fin (m + 2) → Fin 5 → Fin 2) ↔
      vcond r s ∧ chain (Fin.cons s g : Fin (m + 1) → Fin 5 → Fin 2) := by
  unfold chain
  rw [Fin.forall_fin_succ]
  simp only [Fin.forall_fin_succ (n := m+1),Fin.val_zero,Fin.val_succ,Fin.cons_succ,Fin.cons_zero]
  simp

lemma all_hrow_cons {m : ℕ} (s : Fin 5 → Fin 2) (g : Fin m → Fin 5 → Fin 2) :
    (∀ i, hrow ((Fin.cons s g : Fin (m + 1) → Fin 5 → Fin 2) i)) ↔ hrow s ∧ ∀ i, hrow (g i) := by
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma res_cons {m : ℕ} (c : Fin 5 → Fin 3) (s : Fin 5 → Fin 2) (g : Fin m → Fin 5 → Fin 2) :
    (∀ j : Fin 5, 3 ∣ (c j : ℕ) * 2 ^ (m + 1) + colVal (Fin.cons s g : Fin (m + 1) → Fin 5 → Fin 2) j) ↔
      ∀ j : Fin 5, 3 ∣ (resR c s j : ℕ) * 2 ^ m + colVal g j := by
  refine forall_congr' (fun j => ?_)
  rw [colVal_cons, dvd_res]
  rfl

lemma Cont_cons {m : ℕ} (τ : Fin 4 → T2) (c : Fin 5 → Fin 3) (r s : Fin 5 → Fin 2)
    (g : Fin m → Fin 5 → Fin 2) :
    Cont τ c r (Fin.cons s g) ↔ (hrow s ∧ vcond r s) ∧ okR τ s ∧ Cont (stpR τ s) (resR c s) s g := by
  unfold Cont okR stpR
  rw [chain_cons2, all_hrow_cons, res_cons]
  simp only [col_cons, PT_cons]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨h3, h1⟩, fun j => (h5 j).1, h2, h4, fun j => (h5 j).2, h6⟩
  · rintro ⟨⟨h3, h1⟩, h5, h2, h4, h7, h6⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, fun j => ⟨h5 j, h7 j⟩, h6⟩

lemma Cont_nil (τ : Fin 4 → T2) (c : Fin 5 → Fin 3) (r : Fin 5 → Fin 2)
    (f : Fin 0 → Fin 5 → Fin 2) : Cont τ c r f ↔ ∀ j, c j = 0 := by
  unfold Cont
  simp only [colVal_nil, pow_zero, mul_one, add_zero]
  constructor
  · rintro ⟨_, _, _, h⟩ j
    have h3 := h j
    have hc := (c j).isLt
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  · intro h
    refine ⟨fun i i' hi => ?_, fun i => i.elim0, fun j => PT_nil _ _ _, fun j => by simp [h j]⟩
    have := i'.isLt
    have := i.isLt
    omega

lemma card_by_head {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (Q : (Fin (m + 1) → α) → Prop) [DecidablePred Q] :
    (univ.filter Q).card = ∑ v : α, (univ.filter (fun h : Fin m → α => Q (Fin.cons v h))).card := by
  simp only [card_filter]
  rw [← (Fin.consEquiv fun _ => α).sum_comp,Fintype.sum_prod_type]
  rfl

def F (m : ℕ) (τ : Fin 4 → T2) (c : Fin 5 → Fin 3) (r : Fin 5 → Fin 2) : ℕ :=
  (univ.filter (fun f : Fin m → Fin 5 → Fin 2 => Cont τ c r f)).card

lemma F_succ (m : ℕ) (τ : Fin 4 → T2) (c : Fin 5 → Fin 3) (r : Fin 5 → Fin 2) :
    F (m + 1) τ c r = ∑ s : Fin 5 → Fin 2,
      if (hrow s ∧ vcond r s) ∧ okR τ s then F m (stpR τ s) (resR c s) s else 0 := by
  unfold F
  rw [card_by_head]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [Cont_cons]
  split_ifs with h
  · congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hg => hg.2.2, fun hg => ⟨h.1, h.2, hg⟩⟩
  · rw [Finset.card_eq_zero]
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun hg => h ⟨hg.1, hg.2.1⟩

lemma F_zero (τ : Fin 4 → T2) (c : Fin 5 → Fin 3) (r : Fin 5 → Fin 2) :
    F 0 τ c r = if ∀ j, c j = 0 then 1 else 0 := by
  unfold F
  have hu : (univ : Finset (Fin 0 → Fin 5 → Fin 2)) = {Fin.elim0} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact i.elim0
  rw [hu, Finset.filter_singleton]
  simp only [Cont_nil]
  split_ifs <;> simp

lemma good_iff_core {m : ℕ} (x : Fin m → Fin 5 → Fin 2) : good x ↔ core x := by
  unfold good core chain hrow vcond col
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h3, fun j => h4 j.castSucc j.succ (by simp), h2⟩
  · rintro ⟨h1, h3, h4, h2⟩
    refine ⟨h1, h2, h3, fun j j' hj => ?_⟩
    have hj3 : j.val < 4 := by have := j'.isLt; omega
    have e1 : j = (⟨j.val, hj3⟩ : Fin 4).castSucc := Fin.ext rfl
    have e2 : j' = (⟨j.val, hj3⟩ : Fin 4).succ := Fin.ext (by simp; omega)
    rw [e1, e2]
    exact h4 _

def mk2 {α : Type} (t : T2) (f : T2 → α) : α :=
  match t with
  | .z => f .z
  | .d => f .d

lemma mk2_eq {α : Type} (t : T2) (f : T2 → α) : mk2 t f = f t := by cases t <;> rfl

def mkR {α : Type} (t : R3) (f : R3 → α) : α :=
  match t with
  | .q0 => f .q0
  | .q1 => f .q1
  | .q2 => f .q2

lemma mkR_eq {α : Type} (t : R3) (f : R3 → α) : mkR t f = f t := by cases t <;> rfl

/-- Digit j of the code c of a row: the entry in column j. -/
def dg (c j : ℕ) : ℕ := c / 2 ^ j % 2

def okB (t : T2) (x y : ℕ) : Bool :=
  match t with
  | .z => decide (x ≤ y)
  | .d => true

def stpB (t : T2) (x y : ℕ) : T2 := if x = y then t else .d

def ofN (n : ℕ) : R3 := if n = 0 then .q0 else if n = 1 then .q1 else .q2

/-- The residue after appending the bit b. -/
def resB (e : R3) (b : ℕ) : R3 := ofN ((2 * (rf e : ℕ) + b) % 3)

/-- The row with code c is divisible by 3. -/
def hrowB (c : ℕ) : Bool := (dg c 0 * 16 + dg c 1 * 8 + dg c 2 * 4 + dg c 3 * 2 + dg c 4 * 1) % 3 == 0

/-- Lexicographic order on digit lists. -/
def lexB : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys => decide (x < y) || (decide (x = y) && lexB xs ys)
  | _, _ => true

/-- The rows with codes r (above) and s (below) are in the right order. -/
def vB (r s : ℕ) : Bool := lexB (List.ofFn (fun i : Fin 5 => dg r i)) (List.ofFn (fun i : Fin 5 => dg s i))

/-- A sum over a list, by plain recursion (cheap for the kernel). -/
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

def allRows : List (Fin (2 ^ 5)) := List.finRange (2 ^ 5)

def validRows : List (Fin (2 ^ 5)) := allRows.filter (fun c => hrowB c)

lemma sumL_allRows (g : Fin (2 ^ 5) → ℕ) : sumL allRows g = ∑ s, g s := by
  rw [sumL_eq, allRows, Fin.sum_univ_def]

/-- The rows that may follow the row r. -/
def succL (r : Fin (2 ^ 5)) : List (Fin (2 ^ 5)) := validRows.filter (fun s => vB r s)

/-- W(m, state) through the transfer; the kernel evaluates each state once. -/
def cnt : ℕ → T2 → T2 → T2 → T2 → R3 → R3 → R3 → R3 → R3 → Fin (2 ^ 5) → ℕ
  | 0, _, _, _, _, e0, e1, e2, e3, e4, _ => if e0 == .q0 && e1 == .q0 && e2 == .q0 && e3 == .q0 && e4 == .q0 then 1 else 0
  | m + 1, t0, t1, t2, t3, e0, e1, e2, e3, e4, r =>
      sumL (succL r) (fun s : Fin (2 ^ 5) =>
        if okB t0 (dg s 0) (dg s 1) && okB t1 (dg s 1) (dg s 2) && okB t2 (dg s 2) (dg s 3) && okB t3 (dg s 3) (dg s 4) then
          mk2 (stpB t0 (dg s 0) (dg s 1)) (fun u0 => mk2 (stpB t1 (dg s 1) (dg s 2)) (fun u1 => mk2 (stpB t2 (dg s 2) (dg s 3)) (fun u2 => mk2 (stpB t3 (dg s 3) (dg s 4)) (fun u3 => mkR (resB e0 (dg s 0)) (fun f0 => mkR (resB e1 (dg s 1)) (fun f1 => mkR (resB e2 (dg s 2)) (fun f2 => mkR (resB e3 (dg s 3)) (fun f3 => mkR (resB e4 (dg s 4)) (fun f4 => cnt m u0 u1 u2 u3 f0 f1 f2 f3 f4 s)))))))))
        else 0)

lemma ite_band (b c : Bool) (x : ℕ) :
    (if b = true then (if c = true then x else 0) else 0) = if (b && c) = true then x else 0 := by
  cases b <;> cases c <;> rfl

def dec : Fin (2 ^ 5) ≃ (Fin 5 → Fin 2) := finFunctionFinEquiv.symm

lemma dec_val (c : Fin (2 ^ 5)) (j : Fin 5) : (dec c j : ℕ) = dg c j :=
  finFunctionFinEquiv_symm_apply_val c j

lemma okB_iff (t : T2) (x y : Fin 2) : okB t x y = true ↔ okT t x y := by
  cases t
  · show decide ((x : ℕ) ≤ (y : ℕ)) = true ↔ (T2.z = T2.z → x ≤ y)
    rw [decide_eq_true_eq]
    exact ⟨fun h _ => h, fun h => h rfl⟩
  · exact ⟨fun _ h => absurd h (by decide), fun _ => rfl⟩

lemma stpB_eq (t : T2) (x y : Fin 2) : stpB t x y = stpT t x y := by
  unfold stpB stpT
  simp only [Fin.ext_iff]

lemma rf_ofN (n : ℕ) (h : n < 3) : (rf (ofN n) : ℕ) = n := by
  unfold ofN
  split_ifs with h0 h1
  · simp [rf, h0]
  · simp [rf, h1]
  · simp only [rf, Fin.val_two]
    omega

lemma resB_val (e : R3) (b : ℕ) : (rf (resB e b) : ℕ) = (2 * (rf e : ℕ) + b) % 3 :=
  rf_ofN _ (Nat.mod_lt _ (by norm_num))

lemma hrowB_iff : ∀ c : Fin (2 ^ 5), hrowB c = true ↔ hrow (dec c) := by
  decide +kernel

lemma vB_iff : ∀ r s : Fin (2^5), vB r s = true ↔ vcond (dec r) (dec s) := by
  decide +kernel

lemma okR_iff (τ : Fin 4 → T2) (s : Fin 5 → Fin 2) :
    okR τ s ↔ okT (τ 0) (s 0) (s 1) ∧ okT (τ 1) (s 1) (s 2) ∧ okT (τ 2) (s 2) (s 3) ∧ okT (τ 3) (s 3) (s 4) := by
  simp [okR,Fin.forall_fin_succ]

lemma rf_zero (e : R3) : rf e = 0 ↔ e = .q0 := by cases e <;> decide

lemma acc_iff (e0 e1 e2 e3 e4 : R3) :
    (e0 == .q0 && e1 == .q0 && e2 == .q0 && e3 == .q0 && e4 == .q0) = true ↔ ∀ j, (![rf e0, rf e1, rf e2, rf e3, rf e4] : Fin 5 → Fin 3) j = 0 := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ j
    fin_cases j <;> simp [h0, h1, h2, h3, h4, rf]
  · intro h
    exact ⟨⟨⟨⟨(rf_zero e0).1 (h 0), (rf_zero e1).1 (h 1)⟩, (rf_zero e2).1 (h 2)⟩, (rf_zero e3).1 (h 3)⟩, (rf_zero e4).1 (h 4)⟩

lemma cnt_eq : ∀ (m : ℕ) (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (r : Fin (2 ^ 5)),
    cnt m t0 t1 t2 t3 e0 e1 e2 e3 e4 r = F m ![t0, t1, t2, t3] ![rf e0, rf e1, rf e2, rf e3, rf e4] (dec r)
  | 0, t0, t1, t2, t3, e0, e1, e2, e3, e4, r => by
    rw [cnt, F_zero]
    by_cases h : (e0 == .q0 && e1 == .q0 && e2 == .q0 && e3 == .q0 && e4 == .q0) = true
    · rw [if_pos h, if_pos ((acc_iff e0 e1 e2 e3 e4).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((acc_iff e0 e1 e2 e3 e4).2 h'))]
  | m + 1, t0, t1, t2, t3, e0, e1, e2, e3, e4, r => by
    rw [cnt, succL, validRows]
    simp only [sumL_filter]
    rw [sumL_allRows, F_succ, ← Equiv.sum_comp dec]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [ite_band]
    simp only [mk2_eq, mkR_eq, cnt_eq m]
    have d0 : dg s 0 = (dec s 0 : ℕ) := (dec_val s 0).symm
    have d1 : dg s 1 = (dec s 1 : ℕ) := (dec_val s 1).symm
    have d2 : dg s 2 = (dec s 2 : ℕ) := (dec_val s 2).symm
    have d3 : dg s 3 = (dec s 3 : ℕ) := (dec_val s 3).symm
    have d4 : dg s 4 = (dec s 4 : ℕ) := (dec_val s 4).symm
    rw [d0, d1, d2, d3, d4]
    simp only [stpB_eq]
    have hst : stpR ![t0, t1, t2, t3] (dec s) =
        ![stpT t0 (dec s 0) (dec s 1), stpT t1 (dec s 1) (dec s 2), stpT t2 (dec s 2) (dec s 3), stpT t3 (dec s 3) (dec s 4)] := by
      funext j
      fin_cases j <;> rfl
    have hres : resR ![rf e0, rf e1, rf e2, rf e3, rf e4] (dec s) =
        ![rf (resB e0 (dec s 0)), rf (resB e1 (dec s 1)), rf (resB e2 (dec s 2)), rf (resB e3 (dec s 3)), rf (resB e4 (dec s 4))] := by
      funext j
      fin_cases j
      · exact Fin.ext (resB_val e0 _).symm
      · exact Fin.ext (resB_val e1 _).symm
      · exact Fin.ext (resB_val e2 _).symm
      · exact Fin.ext (resB_val e3 _).symm
      · exact Fin.ext (resB_val e4 _).symm
    have hc : (hrowB s && (vB r s && (okB t0 (dec s 0) (dec s 1) && okB t1 (dec s 1) (dec s 2) && okB t2 (dec s 2) (dec s 3) && okB t3 (dec s 3) (dec s 4)))) = true ↔
          (hrow (dec s) ∧ vcond (dec r) (dec s)) ∧ okR ![t0, t1, t2, t3] (dec s) := by
      rw [okR_iff]
      simp only [Bool.and_eq_true, vB_iff, hrowB_iff, okB_iff, and_assoc]
      try exact Iff.rfl
    rw [hst, hres]
    by_cases h : (hrowB s && (vB r s && (okB t0 (dec s 0) (dec s 1) && okB t1 (dec s 1) (dec s 2) && okB t2 (dec s 2) (dec s 3) && okB t3 (dec s 3) (dec s 4)))) = true
    · rw [if_pos h, if_pos (hc.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]

lemma cnt_succ (m : ℕ) (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (r : Fin (2 ^ 5)) :
    cnt (m + 1) t0 t1 t2 t3 e0 e1 e2 e3 e4 r = ∑ s : Fin (2 ^ 5),
      if (hrowB s && (vB r s && (okB t0 (dg s 0) (dg s 1) && okB t1 (dg s 1) (dg s 2) && okB t2 (dg s 2) (dg s 3) && okB t3 (dg s 3) (dg s 4)))) = true then
        cnt m (stpB t0 (dg s 0) (dg s 1)) (stpB t1 (dg s 1) (dg s 2)) (stpB t2 (dg s 2) (dg s 3)) (stpB t3 (dg s 3) (dg s 4)) (resB e0 (dg s 0)) (resB e1 (dg s 1)) (resB e2 (dg s 2)) (resB e3 (dg s 3)) (resB e4 (dg s 4)) s
      else 0 := by
  rw [cnt, succL, validRows]
  simp only [sumL_filter]
  rw [sumL_allRows]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [ite_band, mk2_eq, mkR_eq]

-- The zero row before the array imposes no extra constraint.
def Sa (m : ℕ) := cnt (m+1) .z .z .z .z .q0 .q0 .q0 .q0 .q0 0

lemma a_succ' (m : ℕ) : a m = Sa m := by
  rw [Sa,cnt_eq,a,F]
  congr 1
  ext f
  have v : ∀ s, vcond (dec 0) s := by decide +kernel
  have ht : ![T2.z,.z,.z,.z] = fun _ => T2.z := by funext i; fin_cases i <;> rfl
  have he : ![rf .q0,rf .q0,rf .q0,rf .q0,rf .q0] = fun _ => (0:Fin 3) := by
    funext i; fin_cases i <;> rfl
  obtain ⟨⟨s,g⟩,rfl⟩ := (Fin.consEquiv fun _ => Fin 5 → Fin 2).surjective f
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,mem_filter,good_iff_core,Cont,ht,he,core,
    chain_cons2,v,Fin.val_zero,zero_mul,zero_add,mem_univ,true_and]
  tauto

abbrev St := T2 × T2 × T2 × T2 × R3 × R3 × R3 × R3 × R3
/-! ## The relation for every reachable state -/

/-- For each valid row code, the statuses and residues of the reachable states with that last row
(computed by a search outside Lean; `chk` checks that the table holds the starting states and is
closed under the transitions). -/
def reachT (r : Fin (2 ^ 5)) : List St :=
  let r3 : List ℕ := [15, 1743, 3471, 207, 1935, 3663, 2943, 783, 2511, 2703, 543, 2271, 1471, 3199, 1039, 319, 2047, 3775, 79, 1807, 3535, 1423, 3151, 991]
  let l : List ℕ := match r.val with
  | 0 => [0]
  | 3 => r3
  | 6 => [5, 1733, 197, 3653]
  | 15 => [15, 1743, 3471, 2751, 591, 2319, 1359, 3087, 927, 207, 1935, 3663, 2943, 783, 2511, 2703, 543, 2271, 1551, 3279, 1119, 2623, 463, 2191, 1471, 3199, 1039, 319, 2047, 3775, 79, 1807, 3535, 2815, 655, 2383, 1423, 3151, 991, 271, 1999, 3727]
  | 21 => [15, 1743, 3471, 207, 1935, 3663, 1471, 3199, 1039, 1423, 3151, 991]
  | 24 => [4, 1732]
  | 27 => r3
  | 30 => [1, 1921, 5, 1733, 3461, 197, 1925, 3653]
  | _ => []

  l.map fun n =>
    let b := fun i => if n.testBit i then T2.d else T2.z
    let e := fun i : ℕ => ofN (n / 16 / 3^i % 3)
    (b 0,b 1,b 2,b 3,e 0,e 1,e 2,e 3,e 4)

/-- The state is in the table. -/
def reachB (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (r : Fin (2 ^ 5)) : Bool := List.elem (t0, t1, t2, t3, e0, e1, e2, e3, e4) (reachT r)

/-- The invariant: a valid row whose state is in the table. -/
def reachV (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (r : Fin (2 ^ 5)) : Bool := hrowB r && reachB t0 t1 t2 t3 e0 e1 e2 e3 e4 r

/-- The relation Sum_i c_i W(m + 14 - i) = 0, negative terms on the right. -/
def RL (m : ℕ) (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (r : Fin (2 ^ 5)) : ℕ :=
  cnt (m + 14) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 12 * cnt (m + 11) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 9 * cnt (m + 10) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 40 * cnt (m + 7) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 9 * cnt (m + 4) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 12 * cnt (m + 3) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + cnt m t0 t1 t2 t3 e0 e1 e2 e3 e4 r

def RR (m : ℕ) (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (r : Fin (2 ^ 5)) : ℕ :=
  2 * cnt (m + 13) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 5 * cnt (m + 12) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 30 * cnt (m + 9) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 5 * cnt (m + 8) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 5 * cnt (m + 6) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 30 * cnt (m + 5) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 5 * cnt (m + 2) t0 t1 t2 t3 e0 e1 e2 e3 e4 r + 2 * cnt (m + 1) t0 t1 t2 t3 e0 e1 e2 e3 e4 r

/-- The successor of the state by the (valid) row s is in the table. -/
def fN (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (s : Fin (2 ^ 5)) : Bool :=
  !(okB t0 (dg s 0) (dg s 1) && okB t1 (dg s 1) (dg s 2) && okB t2 (dg s 2) (dg s 3) && okB t3 (dg s 3) (dg s 4)) || reachB (stpB t0 (dg s 0) (dg s 1)) (stpB t1 (dg s 1) (dg s 2)) (stpB t2 (dg s 2) (dg s 3)) (stpB t3 (dg s 3) (dg s 4)) (resB e0 (dg s 0)) (resB e1 (dg s 1)) (resB e2 (dg s 2)) (resB e3 (dg s 3)) (resB e4 (dg s 4)) s

def fB' (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (r : Fin (2 ^ 5)) : Bool :=
  (succL r).all (fun s => fN t0 t1 t2 t3 e0 e1 e2 e3 e4 s) && RL 0 t0 t1 t2 t3 e0 e1 e2 e3 e4 r == RR 0 t0 t1 t2 t3 e0 e1 e2 e3 e4 r

def fB (p : T2 × T2 × T2 × T2 × R3 × R3 × R3 × R3 × R3) (r : Fin (2 ^ 5)) : Bool :=
  mk2 p.1 (fun t0 => mk2 p.2.1 (fun t1 => mk2 p.2.2.1 (fun t2 => mk2 p.2.2.2.1 (fun t3 => mkR p.2.2.2.2.1 (fun e0 => mkR p.2.2.2.2.2.1 (fun e1 => mkR p.2.2.2.2.2.2.1 (fun e2 => mkR p.2.2.2.2.2.2.2.1 (fun e3 => mkR p.2.2.2.2.2.2.2.2 (fun e4 => fB' t0 t1 t2 t3 e0 e1 e2 e3 e4 r)))))))))

/-- The first values a(0..14). -/
def fS : Bool := Sa 0 == 1 && Sa 1 == 3 && Sa 2 == 3 && Sa 3 == 7 && Sa 4 == 7 && Sa 5 == 16 && Sa 6 == 17 && Sa 7 == 41 &&
  Sa 8 == 48 && Sa 9 == 113 && Sa 10 == 141 && Sa 11 == 303 && Sa 12 == 387 && Sa 13 == 752 &&
  Sa 14 == 962

/-- Everything the kernel computes, in one Boolean so that the evaluated counts are shared. -/
def chk : Bool :=
  validRows.all (fun r => (reachT r).all (fun p => fB p r)) && fS

lemma chk_true : chk = true := by decide +kernel

lemma valid_mem {s : Fin (2 ^ 5)} (h : hrowB s = true) : s ∈ validRows :=
  List.mem_filter.2 ⟨List.mem_finRange s, h⟩

lemma imp_of_bool {b c : Bool} (h : (!b || c) = true) (hb : b = true) : c = true := by
  cases b <;> cases c <;> simp_all

lemma chk_parts : (∀ r ∈ validRows, ∀ p ∈ reachT r, fB p r = true) ∧ fS = true := by
  simpa only [chk,Bool.and_eq_true,List.all_eq_true] using chk_true

lemma fB_parts (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (r : Fin (2 ^ 5)) (hr : reachV t0 t1 t2 t3 e0 e1 e2 e3 e4 r = true) :
    (∀ s ∈ succL r, fN t0 t1 t2 t3 e0 e1 e2 e3 e4 s = true) ∧ RL 0 t0 t1 t2 t3 e0 e1 e2 e3 e4 r = RR 0 t0 t1 t2 t3 e0 e1 e2 e3 e4 r := by
  unfold reachV at hr
  rw [Bool.and_eq_true] at hr
  have h := chk_parts.1 r (valid_mem hr.1) _ (List.elem_iff.1 hr.2)
  simp only [fB, mk2_eq, mkR_eq, fB', Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨List.all_eq_true.1 h.1, h.2⟩

lemma reach_next : ∀ (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (r : Fin (2 ^ 5)), reachV t0 t1 t2 t3 e0 e1 e2 e3 e4 r = true →
    ∀ s : Fin (2 ^ 5), (hrowB s && (vB r s && (okB t0 (dg s 0) (dg s 1) && okB t1 (dg s 1) (dg s 2) && okB t2 (dg s 2) (dg s 3) && okB t3 (dg s 3) (dg s 4)))) = true →
      reachV (stpB t0 (dg s 0) (dg s 1)) (stpB t1 (dg s 1) (dg s 2)) (stpB t2 (dg s 2) (dg s 3)) (stpB t3 (dg s 3) (dg s 4)) (resB e0 (dg s 0)) (resB e1 (dg s 1)) (resB e2 (dg s 2)) (resB e3 (dg s 3)) (resB e4 (dg s 4)) s = true := by
  intro t0 t1 t2 t3 e0 e1 e2 e3 e4 r hr s hs
  rw [Bool.and_eq_true, Bool.and_eq_true] at hs
  have hm : s ∈ succL r :=
    List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange s, hs.1⟩, hs.2.1⟩
  simp only [reachV, hs.1, Bool.true_and]
  exact imp_of_bool ((fB_parts t0 t1 t2 t3 e0 e1 e2 e3 e4 r hr).1 s hm) hs.2.2

lemma kernel_facts : Sa 0 = 1 ∧ Sa 1 = 3 ∧ Sa 2 = 3 ∧ Sa 3 = 7 ∧ Sa 4 = 7 ∧ Sa 5 = 16 ∧ Sa 6 = 17 ∧ Sa 7 = 41 ∧
    Sa 8 = 48 ∧ Sa 9 = 113 ∧ Sa 10 = 141 ∧ Sa 11 = 303 ∧ Sa 12 = 387 ∧ Sa 13 = 752 ∧ Sa 14 = 962 := by
  simpa only [fS, Bool.and_eq_true, beq_iff_eq, and_assoc] using chk_parts.2

lemma R_all (m : ℕ) : ∀ (t0 t1 t2 t3 : T2) (e0 e1 e2 e3 e4 : R3) (r : Fin (2 ^ 5)), reachV t0 t1 t2 t3 e0 e1 e2 e3 e4 r = true →
    RL m t0 t1 t2 t3 e0 e1 e2 e3 e4 r = RR m t0 t1 t2 t3 e0 e1 e2 e3 e4 r := by
  induction m with
  | zero => exact fun t0 t1 t2 t3 e0 e1 e2 e3 e4 r hr => (fB_parts t0 t1 t2 t3 e0 e1 e2 e3 e4 r hr).2
  | succ m ih =>
    intro t0 t1 t2 t3 e0 e1 e2 e3 e4 r h
    unfold RL RR
    rw [cnt_succ (m+14), cnt_succ (m+13), cnt_succ (m+12), cnt_succ (m+11), cnt_succ (m+10), cnt_succ (m+9), cnt_succ (m+8), cnt_succ (m+7), cnt_succ (m+6), cnt_succ (m+5), cnt_succ (m+4), cnt_succ (m+3), cnt_succ (m+2), cnt_succ (m+1), cnt_succ m]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs with hc
    · exact ih _ _ _ _ _ _ _ _ _ s (reach_next t0 t1 t2 t3 e0 e1 e2 e3 e4 r h s hc)
    · simp

/-! ## The recurrence for a -/

lemma a_rel (n : ℕ) : a (n + 14) + 12 * a (n + 11) + 9 * a (n + 10) + 40 * a (n + 7) + 9 * a (n + 4) + 12 * a (n + 3) + a n =
    2 * a (n + 13) + 5 * a (n + 12) + 30 * a (n + 9) + 5 * a (n + 8) + 5 * a (n + 6) + 30 * a (n + 5) + 5 * a (n + 2) + 2 * a (n + 1) := by
  simp only [a_succ',Sa]
  exact R_all (n+1) .z .z .z .z .q0 .q0 .q0 .q0 .q0 0 (by decide +kernel)

lemma vals : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 3 ∧ a 3 = 7 ∧ a 4 = 7 ∧ a 5 = 16 ∧ a 6 = 17 ∧ a 7 = 41 ∧
    a 8 = 48 ∧ a 9 = 113 ∧ a 10 = 141 ∧ a 11 = 303 ∧ a 12 = 387 ∧ a 13 = 752 ∧ a 14 = 962 := by
  simpa only [a_succ'] using kernel_facts

set_option maxHeartbeats 1000000 in
/-- Barker's g.f. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (((1 - X) ^ 8 * (1 + X) ^ 6)) =
      X * (3 - 3 * X - 14 * X ^ 2 + 14 * X ^ 3 + 30 * X ^ 4 - 29 * X ^ 5 - 31 * X ^ 6 + 31 * X ^ 7 + 20 * X ^ 8 - 20 * X ^ 9 - 7 * X ^ 10 + 7 * X ^ 11 + X ^ 12 - X ^ 13) := by
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|k) <;>
    simp [vals,← map_ofNat C,coeff_X,coeff_mul_X_pow',coeff_X_pow] <;> try norm_num
  have h := a_rel (k+1)
  qify at h
  linear_combination h

def Fc (x e : ℚ) : ℚ := (315 * (2889 - 841 * e) + (537927 - 96327 * e) * x - 21 * (-4723 + 755 * e) * x ^ 2 - 7 * (-1469 + 45 * e) * x ^ 3 - 105 * (3 + 5 * e) * x ^ 4 - 7 * (-29 + 9 * e) * x ^ 5 + 42 * x ^ 6 + 2 * x ^ 7) / 645120

def Fq (n : ℕ) : ℚ := Fc n ((-1) ^ n)

set_option maxHeartbeats 1000000 in
lemma F_rel (n : ℕ) : Fq (n + 14) + 12 * Fq (n + 11) + 9 * Fq (n + 10) + 40 * Fq (n + 7) + 9 * Fq (n + 4) + 12 * Fq (n + 3) + Fq n = 2 * Fq (n + 13) + 5 * Fq (n + 12) + 30 * Fq (n + 9) + 5 * Fq (n + 8) + 5 * Fq (n + 6) + 30 * Fq (n + 5) + 5 * Fq (n + 2) + 2 * Fq (n + 1) := by
  simp only [Fq, Fc, pow_add]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
lemma a_eq_F : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = Fq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 15 with h | h
    · interval_cases n <;> simp only [vals, Fq, Fc] <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 15 := ⟨n - 15, by omega⟩
      have hr := a_rel (k + 1)
      qify at hr
      simp (disch := omega) only [ih] at hr
      linear_combination hr - F_rel (k + 1)

end OMA.S_oeis_a263869

open OMA.S_oeis_a263869 in
theorem OMA.solution : type_of% @OMA.S_oeis_a263869.main :=
  ⟨gf, a_eq_F⟩
