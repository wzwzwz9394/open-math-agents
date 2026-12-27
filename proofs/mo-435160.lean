import OMAStatements.S_mo_435160
import Mathlib

-- Problem: Enumerating unions of arithmetical sets
-- Upstream: formal-conjectures statements/mo-435160.lean

open OMA.S_mo_435160
namespace OMAAux

@[simp] theorem env0 (x : Nat) (e : Nat → Nat) : envCons x e 0 = x := rfl
@[simp] theorem envS (x : Nat) (e : Nat → Nat) (i : Nat) : envCons x e (i+1) = e i := rfl

def ts (s : Nat → ArithTerm) : ArithTerm → ArithTerm
  | .var i => s i
  | .zero => .zero
  | .succ t => .succ (ts s t)
  | .add t u => .add (ts s t) (ts s u)
  | .mul t u => .mul (ts s t) (ts s u)

@[simp] theorem eval_ts (s : Nat → ArithTerm) (t : ArithTerm) (e : Nat → Nat) :
    evalTerm (ts s t) e = evalTerm t (fun i => evalTerm (s i) e) := by
  induction t <;> simp [ts, evalTerm, *]

def liftS (s : Nat → ArithTerm) : Nat → ArithTerm
  | 0 => .var 0
  | i+1 => ts (fun j => .var (j+1)) (s i)

@[simp] theorem eval_liftS (s : Nat → ArithTerm) (e : Nat → Nat) (a : Nat) :
    (fun i => evalTerm (liftS s i) (envCons a e)) = envCons a (fun i => evalTerm (s i) e) := by
  funext i
  cases i <;> simp [liftS, evalTerm]

def fs (s : Nat → ArithTerm) : ArithForm → ArithForm
  | .eq t u => .eq (ts s t) (ts s u)
  | .lt t u => .lt (ts s t) (ts s u)
  | .mem i t => .mem i (ts s t)
  | .not f => .not (fs s f)
  | .and f g => .and (fs s f) (fs s g)
  | .or f g => .or (fs s f) (fs s g)
  | .imp f g => .imp (fs s f) (fs s g)
  | .ex f => .ex (fs (liftS s) f)
  | .all f => .all (fs (liftS s) f)

@[simp] theorem holds_fs (s : Nat → ArithTerm) (f : ArithForm) (P : Nat → Nat → Prop) (e : Nat → Nat) :
    Holds (fs s f) P e ↔ Holds f P (fun i => evalTerm (s i) e) := by
  induction f generalizing s e <;> simp [fs, Holds, *]

@[simp] theorem bound_fs (s : Nat → ArithTerm) (f : ArithForm) (k : Nat) :
    UsesSetBound k (fs s f) ↔ UsesSetBound k f := by
  induction f generalizing s <;> simp [fs, UsesSetBound, *]

def bottom : ArithForm := .lt .zero .zero

def applyS (t : ArithTerm) : Nat → ArithTerm
  | 0 => t
  | _+1 => .zero

@[simp] theorem eval_applyS (t : ArithTerm) (e : Nat → Nat) :
    (fun i => evalTerm (applyS t i) e) = envCons (evalTerm t e) (fun _ => 0) := by
  funext i
  cases i <;> rfl

def replaceS (r : Nat → ArithForm) : ArithForm → ArithForm
  | .eq t u => .eq t u
  | .lt t u => .lt t u
  | .mem i t => fs (applyS t) (r i)
  | .not f => .not (replaceS r f)
  | .and f g => .and (replaceS r f) (replaceS r g)
  | .or f g => .or (replaceS r f) (replaceS r g)
  | .imp f g => .imp (replaceS r f) (replaceS r g)
  | .ex f => .ex (replaceS r f)
  | .all f => .all (replaceS r f)

@[simp] theorem holds_replaceS (r : Nat → ArithForm) (f : ArithForm) (P : Nat → Nat → Prop) (e : Nat → Nat) :
    Holds (replaceS r f) P e ↔ Holds f (fun i n => Holds (r i) P (envCons n fun _ => 0)) e := by
  induction f generalizing e <;> simp [replaceS, Holds, *]

theorem bound_replaceS (r : Nat → ArithForm) (f : ArithForm) (k : Nat) (h : ∀ i, UsesSetBound k (r i)) :
    UsesSetBound k (replaceS r f) := by
  induction f <;> simp [replaceS, UsesSetBound, *]

def numeral : Nat → ArithTerm
  | 0 => .zero
  | n+1 => .succ (numeral n)

@[simp] theorem eval_numeral (n : Nat) (e : Nat → Nat) : evalTerm (numeral n) e = n := by
  induction n <;> simp [numeral, evalTerm, *]

def freeze (e : Nat → Nat) : Nat → ArithTerm
  | 0 => .var 0
  | i+1 => numeral (e i)

@[simp] theorem eval_freeze (e : Nat → Nat) (n : Nat) :
    (fun i => evalTerm (freeze e i) (envCons n fun _ => 0)) = envCons n e := by
  funext i
  cases i <;> simp [freeze, evalTerm]

def Pure (X : Nat → Prop) : Prop :=
  ∃ f : ArithForm, ∀ n, X n ↔ Holds f (fun _ _ => False) (envCons n fun _ => 0)

def MinModel : OmegaModel where
  Mem := Pure
  ext := by
    intro X Y h hx
    have : X = Y := funext fun n => propext (h n)
    subst Y
    exact hx

theorem min_ac : IsACA0Model MinModel := by
  classical
  constructor
  · exact ⟨fun _ => False, bottom, fun _ => by simp [bottom, Holds, evalTerm]⟩
  · intro f k _ P hP e
    choose r hr using hP
    let rr (i : Nat) := if h : i < k then r ⟨i,h⟩ else bottom
    refine ⟨fs (freeze e) (replaceS rr f), fun n => ?_⟩
    simp only [holds_fs, eval_freeze, holds_replaceS]
    have eqs : (fun i m => Holds (rr i) (fun _ _ => False) (envCons m fun _ => 0)) = setEnvPad P := by
      funext i m
      apply propext
      by_cases h : i < k
      · simpa only [rr, setEnvPad, dif_pos h] using (hr ⟨i,h⟩ m).symm
      · simp [rr, setEnvPad, h, bottom, Holds, evalTerm]
    rw [eqs]

theorem min_le (M : OmegaModel) (h : IsACA0Model M) (X : Nat → Prop) (hX : MinModel.Mem X) : M.Mem X := by
  obtain ⟨f, hf⟩ := hX
  let f' := replaceS (fun _ => bottom) f
  have hb : UsesSetBound 0 f' := bound_replaceS _ _ _ (fun _ => trivial)
  let P : Fin 0 → Nat → Prop := fun i => Fin.elim0 i
  have hc := h.arith_comp f' 0 hb P (fun i => Fin.elim0 i) (fun _ => 0)
  refine M.ext _ _ (fun n => ?_) hc
  simpa only [f', holds_replaceS, bottom, Holds, evalTerm, Nat.lt_irrefl, iff_false] using (hf n).symm

def slot (X : Nat → Prop) (i : Nat) : Nat → Prop := if i = 0 then X else fun _ => False

@[simp] theorem slot_zero (X : Nat → Prop) : slot X 0 = X := rfl

theorem comp_one (M : OmegaModel) (h : IsACA0Model M) (X : Nat → Prop) (hx : M.Mem X)
    (f : ArithForm) (hf : UsesSetBound 1 f) (e : Nat → Nat) (Y : Nat → Prop)
    (hy : ∀ q, Holds f (slot X) (envCons q e) ↔ Y q) : M.Mem Y := by
  let P : Fin 1 → Nat → Prop := fun _ => X
  have he : setEnvPad P = slot X := by
    funext i
    cases i <;> simp [P, setEnvPad, slot]
  have hc := h.arith_comp f 1 hf P (fun _ => hx) e
  rw [he] at hc
  exact M.ext _ _ hy hc

theorem bound_mono (f : ArithForm) (k l : Nat) (h : UsesSetBound k f) (hkl : k ≤ l) : UsesSetBound l f := by
  induction f <;> simp only [UsesSetBound] at * <;> aesop (add safe apply Nat.lt_of_lt_of_le)

def p (a b : Nat) := (a+b)*(a+b)+a

@[simp] theorem p_inj (a b c d : Nat) : p a b = p c d ↔ a = c ∧ b = d := by
  have lt (a b c d : Nat) (h : a+b < c+d) : p a b < p c d := by
    have h₁ := Nat.mul_le_mul (show a+b+1 ≤ c+d by omega) (show a+b+1 ≤ c+d by omega)
    have h₂ : (a+b+1)*(a+b+1) = (a+b)*(a+b) + 2*(a+b)+1 := by ring
    unfold p
    omega
  unfold p at *
  constructor
  · intro h
    have h' := lt a b c d
    have h'' := lt c d a b
    have hs : a+b=c+d := by omega
    rw [hs] at h
    omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem cp_inj (a b c d : Nat) : cantorPair a b = cantorPair c d ↔ a=c ∧ b=d := by
  have lt (a b c d : Nat) (h : a+b < c+d) : cantorPair a b < cantorPair c d := by
    have h₁ := Nat.mul_le_mul (show a+b+1 ≤ c+d by omega) (show a+b+1+1 ≤ c+d+1 by omega)
    have h₂ : (a+b+1)*(a+b+1+1) = (a+b)*(a+b+1) + 2*(a+b+1) := by ring
    unfold cantorPair
    omega
  constructor
  · intro h
    have hs : a+b=c+d := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl | hl
      · exact (Nat.ne_of_lt (lt a b c d hl)) h
      · exact (Nat.ne_of_gt (lt c d a b hl)) h
    unfold cantorPair at h
    rw [hs] at h
    omega
  · rintro ⟨rfl,rfl⟩; rfl

def node (k a b : Nat) := p k (p a b)
def query (i c e v : Nat) := p i (p c (p e v))
@[simp] theorem node_inj (k a b k' a' b' : Nat) : node k a b = node k' a' b' ↔ k=k' ∧ a=a' ∧ b=b' := by simp [node]
@[simp] theorem query_inj (i c e v i' c' e' v' : Nat) : query i c e v = query i' c' e' v' ↔ i=i' ∧ c=c' ∧ e=e' ∧ v=v' := by simp [query]

-- One step of evaluation, using a predicate for the preceding stage.
def body (S : Nat → Nat → Nat → Prop) (k a b e v : Nat) : Prop :=
  (k=0 ∧ v=0) ∨
  (k=1 ∧ ∃ x, S a e x ∧ v=x+1) ∨
  (k=2 ∧ ∃ x y, S a e x ∧ S b e y ∧ v=x+y) ∨
  (k=3 ∧ ∃ x y, S a e x ∧ S b e y ∧ v=x*y) ∨
  (k=4 ∧ ∃ y, e=p v y) ∨
  (k=5 ∧ ∃ x y, e=p x y ∧ S a y v) ∨
  (k=6 ∧ ∃ x, S a e x ∧ S b e x ∧ v=0) ∨
  (k=7 ∧ ∃ x y, S a e x ∧ S b e y ∧ x<y ∧ v=0) ∨
  (k=8 ∧ ¬ S a e 0 ∧ v=0) ∨
  (k=9 ∧ S a e 0 ∧ S b e 0 ∧ v=0) ∨
  (k=10 ∧ (S a e 0 ∨ S b e 0) ∧ v=0) ∨
  (k=11 ∧ (S a e 0 → S b e 0) ∧ v=0) ∨
  (k=12 ∧ (∃ x, S a (p x e) 0) ∧ v=0) ∨
  (k=13 ∧ (∀ x, S a (p x e) 0) ∧ v=0)

def step (S : Nat → Nat → Nat → Prop) (c e v : Nat) : Prop := ∃ k a b, c=node k a b ∧ body S k a b e v

@[simp] theorem step_node (S : Nat → Nat → Nat → Prop) (k a b e v : Nat) :
    step S (node k a b) e v ↔ body S k a b e v := by
  constructor
  · rintro ⟨k',a',b',h,hb⟩
    obtain ⟨rfl,rfl,rfl⟩ := (node_inj ..).mp h
    exact hb
  · exact fun h => ⟨k,a,b,rfl,h⟩

def ev : Nat → Nat → Nat → Nat → Prop
  | 0 => fun _ _ _ => False
  | i+1 => step (ev i)

def table (n q : Nat) : Prop := ∃ i c e v, q = query i c e v ∧ i ≤ n ∧ ev i c e v

theorem table_query (n i c e v : Nat) : table n (query i c e v) ↔ i ≤ n ∧ ev i c e v := by
  constructor
  · rintro ⟨i',c',e',v',h,hi,he⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (query_inj ..).mp h
    exact ⟨hi,he⟩
  · exact fun h => ⟨i,c,e,v,rfl,h.1,h.2⟩

def rhs (X : Nat → Prop) (n q : Nat) : Prop := ∃ i c e v j, q = query i c e v ∧ i < n+1 ∧ i = j+1 ∧
    step (fun c e v => X (query j c e v)) c e v

theorem table_rhs (n m : Nat) (h : n ≤ m+1) (q : Nat) : table n q ↔ rhs (table m) n q := by
  have eq (j : Nat) (hj : j ≤ m) : (fun c e v => table m (query j c e v)) = ev j := by
    funext c e v
    exact propext (by simp [table_query, hj])
  constructor
  · rintro ⟨i,c,e,v,hq,hi,he⟩
    cases i with
    | zero => exact False.elim he
    | succ j => exact ⟨j+1,c,e,v,j,hq,by omega,rfl,by rw [eq j (by omega)]; exact he⟩
  · rintro ⟨i,c,e,v,j,hq,hi,rfl,he⟩
    rw [eq j (by omega)] at he
    exact ⟨j+1,c,e,v,hq,by omega,he⟩

theorem table_unique (X : Nat → Prop) (n : Nat) (h : ∀ q, X q ↔ rhs X n q) : ∀ q, X q ↔ table n q := by
  have sr (i c e v : Nat) : X (query i c e v) ↔ i ≤ n ∧ ev i c e v := by
    induction i generalizing c e v with
    | zero =>
      rw [h]
      simp [rhs, query_inj, ev]
    | succ j ih =>
      have eq (hj : j ≤ n) : (fun c e v => X (query j c e v)) = ev j := by
        funext c e v
        exact propext (by rw [ih]; simp [hj])
      constructor
      · intro hx
        obtain ⟨i,c',e',v',k,he,hi,hk,hs⟩ := (h _).mp hx
        obtain ⟨rfl,rfl,rfl,rfl⟩ := (query_inj ..).mp he
        have : j = k := by omega
        subst k
        rw [eq (by omega)] at hs
        exact ⟨by omega,hs⟩
      · rintro ⟨hj,hs⟩
        exact (h _).mpr ⟨j+1,c,e,v,j,rfl,by omega,rfl,by rw [eq (by omega)]; exact hs⟩
  intro q
  constructor
  · intro hx
    obtain ⟨i,c,e,v,_,rfl,_,_,_⟩ := (h q).mp hx
    exact (table_query ..).mpr ((sr ..).mp hx)
  · rintro ⟨i,c,e,v,rfl,hi,he⟩
    exact (sr ..).mpr ⟨hi,he⟩

-- Formula templates indexed by binder depth.
abbrev T := Nat → ArithTerm
abbrev F := Nat → ArithForm

def vr (i : Nat) : T := fun d => .var (d-i-1)
def num (i : Nat) : T := fun _ => numeral i

def ta (a b : T) : T := fun d => .add (a d) (b d)
def tm (a b : T) : T := fun d => .mul (a d) (b d)
def pp (a b : T) : T := ta (tm (ta a b) (ta a b)) a

def nd (k a b : T) : T := pp k (pp a b)
def qu (i c e v : T) : T := pp i (pp c (pp e v))

def eqF (a b : T) : F := fun d => .eq (a d) (b d)
def ltF (a b : T) : F := fun d => .lt (a d) (b d)
def memF (a : T) : F := fun d => .mem 0 (a d)
def noF (f : F) : F := fun d => .not (f d)
def andF (f g : F) : F := fun d => .and (f d) (g d)
def orF (f g : F) : F := fun d => .or (f d) (g d)
def impF (f g : F) : F := fun d => .imp (f d) (g d)
def iffF (f g : F) : F := andF (impF f g) (impF g f)
def allF (f : T → F) : F := fun d => .all (f (vr d) (d+1))
def exF (f : T → F) : F := fun d => .ex (f (vr d) (d+1))

def ruleF (S : T → T → T → F) (k a b e v : T) : F :=
  orF (andF (eqF k (num 0)) (eqF v (num 0))) <|
  orF (andF (eqF k (num 1)) (exF fun x => andF (S a e x) (eqF v (ta x (num 1))))) <|
  orF (andF (eqF k (num 2)) (exF fun x => exF fun y => andF (S a e x) (andF (S b e y) (eqF v (ta x y))))) <|
  orF (andF (eqF k (num 3)) (exF fun x => exF fun y => andF (S a e x) (andF (S b e y) (eqF v (tm x y))))) <|
  orF (andF (eqF k (num 4)) (exF fun y => eqF e (pp v y))) <|
  orF (andF (eqF k (num 5)) (exF fun x => exF fun y => andF (eqF e (pp x y)) (S a y v))) <|
  orF (andF (eqF k (num 6)) (exF fun x => andF (S a e x) (andF (S b e x) (eqF v (num 0))))) <|
  orF (andF (eqF k (num 7)) (exF fun x => exF fun y => andF (S a e x) (andF (S b e y) (andF (ltF x y) (eqF v (num 0)))))) <|
  orF (andF (eqF k (num 8)) (andF (noF (S a e (num 0))) (eqF v (num 0)))) <|
  orF (andF (eqF k (num 9)) (andF (S a e (num 0)) (andF (S b e (num 0)) (eqF v (num 0))))) <|
  orF (andF (eqF k (num 10)) (andF (orF (S a e (num 0)) (S b e (num 0))) (eqF v (num 0)))) <|
  orF (andF (eqF k (num 11)) (andF (impF (S a e (num 0)) (S b e (num 0))) (eqF v (num 0)))) <|
  orF (andF (eqF k (num 12)) (andF (exF fun x => S a (pp x e) (num 0)) (eqF v (num 0))))
      (andF (eqF k (num 13)) (andF (allF fun x => S a (pp x e) (num 0)) (eqF v (num 0))))

def rhsF (n q : T) : F :=
  exF fun i => exF fun c => exF fun e => exF fun v => exF fun j =>
  andF (eqF q (qu i c e v)) <| andF (ltF i (ta n (num 1))) <|
  andF (eqF i (ta j (num 1))) <|
  exF fun k => exF fun a => exF fun b => andF (eqF c (nd k a b)) <|
  ruleF (fun c' e' v' => memF (qu j c' e' v')) k a b e v

def codeF : ArithForm := (allF fun q => iffF (memF q) (rhsF (vr 0) q)) 1

def nextF : ArithForm := rhsF (vr 0) (vr 1) 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem code_sem (X : Nat → Prop) (n : Nat) :
    ArithCodeSet codeF (fun _ => False) n X ↔ ∀ q, X q ↔ rhs X n q := by
  change (∀ q, (X q → rhs X n q) ∧ (rhs X n q → X q)) ↔ _
  exact forall_congr' fun _ => Iff.intro (fun h => ⟨h.1,h.2⟩) (fun h => ⟨h.mp,h.mpr⟩)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem next_sem (X : Nat → Prop) (n q : Nat) :
    Holds nextF (slot X) (envCons q (envCons n fun _ => 0)) ↔ rhs X n q := by rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem code_bound : UsesSetBound 1 codeF := by
  simp [codeF, rhsF, ruleF, allF, iffF, impF, andF, exF, orF, noF, eqF, ltF, memF, UsesSetBound]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem next_bound : UsesSetBound 1 nextF := by
  simp [nextF, rhsF, ruleF, allF, impF, andF, exF, orF, noF, eqF, ltF, memF, UsesSetBound]

theorem table_mem (n : Nat) : MinModel.Mem (table n) := by
  induction n with
  | zero =>
    refine ⟨bottom, fun q => ?_⟩
    simp only [bottom, Holds, evalTerm, Nat.lt_irrefl, iff_false]
    rintro ⟨i,c,e,v,_,hi,h⟩
    have : i=0 := by omega
    subst i
    exact h
  | succ n ih =>
    exact comp_one _ min_ac _ ih nextF next_bound (envCons (n+1) fun _ => 0) _
      (fun q => (next_sem _ _ _).trans (table_rhs _ _ (by omega) _).symm)

theorem table_code (n : Nat) : ArithCodeSet codeF (fun _ => False) n (table n) :=
  (code_sem ..).mpr (fun q => table_rhs n n (by omega) q)

def cpRel (a b c : Nat) := ∃ s, c=s+b ∧
    (2*s=(a+b)*(a+b+1) ∨ 2*s+1=(a+b)*(a+b+1))

theorem cpRel_iff (a b c : Nat) : cpRel a b c ↔ c = cantorPair a b := by
  unfold cpRel cantorPair
  generalize (a+b)*(a+b+1) = t
  constructor
  · rintro ⟨s, rfl, h | h⟩ <;> omega
  · intro h
    refine ⟨t/2,h,?_⟩
    omega

def cpF (a b c : T) : F := exF fun s =>
  let u := tm (ta a b) (ta (ta a b) (num 1))
  let w := tm (num 2) s
  andF (eqF c (ta s b)) (orF (eqF w u) (eqF (ta w (num 1)) u))

def singleF : ArithForm := (exF fun m => andF (cpF (num 0) m (vr 0)) (memF m)) 1

theorem single_bound : UsesSetBound 1 singleF := by
  simp [singleF, cpF, exF, andF, orF, eqF, memF, UsesSetBound]

theorem single_sem (X : Nat → Prop) (q : Nat) :
    Holds singleF (slot X) (envCons q fun _ => 0) ↔ ∃ m, q = cantorPair 0 m ∧ X m := by
  change (∃ m, cpRel 0 m q ∧ X m) ↔ _
  simp only [cpRel_iff]

theorem table_count (n : Nat) : IsCountableIn MinModel (ArithCodeSet codeF (fun _ => False) n) := by
  let E (q : Nat) := ∃ m, q = cantorPair 0 m ∧ table n m
  refine ⟨E, comp_one _ min_ac _ (table_mem n) singleF single_bound _ _ (single_sem _), ?_⟩
  intro X _ hX
  refine ⟨0, fun m => (table_unique _ _ ((code_sem ..).mp hX) m).trans ?_⟩
  change table n m ↔ ∃ m', cantorPair 0 m = cantorPair 0 m' ∧ table n m'
  simp [cp_inj]

def diagF : ArithForm := (noF (exF fun k => exF fun i => exF fun c => exF fun t =>
    andF (eqF (vr 0) (nd k i c)) <| andF (cpF k (qu i c (pp (vr 0) (num 0)) (num 0)) t) (memF t))) 1

def diag (E : Nat → Prop) (m : Nat) : Prop :=
  ¬ ∃ k i c, m = node k i c ∧ E (cantorPair k (query i c (p m 0) 0))

theorem diag_bound : UsesSetBound 1 diagF := by
  simp [diagF, cpF, noF, exF, andF, orF, eqF, memF, UsesSetBound]

theorem diag_sem (E : Nat → Prop) (m : Nat) : Holds diagF (slot E) (envCons m fun _ => 0) ↔ diag E m := by
  change (¬ ∃ k i c t, m = node k i c ∧ cpRel k (query i c (p m 0) 0) t ∧ E t) ↔ _
  simp only [diag, cpRel_iff]
  apply not_congr
  constructor
  · rintro ⟨k,i,c,t,hm,rfl,ht⟩
    exact ⟨k,i,c,hm,ht⟩
  · rintro ⟨k,i,c,hm,ht⟩
    exact ⟨k,i,c,_,hm,rfl,ht⟩

@[simp] theorem diag_node (E : Nat → Prop) (k i c : Nat) : diag E (node k i c) ↔
    ¬ E (cantorPair k (query i c (p (node k i c) 0) 0)) := by
  simp [diag]

def pack : List Nat → Nat
  | [] => 0
  | x::l => p x (pack l)
def le : List Nat → Nat → Nat
  | [] => fun _ => 0
  | x::l => envCons x (le l)

theorem pack_cons (x : Nat) (l : List Nat) : pack (x::l) = p x (pack l) := rfl

def vc : Nat → Nat
  | 0 => node 4 0 0
  | i+1 => node 5 (vc i) 0

def tc : ArithTerm → Nat
  | .var i => vc i
  | .zero => node 0 0 0
  | .succ t => node 1 (tc t) 0
  | .add t u => node 2 (tc t) (tc u)
  | .mul t u => node 3 (tc t) (tc u)

def fc : ArithForm → Nat
  | .eq t u => node 6 (tc t) (tc u)
  | .lt t u => node 7 (tc t) (tc u)
  | .mem _ _ => node 14 0 0
  | .not f => node 8 (fc f) 0
  | .and f g => node 9 (fc f) (fc g)
  | .or f g => node 10 (fc f) (fc g)
  | .imp f g => node 11 (fc f) (fc g)
  | .ex f => node 12 (fc f) 0
  | .all f => node 13 (fc f) 0

theorem vc_ok (i : Nat) : ∃ r, ∀ s ≥ r, ∀ l v, ev s (vc i) (pack l) v ↔ v = le l i := by
  induction i with
  | zero =>
    refine ⟨1, ?_⟩
    intro s hs l v
    cases s with
    | zero => omega
    | succ s =>
      cases l <;> simp [vc, ev, body, le, pack_cons, show pack [] = p 0 0 by rfl, envCons, eq_comm]
  | succ i ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨r+1, ?_⟩
    intro s hs l v
    cases s with
    | zero => omega
    | succ s =>
      have h := hr s (by omega)
      cases l <;> simp [vc, ev, body, le, pack_cons, show pack [] = p 0 0 by rfl, envCons, eq_comm, h]
      exact h [] v

theorem tc_ok (t : ArithTerm) : ∃ r, ∀ s ≥ r, ∀ l v, ev s (tc t) (pack l) v ↔ v = evalTerm t (le l) := by
  induction t with
  | var i => exact vc_ok i
  | zero =>
    refine ⟨1, ?_⟩
    intro s hs l v
    cases s with
    | zero => omega
    | succ s => simp [tc, ev, body, evalTerm]
  | succ t ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨r+1, ?_⟩
    intro s hs l v
    cases s with
    | zero => omega
    | succ s => simp [tc, ev, body, evalTerm, hr s (by omega : s ≥ r)]
  | add t u ih ih' | mul t u ih ih' =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨r',hr'⟩ := ih'
    refine ⟨r+r'+1, ?_⟩
    intro s hs l v
    cases s with
    | zero => omega
    | succ s => simp [tc, ev, body, evalTerm, hr s (by omega : s ≥ r), hr' s (by omega : s ≥ r')]

theorem fc_ok (f : ArithForm) : ∃ r, ∀ s ≥ r, ∀ l, ev s (fc f) (pack l) 0 ↔ Holds f (fun _ _ => False) (le l) := by
  induction f with
  | eq t u | lt t u =>
    obtain ⟨r,hr⟩ := tc_ok t
    obtain ⟨r',hr'⟩ := tc_ok u
    refine ⟨r+r'+1, ?_⟩
    intro s hs l
    cases s with
    | zero => omega
    | succ s => simp [fc, ev, body, Holds, hr s (by omega : s ≥ r), hr' s (by omega : s ≥ r')]
  | mem i t =>
    refine ⟨1, ?_⟩
    intro s hs l
    cases s with
    | zero => omega
    | succ s => simp [fc, ev, body, Holds]
  | not f ih | ex f ih | all f ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨r+1, ?_⟩
    intro s hs l
    cases s with
    | zero => omega
    | succ s => simp [fc, ev, body, Holds, le, ← pack_cons, hr s (by omega : s ≥ r)]
  | and f g ih ih' | or f g ih ih' | imp f g ih ih' =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨r',hr'⟩ := ih'
    refine ⟨r+r'+1, ?_⟩
    intro s hs l
    cases s with
    | zero => omega
    | succ s => simp [fc, ev, body, Holds, hr s (by omega : s ≥ r), hr' s (by omega : s ≥ r')]

theorem union_uncount : ¬ IsCountableIn MinModel (ArithCodeUnion codeF (fun _ => False)) := by
  rintro ⟨E,hE,hcover⟩
  have hd := comp_one _ min_ac E hE diagF diag_bound (fun _ => 0) _ (diag_sem E)
  obtain ⟨f,hf⟩ := hd
  obtain ⟨r,hr⟩ := fc_ok f
  obtain ⟨k,hk⟩ := hcover (table r) (table_mem r) ⟨r,table_code r⟩
  let m := node k r (fc f)
  let q := query r (fc f) (p m 0) 0
  have he : E (cantorPair k q) ↔ diag E m := by
    calc
      E (cantorPair k q) ↔ table r q := (hk q).symm
      _ ↔ ev r (fc f) (p m 0) 0 := by simp [q, table_query]
      _ ↔ Holds f (fun _ _ => False) (envCons m fun _ => 0) := hr r le_rfl [m]
      _ ↔ diag E m := (hf m).symm
  have hn := diag_node E k r (fc f)
  change diag E m ↔ ¬ E (cantorPair k q) at hn
  have hh := he.trans hn
  have hnot : ¬ E (cantorPair k q) := fun h => hh.mp h h
  exact hnot (hh.mpr hnot)

theorem union_count_full : IsCountableIn FullOmegaModel (ArithCodeUnion codeF (fun _ => False)) := by
  let E (q : Nat) := ∃ n m, q = cantorPair n m ∧ table n m
  refine ⟨E, trivial, ?_⟩
  rintro X _ ⟨n,h⟩
  refine ⟨n, fun m => (table_unique _ _ ((code_sem ..).mp h) m).trans ?_⟩
  change table n m ↔ ∃ i j, cantorPair n m = cantorPair i j ∧ table i j
  simp [cp_inj]

def flatF : ArithForm := (exF fun n => exF fun k => exF fun m => exF fun z => exF fun w => exF fun u =>
  andF (cpF n k z) <| andF (cpF z m (vr 0)) <| andF (cpF k m w) <| andF (cpF n w u) (memF u)) 1

def flat (U : Nat → Prop) (q : Nat) := ∃ n k m, q = cantorPair (cantorPair n k) m ∧ U (cantorPair n (cantorPair k m))

theorem flat_bound : UsesSetBound 1 flatF := by
  simp [flatF, cpF, exF, andF, orF, eqF, memF, UsesSetBound]

theorem flat_sem (U : Nat → Prop) (q : Nat) : Holds flatF (slot U) (envCons q fun _ => 0) ↔ flat U q := by
  change (∃ n k m z w u, cpRel n k z ∧ cpRel z m q ∧ cpRel k m w ∧ cpRel n w u ∧ U u) ↔ _
  simp only [cpRel_iff, flat]
  constructor
  · rintro ⟨n,k,m,z,w,u,rfl,h,rfl,rfl,hu⟩
    exact ⟨n,k,m,h,hu⟩
  · rintro ⟨n,k,m,h,hu⟩
    exact ⟨n,k,m,_,_,_,rfl,h,rfl,rfl,hu⟩

theorem uniform_ok (M : OmegaModel) (h : IsACA0Model M) (hu : HasUniformEnumerations M) : CountableUnionArithPrinciple M := by
  intro f P hb hP hc
  obtain ⟨U,hU,hcovers⟩ := hu f P hb hP hc
  refine ⟨flat U, comp_one _ h _ hU flatF flat_bound _ _ (flat_sem U), ?_⟩
  rintro X hX ⟨n,hn⟩
  obtain ⟨k,hk⟩ := hcovers n X hX hn
  refine ⟨cantorPair n k, fun m => (hk m).trans ?_⟩
  change U (cantorPair n (cantorPair k m)) ↔ flat U (cantorPair (cantorPair n k) m)
  simp [flat, cp_inj]

end OMAAux

open OMAAux

theorem OMA.solution : type_of% @OMA.S_mo_435160.main := by
  refine ⟨⟨MinModel,min_ac,min_le,?_,codeF,code_bound,?_,union_uncount,union_count_full⟩,?_,uniform_ok⟩
  · intro h
    exact union_uncount (h codeF (fun _ => False) (bound_mono _ 1 2 code_bound (by decide))
      ⟨bottom,fun _ => by simp [bottom, Holds, evalTerm]⟩ table_count)
  · exact fun n => ⟨⟨table n,table_mem n,table_code n,fun Y _ hY => table_unique Y n ((code_sem ..).mp hY)⟩,table_count n⟩
  · exact ⟨⟨fun _ => False,trivial⟩,fun _ _ _ _ _ _ => trivial⟩