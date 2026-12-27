import OMAStatements.S_oeis_a240821
namespace Cex

def K : ℕ := 3619889004165959622569819385257915469387873088870256887612944748400
def U : ℕ := 1239361466965813356414172946831155255052277429769404485564812318763
def I : ℕ := 56*K+U
abbrev Cache := Std.HashMap ℕ ℕ

def compute (k : ℕ) : ℕ → ℕ → StateM Cache ℕ
  | 0, _ => return 0
  | depth+1, i => do
    if i ≤ 2*k then return i
    if let some v := (← get)[i]? then return v
    let p ← compute k depth (i-k)
    let q ← compute k depth (i-2*k)
    let a ← compute k depth (i-p)
    let b ← compute k depth (i-q)
    modify (·.insert i (a+b))
    return a+b

inductive Tree where
  | nil
  | node (key num : ℕ) (left right : Tree)
  deriving Lean.ToExpr

def build (a : Array (ℕ × ℕ)) : ℕ → ℕ → ℕ → Tree
  | 0, _, _ => .nil
  | d+1, l, r =>
    if l ≥ r then .nil else
      let m := (l+r)/2
      let p := a[m]!
      .node p.1 p.2 (build a d l m) (build a d (m+1) r)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def table : Tree := eval% (let m := ((compute K 180 I).run {}).2; let a := (m.toList.mergeSort (fun p q => p.1 ≤ q.1)).toArray; build a 20 0 a.size)

def find (i : ℕ) : Tree → ℕ
  | .nil => 0
  | .node j v l r => if i < j then find i l else if j < i then find i r else v

def value (t : Tree) (i : ℕ) : ℕ := if i ≤ 2*K then i else find i t

def rowOK (t : Tree) (i v : ℕ) : Prop :=
  let p := value t (i-K)
  let q := value t (i-2*K)
  let a := value t (i-p)
  let b := value t (i-q)
  0 < p ∧ p < i ∧ 0 < q ∧ q < i ∧ 0 < a ∧ 0 < b ∧ v = a+b
instance (t : Tree) (i v : ℕ) : Decidable (rowOK t i v) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def checked (t : Tree) : Tree → Bool
  | .nil => true
  | .node i v l r => decide (rowOK t i v) && checked t l && checked t r

lemma find_ok (t : Tree) (i : ℕ) (s : Tree) (ok : checked t s = true) (hp : 0 < find i s) : rowOK t i (find i s) := by
  induction s with
  | nil => simp [find] at hp
  | node j v l r il ir =>
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases hl : i < j
    · simp only [find, if_pos hl] at hp ⊢
      exact il ok.1.2 hp
    · by_cases hr : j < i
      · simp only [find, if_neg hl, if_pos hr] at hp ⊢
        exact ir ok.2 hp
      · have he : i = j := by omega
        subst j
        simpa [find] using ok.1.1

lemma sound (t : Tree) (ok : checked t t = true) {f : ℕ → ℕ}
    (h0 : ∀ i, 1 ≤ i → i ≤ 2*K → f i = i)
    (hs : ∀ i, 2*K < i → f i = f (i-f (i-K))+f (i-f (i-2*K))) :
    ∀ i, 0 < value t i → f i = value t i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hp
    by_cases hl : i ≤ 2*K
    · simp only [value, if_pos hl] at hp ⊢
      exact h0 i hp hl
    · simp only [value, if_neg hl] at hp ⊢
      obtain ⟨pp,pi,qp,qi,ap,bp,eq⟩ := find_ok t i t ok hp
      have hK : 0 < K := by decide
      have ep := ih (i-K) (by omega) pp
      have eq' := ih (i-2*K) (by omega) qp
      have ea := ih (i-value t (i-K)) (by omega) ap
      have eb := ih (i-value t (i-2*K)) (by omega) bp
      rw [hs i (by omega), ep, eq', ea, eb, eq]

set_option maxHeartbeats 10000000 in
lemma valid : checked table table = true := by decide +kernel
lemma spike : I + K ≤ value table I := by decide +kernel
end Cex

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a240821.main) := by
  intro h
  obtain ⟨f,h0,hs⟩ := (h (2*Cex.K) Cex.K (by decide) (by unfold Cex.K; omega)).2 (Or.inl rfl)
  have hx := (hs (Cex.I+Cex.K) (by unfold Cex.I Cex.K Cex.U; decide)).1
  rw [Nat.add_sub_cancel] at hx
  have hl := Cex.spike
  have hk : 0 < Cex.K := by decide
  have hf := Cex.sound Cex.table Cex.valid h0 (fun i hi => (hs i hi).2.2) Cex.I (by omega)
  omega