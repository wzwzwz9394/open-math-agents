import Mathlib.ModelTheory.Satisfiability

/-!
# Is Z + Differentiable Functionality interpretable by ZFC?

Source: https://mathoverflow.net/questions/509868

Starting with Z minus Separation in first-order set theory, add a primitive constant `0` for the
empty set and, for each `n, i : ℕ`, a primitive total `(n + 1)`-ary function symbol `f^n_i` (taking
input `x` together with `n` parameters `w_0, ..., w_{n-1}`), indexed by an enumeration of all
formulas of `FOL(=, ∈)` whose free variables are all and only `x, y, w_0, ..., w_{n-1}`, together
with the universal closures of the axiom schemata of Attribution, Differentiability, and
Functionality. The question asks whether `Z + Differentiable Functionality` is interpretable by
`ZFC`.
-/

namespace OMA.S_mo_509868

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

/-- The single binary membership relation symbol `∈` of first-order set theory. -/
inductive SetRel : ℕ → Type
  | mem : SetRel 2

/-- The language `FOL(=, ∈)` of first-order set theory. -/
def setLang : Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := SetRel

/-- Function symbols of `Z + Differentiable Functionality`: constant `0` and `(n + 1)`-ary `f n i`
for `n, i : ℕ` (taking `x` and `n` parameters `w_0, ..., w_{n-1}`). -/
inductive ZDFFunc : ℕ → Type
  | zero : ZDFFunc 0
  | f (n i : ℕ) : ZDFFunc (n + 1)

/-- The language of `Z + Differentiable Functionality`. -/
def zdfLang : Language.{0, 0} where
  Functions := ZDFFunc
  Relations := SetRel

/-- Inclusion of `FOL(=, ∈)` into the language of `Z + Differentiable Functionality`. -/
def setToZDF : setLang →ᴸ zdfLang where
  onFunction := fun {_} e => Empty.elim e
  onRelation := fun {_} r => r

/-- Atomic membership formula `t₁ ∈ t₂`. -/
def memF {L : Language.{0, 0}} (mem : L.Relations 2) {α : Type} {k : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin k)) : L.BoundedFormula α k :=
  BoundedFormula.rel mem ![t₁, t₂]

/-- Bound variable `j : Fin k` as a term in `L.Term (α ⊕ Fin k)`. -/
def bvar {L : Language.{0, 0}} {α : Type} {k : ℕ} (j : Fin k) : L.Term (α ⊕ Fin k) :=
  Term.var (Sum.inr j)

/-- Iterated universal closure of a bounded formula with `n` bound variables. -/
def forallN {L : Language.{0, 0}} : ∀ {n : ℕ}, L.BoundedFormula Empty n → L.Sentence
  | 0, φ => φ
  | _ + 1, φ => forallN (BoundedFormula.all φ)

/-- Reindex free variables of `φ : L.Formula α` into `β ⊕ Fin k`. -/
def instFormula {L : Language.{0, 0}} {α β : Type} {k : ℕ}
    (φ : L.Formula α) (vs : α → β ⊕ Fin k) : L.BoundedFormula β k :=
  BoundedFormula.relabel vs φ

/-- Reindex bound variables of a bounded formula while keeping free variables fixed. -/
def mapBVar {L : Language.{0, 0}} {α : Type} :
    ∀ {m n : ℕ}, (Fin m → Fin n) → L.BoundedFormula α m → L.BoundedFormula α n
  | _, _, _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, _, g, BoundedFormula.equal t₁ t₂ =>
      BoundedFormula.equal (t₁.relabel (Sum.map id g)) (t₂.relabel (Sum.map id g))
  | _, _, g, BoundedFormula.rel R ts =>
      BoundedFormula.rel R (fun i => (ts i).relabel (Sum.map id g))
  | _, _, g, BoundedFormula.imp f₁ f₂ =>
      BoundedFormula.imp (mapBVar g f₁) (mapBVar g f₂)
  | _, _, g, BoundedFormula.all f =>
      BoundedFormula.all
        (mapBVar (Fin.lastCases (Fin.last _) (fun j => (g j).castSucc)) f)

/-- Tarski's parameter-free `FOL(=, ∈)` formula asserting that `z` is finite: every nonempty family
of subsets of `z` has a `⊆`-minimal element. -/
def isFiniteF {L : Language.{0, 0}} (mem : L.Relations 2) {α : Type} {k : ℕ}
    (z : Fin k) : L.BoundedFormula α k :=
  let b : ∀ {m : ℕ}, Fin m → L.Term (α ⊕ Fin m) := fun j => bvar j
  let fIdx : ∀ (d : ℕ), Fin (k + (d + 1)) := fun d => ⟨k, Nat.lt_add_of_pos_right (Nat.succ_pos d)⟩
  let zIdx : ∀ (d : ℕ), Fin (k + d) := fun d => ⟨z.1, Nat.lt_of_lt_of_le z.2 (Nat.le_add_right k d)⟩
  let s1 : ∀ (d : ℕ), Fin (k + (d + 2)) :=
    fun d => ⟨k + 1, Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos d)) k⟩
  let s2 : ∀ (d : ℕ), Fin (k + (d + 3)) :=
    fun d => ⟨k + 2, Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos d))) k⟩
  let s3 : Fin (k + 4) := ⟨k + 3, Nat.add_lt_add_left (Nat.lt_succ_self 3) k⟩
  ∀' (((∀' (memF mem (b (s1 0)) (b (fIdx 1)) ⟹
          ∀' (memF mem (b (s2 0)) (b (s1 1)) ⟹ memF mem (b (s2 0)) (b (zIdx 3))))) ⊓
        ∃' (memF mem (b (s1 0)) (b (fIdx 1)))) ⟹
      ∃' (memF mem (b (s1 0)) (b (fIdx 1)) ⊓
        ∀' (memF mem (b (s2 0)) (b (fIdx 2)) ⟹
          ((∀' (memF mem (b s3) (b (s2 1)) ⟹ memF mem (b s3) (b (s1 2)))) ⟹
            Term.bdEqual (b (s2 0)) (b (s1 1))))))

/-- Axiom of Extensionality in `FOL(=, ∈)`. -/
def extensionalityAx : setLang.Sentence :=
  ∀' ∀' ((∀' (memF SetRel.mem (bvar 2) (bvar 0) ⇔ memF SetRel.mem (bvar 2) (bvar 1))) ⟹
    Term.bdEqual (bvar 0) (bvar 1))

/-- Axiom of Empty Set in `FOL(=, ∈)`. -/
def emptySetAx : setLang.Sentence :=
  ∃' ∀' (∼(memF SetRel.mem (bvar 1) (bvar 0)))

/-- Axiom of Pairing in `FOL(=, ∈)`. -/
def pairingAx : setLang.Sentence :=
  ∀' ∀' ∃' ∀' (memF SetRel.mem (bvar 3) (bvar 2) ⇔
    (Term.bdEqual (bvar 3) (bvar 0) ⊔ Term.bdEqual (bvar 3) (bvar 1)))

/-- Axiom of Union in `FOL(=, ∈)`. -/
def unionAx : setLang.Sentence :=
  ∀' ∃' ∀' (memF SetRel.mem (bvar 2) (bvar 1) ⇔
    ∃' (memF SetRel.mem (bvar 3) (bvar 0) ⊓ memF SetRel.mem (bvar 2) (bvar 3)))

/-- Axiom of Power Set in `FOL(=, ∈)`. -/
def powersetAx : setLang.Sentence :=
  ∀' ∃' ∀' (memF SetRel.mem (bvar 2) (bvar 1) ⇔
    ∀' (memF SetRel.mem (bvar 3) (bvar 2) ⟹ memF SetRel.mem (bvar 3) (bvar 0)))

/-- Axiom of Infinity in `FOL(=, ∈)`. -/
def infinityAx : setLang.Sentence :=
  ∃' ((∃' (memF SetRel.mem (bvar 1) (bvar 0) ⊓ ∀' (∼(memF SetRel.mem (bvar 2) (bvar 1))))) ⊓
    ∀' (memF SetRel.mem (bvar 1) (bvar 0) ⟹
      ∃' (memF SetRel.mem (bvar 2) (bvar 0) ⊓
        ∀' (memF SetRel.mem (bvar 3) (bvar 2) ⇔
          (memF SetRel.mem (bvar 3) (bvar 1) ⊔ Term.bdEqual (bvar 3) (bvar 1))))))

/-- Axiom of Foundation (Regularity) in `FOL(=, ∈)`. -/
def foundationAx : setLang.Sentence :=
  ∀' ((∃' (memF SetRel.mem (bvar 1) (bvar 0))) ⟹
    ∃' (memF SetRel.mem (bvar 1) (bvar 0) ⊓
      ∼(∃' (memF SetRel.mem (bvar 2) (bvar 0) ⊓ memF SetRel.mem (bvar 2) (bvar 1)))))

/-- Axiom schema of Separation in `FOL(=, ∈)` (variable `0` is `x`, variables `1..k` are
parameters). -/
def separationAx (k : ℕ) (φ : setLang.Formula (Fin (k + 1))) : setLang.Sentence :=
  let pA : Fin (k + 3) := ⟨k, Nat.lt_add_of_pos_right (Nat.succ_pos 2)⟩
  let pB : Fin (k + 3) := ⟨k + 1, Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos 1)) k⟩
  let pX : Fin (k + 3) := ⟨k + 2, Nat.add_lt_add_left (Nat.lt_succ_self 2) k⟩
  let env : Fin (k + 1) → Empty ⊕ Fin (k + 3) :=
    Fin.cases (Sum.inr pX) (fun r => Sum.inr ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right k 3)⟩)
  forallN (∀' ∃' ∀' (memF SetRel.mem (bvar pX) (bvar pB) ⇔
    (memF SetRel.mem (bvar pX) (bvar pA) ⊓ instFormula φ env)))

/-- Axiom schema of Replacement in `FOL(=, ∈)` (variable `0` is `x`, `1` is `y`, `2..k+1` are
parameters). -/
def replacementAx (k : ℕ) (φ : setLang.Formula (Fin (k + 2))) : setLang.Sentence :=
  let envAt : ∀ {m : ℕ}, Fin m → Fin m → (k ≤ m) → Fin (k + 2) → Empty ⊕ Fin m :=
    fun x y hk => Fin.cases (Sum.inr x)
      (Fin.cases (Sum.inr y) (fun r => Sum.inr ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩))
  let h3 : k ≤ k + 3 := Nat.le_add_right k 3
  let h4 : k ≤ k + 4 := Nat.le_add_right k 4
  let k0_3 : Fin (k + 3) := ⟨k, Nat.lt_add_of_pos_right (Nat.succ_pos 2)⟩
  let k1_3 : Fin (k + 3) := ⟨k + 1, Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos 1)) k⟩
  let k2_3 : Fin (k + 3) := ⟨k + 2, Nat.add_lt_add_left (Nat.lt_succ_self 2) k⟩
  let k0_4 : Fin (k + 4) := ⟨k, Nat.lt_add_of_pos_right (Nat.succ_pos 3)⟩
  let k2_4 : Fin (k + 4) :=
    ⟨k + 2, Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.succ_pos 1)) k⟩
  let k3_4 : Fin (k + 4) := ⟨k + 3, Nat.add_lt_add_left (Nat.lt_succ_self 3) k⟩
  forallN
    ((∀' ∀' ∀' (instFormula φ (envAt k0_3 k1_3 h3) ⟹
        instFormula φ (envAt k0_3 k2_3 h3) ⟹ Term.bdEqual (bvar k1_3) (bvar k2_3))) ⟹
      ∀' ∃' ∀' (memF SetRel.mem (bvar k2_3) (bvar k1_3) ⇔
        ∃' (memF SetRel.mem (bvar k3_4) (bvar k0_4) ⊓ instFormula φ (envAt k3_4 k2_4 h4))))

/-- Axiom of Choice in `FOL(=, ∈)`: every family of nonempty pairwise disjoint sets admits a
transversal. -/
def choiceAx : setLang.Sentence :=
  ∀' (((∀' (memF SetRel.mem (bvar 1) (bvar 0) ⟹ ∃' (memF SetRel.mem (bvar 2) (bvar 1)))) ⊓
        ∀' ∀' (memF SetRel.mem (bvar 1) (bvar 0) ⟹ memF SetRel.mem (bvar 2) (bvar 0) ⟹
          (∃' (memF SetRel.mem (bvar 3) (bvar 1) ⊓ memF SetRel.mem (bvar 3) (bvar 2))) ⟹
          Term.bdEqual (bvar 1) (bvar 2))) ⟹
      ∃' ∀' (memF SetRel.mem (bvar 2) (bvar 0) ⟹
        ∃' ((memF SetRel.mem (bvar 3) (bvar 2) ⊓ memF SetRel.mem (bvar 3) (bvar 1)) ⊓
          ∀' ((memF SetRel.mem (bvar 4) (bvar 2) ⊓ memF SetRel.mem (bvar 4) (bvar 1)) ⟹
            Term.bdEqual (bvar 4) (bvar 3)))))

/-- The first-order theory `ZFC` in `FOL(=, ∈)`. -/
def zfcTheory : setLang.Theory :=
  {extensionalityAx, emptySetAx, pairingAx, unionAx, powersetAx, infinityAx, foundationAx,
    choiceAx} ∪
  {σ | ∃ (k : ℕ) (φ : setLang.Formula (Fin (k + 1))), σ = separationAx k φ} ∪
  {σ | ∃ (k : ℕ) (φ : setLang.Formula (Fin (k + 2))), σ = replacementAx k φ}

/-- The constant term `0` of `zdfLang`. -/
def zeroT {α : Type} {k : ℕ} : zdfLang.Term (α ⊕ Fin k) :=
  Term.func ZDFFunc.zero ![]

/-- Defining axiom for the primitive empty-set constant `0`: `∀ z, z ∉ 0`. -/
def zeroEmptyAx : zdfLang.Sentence :=
  ∀' (∼(memF SetRel.mem (bvar 0) zeroT))

/-- Axiom of Infinity in `zdfLang` using the primitive empty-set constant `0`. -/
def zdfInfinityAx : zdfLang.Sentence :=
  ∃' (memF SetRel.mem zeroT (bvar 0) ⊓
    ∀' (memF SetRel.mem (bvar 1) (bvar 0) ⟹
      ∃' (memF SetRel.mem (bvar 2) (bvar 0) ⊓
        ∀' (memF SetRel.mem (bvar 3) (bvar 2) ⇔
          (memF SetRel.mem (bvar 3) (bvar 1) ⊔ Term.bdEqual (bvar 3) (bvar 1))))))

/-- Instantiate `φ(x, y, w_0, ..., w_{n-1}) : setLang.Formula (Fin (n + 2))` in `zdfLang` with
bound variables `0..n-1` bound to `w_0..w_{n-1}` and `x, y : Fin m` (for `n ≤ m`). -/
def instParamF {n m : ℕ} (φ : setLang.Formula (Fin (n + 2)))
    (x y : Fin m) (h : n ≤ m) : zdfLang.BoundedFormula Empty m :=
  setToZDF.onBoundedFormula (instFormula φ
    (Fin.cases (Sum.inr x)
      (Fin.cases (Sum.inr y) (fun r => Sum.inr ⟨r.1, Nat.lt_of_lt_of_le r.2 h⟩))))

/-- Term `f^n_i(x, w_0, ..., w_{n-1})` in `zdfLang` with `w_r` as bound variable `r`. -/
def fAppT (n i : ℕ) {m : ℕ} (x : Fin m) (h : n ≤ m) : zdfLang.Term (Empty ⊕ Fin m) :=
  Term.func (ZDFFunc.f n i)
    (Fin.cons (bvar x) (fun r : Fin n => bvar ⟨r.1, Nat.lt_of_lt_of_le r.2 h⟩))

/-- Totality formula `∀ x, ∃ y, φ(x, y, w_0, ..., w_{n-1})`. -/
def isTotalF {n : ℕ} (φ : setLang.Formula (Fin (n + 2))) : zdfLang.BoundedFormula Empty n :=
  let x : Fin (n + 2) := ⟨n, Nat.lt_add_of_pos_right (Nat.succ_pos 1)⟩
  let y : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  ∀' ∃' instParamF φ x y (Nat.le_add_right n 2)

/-- Attribution axiom for `f^n_i` and `φ_i(x, y, w_0, ..., w_{n-1})`. -/
def attributionAx (n i : ℕ) (φ : setLang.Formula (Fin (n + 2))) : zdfLang.Sentence :=
  let h1 : n ≤ n + 1 := Nat.le_add_right n 1
  let h2 : n ≤ n + 2 := Nat.le_add_right n 2
  let x1 : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let x2 : Fin (n + 2) := ⟨n, Nat.lt_add_of_pos_right (Nat.succ_pos 1)⟩
  let y2 : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  forallN
    ((isTotalF φ ⟹
        ∀' ∀' (Term.bdEqual (fAppT n i x2 h2) (bvar y2) ⟹ instParamF φ x2 y2 h2)) ⊓
      ((∼(isTotalF φ)) ⟹ ∀' Term.bdEqual (fAppT n i x1 h1) zeroT))

/-- Differentiability axiom for `f^n_i, f^n_j` and `φ_i, φ_j` (universally closed over all
parameters `w_0, ..., w_{n-1}`). -/
def differentiabilityAx (n i j : ℕ)
    (φ ψ : setLang.Formula (Fin (n + 2))) : zdfLang.Sentence :=
  let h1 : n ≤ n + 1 := Nat.le_add_right n 1
  let h3 : n ≤ n + 3 := Nat.le_add_right n 3
  let z1 : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let z2 : Fin (n + 2) := ⟨n, Nat.lt_add_of_pos_right (Nat.succ_pos 1)⟩
  let x2 : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  let x3 : Fin (n + 3) := ⟨n + 1, Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos 1)) n⟩
  let y3 : Fin (n + 3) := ⟨n + 2, Nat.add_lt_add_left (Nat.lt_succ_self 2) n⟩
  forallN
    (((isTotalF φ ⊓ isTotalF ψ) ⊓
        ∼(∃' (isFiniteF SetRel.mem z1 ⊓
          ∀' ((∼(∀' (instParamF φ x3 y3 h3 ⇔ instParamF ψ x3 y3 h3))) ⟹
            memF SetRel.mem (bvar x2) (bvar z2))))) ⟹
      ∼(∀' Term.bdEqual (fAppT n i z1 h1) (fAppT n j z1 h1)))

/-- Functionality axiom for `f^n_i` (universally closed over all parameters `w_0, ..., w_{n-1}`). -/
def functionalityAx (n i : ℕ) : zdfLang.Sentence :=
  let h4 : n ≤ n + 4 := Nat.le_add_right n 4
  let a4 : Fin (n + 4) := ⟨n, Nat.lt_add_of_pos_right (Nat.succ_pos 3)⟩
  let b3 : Fin (n + 3) := ⟨n + 1, Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos 1)) n⟩
  let y3 : Fin (n + 3) := ⟨n + 2, Nat.add_lt_add_left (Nat.lt_succ_self 2) n⟩
  let y4 : Fin (n + 4) := ⟨n + 2, Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.succ_pos 1)) n⟩
  let x4 : Fin (n + 4) := ⟨n + 3, Nat.add_lt_add_left (Nat.lt_succ_self 3) n⟩
  forallN
    (∀' ∃' ∀' (memF SetRel.mem (bvar y3) (bvar b3) ⇔
      ∃' (memF SetRel.mem (bvar x4) (bvar a4) ⊓ Term.bdEqual (bvar y4) (fAppT n i x4 h4))))

/-- For each `n : ℕ`, `enum n` enumerates all and only the formulas in `FOL(=, ∈)` whose free
variables are all and only `x, y, w_0, ..., w_{n-1}` (indexed by `Fin (n + 2)`). -/
def IsFormulaEnumeration (enum : (n : ℕ) → ℕ → setLang.Formula (Fin (n + 2))) : Prop :=
  ∀ n : ℕ,
    (∀ i : ℕ, (enum n i).freeVarFinset = Finset.univ) ∧
    (∀ φ : setLang.Formula (Fin (n + 2)), φ.freeVarFinset = Finset.univ → ∃ i : ℕ, enum n i = φ)

/-- The theory `Z + Differentiable Functionality` associated to an enumeration `enum`. -/
def zDiffFuncTheory (enum : (n : ℕ) → ℕ → setLang.Formula (Fin (n + 2))) : zdfLang.Theory :=
  {setToZDF.onSentence extensionalityAx, zeroEmptyAx, setToZDF.onSentence pairingAx,
    setToZDF.onSentence unionAx, setToZDF.onSentence powersetAx, zdfInfinityAx,
    setToZDF.onSentence foundationAx} ∪
  {σ | ∃ n i : ℕ, σ = attributionAx n i (enum n i)} ∪
  {σ | ∃ n i j : ℕ, σ = differentiabilityAx n i j (enum n i) (enum n j)} ∪
  {σ | ∃ n i : ℕ, σ = functionalityAx n i}

/-- A parameter-free first-order relative interpretation of `L₁` in `L₂` (with relativized domain
and definable congruence `eqv`, translating relations and functions to formulas). -/
structure RelInterpretation (L₁ L₂ : Language.{0, 0}) where
  domain : L₂.Formula (Fin 1)
  eqv : L₂.Formula (Fin 2)
  onRel : ∀ {k : ℕ}, L₁.Relations k → L₂.Formula (Fin k)
  onFunc : ∀ {k : ℕ}, L₁.Functions k → L₂.Formula (Fin (k + 1))

/-- Wrap `body` in `k` relativized existential quantifiers `∃ u_0 ... u_{k-1} ∈ domain`. -/
def existsDomN {L : Language.{0, 0}} (dom : L.Formula (Fin 1)) {α : Type} {m : ℕ} :
    ∀ (k : ℕ), L.BoundedFormula α (m + k) → L.BoundedFormula α m
  | 0, body => body
  | k + 1, body =>
      existsDomN dom k
        (∃' (instFormula dom (fun _ => Sum.inr (Fin.last (m + k))) ⊓ body))

/-- Wrap a formula `body` in `k` relativized universal quantifiers `∀ u_0 ... u_{k-1} ∈ domain`. -/
def forallDomN {L : Language.{0, 0}} (dom : L.Formula (Fin 1)) :
    ∀ {k : ℕ}, L.BoundedFormula Empty k → L.Sentence
  | 0, body => body
  | _ + 1, body =>
      forallDomN dom (∀' (instFormula dom (fun _ => Sum.inr (Fin.last _)) ⟹ body))

/-- Big conjunction over `r : Fin k`. -/
def conjFin {L : Language.{0, 0}} {α : Type} {m : ℕ} :
    ∀ {k : ℕ}, (Fin k → L.BoundedFormula α m) → L.BoundedFormula α m
  | 0, _ => ⊤
  | _ + 1, fs => conjFin (fun r => fs r.castSucc) ⊓ fs (Fin.last _)

/-- Translate a term `t : L₁.Term (α ⊕ Fin m)` into a formula asserting that `t` evaluates to the
designated bound variable `out : Fin (m + 1)`. -/
def RelInterpretation.translateTerm {L₁ L₂ : Language.{0, 0}} (I : RelInterpretation L₁ L₂)
    {α : Type} {m : ℕ} : L₁.Term (α ⊕ Fin m) → L₂.BoundedFormula α (m + 1)
  | Term.var v =>
      instFormula I.eqv
        (Fin.cases (Sum.map id Fin.castSucc v) (fun _ => Sum.inr (Fin.last m)))
  | @Term.func _ _ k f ts =>
      let argVar : Fin k → Fin (m + 1 + k) :=
        fun r => ⟨m + 1 + r.1, Nat.add_lt_add_left r.2 (m + 1)⟩
      let outVar : Fin (m + 1 + k) :=
        ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right (m + 1) k)⟩
      let liftArg : Fin k → L₂.BoundedFormula α (m + 1 + k) := fun r =>
        mapBVar
          (Fin.lastCases (argVar r)
            (fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2
              (Nat.le_trans (Nat.le_succ m) (Nat.le_add_right (m + 1) k))⟩))
          (I.translateTerm (ts r))
      existsDomN I.domain k
        (conjFin liftArg ⊓
          instFormula (I.onFunc f) (Fin.lastCases (Sum.inr outVar) (fun r => Sum.inr (argVar r))))

/-- Syntactic translation of an `L₁`-formula under a relative interpretation `I`. -/
def RelInterpretation.translateFormula {L₁ L₂ : Language.{0, 0}} (I : RelInterpretation L₁ L₂)
    {α : Type} : ∀ {m : ℕ}, L₁.BoundedFormula α m → L₂.BoundedFormula α m
  | _, BoundedFormula.falsum => ⊥
  | m, BoundedFormula.equal t₁ t₂ =>
      let u0 : Fin (m + 2) := ⟨m, Nat.lt_add_of_pos_right (Nat.succ_pos 1)⟩
      let u1 : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      let e1 : L₂.BoundedFormula α (m + 2) :=
        mapBVar (Fin.lastCases u0 (fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right m 2)⟩))
          (I.translateTerm t₁)
      let e2 : L₂.BoundedFormula α (m + 2) :=
        mapBVar (Fin.lastCases u1 (fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right m 2)⟩))
          (I.translateTerm t₂)
      existsDomN I.domain 2
        ((e1 ⊓ e2) ⊓ instFormula I.eqv (Fin.cases (Sum.inr u0) (fun _ => Sum.inr u1)))
  | m, @BoundedFormula.rel _ _ _ k R ts =>
      let argVar : Fin k → Fin (m + k) := fun r => ⟨m + r.1, Nat.add_lt_add_left r.2 m⟩
      let liftArg : Fin k → L₂.BoundedFormula α (m + k) := fun r =>
        mapBVar
          (Fin.lastCases (argVar r)
            (fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right m k)⟩))
          (I.translateTerm (ts r))
      existsDomN I.domain k
        (conjFin liftArg ⊓ instFormula (I.onRel R) (fun r => Sum.inr (argVar r)))
  | _, BoundedFormula.imp φ₁ φ₂ => I.translateFormula φ₁ ⟹ I.translateFormula φ₂
  | m, BoundedFormula.all φ =>
      ∀' (instFormula I.domain (fun _ => Sum.inr (Fin.last m)) ⟹ I.translateFormula φ)

/-- Domain nonemptiness, equivalence-relation, congruence, and totality/uniqueness conditions
required of a relative interpretation `I : RelInterpretation L₁ L₂`. -/
def RelInterpretation.conditions {L₁ L₂ : Language.{0, 0}}
    (I : RelInterpretation L₁ L₂) : L₂.Theory :=
  let domNonempty : L₂.Sentence := ∃' instFormula I.domain (fun _ => Sum.inr (0 : Fin 1))
  let eqvRefl : L₂.Sentence :=
    forallDomN I.domain (instFormula I.eqv (fun _ => Sum.inr (0 : Fin 1)))
  let eqvSymm : L₂.Sentence :=
    forallDomN I.domain
      (instFormula I.eqv (Fin.cases (Sum.inr (0 : Fin 2)) (fun _ => Sum.inr (1 : Fin 2))) ⟹
        instFormula I.eqv (Fin.cases (Sum.inr (1 : Fin 2)) (fun _ => Sum.inr (0 : Fin 2))))
  let eqvTrans : L₂.Sentence :=
    forallDomN I.domain
      (instFormula I.eqv (Fin.cases (Sum.inr (0 : Fin 3)) (fun _ => Sum.inr (1 : Fin 3))) ⟹
        instFormula I.eqv (Fin.cases (Sum.inr (1 : Fin 3)) (fun _ => Sum.inr (2 : Fin 3))) ⟹
        instFormula I.eqv (Fin.cases (Sum.inr (0 : Fin 3)) (fun _ => Sum.inr (2 : Fin 3))))
  let relCong : Set L₂.Sentence :=
    {ψ | ∃ (k : ℕ) (R : L₁.Relations k),
      let x : Fin k → Fin (k + k) := fun r => ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right k k)⟩
      let y : Fin k → Fin (k + k) := fun r => ⟨k + r.1, Nat.add_lt_add_left r.2 k⟩
      ψ = forallDomN I.domain
        (conjFin (fun r => instFormula I.eqv (Fin.cases (Sum.inr (x r)) (fun _ => Sum.inr (y r)))) ⟹
          instFormula (I.onRel R) (fun r => Sum.inr (x r)) ⟹
          instFormula (I.onRel R) (fun r => Sum.inr (y r)))}
  let funcTotal : Set L₂.Sentence :=
    {ψ | ∃ (k : ℕ) (f : L₁.Functions k),
      let x1 : Fin k → Fin (k + 1) := fun r => ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_succ k)⟩
      let x2 : Fin k → Fin (k + 2) := fun r => ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right k 2)⟩
      let y1 : Fin (k + 2) := ⟨k, Nat.lt_add_of_pos_right (Nat.succ_pos 1)⟩
      let y2 : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
      ψ = forallDomN I.domain
        (∃' (instFormula I.domain (fun _ => Sum.inr (Fin.last k)) ⊓
          (instFormula (I.onFunc f)
              (Fin.lastCases (Sum.inr (Fin.last k)) (fun r => Sum.inr (x1 r))) ⊓
            ∀' (instFormula I.domain (fun _ => Sum.inr y2) ⟹
              instFormula (I.onFunc f) (Fin.lastCases (Sum.inr y2) (fun r => Sum.inr (x2 r))) ⟹
              instFormula I.eqv (Fin.cases (Sum.inr y1) (fun _ => Sum.inr y2))))))}
  let funcCong : Set L₂.Sentence :=
    {ψ | ∃ (k : ℕ) (f : L₁.Functions k),
      let x : Fin k → Fin (k + k + 2) := fun r =>
        ⟨r.1, Nat.lt_of_lt_of_le r.2
          (Nat.le_trans (Nat.le_add_right k k) (Nat.le_add_right (k + k) 2))⟩
      let y : Fin k → Fin (k + k + 2) := fun r =>
        ⟨k + r.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 k) (Nat.le_add_right (k + k) 2)⟩
      let u : Fin (k + k + 2) := ⟨k + k, Nat.lt_add_of_pos_right (Nat.succ_pos 1)⟩
      let v : Fin (k + k + 2) := ⟨k + k + 1, Nat.lt_succ_self (k + k + 1)⟩
      ψ = forallDomN I.domain
        ((conjFin (fun r =>
              instFormula I.eqv (Fin.cases (Sum.inr (x r)) (fun _ => Sum.inr (y r)))) ⊓
            instFormula I.eqv (Fin.cases (Sum.inr u) (fun _ => Sum.inr v))) ⟹
          instFormula (I.onFunc f) (Fin.lastCases (Sum.inr u) (fun r => Sum.inr (x r))) ⟹
          instFormula (I.onFunc f) (Fin.lastCases (Sum.inr v) (fun r => Sum.inr (y r))))}
  {domNonempty, eqvRefl, eqvSymm, eqvTrans} ∪ relCong ∪ funcTotal ∪ funcCong

/-- A first-order theory `T₁` is interpretable by `T₂` if there is a parameter-free relative
interpretation `I` whose admissibility conditions and translated `T₁`-axioms are all first-order
consequences of `T₂` (equivalently, provable in `T₂` by completeness). -/
def IsInterpretable {L₁ L₂ : Language.{0, 0}} (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∃ I : RelInterpretation L₁ L₂,
    (∀ ψ ∈ I.conditions, T₂ ⊨ᵇ ψ) ∧
    (∀ σ ∈ T₁, T₂ ⊨ᵇ I.translateFormula σ)

theorem main :
    ∀ enum : (n : ℕ) → ℕ → setLang.Formula (Fin (n + 2)),
      IsFormulaEnumeration enum →
      IsInterpretable (zDiffFuncTheory enum) zfcTheory := by
  sorry

end OMA.S_mo_509868
