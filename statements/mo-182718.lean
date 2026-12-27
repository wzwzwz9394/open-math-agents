import Mathlib

/-!
# Upper bound on ranks of well-founded trees in SKIΩ calculus

Source: https://mathoverflow.net/questions/182718

SKIΩ calculus extends standard SKI combinatory logic with an oracle combinator `Ω` taking three
arguments: `Ω x y z` reduces to `y` if `x` eventually reduces to the lone combinator `I`, and to
`z` otherwise. Under standard leftmost-outermost normal-order reduction, the transfinite rank of a
tree is defined by recursion on ordinals: a tree has rank `0` if it never makes an oracle query,
and rank `α` if every oracle query it makes is on a tree of rank `< α`. A tree is well-founded if
it has some ordinal rank, and its proper (minimal) rank is the least such ordinal.

We formalize the exact answer: the least ordinal which is not the proper rank of any well-founded
SKIΩ tree—equivalently, the least ordinal `α` such that every well-founded tree has rank `< α`—is
the Church–Kleene ordinal `ω₁^CK`, the least non-computable ordinal.
-/

namespace OMA.S_mo_182718

/-- An SKIΩ combinator tree. -/
inductive Tree : Type
  | S : Tree
  | K : Tree
  | I : Tree
  | Ω : Tree
  | app : Tree → Tree → Tree
  deriving DecidableEq

/-- The result of a single leftmost-outermost normal-order reduction step with a partial oracle. -/
inductive StepResult : Type
  | normal : StepResult
  | ok : Tree → StepResult
  | bad : StepResult
  deriving DecidableEq

/-- One step of leftmost-outermost normal-order reduction relative to a partial oracle `O`.
The oracle returns `some true` for trees of smaller rank that reduce to `I`, `some false` for
trees of smaller rank that do not reduce to `I`, and `none` for unranked queries. -/
def step (O : Tree → Option Bool) : Tree → StepResult
  | .S => .normal
  | .K => .normal
  | .I => .normal
  | .Ω => .normal
  | .app .I x => .ok x
  | .app (.app .K x) _ => .ok x
  | .app (.app (.app .S x) y) z => .ok (.app (.app x z) (.app y z))
  | .app (.app (.app .Ω x) y) z =>
      match O x with
      | some true => .ok y
      | some false => .ok z
      | none => .bad
  | .app f x =>
      match step O f with
      | .ok f' => .ok (.app f' x)
      | .bad => .bad
      | .normal =>
          match step O x with
          | .ok x' => .ok (.app f x')
          | .bad => .bad
          | .normal => .normal

/-- Evaluation state for iterated normal-order reduction. -/
inductive EvalState : Type
  | running : Tree → EvalState
  | halted : Tree → EvalState
  | stuck : EvalState
  deriving DecidableEq

/-- Advance an evaluation state by one reduction step. -/
def advance (O : Tree → Option Bool) : EvalState → EvalState
  | .running t =>
      match step O t with
      | .ok t' => .running t'
      | .normal => .halted t
      | .bad => .stuck
  | .halted t => .halted t
  | .stuck => .stuck

/-- Result of iterating `advance O` for `n` steps from `t`. -/
def evalN (O : Tree → Option Bool) (n : ℕ) (t : Tree) : EvalState :=
  (advance O)^[n] (.running t)

open Classical in
/-- Transfinite stage `(P α, N α)` of well-founded SKIΩ trees of rank `≤ α`:
`P α` consists of trees whose reduction using only oracle queries of rank `< α` reaches lone `I`,
and `N α` consists of trees whose reduction never makes an unranked query and never reaches `I`. -/
noncomputable def rankPair : Ordinal.{0} → Set Tree × Set Tree :=
  WellFounded.fix Ordinal.lt_wf fun α ih =>
    let P_lt : Set Tree := {x | ∃ (β : Ordinal.{0}) (h : β < α), x ∈ (ih β h).1}
    let N_lt : Set Tree := {x | ∃ (β : Ordinal.{0}) (h : β < α), x ∈ (ih β h).2}
    let O : Tree → Option Bool := fun x =>
      if x ∈ P_lt then some true
      else if x ∈ N_lt then some false
      else none
    ({t | ∃ n : ℕ, evalN O n t = .halted .I},
     {t | (∀ n : ℕ, evalN O n t ≠ .stuck) ∧ ¬ ∃ n : ℕ, evalN O n t = .halted .I})

/-- A tree `t` has rank `α` if its reduction only ever queries `Ω` on trees of rank `< α`. -/
def HasRank (α : Ordinal.{0}) (t : Tree) : Prop :=
  t ∈ (rankPair α).1 ∪ (rankPair α).2

/-- A tree is well-founded if it has some ordinal rank. -/
def IsWellFounded (t : Tree) : Prop :=
  ∃ α : Ordinal.{0}, HasRank α t

/-- The proper (minimal) rank of a tree. -/
noncomputable def properRank (t : Tree) : Ordinal.{0} :=
  sInf {α : Ordinal.{0} | HasRank α t}

/-- An ordinal `α` is computable (recursive) if it is the order type of a computable
well-ordering on a computable subset of `ℕ`. -/
def IsComputableOrdinal (α : Ordinal.{0}) : Prop :=
  ∃ (D : ℕ → Bool) (lt : ℕ → ℕ → Bool),
    Computable D ∧ Computable₂ lt ∧
    ∃ (wo : IsWellOrder {n : ℕ // D n = true} (fun a b => lt a.1 b.1 = true)),
      @Ordinal.type _ _ wo = α

/-- The Church–Kleene ordinal `ω₁^CK`: the least non-computable ordinal. -/
noncomputable def omega1CK : Ordinal.{0} :=
  sInf {α : Ordinal.{0} | ¬ IsComputableOrdinal α}

/-- The set of proper ranks of well-founded SKIΩ trees is precisely the initial segment
`{α | α < omega1CK}`. In particular, `omega1CK` is both the least ordinal that is not the proper
rank of any well-founded tree and the least ordinal strictly bounding the ranks of all
well-founded trees. -/
theorem main :
    (∀ t : Tree, IsWellFounded t → properRank t < omega1CK) ∧
    (∀ α : Ordinal.{0}, α < omega1CK → ∃ t : Tree, IsWellFounded t ∧ properRank t = α) ∧
    sInf {α : Ordinal.{0} | ¬ ∃ t : Tree, IsWellFounded t ∧ properRank t = α} = omega1CK ∧
    sInf {α : Ordinal.{0} | ∀ t : Tree, IsWellFounded t → ∃ β < α, HasRank β t} = omega1CK := by
  sorry

end OMA.S_mo_182718
