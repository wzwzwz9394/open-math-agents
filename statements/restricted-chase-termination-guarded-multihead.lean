import Mathlib

/-!
# Decidability of all-instances restricted chase termination for guarded multi-head TGDs

Source: https://proceedings.kr.org/2025/34/
Credit: @sbkoth

Open problem (`CT^res_∀∀(guarded)`): given a finite set `T` of guarded (possibly multi-head)
tuple-generating dependencies (existential rules), is it decidable whether for every finite
database `D`, every fair restricted (standard) chase derivation of `D` with respect to `T`
terminates in finitely many steps?

Conventions:
* A relational schema has `numRels` relation symbols (`Fin numRels`) with arities
  `arity : Fin numRels → ℕ`. Atoms hold variable (or domain) IDs in `ℕ`.
* A TGD `r` has a list of body atoms `r.body` and a list of head atoms `r.head` (multi-head
  allows `r.head.length > 1`). It is *guarded* if some body atom contains every variable
  occurring anywhere in `r.body`.
* A trigger `(r, h)` is active in instance `I` if `h` maps all body atoms of `r` into `I`,
  and no extension `h'` agreeing with `h` on all body variables maps all head atoms of `r`
  into `I`.
* Applying an active trigger adds the head atoms under the fresh-null extension that leaves
  body variables fixed and assigns each non-body variable `x` the fresh null `nxt + x`
  (where all elements currently occurring in `I` are `< nxt`), advancing `nxt` strictly
  past all newly introduced nulls.
* A derivation starting from finite database `D` is *fair* if every trigger active at step
  `k` becomes inactive at some step `m ≥ k`. (A finite derivation ends at `none` only when
  no trigger is active.)
* `AllInstResTerminates rs` asserts that for every finite database `D`, there is no
  infinite fair restricted chase derivation of `D` under `rs`.
* Decidability is expressed via Mathlib's `Computable` on `List Bool → Bool` over an exact
  self-delimiting binary encoding `encRuleSet rs` (total Turing computability).
* `main` states the affirmative answer (decidability). (A proof of either `main` or its
  negation resolves the problem.)
-/

namespace OMA.S_restricted_chase_termination_guarded_multihead

/-- A relational atom over `numRels` relation symbols with given arities; arguments are
natural-number variable IDs (in rules) or domain elements (in instances). -/
structure Atom (numRels : ℕ) (arity : Fin numRels → ℕ) where
  /-- Relation symbol. -/
  rel : Fin numRels
  /-- Tuple of arguments (variable IDs or domain elements). -/
  args : Fin (arity rel) → ℕ

/-- A tuple-generating dependency (existential rule): `∀ x̄, body → ∃ z̄, head`. -/
structure TGD (numRels : ℕ) (arity : Fin numRels → ℕ) where
  /-- Conjunction of body atoms. -/
  body : List (Atom numRels arity)
  /-- Conjunction of head atoms (multi-head allowed). -/
  head : List (Atom numRels arity)

/-- A finite set of TGDs over a finite relational schema. -/
structure RuleSet where
  /-- Number of relation symbols. -/
  numRels : ℕ
  /-- Arity of each relation symbol. -/
  arity : Fin numRels → ℕ
  /-- Finite list of existential rules. -/
  rules : List (TGD numRels arity)

/-- Set of variable IDs appearing in a single atom. -/
def atomVars {numRels : ℕ} {arity : Fin numRels → ℕ} (a : Atom numRels arity) : Set ℕ :=
  {x : ℕ | ∃ i : Fin (arity a.rel), a.args i = x}

/-- Set of variable IDs appearing in the body of a rule. -/
def bodyVars {numRels : ℕ} {arity : Fin numRels → ℕ} (r : TGD numRels arity) : Set ℕ :=
  {x : ℕ | ∃ a ∈ r.body, x ∈ atomVars a}

/-- A TGD is guarded if some body atom contains every variable appearing in its body. -/
def IsGuardedRule {numRels : ℕ} {arity : Fin numRels → ℕ} (r : TGD numRels arity) : Prop :=
  ∃ g ∈ r.body, ∀ x ∈ bodyVars r, x ∈ atomVars g

/-- A rule set is guarded if every rule in it is guarded. -/
def IsGuarded (rs : RuleSet) : Prop :=
  ∀ r ∈ rs.rules, IsGuardedRule r

/-- Apply a variable assignment `h : ℕ → ℕ` to an atom. -/
def applyAtom {numRels : ℕ} {arity : Fin numRels → ℕ} (h : ℕ → ℕ)
    (a : Atom numRels arity) : Atom numRels arity :=
  ⟨a.rel, fun i => h (a.args i)⟩

/-- Trigger `(r, h)` is satisfied in instance `I` if some extension of `h` on body
variables maps every head atom into `I`. -/
def TriggerSatisfied {numRels : ℕ} {arity : Fin numRels → ℕ}
    (I : Set (Atom numRels arity)) (r : TGD numRels arity) (h : ℕ → ℕ) : Prop :=
  ∃ h' : ℕ → ℕ,
    (∀ x ∈ bodyVars r, h' x = h x) ∧
    ∀ b ∈ r.head, applyAtom h' b ∈ I

/-- Trigger `(r, h)` is active in `I` if it maps the body into `I` and is not yet
satisfied. -/
def TriggerActive {numRels : ℕ} {arity : Fin numRels → ℕ}
    (I : Set (Atom numRels arity)) (r : TGD numRels arity) (h : ℕ → ℕ) : Prop :=
  (∀ a ∈ r.body, applyAtom h a ∈ I) ∧ ¬ TriggerSatisfied I r h

/-- Fresh-null extension of `h` relative to counter `nxt`: keeps body variables fixed and
maps each existential (non-body) variable `x` to the fresh null `nxt + x`. -/
noncomputable def freshExt {numRels : ℕ} {arity : Fin numRels → ℕ}
    (r : TGD numRels arity) (h : ℕ → ℕ) (nxt : ℕ) (x : ℕ) : ℕ :=
  letI := Classical.dec (x ∈ bodyVars r)
  if x ∈ bodyVars r then h x else nxt + x

/-- Upper bound strictly above all elements occurring in a finite set of atoms. -/
def freshBound {numRels : ℕ} {arity : Fin numRels → ℕ}
    (D : Finset (Atom numRels arity)) : ℕ :=
  D.sup (fun a => (Finset.univ.sup a.args) + 1)

/-- Maximum variable ID occurring in the head of a rule. -/
def headMaxVar {numRels : ℕ} {arity : Fin numRels → ℕ}
    (r : TGD numRels arity) : ℕ :=
  (r.head.map (fun b => Finset.univ.sup b.args)).foldr max 0

/-- Single restricted chase step from `(I, nxt)` to `(I', nxt')` firing an active trigger. -/
def ChaseStep (rs : RuleSet) (I : Set (Atom rs.numRels rs.arity)) (nxt : ℕ)
    (I' : Set (Atom rs.numRels rs.arity)) (nxt' : ℕ) : Prop :=
  ∃ r ∈ rs.rules, ∃ h : ℕ → ℕ,
    TriggerActive I r h ∧
    I' = I ∪ {a | ∃ b ∈ r.head, applyAtom (freshExt r h nxt) b = a} ∧
    nxt' = nxt + headMaxVar r + 1

/-- Existence of an infinite fair restricted chase derivation starting from finite database `D`. -/
def HasInfiniteFairDerivation (rs : RuleSet) (D : Finset (Atom rs.numRels rs.arity)) : Prop :=
  ∃ (inst : ℕ → Set (Atom rs.numRels rs.arity)) (nxt : ℕ → ℕ),
    inst 0 = (D : Set (Atom rs.numRels rs.arity)) ∧
    nxt 0 = freshBound D ∧
    (∀ k : ℕ, ChaseStep rs (inst k) (nxt k) (inst (k + 1)) (nxt (k + 1))) ∧
    ∀ (k : ℕ), ∀ r ∈ rs.rules, ∀ h : ℕ → ℕ,
      TriggerActive (inst k) r h →
      ∃ m : ℕ, k ≤ m ∧ ¬ TriggerActive (inst m) r h

/-- All-instances restricted chase termination: every fair restricted chase derivation from
every finite database terminates. -/
def AllInstResTerminates (rs : RuleSet) : Prop :=
  ∀ D : Finset (Atom rs.numRels rs.arity), ¬ HasInfiniteFairDerivation rs D

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of an atom. -/
def encAtom {numRels : ℕ} {arity : Fin numRels → ℕ} (a : Atom numRels arity) : List Bool :=
  encNat a.rel.val ++ (List.ofFn (fun i => encNat (a.args i))).flatten

/-- Self-delimiting binary encoding of a list of atoms. -/
def encAtomList {numRels : ℕ} {arity : Fin numRels → ℕ} (xs : List (Atom numRels arity)) :
    List Bool :=
  xs.flatMap (fun a => true :: encAtom a) ++ [false]

/-- Exact self-delimiting binary encoding of a finite rule set. -/
def encRuleSet (rs : RuleSet) : List Bool :=
  encNat rs.numRels ++
    (List.ofFn (fun r => encNat (rs.arity r))).flatten ++
    rs.rules.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++
    [false]

/-- Is all-instances restricted chase termination (`CT^res_∀∀(guarded)`) decidable for
finite sets of guarded (possibly multi-head) existential rules? (A proof of either this
statement or its negation resolves the problem.) -/
theorem main :
    ∃ f : List Bool → Bool,
      Computable f ∧
      ∀ rs : RuleSet,
        IsGuarded rs →
        (f (encRuleSet rs) = true ↔ AllInstResTerminates rs) := by
  sorry

end OMA.S_restricted_chase_termination_guarded_multihead
