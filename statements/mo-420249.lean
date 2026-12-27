import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.ZFC.Basic

/-!
# Fragments of infinitary logic with a weak definability property

Source: https://mathoverflow.net/questions/420249

For a countable admissible ordinal `α` (`ω < α` countable with `L_α ⊨ KP`), let
`ℒ_α = ℒ_{∞,ω} ∩ L_α` and let `≡_α` denote `ℒ_α`-elementary equivalence. Such an `α`
is called *locally Fraissean* if there is an `ℒ_α`-sentence `η` in the relational
language `{R, S, A, B}` (`R, S` binary, `A, B` unary) such that for all `{R}`-structures
`𝒳, 𝒴 ∈ L_α`, `𝒳 ≡_α 𝒴` holds if and only if there exists an `{R, S, A, B}`-structure
`ℳ ∈ L_α` satisfying `ℳ ⊨ η` together with `{R}`-isomorphisms `A^ℳ ≅ 𝒳` and `B^ℳ ≅ 𝒴`
belonging to `L_α`.

Question: What is the smallest locally Fraissean ordinal?

The smallest locally Fraissean ordinal exists and equals the first recursively
inaccessible ordinal (the least countable admissible ordinal that is a limit of
admissible ordinals).
-/

namespace OMA.S_mo_420249

/-- First-order formulas in the language `{∈}` of set theory, with variables indexed by `ℕ`. -/
inductive SetFormula : Type
  | mem : ℕ → ℕ → SetFormula
  | eq : ℕ → ℕ → SetFormula
  | neg : SetFormula → SetFormula
  | conj : SetFormula → SetFormula → SetFormula
  | all : ℕ → SetFormula → SetFormula

/-- Standard Tarski satisfaction of a `SetFormula` over `(M, ∈)`. -/
def SetFormula.Eval (M : ZFSet.{0}) : (ℕ → ZFSet.{0}) → SetFormula → Prop
  | env, .mem i j => env i ∈ env j
  | env, .eq i j => env i = env j
  | env, .neg φ => ¬ φ.Eval M env
  | env, .conj φ ψ => φ.Eval M env ∧ ψ.Eval M env
  | env, .all i φ => ∀ x ∈ M, φ.Eval M (Function.update env i x)

/-- Bounded (`Δ₀`) formulas of `{∈}`: atomic formulas closed under `¬`, `∧`, and bounded
universal quantification `∀ v_i (v_i ∈ v_j → φ)` with `i ≠ j`. -/
inductive SetFormula.IsDelta0 : SetFormula → Prop
  | mem (i j : ℕ) : IsDelta0 (.mem i j)
  | eq (i j : ℕ) : IsDelta0 (.eq i j)
  | neg {φ : SetFormula} : IsDelta0 φ → IsDelta0 (.neg φ)
  | conj {φ ψ : SetFormula} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (.conj φ ψ)
  | ball (i j : ℕ) {φ : SetFormula} :
      i ≠ j → IsDelta0 φ → IsDelta0 (.all i (.neg (.conj (.mem i j) (.neg φ))))

/-- First-order definable powerset `Def(M)` of a set `M` with parameters from `M`. -/
noncomputable def defPow (M : ZFSet.{0}) : ZFSet.{0} :=
  M.powerset.sep fun s =>
    ∃ (φ : SetFormula) (params : List ZFSet.{0}),
      (∀ p ∈ params, p ∈ M) ∧
      ∀ x ∈ M, x ∈ s ↔ φ.Eval M (fun k => (x :: params).getD k ∅)

/-- Gödel's constructible hierarchy `L_α` indexed by `α : Ordinal.{0}`. -/
noncomputable def constructibleL (α : Ordinal.{0}) : ZFSet.{0} :=
  Ordinal.limitRecOn α ∅ (fun _ M => defPow M) fun δ _ ih =>
    ZFSet.sUnion (ZFSet.range fun i : (Quot.out δ).α =>
      ih (Ordinal.typein (Quot.out δ).r i) (Ordinal.typein_lt_self i))

/-- A set `M` is transitive if every element of an element of `M` belongs to `M`. -/
def IsTransitiveSet (M : ZFSet.{0}) : Prop :=
  ∀ x ∈ M, ∀ y ∈ x, y ∈ M

/-- Kripke–Platek set theory (with Infinity) on a nonempty transitive set `M` (which
automatically satisfies Extensionality and Foundation): Pairing, Union, Infinity,
`Δ₀`-Separation, and `Δ₀`-Collection. -/
def ModelsKP (M : ZFSet.{0}) : Prop :=
  M ≠ ∅ ∧
  IsTransitiveSet M ∧
  (∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{0}) ∈ M) ∧
  (∀ x ∈ M, ZFSet.sUnion x ∈ M) ∧
  (∃ w ∈ M, (∅ : ZFSet.{0}) ∈ w ∧ ∀ x ∈ w, insert x x ∈ w) ∧
  (∀ (φ : SetFormula), φ.IsDelta0 → ∀ (env : ℕ → ZFSet.{0}), (∀ k, env k ∈ M) →
    ∀ a ∈ M, a.sep (fun x => φ.Eval M (Function.update env 0 x)) ∈ M) ∧
  (∀ (φ : SetFormula), φ.IsDelta0 → ∀ (env : ℕ → ZFSet.{0}), (∀ k, env k ∈ M) →
    ∀ a ∈ M,
      (∀ x ∈ a, ∃ y ∈ M, φ.Eval M (Function.update (Function.update env 0 x) 1 y)) →
      ∃ b ∈ M, ∀ x ∈ a, ∃ y ∈ b,
        φ.Eval M (Function.update (Function.update env 0 x) 1 y))

/-- A countable admissible ordinal (`ω < α`, `|α| ≤ ℵ₀`, and `L_α ⊨ KP`). -/
def IsCountableAdmissible (α : Ordinal.{0}) : Prop :=
  Ordinal.omega0 < α ∧ α.card ≤ Cardinal.aleph0 ∧ ModelsKP (constructibleL α)

/-- A countable recursively inaccessible ordinal: a countable admissible ordinal that is a
limit of admissible ordinals. -/
def IsRecursivelyInaccessible (α : Ordinal.{0}) : Prop :=
  IsCountableAdmissible α ∧ ∀ β < α, ∃ γ, β < γ ∧ γ < α ∧ IsCountableAdmissible γ

/-- Finite von Neumann ordinals in `ZFSet`. -/
noncomputable def natToZF : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (natToZF n) (natToZF n)

/-- Standard set-theoretic constructors for `ℒ_{∞,ω}`-formulas over `{R}` and `{R, S, A, B}`
(following Barwise, *Admissible Sets and Structures*, Ch. III.1). -/
noncomputable def infEq (i j : ℕ) : ZFSet.{0} :=
  (natToZF 0).pair ((natToZF i).pair (natToZF j))

noncomputable def infRelR (i j : ℕ) : ZFSet.{0} :=
  (natToZF 1).pair ((natToZF i).pair (natToZF j))

noncomputable def infRelS (i j : ℕ) : ZFSet.{0} :=
  (natToZF 2).pair ((natToZF i).pair (natToZF j))

noncomputable def infPredA (i : ℕ) : ZFSet.{0} :=
  (natToZF 3).pair (natToZF i)

noncomputable def infPredB (i : ℕ) : ZFSet.{0} :=
  (natToZF 4).pair (natToZF i)

noncomputable def infNeg (φ : ZFSet.{0}) : ZFSet.{0} :=
  (natToZF 5).pair φ

noncomputable def infConj (Φ : ZFSet.{0}) : ZFSet.{0} :=
  (natToZF 6).pair Φ

noncomputable def infDisj (Φ : ZFSet.{0}) : ZFSet.{0} :=
  (natToZF 7).pair Φ

noncomputable def infEx (i : ℕ) (φ : ZFSet.{0}) : ZFSet.{0} :=
  (natToZF 8).pair ((natToZF i).pair φ)

noncomputable def infAll (i : ℕ) (φ : ZFSet.{0}) : ZFSet.{0} :=
  (natToZF 9).pair ((natToZF i).pair φ)

/-- Set-coded `ℒ_{∞,ω}`-formulas paired with their finite set of free variables; `fullSig`
is `false` for the language `{R}` and `true` for the language `{R, S, A, B}`. -/
inductive IsLInfFormula (fullSig : Bool) : ZFSet.{0} → Set ℕ → Prop
  | eq (i j : ℕ) : IsLInfFormula fullSig (infEq i j) {i, j}
  | relR (i j : ℕ) : IsLInfFormula fullSig (infRelR i j) {i, j}
  | relS : fullSig = true → ∀ i j : ℕ, IsLInfFormula fullSig (infRelS i j) {i, j}
  | predA : fullSig = true → ∀ i : ℕ, IsLInfFormula fullSig (infPredA i) {i}
  | predB : fullSig = true → ∀ i : ℕ, IsLInfFormula fullSig (infPredB i) {i}
  | neg {φ : ZFSet.{0}} {fv : Set ℕ} :
      IsLInfFormula fullSig φ fv → IsLInfFormula fullSig (infNeg φ) fv
  | conj {Φ : ZFSet.{0}} {fv : ZFSet.{0} → Set ℕ} :
      (∀ φ ∈ Φ, IsLInfFormula fullSig φ (fv φ)) →
      (⋃ φ ∈ Φ, fv φ).Finite →
      IsLInfFormula fullSig (infConj Φ) (⋃ φ ∈ Φ, fv φ)
  | disj {Φ : ZFSet.{0}} {fv : ZFSet.{0} → Set ℕ} :
      (∀ φ ∈ Φ, IsLInfFormula fullSig φ (fv φ)) →
      (⋃ φ ∈ Φ, fv φ).Finite →
      IsLInfFormula fullSig (infDisj Φ) (⋃ φ ∈ Φ, fv φ)
  | ex (i : ℕ) {φ : ZFSet.{0}} {fv : Set ℕ} :
      IsLInfFormula fullSig φ fv → IsLInfFormula fullSig (infEx i φ) (fv \ {i})
  | all (i : ℕ) {φ : ZFSet.{0}} {fv : Set ℕ} :
      IsLInfFormula fullSig φ fv → IsLInfFormula fullSig (infAll i φ) (fv \ {i})

/-- An `ℒ_{∞,ω}`-sentence is an `ℒ_{∞,ω}`-formula with empty free-variable set. -/
def IsLInfSentence (fullSig : Bool) (φ : ZFSet.{0}) : Prop :=
  IsLInfFormula fullSig φ ∅

/-- Tarski truth (`true`) and falsity (`false`) of a set-coded `ℒ_{∞,ω}`-formula in a
structure with universe `U`, binary relations `R, S`, and unary relations `A, B`. -/
inductive LInfSat (U R S A B : ZFSet.{0}) : (ℕ → ZFSet.{0}) → Bool → ZFSet.{0} → Prop
  | eqTrue (env) (i j : ℕ) : env i = env j → LInfSat U R S A B env true (infEq i j)
  | eqFalse (env) (i j : ℕ) : env i ≠ env j → LInfSat U R S A B env false (infEq i j)
  | relRTrue (env) (i j : ℕ) :
      (env i).pair (env j) ∈ R → LInfSat U R S A B env true (infRelR i j)
  | relRFalse (env) (i j : ℕ) :
      (env i).pair (env j) ∉ R → LInfSat U R S A B env false (infRelR i j)
  | relSTrue (env) (i j : ℕ) :
      (env i).pair (env j) ∈ S → LInfSat U R S A B env true (infRelS i j)
  | relSFalse (env) (i j : ℕ) :
      (env i).pair (env j) ∉ S → LInfSat U R S A B env false (infRelS i j)
  | predATrue (env) (i : ℕ) : env i ∈ A → LInfSat U R S A B env true (infPredA i)
  | predAFalse (env) (i : ℕ) : env i ∉ A → LInfSat U R S A B env false (infPredA i)
  | predBTrue (env) (i : ℕ) : env i ∈ B → LInfSat U R S A B env true (infPredB i)
  | predBFalse (env) (i : ℕ) : env i ∉ B → LInfSat U R S A B env false (infPredB i)
  | neg (env) (b : Bool) {φ : ZFSet.{0}} :
      LInfSat U R S A B env (!b) φ → LInfSat U R S A B env b (infNeg φ)
  | conjTrue (env) {Φ : ZFSet.{0}} :
      (∀ φ ∈ Φ, LInfSat U R S A B env true φ) → LInfSat U R S A B env true (infConj Φ)
  | conjFalse (env) {Φ φ : ZFSet.{0}} :
      φ ∈ Φ → LInfSat U R S A B env false φ → LInfSat U R S A B env false (infConj Φ)
  | disjTrue (env) {Φ φ : ZFSet.{0}} :
      φ ∈ Φ → LInfSat U R S A B env true φ → LInfSat U R S A B env true (infDisj Φ)
  | disjFalse (env) {Φ : ZFSet.{0}} :
      (∀ φ ∈ Φ, LInfSat U R S A B env false φ) → LInfSat U R S A B env false (infDisj Φ)
  | exTrue (env) (i : ℕ) {x φ : ZFSet.{0}} :
      x ∈ U → LInfSat U R S A B (Function.update env i x) true φ →
      LInfSat U R S A B env true (infEx i φ)
  | exFalse (env) (i : ℕ) {φ : ZFSet.{0}} :
      (∀ x ∈ U, LInfSat U R S A B (Function.update env i x) false φ) →
      LInfSat U R S A B env false (infEx i φ)
  | allTrue (env) (i : ℕ) {φ : ZFSet.{0}} :
      (∀ x ∈ U, LInfSat U R S A B (Function.update env i x) true φ) →
      LInfSat U R S A B env true (infAll i φ)
  | allFalse (env) (i : ℕ) {x φ : ZFSet.{0}} :
      x ∈ U → LInfSat U R S A B (Function.update env i x) false φ →
      LInfSat U R S A B env false (infAll i φ)

/-- A set `R` is a binary relation on `U`. -/
def IsBinRelOn (U R : ZFSet.{0}) : Prop :=
  ∀ p ∈ R, ∃ x ∈ U, ∃ y ∈ U, p = x.pair y

/-- A nonempty `{R}`-structure `(U, R)`. -/
def IsRStruct (U R : ZFSet.{0}) : Prop :=
  U ≠ ∅ ∧ IsBinRelOn U R

/-- A nonempty `{R, S, A, B}`-structure `(U, R, S, A, B)`. -/
def IsRSABStruct (U R S A B : ZFSet.{0}) : Prop :=
  U ≠ ∅ ∧ IsBinRelOn U R ∧ IsBinRelOn U S ∧ A ⊆ U ∧ B ⊆ U

/-- Restriction of a binary relation `R` to a subset `D`, giving the induced `{R}`-structure
on `D` (used for `A^ℳ` and `B^ℳ`). -/
noncomputable def restrictRel (R D : ZFSet.{0}) : ZFSet.{0} :=
  R.sep fun p => ∃ x ∈ D, ∃ y ∈ D, p = x.pair y

/-- Graph `f` is an isomorphism of `{R}`-structures `(U₁, R₁) ≅ (U₂, R₂)`. -/
def IsRStructIso (f U₁ R₁ U₂ R₂ : ZFSet.{0}) : Prop :=
  (∀ p ∈ f, ∃ x ∈ U₁, ∃ y ∈ U₂, p = x.pair y) ∧
  (∀ x ∈ U₁, ∃ y ∈ U₂, x.pair y ∈ f ∧ ∀ y' ∈ U₂, x.pair y' ∈ f → y' = y) ∧
  (∀ y ∈ U₂, ∃ x ∈ U₁, x.pair y ∈ f ∧ ∀ x' ∈ U₁, x'.pair y ∈ f → x' = x) ∧
  (∀ x₁ ∈ U₁, ∀ x₂ ∈ U₁, ∀ y₁ ∈ U₂, ∀ y₂ ∈ U₂,
    x₁.pair y₁ ∈ f → x₂.pair y₂ ∈ f → (x₁.pair x₂ ∈ R₁ ↔ y₁.pair y₂ ∈ R₂))

/-- Elementary equivalence `≡_α` with respect to `ℒ_α = ℒ_{∞,ω} ∩ L_α`. -/
def ElemEquivAlpha (α : Ordinal.{0}) (U₁ R₁ U₂ R₂ : ZFSet.{0}) : Prop :=
  ∀ φ ∈ constructibleL α, IsLInfSentence false φ →
    (LInfSat U₁ R₁ ∅ ∅ ∅ (fun _ => ∅) true φ ↔ LInfSat U₂ R₂ ∅ ∅ ∅ (fun _ => ∅) true φ)

/-- A countable admissible ordinal `α` is *locally Fraissean* if there is an `ℒ_α`-sentence
`η` in `{R, S, A, B}` characterizing `≡_α` on `{R}`-structures in `L_α` via existence of
`ℳ ∈ L_α` with `ℳ ⊨ η` and `(A^ℳ ≅ 𝒳 ∧ B^ℳ ≅ 𝒴)^{L_α}`. -/
def IsLocallyFraissean (α : Ordinal.{0}) : Prop :=
  IsCountableAdmissible α ∧
    ∃ η ∈ constructibleL α, IsLInfSentence true η ∧
      ∀ U₁ R₁ U₂ R₂ : ZFSet.{0},
        U₁.pair R₁ ∈ constructibleL α →
        U₂.pair R₂ ∈ constructibleL α →
        IsRStruct U₁ R₁ →
        IsRStruct U₂ R₂ →
          (ElemEquivAlpha α U₁ R₁ U₂ R₂ ↔
            ∃ U R S A B : ZFSet.{0},
              U.pair (R.pair (S.pair (A.pair B))) ∈ constructibleL α ∧
              IsRSABStruct U R S A B ∧
              LInfSat U R S A B (fun _ => ∅) true η ∧
              (∃ f ∈ constructibleL α, IsRStructIso f A (restrictRel R A) U₁ R₁) ∧
              (∃ g ∈ constructibleL α, IsRStructIso g B (restrictRel R B) U₂ R₂))

/-- The smallest locally Fraissean ordinal is the first recursively inaccessible ordinal. -/
theorem main :
    (∃ α : Ordinal.{0}, IsRecursivelyInaccessible α) ∧
    IsLeast {α : Ordinal.{0} | IsLocallyFraissean α}
      (sInf {α : Ordinal.{0} | IsRecursivelyInaccessible α}) := by
  sorry

end OMA.S_mo_420249
