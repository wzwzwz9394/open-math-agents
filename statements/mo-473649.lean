import Mathlib

/-!
# Is the Tarski–Seidenberg theorem constructively provable?

Source: https://mathoverflow.net/questions/473649

The Tarski–Seidenberg theorem asserts that the projection of a semialgebraic subset of `ℝ^{n+1}`
is semialgebraic in `ℝ^n`, and its constructive dual ("co-Tarski–Seidenberg") asserts the same
for co-projections (`∀ x_{n+1} ∈ ℝ`). A statement about the real numbers is constructively
provable (even in Bishop's constructive mathematics with Dependent Choice, where internal Cauchy
and Dedekind reals agree) only if it holds in the Kripke–Joyal sheaf semantics of `Sh(X)` for
every compact totally disconnected metric space `X` (Stone space), where the internal real line
is the sheaf `U ↦ C(U, ℝ)` of continuous real-valued functions and quantifier-free formulas in
`(+, ·, <)` with parameters form a Heyting algebra of open subsheaves.

Here `main` states that either the Tarski–Seidenberg theorem or the co-Tarski–Seidenberg theorem
holds in `Sh(X)` for every compact totally disconnected metric space `X`. A disproof `¬ main`
simultaneously refutes constructive provability of both theorems.
-/

namespace OMA.S_mo_473649

/-- Terms in the language `(+, ·)` with `n` free variables and `m` parameters. -/
inductive Term (n m : ℕ) : Type
  | var : Fin n → Term n m
  | param : Fin m → Term n m
  | add : Term n m → Term n m → Term n m
  | mul : Term n m → Term n m → Term n m

/-- Intuitionistic quantifier-free formulas in the language `(+, ·, <)` (Heyting algebra). -/
inductive QFForm (n m : ℕ) : Type
  | lt : Term n m → Term n m → QFForm n m
  | top : QFForm n m
  | bot : QFForm n m
  | and : QFForm n m → QFForm n m → QFForm n m
  | or : QFForm n m → QFForm n m → QFForm n m
  | imp : QFForm n m → QFForm n m → QFForm n m

/-- Restriction of a continuous function on an open set `U` to an open subset `V ≤ U`. -/
def restrictCont {X : Type*} [TopologicalSpace X] {U V : TopologicalSpace.Opens X}
    (h : V ≤ U) (f : C(U, ℝ)) : C(V, ℝ) :=
  f.comp ⟨Set.inclusion h, continuous_inclusion h⟩

/-- Restriction of a global continuous function on `X` to an open subset `V`. -/
def restrictTop {X : Type*} [TopologicalSpace X] (V : TopologicalSpace.Opens X)
    (f : C(X, ℝ)) : C(V, ℝ) :=
  f.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- Append one coordinate section `y` to an `n`-tuple `x` of continuous sections. -/
def snocCont {X : Type*} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {n : ℕ}
    (x : Fin n → C(U, ℝ)) (y : C(U, ℝ)) : Fin (n + 1) → C(U, ℝ) :=
  Fin.snoc x y

/-- Pointwise evaluation of a term on local continuous sections over `U`. -/
def evalTerm {X : Type*} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {n m : ℕ}
    (x : Fin n → C(U, ℝ)) (c : Fin m → C(U, ℝ)) : Term n m → U → ℝ
  | .var i, u => x i u
  | .param j, u => c j u
  | .add t₁ t₂, u => evalTerm x c t₁ u + evalTerm x c t₂ u
  | .mul t₁ t₂, u => evalTerm x c t₁ u * evalTerm x c t₂ u

/-- Kripke–Joyal / Heyting truth value of a quantifier-free formula in the frame of opens of `U`. -/
def evalQFForm {X : Type*} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {n m : ℕ}
    (x : Fin n → C(U, ℝ)) (c : Fin m → C(U, ℝ)) : QFForm n m → Set U
  | .lt t₁ t₂ => {u : U | evalTerm x c t₁ u < evalTerm x c t₂ u}
  | .top => Set.univ
  | .bot => ∅
  | .and φ ψ => evalQFForm x c φ ∩ evalQFForm x c ψ
  | .or φ ψ => evalQFForm x c φ ∪ evalQFForm x c ψ
  | .imp φ ψ => interior ((evalQFForm x c φ)ᶜ ∪ evalQFForm x c ψ)

/-- Kripke–Joyal truth value in `Sh(X)` of the existential projection
`∃ x_{n+1} ∈ ℝ, φ(x_1, …, x_n, x_{n+1}, c)`. -/
def evalProj {X : Type*} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {n m : ℕ}
    (x : Fin n → C(U, ℝ)) (c : Fin m → C(U, ℝ)) (φ : QFForm (n + 1) m) : Set U :=
  {u : U | ∃ (V : TopologicalSpace.Opens X) (hVU : V ≤ U) (huV : (u : X) ∈ V)
    (y : C(V, ℝ)),
      (⟨(u : X), huV⟩ : V) ∈
        evalQFForm (snocCont (fun i => restrictCont hVU (x i)) y)
          (fun j => restrictCont hVU (c j)) φ}

/-- Kripke–Joyal truth value in `Sh(X)` of the universal co-projection
`∀ x_{n+1} ∈ ℝ, φ(x_1, …, x_n, x_{n+1}, c)`. -/
def evalCoProj {X : Type*} [TopologicalSpace X] {U : TopologicalSpace.Opens X} {n m : ℕ}
    (x : Fin n → C(U, ℝ)) (c : Fin m → C(U, ℝ)) (φ : QFForm (n + 1) m) : Set U :=
  {u : U | ∃ (W : TopologicalSpace.Opens X) (hWU : W ≤ U), (u : X) ∈ W ∧
    ∀ (V : TopologicalSpace.Opens X) (hVW : V ≤ W) (y : C(V, ℝ)),
      evalQFForm (snocCont (fun i => restrictCont (hVW.trans hWU) (x i)) y)
        (fun j => restrictCont (hVW.trans hWU) (c j)) φ = Set.univ}

/-- Internal validity of the Tarski–Seidenberg theorem in the spatial topos `Sh(X)`:
for every semialgebraic set in `ℝ^{n+1}` (with global parameters `c`), locally on an open cover
of `X` its internal projection is defined by some quantifier-free formula `ψ` with local
parameters `d`. -/
def TarskiSeidenbergInSh (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (n m : ℕ) (φ : QFForm (n + 1) m) (c : Fin m → C(X, ℝ)) (p : X),
    ∃ (U : TopologicalSpace.Opens X), p ∈ U ∧
      ∃ (k : ℕ) (ψ : QFForm n k) (d : Fin k → C(U, ℝ)),
        ∀ (V : TopologicalSpace.Opens X) (hVU : V ≤ U) (x : Fin n → C(V, ℝ)),
          evalProj x (fun j => restrictTop V (c j)) φ =
            evalQFForm x (fun j => restrictCont hVU (d j)) ψ

/-- Internal validity of the co-Tarski–Seidenberg theorem in the spatial topos `Sh(X)`:
for every semialgebraic set in `ℝ^{n+1}` (with global parameters `c`), locally on an open cover
of `X` its internal co-projection is defined by some quantifier-free formula `ψ` with local
parameters `d`. -/
def CoTarskiSeidenbergInSh (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (n m : ℕ) (φ : QFForm (n + 1) m) (c : Fin m → C(X, ℝ)) (p : X),
    ∃ (U : TopologicalSpace.Opens X), p ∈ U ∧
      ∃ (k : ℕ) (ψ : QFForm n k) (d : Fin k → C(U, ℝ)),
        ∀ (V : TopologicalSpace.Opens X) (hVU : V ≤ U) (x : Fin n → C(V, ℝ)),
          evalCoProj x (fun j => restrictTop V (c j)) φ =
            evalQFForm x (fun j => restrictCont hVU (d j)) ψ

/-- Either the Tarski–Seidenberg theorem or the co-Tarski–Seidenberg theorem holds in `Sh(X)` for
every compact totally disconnected metric space `X`. -/
theorem main :
    (∀ (X : Type) [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X],
      TarskiSeidenbergInSh X) ∨
    (∀ (X : Type) [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X],
      CoTarskiSeidenbergInSh X) := by
  sorry

end OMA.S_mo_473649
