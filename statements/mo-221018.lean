import Mathlib

/-!
# MathOverflow 221018: Polynomial relations between modular functions

We formalize the three questions of MathOverflow 221018 ("polynomial relations between modular
functions").

A modular function for a finite-index subgroup `Γ ≤ SL(2, ℤ)` (not necessarily congruence) is a
holomorphic `Γ`-invariant function `f : ℍ → ℂ` on the upper half-plane that is meromorphic at all
cusps (bounded at infinity after multiplying `f (σ • ·)` by a power of `Δ` for every
`σ : SL(2, ℤ)`) and integral over `Qbar[j]`, where `j = E₄³ / Δ` is the classical modular
`j`-invariant and `Qbar ⊆ ℂ` is the field of algebraic numbers (`IsAlgebraic ℚ`).

We say `f` is primitive for `Γ` if `Γ` is the exact stabilizer of `f` in `SL(2, ℤ)` (so `f` is
not invariant under any strictly larger subgroup of `SL(2, ℤ)`). A modular function `h` is
*only branched over algebraic integers* if there exists a monic polynomial `P ∈ Qbar[X][T]`
vanishing on `(j, h)` such that every `x ∈ ℂ` at which the specialization `P(x, T) ∈ ℂ[T]` fails
to be separable is an algebraic integer (`IsIntegral ℤ x`).

The conjecture `main` asserts that for every finite-index subgroup `Γ ≤ SL(2, ℤ)` and every
primitive holomorphic modular function `f` for `Γ` integral over `Qbar[j]`, at least one of the
three questions has a positive answer:
1. There exists `γ ∈ GL₂⁺(ℚ)` such that `z ↦ f (γ • z)` is only branched over algebraic integers.
2. There exist a congruence subgroup `Γ₁ ≤ SL(2, ℤ)` and holomorphic `Γ₁`-invariant functions
   `g, h : ℍ → ℂ` with `g ≠ 0` such that `z ↦ g z * f z + h z` is only branched over algebraic
   integers.
3. There exists a congruence subgroup `Γ₀ ≤ SL(2, ℤ)` such that the extension `Qbar[Γ₀][f]` over
   `Qbar[Γ₀]` is unramified at every point `z ∈ ℍ` away from the preimages of `j = 0, 1728`
   (i.e. at every `z ∈ ℍ` with `j z ∉ {0, 1728}`, there exists a relation polynomial `Q` over
   holomorphic `Γ₀`-invariant functions vanishing on `f` whose `T`-derivative does not vanish at
   `(z, f z)`).

Disproving `main` simultaneously refutes Questions 1, 2, and 3 with a single explicit counterexample
`(Γ, f)` where `Γ` is a finite-index noncongruence subgroup of `SL(2, ℤ)`.
-/

open UpperHalfPlane ModularForm Complex
open scoped MatrixGroups Manifold

namespace OMA.S_mo_221018

/-- The classical modular `j`-invariant `j(z) = E₄(z)³ / Δ(z) = q⁻¹ + 744 + 196884 q + ⋯` on `ℍ`. -/
noncomputable def jInv (z : ℍ) : ℂ :=
  ModularForm.E₄ z ^ 3 / ModularForm.discriminant z

/-- The group `GL₂⁺(ℚ)` of rational `2 × 2` matrices with positive determinant. -/
def GL2QPos : Type :=
  {γ : GL (Fin 2) ℚ // (0 : ℚ) < γ.det.val}

/-- Canonical embedding of `GL (Fin 2) ℚ` into `GL (Fin 2) ℝ`. -/
noncomputable def gl2QToReal (γ : GL (Fin 2) ℚ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) γ

/-- Möbius action of `γ ∈ GL₂⁺(ℚ)` on the upper half-plane `ℍ`. -/
noncomputable def gl2QPosAct (γ : GL2QPos) (z : ℍ) : ℍ :=
  gl2QToReal γ.1 • z

/-- A subgroup `Γ ≤ SL(2, ℤ)` is a congruence subgroup if it contains some principal congruence
subgroup `Γ(N)` with `N ≥ 1`. -/
def IsCongruenceSubgroup (Γ : Subgroup SL(2, ℤ)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ CongruenceSubgroup.Gamma N ≤ Γ

/-- A polynomial `P ∈ ℂ[X][T]` has algebraic coefficients (lies in `Qbar[X][T]`). -/
def HasAlgebraicCoeffs (P : Polynomial (Polynomial ℂ)) : Prop :=
  ∀ k m : ℕ, IsAlgebraic ℚ ((P.coeff k).coeff m)

/-- Specialize `P ∈ ℂ[X][T]` at `X = x` to get a polynomial `P(x, T) ∈ ℂ[T]`. -/
noncomputable def evalX (P : Polynomial (Polynomial ℂ)) (x : ℂ) : Polynomial ℂ :=
  P.map (Polynomial.evalRingHom x)

/-- `P ∈ ℂ[X][T]` vanishes identically on `(jInv z, h z)` for all `z ∈ ℍ`. -/
def VanishesOnJ (P : Polynomial (Polynomial ℂ)) (h : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, (evalX P (jInv z)).eval (h z) = 0

/-- `h : ℍ → ℂ` is integral over `Qbar[j]`: it satisfies a monic polynomial in `Qbar[X][T]`. -/
def IsIntegralOverQbarJ (h : ℍ → ℂ) : Prop :=
  ∃ P : Polynomial (Polynomial ℂ), P.Monic ∧ HasAlgebraicCoeffs P ∧ VanishesOnJ P h

/-- `f : ℍ → ℂ` is meromorphic at all cusps: for every `σ ∈ SL(2, ℤ)`, multiplying `f (σ • ·)` by
a sufficiently high power of `Δ` is bounded as `Im z → ∞`. -/
def IsMeromorphicAtCusps (f : ℍ → ℂ) : Prop :=
  ∀ σ : SL(2, ℤ), ∃ K : ℕ,
    UpperHalfPlane.IsBoundedAtImInfty (fun z : ℍ => ModularForm.discriminant z ^ K * f (σ • z))

/-- `f : ℍ → ℂ` is a holomorphic modular function for `Γ ≤ SL(2, ℤ)` that is primitive for `Γ`
(its exact stabilizer in `SL(2, ℤ)` is `Γ`), meromorphic at all cusps, and integral over
`Qbar[j]`, with minimal polynomial degree equal to `[SL(2, ℤ) : Γ] = [PSL(2, ℤ) : ±Γ]`. -/
def IsPrimitiveModularFunction (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) : Prop :=
  Γ.FiniteIndex ∧
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
  (∀ γ : SL(2, ℤ), (∀ z : ℍ, f (γ • z) = f z) ↔ γ ∈ Γ) ∧
  IsMeromorphicAtCusps f ∧
  IsIntegralOverQbarJ f ∧
  (∃ P : Polynomial (Polynomial ℂ),
    P.Monic ∧ HasAlgebraicCoeffs P ∧ VanishesOnJ P f ∧ P.natDegree = Γ.index ∧
    ∀ Q : Polynomial (Polynomial ℂ), Q ≠ 0 → VanishesOnJ Q f → Γ.index ≤ Q.natDegree)

/-- `h : ℍ → ℂ` is *only branched over algebraic integers*: there exists a monic polynomial
`P ∈ Qbar[X][T]` vanishing on `(j, h)` whose specialization `P(x, T)` is separable at every
non-algebraic-integer `x ∈ ℂ`. -/
def OnlyBranchedOverAlgInt (h : ℍ → ℂ) : Prop :=
  ∃ P : Polynomial (Polynomial ℂ),
    P.Monic ∧ HasAlgebraicCoeffs P ∧ VanishesOnJ P h ∧
    ∀ x : ℂ, ¬ (evalX P x).Separable → IsIntegral ℤ x

/-- Question 1 of MO 221018: there exists `γ ∈ GL₂⁺(ℚ)` such that `z ↦ f (γ • z)` is only
branched over algebraic integers. -/
def Question1 (f : ℍ → ℂ) : Prop :=
  ∃ γ : GL2QPos, OnlyBranchedOverAlgInt (fun z : ℍ => f (gl2QPosAct γ z))

/-- Question 2 of MO 221018: there exist a congruence subgroup `Γ₁ ≤ SL(2, ℤ)` and holomorphic
`Γ₁`-invariant functions `g, h : ℍ → ℂ` with `g` not identically zero such that `g * f + h` is
only branched over algebraic integers. -/
def Question2 (f : ℍ → ℂ) : Prop :=
  ∃ (Γ₁ : Subgroup SL(2, ℤ)) (g h : ℍ → ℂ),
    IsCongruenceSubgroup Γ₁ ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧
    (∀ γ ∈ Γ₁, ∀ z : ℍ, g (γ • z) = g z) ∧
    (∀ γ ∈ Γ₁, ∀ z : ℍ, h (γ • z) = h z) ∧
    (∃ z : ℍ, g z ≠ 0) ∧
    OnlyBranchedOverAlgInt (fun z : ℍ => g z * f z + h z)

/-- Specialize a polynomial `Q` with function coefficients `ℍ → ℂ` at `z ∈ ℍ`. -/
noncomputable def evalAt (Q : Polynomial (ℍ → ℂ)) (z : ℍ) : Polynomial ℂ :=
  Q.map (Pi.evalRingHom (fun _ : ℍ => ℂ) z)

/-- Question 3 of MO 221018: there exists a congruence subgroup `Γ₀ ≤ SL(2, ℤ)` such that
`Qbar[Γ₀][f]` is unramified over `Qbar[Γ₀]` away from the preimages of `j = 0, 1728`: at every
`z ∈ ℍ` with `j z ∉ {0, 1728}`, there exists a polynomial `Q` over holomorphic `Γ₀`-invariant
functions vanishing identically on `f` whose `T`-derivative at `(z, f z)` is nonzero. -/
def Question3 (f : ℍ → ℂ) : Prop :=
  ∃ Γ₀ : Subgroup SL(2, ℤ), IsCongruenceSubgroup Γ₀ ∧
    ∀ z : ℍ, jInv z ≠ 0 → jInv z ≠ 1728 →
      ∃ Q : Polynomial (ℍ → ℂ),
        (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Q.coeff k)) ∧
        (∀ k, ∀ γ ∈ Γ₀, ∀ w : ℍ, Q.coeff k (γ • w) = Q.coeff k w) ∧
        (∀ w : ℍ, (evalAt Q w).eval (f w) = 0) ∧
        (Polynomial.derivative (evalAt Q z)).eval (f z) ≠ 0

/-- Conjecture combining Questions 1, 2, and 3 of MathOverflow 221018: for every finite-index
subgroup `Γ ≤ SL(2, ℤ)` and every primitive holomorphic modular function `f` for `Γ` integral over
`Qbar[j]`, at least one of Questions 1, 2, or 3 admits a positive solution. -/
theorem main :
    ∀ (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ),
      IsPrimitiveModularFunction Γ f →
      Question1 f ∨ Question2 f ∨ Question3 f := by
  sorry

end OMA.S_mo_221018
