import Mathlib

/-!
# Geometric intersection number for product of elements of the fundamental group

Source: https://mathoverflow.net/questions/258189

Let $F$ be an orientable hyperbolic surface and $p \in F$ be a base point.
For $x, y \in \pi_1(F, p)$ and a simple closed curve $z$ in $F$ with geometric
intersection number $i(z, x * y) \neq 0$, is $i(z, [(x * y)^n * (y * x)]) \neq 0$
for all $n \in \mathbb{N}$?
-/

namespace OMA.S_mo_258189

noncomputable abbrev PSL2R : Subgroup (Equiv.Perm UpperHalfPlane) :=
  (MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 2) ℝ) UpperHalfPlane).range

def IsFuchsianFree (Γ : Subgroup PSL2R) : Prop :=
  (∀ z : UpperHalfPlane, ∃ U : Set UpperHalfPlane, IsOpen U ∧ z ∈ U ∧
    ∀ γ : Γ, γ ≠ 1 → Disjoint (γ.1.1 '' U) U) ∧
  (∀ K : Set UpperHalfPlane, IsCompact K →
    {γ : Γ | (γ.1.1 '' K ∩ K).Nonempty}.Finite)

abbrev HyperbolicSurface (Γ : Subgroup PSL2R) : Type :=
  Quotient (MulAction.orbitRel Γ UpperHalfPlane)

abbrev S1 : Type := AddCircle (1 : ℝ)

def FreelyHomotopic {X : Type*} [TopologicalSpace X] (γ₁ γ₂ : C(S1, X)) : Prop :=
  ∃ H : C(unitInterval × S1, X), (∀ s, H (0, s) = γ₁ s) ∧ (∀ s, H (1, s) = γ₂ s)

def RepresentsLoop {X : Type*} [TopologicalSpace X] {p : X}
    (α : FundamentalGroup X p) (γ : C(S1, X)) : Prop :=
  ∃ (l : Path p p) (γ₀ : C(S1, X)),
    (Quotient.mk'' l : FundamentalGroup X p) = α ∧
    (∀ t : unitInterval, γ₀ ((t : ℝ) : S1) = l t) ∧
    FreelyHomotopic γ₀ γ

noncomputable def geomIntersection {X : Type*} [TopologicalSpace X] {p : X}
    (z : C(S1, X)) (α : FundamentalGroup X p) : ℕ∞ :=
  ⨅ (ζ : C(S1, X)) (_ : FreelyHomotopic z ζ)
    (γ : C(S1, X)) (_ : RepresentsLoop α γ),
    ENat.card {q : S1 × S1 // ζ q.1 = γ q.2}

theorem main :
    ∀ (Γ : Subgroup PSL2R), IsFuchsianFree Γ →
    ∀ (p : HyperbolicSurface Γ) (x y : FundamentalGroup (HyperbolicSurface Γ) p)
      (z : C(S1, HyperbolicSurface Γ)),
      Function.Injective z →
      geomIntersection z (x * y) ≠ 0 →
      ∀ n : ℕ, geomIntersection z ((x * y) ^ n * (y * x)) ≠ 0 := by
  sorry

end OMA.S_mo_258189
