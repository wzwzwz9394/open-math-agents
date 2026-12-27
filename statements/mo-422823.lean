import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Any manifold in Fujiki class C admits a Kahler deformation?

Source: https://mathoverflow.net/questions/422823

A connected compact complex manifold `X` belongs to Fujiki class `C` if it is bimeromorphic to a
compact Kahler manifold. The question asks whether for every `X` in Fujiki class `C`, there exists
a holomorphic deformation `π : E → B` of `X` (with central fiber `π⁻¹(b₀) ≅ X`) such that every
neighborhood `U` of `b₀` in `B` contains a point `t ∈ U` whose fiber `X_t = π⁻¹(t)` is Kahler.
-/

namespace OMA.S_mo_422823

open scoped Manifold

/-- Pullback of a real continuous alternating `2`-form `ω` on a complex `n`-manifold `X` along the
inverse of a chart `e`, giving its local coordinate representation on `e.target ⊆ Fin n → ℂ`. -/
noncomputable def localTwoForm (n : ℕ)
    {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (ω : ∀ x : X, TangentSpace 𝓘(ℂ, Fin n → ℂ) x [⋀^Fin 2]→L[ℝ] ℝ)
    (e : OpenPartialHomeomorph X (Fin n → ℂ)) (z : Fin n → ℂ) :
    (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (ω (e.symm z)).compContinuousLinearMap
    ((mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) e.symm z).restrictScalars ℝ)

/-- A Kahler form on a complex `n`-manifold `X`: a smooth (`C^∞`), closed (`dω = 0`), `J`-invariant
(type `(1, 1)`) real `2`-form `ω` such that `ω_x(u, i • u) > 0` for every nonzero tangent vector
`u` at `x`. -/
structure IsKahlerForm (n : ℕ)
    {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (ω : ∀ x : X, TangentSpace 𝓘(ℂ, Fin n → ℂ) x [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  smooth : ∀ e ∈ atlas (Fin n → ℂ) X, ContDiffOn ℝ (⊤ : ℕ∞) (localTwoForm n ω e) e.target
  closed : ∀ e ∈ atlas (Fin n → ℂ) X, ∀ z ∈ e.target, ∀ u v w : Fin n → ℂ,
    (fderiv ℝ (localTwoForm n ω e) z u) ![v, w] -
      (fderiv ℝ (localTwoForm n ω e) z v) ![u, w] +
      (fderiv ℝ (localTwoForm n ω e) z w) ![u, v] = 0
  j_invariant : ∀ (x : X) (u v : TangentSpace 𝓘(ℂ, Fin n → ℂ) x),
    ω x ![Complex.I • u, Complex.I • v] = ω x ![u, v]
  pos : ∀ (x : X) (u : TangentSpace 𝓘(ℂ, Fin n → ℂ) x), u ≠ 0 →
    0 < ω x ![u, Complex.I • u]

/-- A complex `n`-manifold `X` is Kahler if it admits a Kahler form. -/
def IsKahlerManifold (n : ℕ)
    (X : Type) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] : Prop :=
  ∃ ω : ∀ x : X, TangentSpace 𝓘(ℂ, Fin n → ℂ) x [⋀^Fin 2]→L[ℝ] ℝ, IsKahlerForm n ω

/-- A closed complex-analytic subset `S` of a complex `n`-manifold `X`: `S` is closed and locally
cut out by finitely many holomorphic functions. -/
def IsClosedAnalyticSubset (n : ℕ)
    {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] (S : Set X) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, ∃ (U : Set X) (m : ℕ) (g : Fin m → X → ℂ),
    IsOpen U ∧ x ∈ U ∧
      (∀ i : Fin m, ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (⊤ : ℕ∞) (g i) U) ∧
      U ∩ S = {y ∈ U | ∀ i : Fin m, g i y = 0}

/-- A holomorphic bimeromorphic modification `f : Z → X` between connected compact complex
`n`-manifolds: a surjective holomorphic map restricting to a biholomorphism `Z \ SZ ≃ X \ SX`
outside proper closed complex-analytic subsets `SZ ⊂ Z` and `SX ⊂ X`. -/
def IsBimeromorphicModification (n : ℕ)
    {Z : Type} [TopologicalSpace Z] [ChartedSpace (Fin n → ℂ) Z]
    {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (f : Z → X) : Prop :=
  ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (⊤ : ℕ∞) f ∧
    Function.Surjective f ∧
    ∃ (SZ : Set Z) (SX : Set X) (g : X → Z),
      IsClosedAnalyticSubset n SZ ∧ SZ ≠ Set.univ ∧
        IsClosedAnalyticSubset n SX ∧ SX ≠ Set.univ ∧
        ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (⊤ : ℕ∞) g SXᶜ ∧
        Set.MapsTo f SZᶜ SXᶜ ∧ Set.MapsTo g SXᶜ SZᶜ ∧
        (∀ z ∈ SZᶜ, g (f z) = z) ∧ (∀ x ∈ SXᶜ, f (g x) = x)

/-- Two connected compact complex `n`-manifolds `X` and `Y` are bimeromorphic if they are linked by
a roof of holomorphic bimeromorphic modifications `X ← Z → Y` from a connected compact complex
`n`-manifold `Z`. -/
def AreBimeromorphic (n : ℕ)
    (X : Type) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y] : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : SecondCountableTopology Z)
    (_ : CompactSpace Z) (_ : ConnectedSpace Z) (_ : ChartedSpace (Fin n → ℂ) Z)
    (_ : IsManifold 𝓘(ℂ, Fin n → ℂ) (⊤ : ℕ∞) Z) (p : Z → X) (q : Z → Y),
    IsBimeromorphicModification n p ∧ IsBimeromorphicModification n q

/-- A connected compact complex `n`-manifold `X` is in Fujiki class `C` if it is bimeromorphic to a
connected compact Kahler `n`-manifold `Y`. -/
def InFujikiClassC (n : ℕ)
    (X : Type) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SecondCountableTopology Y)
    (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace (Fin n → ℂ) Y)
    (_ : IsManifold 𝓘(ℂ, Fin n → ℂ) (⊤ : ℕ∞) Y),
    IsKahlerManifold n Y ∧ AreBimeromorphic n X Y

/-- A holomorphic embedding `j : F → E` (topological embedding and injective holomorphic immersion)
identifying a complex `n`-manifold `F` with the fiber `π ⁻¹' {b}` of `π : E → B`. -/
def IsComplexFiber (n k : ℕ)
    {E : Type} [TopologicalSpace E] [ChartedSpace (Fin (n + k) → ℂ) E]
    {B : Type} (π : E → B) (b : B)
    {F : Type} [TopologicalSpace F] [ChartedSpace (Fin n → ℂ) F] (j : F → E) : Prop :=
  ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + k) → ℂ) (⊤ : ℕ∞) j ∧
    Topology.IsEmbedding j ∧
    (∀ y : F, Function.Injective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + k) → ℂ) j y)) ∧
    Set.range j = π ⁻¹' {b}

/-- A holomorphic deformation `π : E → (B, b₀)` of a compact complex `n`-manifold `X`: a proper
holomorphic submersion `π` from a complex `(n + k)`-manifold `E` to a connected complex
`k`-manifold `B` with base point `b₀` and central fiber `π ⁻¹' {b₀}` identified with `X` via `j₀`.
-/
def IsDeformation (n k : ℕ)
    {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {E : Type} [TopologicalSpace E] [ChartedSpace (Fin (n + k) → ℂ) E]
    {B : Type} [TopologicalSpace B] [ChartedSpace (Fin k → ℂ) B]
    (π : E → B) (b₀ : B) (j₀ : X → E) : Prop :=
  ContMDiff 𝓘(ℂ, Fin (n + k) → ℂ) 𝓘(ℂ, Fin k → ℂ) (⊤ : ℕ∞) π ∧
    IsProperMap π ∧
    (∀ p : E, Function.Surjective (mfderiv 𝓘(ℂ, Fin (n + k) → ℂ) 𝓘(ℂ, Fin k → ℂ) π p)) ∧
    IsComplexFiber n k π b₀ j₀

/-- The fiber `π ⁻¹' {t}` of `π : E → B` over `t : B` is a compact Kahler `n`-manifold. -/
def HasKahlerFiber (n k : ℕ)
    {E : Type} [TopologicalSpace E] [ChartedSpace (Fin (n + k) → ℂ) E]
    {B : Type} (π : E → B) (t : B) : Prop :=
  ∃ (Xt : Type) (_ : TopologicalSpace Xt) (_ : T2Space Xt) (_ : SecondCountableTopology Xt)
    (_ : CompactSpace Xt) (_ : ChartedSpace (Fin n → ℂ) Xt)
    (_ : IsManifold 𝓘(ℂ, Fin n → ℂ) (⊤ : ℕ∞) Xt) (j : Xt → E),
    IsComplexFiber n k π t j ∧ IsKahlerManifold n Xt

/-- Does every connected compact complex manifold `X` in Fujiki class `C` admit a holomorphic
deformation `π : E → (B, b₀)` such that every neighborhood `U` of `b₀` contains a point `t ∈ U`
whose fiber `π ⁻¹' {t}` is Kahler? -/
theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Fin n → ℂ) X]
      [IsManifold 𝓘(ℂ, Fin n → ℂ) (⊤ : ℕ∞) X],
      InFujikiClassC n X →
      ∃ (k : ℕ) (E B : Type) (_ : TopologicalSpace E) (_ : T2Space E)
        (_ : SecondCountableTopology E) (_ : ChartedSpace (Fin (n + k) → ℂ) E)
        (_ : IsManifold 𝓘(ℂ, Fin (n + k) → ℂ) (⊤ : ℕ∞) E)
        (_ : TopologicalSpace B) (_ : T2Space B) (_ : SecondCountableTopology B)
        (_ : ConnectedSpace B) (_ : ChartedSpace (Fin k → ℂ) B)
        (_ : IsManifold 𝓘(ℂ, Fin k → ℂ) (⊤ : ℕ∞) B)
        (π : E → B) (b₀ : B) (j₀ : X → E),
        IsDeformation n k π b₀ j₀ ∧
          ∀ U ∈ nhds b₀, ∃ t ∈ U, HasKahlerFiber n k π t := by
  sorry

end OMA.S_mo_422823
