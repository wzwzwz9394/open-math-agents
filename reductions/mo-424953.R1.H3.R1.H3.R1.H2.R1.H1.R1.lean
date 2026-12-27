import OMAReductions.R_mo_424953_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Function
open scoped Manifold ContDiff

namespace OMA.R_mo_424953_R1_H3_R1_H3_R1_H2_R1_H1_R1

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Intrinsic core (Wu formula content): every closed surface has a formal immersion
into three-space, a smooth fiberwise injective map from the tangent bundle to a trivial
rank-three bundle. Equivalently TM ⊕ det TM is trivial, since w₂ + w₁² = 0 for
closed surfaces. It does not depend on the immersion into five-space. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (E 2) M] [IsManifold 𝓘(ℝ, E 2) ∞ M],
    ∃ F : ∀ x : M, TangentSpace 𝓘(ℝ, E 2) x →L[ℝ] E 3,
      ContMDiff 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 3) ∞
        (fun p : TangentBundle 𝓘(ℝ, E 2) M => F p.1 p.2) ∧
      ∀ x, Injective (F x)

/-- Stable range cancellation: if TM embeds in a trivial rank-three bundle with line
cokernel L, then the rank-three normal bundle ν of an immersion into five-space satisfies
ν ⊕ ε³ ≅ ε⁵ ⊕ L, so ν ≅ L ⊕ ε² because the rank exceeds the base dimension.
The two trivial summands give a continuous transverse 2-frame. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (E 2) M] [IsManifold 𝓘(ℝ, E 2) ∞ M]
    (f : M → E 5), ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ f →
    (∀ x, Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x)) →
    ∀ F : ∀ x : M, TangentSpace 𝓘(ℝ, E 2) x →L[ℝ] E 3,
      ContMDiff 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 3) ∞
        (fun p : TangentBundle 𝓘(ℝ, E 2) M => F p.1 p.2) →
      (∀ x, Injective (F x)) →
    ∃ v w : M → E 5, Continuous v ∧ Continuous w ∧
      ∀ (x : M) (u : TangentSpace 𝓘(ℝ, E 2) x) (a b : ℝ),
        mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x u = a • v x + b • w x →
        u = 0 ∧ a = 0 ∧ b = 0

theorem main : H1 → H2 → OMA.R_mo_424953_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 M _ _ _ _ _ _ _ f hf hi
  obtain ⟨F, hF, hFi⟩ := h1 M
  exact h2 M f hf hi F hF hFi

end OMA.R_mo_424953_R1_H3_R1_H3_R1_H2_R1_H1_R1
