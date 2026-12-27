import OMAReductions.R_mo_424953_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Function
open scoped Manifold ContDiff

namespace OMA.R_mo_424953_R1_H3_R1_H3_R1_H2_R1

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Topological core: a continuous transverse 2-frame along a surface immersion into
five-space. The rank-three normal bundle has a 2-frame because
w₂(ν) = w₂(TM) + w₁(TM)² = 0 for closed surfaces (Wu formula). -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (E 2) M] [IsManifold 𝓘(ℝ, E 2) ∞ M]
    (f : M → E 5), ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ f →
    (∀ x, Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x)) →
    ∃ v w : M → E 5, Continuous v ∧ Continuous w ∧
      ∀ (x : M) (u : TangentSpace 𝓘(ℝ, E 2) x) (a b : ℝ),
        mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x u = a • v x + b • w x →
        u = 0 ∧ a = 0 ∧ b = 0

/-- Analytic step: on a compact surface, transversality of a 2-frame is an open
condition in the uniform topology, and smooth maps are uniformly dense in continuous
maps, so a continuous transverse 2-frame can be replaced by a smooth one. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (E 2) M] [IsManifold 𝓘(ℝ, E 2) ∞ M]
    (f : M → E 5), ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ f →
    (∀ x, Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x)) →
    ∀ v w : M → E 5, Continuous v → Continuous w →
      (∀ (x : M) (u : TangentSpace 𝓘(ℝ, E 2) x) (a b : ℝ),
        mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x u = a • v x + b • w x →
        u = 0 ∧ a = 0 ∧ b = 0) →
    ∃ v' w' : M → E 5, ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ v' ∧
      ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ w' ∧
      ∀ (x : M) (u : TangentSpace 𝓘(ℝ, E 2) x) (a b : ℝ),
        mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x u = a • v' x + b • w' x →
        u = 0 ∧ a = 0 ∧ b = 0

theorem main : H1 → H2 → OMA.R_mo_424953_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 M _ _ _ _ _ _ _ f hf hi
  obtain ⟨v, w, hv, hw, ht⟩ := h1 M f hf hi
  exact h2 M f hf hi v w hv hw ht

end OMA.R_mo_424953_R1_H3_R1_H3_R1_H2_R1
