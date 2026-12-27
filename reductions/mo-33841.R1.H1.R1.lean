import OMAReductions.R_mo_33841_R1

/-!
# Reduction of mo-33841.R1.H1 by deriving path-connectedness, connectedness, and infiniteness of `N`

Every contractible noncompact topological space `N` is nonempty, path-connected, connected, and
infinite (since every finite space is compact).
-/

namespace OMA.R_mo_33841_R1_H1_R1

open scoped Manifold ContDiff

/-- Contractibility and noncompactness force `PathConnectedSpace N`, `ConnectedSpace N`, and `Infinite N`. -/
def H1 : Prop :=
  ∀ (N : Type) [TopologicalSpace N],
    ContractibleSpace N → ¬ CompactSpace N →
    PathConnectedSpace N ∧ ConnectedSpace N ∧ Infinite N

/-- Product diffeomorphism `ℝ × N ≅ ℝ^4` for infinite path-connected contractible open 3-manifolds. -/
def H2 : Prop :=
  ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace Real (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N],
    PathConnectedSpace N → ConnectedSpace N → Infinite N →
    ContractibleSpace N → ¬ CompactSpace N →
    Nonempty (Diffeomorph
      ((𝓘(Real, Real)).prod (𝓡 3)) (𝓡 4)
      (Real × N) (EuclideanSpace Real (Fin 4)) ∞)

theorem main : H1 → H2 → OMA.R_mo_33841_R1.H1 := by
  intro h1 h2 N _ _ _ hcontr hncomp
  obtain ⟨hpath, hconn, hinf⟩ := h1 N hcontr hncomp
  exact h2 N hpath hconn hinf hcontr hncomp

end OMA.R_mo_33841_R1_H1_R1
