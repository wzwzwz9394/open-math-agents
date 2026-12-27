import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Currently active research areas in topological groups

Source: https://mathoverflow.net/questions/309353 (Sumit Mittal, CC BY-SA)
Credit: @PianothShaveck

This is a request for research directions and papers. Here are three
connected reading projects, starting from the suggestion of user95282
to look at dynamics and harmonic analysis.

* Permutation groups and model theory. Start with Todor Tsankov,
  Unitary representations of oligomorphic groups (arXiv:1101.2194),
  Section 2, especially Theorem 2.4. Compare the diagonal orbits of two
  discrete homogeneous spaces with the double cosets of their stabilizers.
* Uniform structures and dynamics. I. Ben Yaacov and T. Tsankov,
  Locally aleph_0-categorical theories and locally Roelcke precompact
  groups (arXiv:2603.09711), study isometric actions and the local version
  of the condition below. Which finite tests survive localization?
* Unitary representation theory. Return to Tsankov's classification in
  arXiv:1101.2194. First ask how many coefficients determine a vector
  fixed by an open subgroup. Compare the resulting bound with examples
  from finite permutation representations.

Here is a common starting theorem for these projects, with no countability
hypothesis. It makes the connection quantitative: the same finite test set
for a pair of orbits gives a sampling map and a dimension bound. No claim
of novelty for the orbit criterion. The bibliography and research status
are context, not assertions about publication activity in Lean.
-/

namespace OMA.S_mo_309353

open Topology
open scoped InnerProductSpace
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]

def Covers (U V : Set G) (F : Finset G) : Prop :=
  ∀ g : G, ∃ f ∈ F, ∃ a ∈ U, ∃ b ∈ V, g = a * f * b

def Roelcke (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ W ∈ 𝓝 (1 : G), ∃ F : Finset G, Covers W W F

/-- On the two orbits of x and y, every pair can be translated to (x, g y).
The test asks if (x, f y) for f in F meet every diagonal orbit. -/
def Tests {X Y : Type u} [MulAction G X] [MulAction G Y]
    (x : X) (y : Y) (F : Finset G) : Prop :=
  ∀ g : G, ∃ f ∈ F, ∃ a : G, a • x = x ∧ a • (f • y) = g • y

def DiscretePairs (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X Y : Type u) [MulAction G X] [MulAction G Y] (x : X) (y : Y),
    IsOpen {a : G | a • x = x} → IsOpen {a : G | a • y = y} →
      ∃ F : Finset G, Tests x y F

/-- U fixes the vectors being sampled, V fixes the cyclic vector.
The conclusion applies to every subspace consisting of U-fixed vectors. -/
def Sampling (U V : Subgroup G) (F : Finset G) : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : G →* (E ≃ₗᵢ[ℂ] E)) (ξ : E) (W : Submodule ℂ E),
    Dense (Submodule.span ℂ (Set.range fun g => π g ξ) : Set E) →
    (∀ b ∈ V, π b ξ = ξ) → (∀ a ∈ U, ∀ w : W, π a w = (w : E)) →
    (∃ L : W →ₗ[ℂ] (↥F → ℂ), Function.Injective L ∧
       ∀ w : W, ∀ f : ↥F, L w f = ⟪π f.val ξ, (w : E)⟫_ℂ) ∧
    Module.Finite ℂ W ∧ Module.finrank ℂ W ≤ F.card

theorem main : ∀ (G : Type u) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G],
    (Roelcke G ↔ DiscretePairs G) ∧
    ∀ (X Y : Type u) [MulAction G X] [MulAction G Y] (x : X) (y : Y) (F : Finset G),
      (Tests x y F ↔ Covers (MulAction.stabilizer G x : Set G)
        (MulAction.stabilizer G y : Set G) F) ∧
      (Tests x y F → Sampling.{u,v} (MulAction.stabilizer G x)
        (MulAction.stabilizer G y) F) := by
  sorry

end OMA.S_mo_309353
