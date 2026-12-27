import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Open construction problems for manifolds

Source: https://mathoverflow.net/questions/291868 (nicolas bourbaki, CC BY-SA)
Credit: @PianothShaveck

Two related existence questions in transformation groups. Seek closed
manifolds covered by products of positive-dimensional spheres, with a
specified finite group acting freely by deck transformations.

1. For a finite p-group of rank r, can one always construct a free
   action on a product of r spheres of suitable dimensions? Seek a
   uniform construction in higher rank (r ≥ 4). Even a topological
   construction would be interesting. The stronger smooth problem is
   discussed by E. Yalçın, arXiv:1412.3141 §1, who gives smooth actions
   in rank three for odd p. See also Ünlü and Yalçın, arXiv:1006.5797,
   for the equivariant bundle approach and special families.
2. In the opposite direction, for odd p, can one construct a free
   action of an elementary abelian group of rank greater than k on
   a product of k spheres? One such example would disprove the sphere
   rank conjecture. See the introduction of arXiv:1412.3141. The
   restriction to odd primes matters in light of arXiv:2607.22844.

These are proposed research problems, not claims to settle either
conjecture. Below are exact construction targets for both. One may
instead build a finite open cover by patches disjoint from all their
nonidentity translates. In the second search it suffices to construct
rank k+1, even if the group originally sought is larger. The actions
are continuous for the discrete group, with no factorwise restriction.
The references and research status are bibliographic context.
-/

namespace OMA.S_mo_291868

abbrev ProductSpheres {k : ℕ} (d : Fin k → ℕ) :=
  (i : Fin k) → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d i + 2))) 1)

abbrev Elementary (p r : ℕ) := Multiplicative (Fin r → ZMod p)

def RankAtLeast (G : Type) [Group G] (p r : ℕ) : Prop :=
  ∃ e : Elementary p r →* G, Function.Injective e

def Construct (G : Type) [Group G] (k : ℕ) : Prop :=
  ∃ (d : Fin k → ℕ) (a : G →* (ProductSpheres d ≃ₜ ProductSpheres d)),
    ∀ g : G, g ≠ 1 → ∀ x, a g x ≠ x

def Patches (G : Type) [Group G] (k : ℕ) : Prop :=
  ∃ (d : Fin k → ℕ) (a : G →* (ProductSpheres d ≃ₜ ProductSpheres d))
    (C : Finset (Set (ProductSpheres d))),
    (∀ x, ∃ U ∈ C, x ∈ U) ∧
    ∀ U ∈ C, IsOpen U ∧ ∀ g : G, g ≠ 1 → ∀ x ∈ U, a g x ∉ U

theorem main : (∀ (G : Type) [Group G] [Finite G] (k : ℕ),
      Construct G k ↔ Patches G k) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ k : ℕ, 0 < k →
      ((∃ (G : Type) (_ : Group G) (_ : Finite G),
        RankAtLeast G p (k + 1) ∧ Construct G k) ↔
        Patches (Elementary p (k + 1)) k)) := by
  sorry

end OMA.S_mo_291868
