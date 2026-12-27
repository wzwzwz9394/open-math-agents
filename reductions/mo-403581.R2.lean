import OMAStatements.S_mo_403581
import Mathlib

-- Reduction mo-403581.R2: a non-smoothable closed manifold with a circle action and finitely many
-- fixed points.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- FINITENESS OF THE FIXED SET IS NOT A CONSTRUCTION PROBLEM, IT IS A TOPOLOGY LEMMA. The target asks
-- for a closed topological manifold carrying NO smooth structure, together with a circle action whose
-- fixed set is nonempty and FINITE. The finiteness looks like one more thing to arrange, but it is
-- free once the fixed points are ISOLATED: the fixed set of a continuous action on a Hausdorff space
-- is closed, being the intersection over group elements of the equalisers `{x | g • x = x}`, each
-- closed; a closed subset of a compact space is compact; and a compact discrete space is finite. My
-- glue proves exactly that chain, so neither step ever mentions finiteness or cardinality.
--
-- WHAT THAT BUYS: the research steps get to work with the GEOMETRIC condition - isolated fixed points
-- - instead of a counting condition. Every natural construction of a circle action produces isolated
-- fixed points directly (think of rotations of a sphere, or scalar multiplication on complex
-- coordinates, where the fixed set is cut out by vanishing of coordinates), and nobody has to argue
-- about cardinalities afterwards. The isolation condition is also the one that interacts with the
-- fixed-point theory: for a circle action, isolated fixed points are what make the Atiyah-Bott-Berline-
-- Vergne localisation and the Kosniowski-style constraints apply.
--
-- THE SPLIT IS "GET AN EXAMPLE" THEN "MAKE THE FIXED POINTS ISOLATED". The first step asks only for a
-- non-smoothable closed manifold with a circle action having SOME fixed point, with no condition on
-- the fixed set; this is where the hard input lives, since non-smoothability is a deep fact -
-- Freedman's E8-type four-manifolds are the standard source, and Kirby-Siebenmann theory is what
-- detects the obstruction. The second step is the upgrade: from any such example produce one whose
-- fixed set is discrete. That is a genuinely separate task - a given action may fix a whole
-- submanifold, and shrinking the fixed set typically means changing the action rather than the space.
--
-- WHY NOT SPLIT ALONG THE PRODUCT CONSTRUCTION, as the existing R1 does: R1 builds the example from a
-- non-smoothable product with a torus together with a six-dimensional model action having exactly two
-- fixed points. That is a concrete and good route, but it commits both steps to specific dimensions
-- and to a specific model. This reduction commits to nothing: a prover may realise the first step in
-- any dimension and by any construction, and the second step is stated as a general upgrade. The two
-- reductions are therefore complementary rather than competing.

namespace OMA.R_mo_403581_R2

open OMA.S_mo_403581

/-- **An example with no condition on the fixed set.** There is a closed topological manifold with no
smooth structure carrying a circle action with at least one fixed point.

Where the hard input lives. Non-smoothability of a closed topological manifold is deep: the standard
examples are Freedman's four-manifolds whose Kirby-Siebenmann invariant obstructs smoothing, and the
step is open here mainly as a formalisation problem - that theory is far from Mathlib. No constraint
is placed on the dimension or on the shape of the fixed set, so any construction is admissible. -/
def H1 : Prop := HasExample (fun _ _ => True)

/-- **Isolating the fixed points.** Any such example can be replaced by one whose fixed set is
discrete.

The upgrade step, and genuinely separate from the first: an arbitrary circle action may fix an entire
submanifold, and reducing the fixed set to isolated points generally means changing the action, not
the space - for instance by combining it with a rotation that has isolated fixed points, or by
restricting to a subgroup whose fixed set is smaller. Discreteness is the right target because my glue
converts it to finiteness using only that the fixed set is closed in a compact Hausdorff space. -/
def H2 : Prop := HasExample (fun _ _ => True) → HasExample (fun F _ => DiscreteTopology F)

theorem main : H1 → H2 → type_of% @OMA.S_mo_403581.main := by
  intro h1 h2
  obtain ⟨n, M, mtop, mcharts, maction, hT2, hSC, hcomp, hns, hcsm, hne, hdisc⟩ := h2 h1
  refine ⟨n, M, mtop, mcharts, maction, hT2, hSC, hcomp, hns, hcsm, hne, ?_⟩
  -- the fixed set is closed, hence compact; being discrete as well, it is finite
  have hclosed : IsClosed (MulAction.fixedPoints Circle M) := by
    have hEq : MulAction.fixedPoints Circle M = ⋂ g : Circle, {x : M | g • x = x} := by
      ext x
      simp [MulAction.mem_fixedPoints, Set.mem_iInter]
    rw [hEq]
    exact isClosed_iInter fun g =>
      isClosed_eq (continuous_const.smul continuous_id) continuous_id
  haveI : CompactSpace (MulAction.fixedPoints Circle M) :=
    isCompact_iff_compactSpace.mp hclosed.isCompact
  exact finite_of_compact_of_discrete

end OMA.R_mo_403581_R2
