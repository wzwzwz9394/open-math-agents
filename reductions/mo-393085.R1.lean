import OMAStatements.S_mo_393085
import Mathlib

-- Reduction mo-393085.R1: triangulating a manifold by minimal surfaces.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE QUESTION HAS TWO INDEPENDENT HALVES, and they come from different subjects. One is that the
-- manifold can be triangulated at all, with finitely many faces and every facet of the right
-- dimension - that is Whitehead's theorem on smooth triangulations, differential topology from
-- 1940, and nothing in it mentions minimality. The other is that a triangulation, once it exists,
-- can be replaced by one whose codimension-one faces are minimal surfaces - that is geometric
-- measure theory and it is the open part. Splitting there is the honest split: a solution of the
-- problem will consist of exactly these two inputs, and separating them means the person working
-- on the hard half may assume a triangulation is given rather than having to build one.
--
-- WHAT IS KNOWN ABOUT THE HARD HALF, so that nobody starts from scratch. For surfaces, n = 2, the
-- minimal faces are geodesics, and geodesic triangulations exist for hyperbolic and flat metrics
-- but need not exist for an arbitrary metric on a sphere - already there the deformation has to
-- move the vertices, not only the faces. In higher dimensions the natural tool is Plateau: fill
-- each codimension-one skeleton cell with an area-minimising current and hope the result is a
-- smooth embedded disc meeting the others only along the skeleton. Both hopes can fail -
-- minimisers can be singular from dimension 8 onward, and nearby minimal discs can intersect - so
-- the hard step is not a routine application of existence theory but a statement about the
-- existence of a COMPATIBLE family, which is why the question has stayed open on MathOverflow.

namespace OMA.R_mo_393085_R1

open OMA.S_mo_393085
open scoped ContDiff InnerProductSpace Topology

/-- **Whitehead triangulation.** Every compact set that is locally parametrised by orthonormal
`n`-dimensional patches admits a finite simplicial complex homeomorphic to it whose facets all
have `n + 1` vertices.

This is classical differential topology and is not part of the question: a compact smooth
`n`-manifold has a finite smooth triangulation, and the hypothesis here is exactly a smooth
`n`-manifold structure written through charts. No minimality is asserted. Mathlib has the
simplicial complex API but not the triangulation theorem, so this step is a substantial
formalisation task that is independently useful - any future problem about triangulated manifolds
needs it. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (M : Set (E m)), IsCompact M →
    (∀ x ∈ M, ∃ f : E n → E m, OrthonormalPatch M x f) →
    ∃ (d : ℕ) (K : Geometry.SimplicialComplex ℝ (E d)) (_h : K.space ≃ₜ M),
      K.faces.Finite ∧ (∀ s ∈ K.facets, s.card = n + 1)

/-- **Minimal replacement of a given triangulation.** Given any finite triangulation of the
manifold whose facets have `n + 1` vertices, there is another one, with the same properties, in
which every face with `n` vertices sits on a minimal hypersurface of the manifold.

This is the whole open content, and it is stated for an ARBITRARY given triangulation so that it
does not secretly contain the existence half: the input is a triangulation, the output is a better
one. The deformation must move the vertices as well as the faces, since fixing the vertices
already fails for the round sphere, and it must produce a compatible family of minimal faces
rather than minimising each face separately - independent minimisers can intersect, and
area-minimising hypersurfaces can be singular in dimension eight and above, so the statement is
not a corollary of Plateau's problem. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (M : Set (E m)) (d : ℕ) (K : Geometry.SimplicialComplex ℝ (E d))
      (_h : K.space ≃ₜ M), IsCompact M →
    (∀ x ∈ M, ∃ f : E n → E m, OrthonormalPatch M x f) →
    K.faces.Finite → (∀ s ∈ K.facets, s.card = n + 1) →
    ∃ (d' : ℕ) (K' : Geometry.SimplicialComplex ℝ (E d')) (h' : K'.space ≃ₜ M),
      K'.faces.Finite ∧ (∀ s ∈ K'.facets, s.card = n + 1) ∧
      ∀ s ∈ K'.faces, s.card = n →
        MinimalIn (n - 1) M {y | ∃ x : K'.space, x.val ∈ OpenFace s ∧ (h' x).val = y}

theorem main : H1 → H2 → type_of% @OMA.S_mo_393085.main := by
  intro h1 h2 n m M hcomp hpatch
  obtain ⟨d, K, h, hfin, hfacets⟩ := h1 n m M hcomp hpatch
  exact h2 n m M d K h hcomp hpatch hfin hfacets

end OMA.R_mo_393085_R1
