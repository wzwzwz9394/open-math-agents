import Mathlib

/-!
# Isospectral seven-dimensional spherical space forms with non-isomorphic fundamental groups

Source: problem `isospectral-spherical-space-forms-smallest-dimension` of Left to Solve.

A spherical space form is the quotient of the round unit sphere by a finite group of orthogonal
maps acting freely, with the induced metric. Two are isospectral when their Laplace-Beltrami
operators have the same eigenvalues with the same multiplicities. The entry asks for the SMALLEST
dimension carrying an isospectral pair whose fundamental groups are not isomorphic, records that
the answer is seven, eleven or fifteen, and gives the equivalent yes-or-no form it is asked in
here: does such a pair exist in dimension seven? A disproof moves the question to dimension
eleven, which the same file would carry with the two occurrences of eight replaced by twelve.

Encoding of the spectrum. Mathlib has no Laplace-Beltrami operator on a manifold, so the spectrum
is written the classical way, which is also how every paper on the subject computes it: on the
quotient of the sphere by the group, the eigenvalue indexed by a natural number has multiplicity
equal to the dimension of the space of polynomials in one more variable than the dimension that
are HOMOGENEOUS of that degree, HARMONIC - killed by the sum of the second partial derivatives -
and INVARIANT under the substitution action of every element of the group. The eigenvalues
themselves are the same numbers for every quotient of the same sphere, so having the same spectrum
with multiplicities is exactly having these dimensions equal for every degree, which is the
condition stated here. The three conditions are each a submodule - the homogeneous one from
Mathlib, the kernel of the polynomial Laplacian, and the intersection over the group of the
kernels of substitution minus the identity - so the multiplicity is the rank of their
intersection.

Free action is written on the sphere as the sum of squares equal to one, rather than through a
norm, because the norm carried by functions on a finite index type is the supremum one and would
say something else.

`main` asserts that such a pair exists in dimension seven: two finite groups of orthogonal eight
by eight matrices, each acting freely on the unit sphere, with equal multiplicities in every
degree and with no group isomorphism between them. Prove or disprove.
-/

namespace OMA.S_isospectral_spherical_space_forms_smallest_dimension

open MvPolynomial

/-- The polynomial Laplacian in `m` variables. -/
noncomputable def lap (m : ℕ) : MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin m) ℝ :=
  ∑ i : Fin m, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

/-- Substitution of an orthogonal matrix into a polynomial. -/
noncomputable def sub (m : ℕ) (g : Matrix (Fin m) (Fin m) ℝ) :
    MvPolynomial (Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ :=
  aeval fun j : Fin m => ∑ i : Fin m, C (g i j) * X i

/-- The homogeneous harmonic polynomials of a given degree that are invariant under the group. -/
noncomputable def invHarm (m k : ℕ) (G : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ)) :
    Submodule ℝ (MvPolynomial (Fin m) ℝ) :=
  homogeneousSubmodule (Fin m) ℝ k ⊓ LinearMap.ker (lap m) ⊓
    ⨅ g : G, LinearMap.ker ((sub m (g.1 : Matrix (Fin m) (Fin m) ℝ)).toLinearMap - LinearMap.id)

/-- The group acts freely on the unit sphere. -/
def ActsFreely (m : ℕ) (G : Subgroup (Matrix.orthogonalGroup (Fin m) ℝ)) : Prop :=
  ∀ g : G, g ≠ 1 → ∀ x : Fin m → ℝ, (∑ i : Fin m, x i ^ 2) = 1 →
    (g.1 : Matrix (Fin m) (Fin m) ℝ).mulVec x ≠ x

/-- Isospectral seven-dimensional spherical space forms with non-isomorphic groups exist. -/
theorem main :
    ∃ G1 G2 : Subgroup (Matrix.orthogonalGroup (Fin 8) ℝ),
      Finite G1 ∧ Finite G2 ∧ ActsFreely 8 G1 ∧ ActsFreely 8 G2 ∧
      (∀ k : ℕ, Module.finrank ℝ (invHarm 8 k G1) = Module.finrank ℝ (invHarm 8 k G2)) ∧
      IsEmpty (G1 ≃* G2) := by
  sorry

end OMA.S_isospectral_spherical_space_forms_smallest_dimension
