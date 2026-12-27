import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs

/-!
# Relation between Donaldson invariants and GW invariants

Source: https://mathoverflow.net/questions/264967 (Gorbz, CC BY-SA)
Credit: @PianothShaveck

The question asks for any precise relation. Here is a two-way one.
Blow up a smooth complex projective K3 at m distinct points off all
rational curves. Such points exist: rational curves occur in countably
many families, none sweeping out a K3 since it is not uniruled. Write
S for the blowup. Use the standard homology orientation and w = 0.
The mixed quadratic Donaldson coefficient, intersection form Q and
canonical class K determine ALL connected genus-zero, unmarked local
GW numbers of Tot(K_S) in K-negative degrees. Conversely their degree
K = -1 support together with Q recovers that Donaldson tensor.

Here are the closed formulas used to specify the numbers in Lean.

* For h in the integral lattice H₂(S), Kronheimer and Mrowka,
  Embedded surfaces and the structure of Donaldson's polynomial
  invariants, Prop. 7.23 (https://people.math.harvard.edu/~kronheim/structhm.pdf),
  give exp(Q(h,h)/2) times the product of cosh(E_i.h). Thus the
  coefficient of st at h = sx + ty is Q(x,y) + sum (E_i.x)(E_i.y).
  In the blowup coordinates H₂(K3) plus the exceptional summands,
  E_i.x = -x_i and K.x = -sum x_i. Only nonsingularity of the old
  intersection pairing is needed, so the lattice calculation is general.
* A K-negative connected genus-zero map projects to a curve meeting
  an exceptional component, since K is their sum. Its further projection
  to K3 must be constant: otherwise a chain would contain a rational
  curve through a center. Thus it lies over one exceptional line.
  The section in the canonical direction vanishes by negative degree
  on nonconstant components and connectedness on contracted trees.
  The line has normal bundle O(-1) + O(-1) in the total space, by
  splitting along the zero section. Hence the stable-map space here
  is proper and the degree d contribution is 1/d^3 by the
  Aspinwall-Morrison formula (Faber-Pandharipande, arXiv:math/9810173,
  C(0,d)). All other classes in this sector have empty moduli.

The theorem relates these explicit invariant values. The geometric
evaluations above are background, not claims of formalizing moduli spaces.
-/

namespace OMA.S_mo_264967

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℤ V] {m : ℕ}

abbrev Lattice (V : Type) (m : ℕ) := V × (Fin m → ℤ)

def intersection (B : LinearMap.BilinForm ℤ V) (x y : Lattice V m) : ℤ :=
  B x.1 y.1 - ∑ i, x.2 i * y.2 i

def canonical (x : Lattice V m) : ℤ := -∑ i, x.2 i

def exceptional (V : Type) [Zero V] (i : Fin m) : Lattice V m :=
  (0, fun j => if j = i then 1 else 0)

def donaldson (B : LinearMap.BilinForm ℤ V) (x y : Lattice V m) : ℤ :=
  intersection B x y + ∑ i, x.2 i * y.2 i

/-- Only used on K.beta = -d, d positive. -/
noncomputable def localGW (d : ℕ) (β : Lattice V m) : ℚ :=
  if ∃ i : Fin m, β = d • exceptional V i then 1 / (d : ℚ)^3 else 0

/-- Uses only Q, K and the Donaldson tensor. -/
def root (B : LinearMap.BilinForm ℤ V) (x : Lattice V m) : Prop :=
  canonical x = -1 ∧ intersection B x x = -1 ∧ ∀ y, donaldson B x y = 0

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℤ V]
    (B : LinearMap.BilinForm ℤ V) (_ : ∀ v, (∀ w, B v w = 0) → v = 0) (m : ℕ),
    (∀ (d : ℕ) (_ : 0 < d) (β : Lattice V m), canonical β = -(d : ℤ) →
      localGW d β = if ∃ x : Lattice V m, root B x ∧ β = d • x
        then 1 / (d : ℚ)^3 else 0) ∧
    ∃ S : Finset (Lattice V m),
      (∀ x, x ∈ S ↔ canonical x = -1 ∧ localGW 1 x ≠ 0) ∧
      ∀ x y, donaldson B x y = intersection B x y +
        ∑ e ∈ S, intersection B e x * intersection B e y := by
  sorry

end OMA.S_mo_264967
