import Mathlib

/-!
# Testing whether a function can be harmonic in a Riemannian metric

Source: https://mathoverflow.net/questions/486429
Question by Weifeng Sun (CC BY-SA).
Credit: @asieke

We take the classical interpretation discussed in the comments. The
input is a real-valued C² function on ℝⁿ and the metric is smooth
Riemannian, with no completeness restriction.

We give a necessary and sufficient test using only the first and second
derivatives of the input at rational points. It asks whether there is a
profile of integer bounds for which countably many finite systems of
real algebraic constraints are feasible. There is no requirement that
solutions to distinct finite systems be compatible. This is a mathematical
criterion. For a terminating decision method based on local queries the
answer is negative, even for smooth inputs. On the zero input, any finite
list of queried points leaves an indistinguishable input of the opposite
verdict, even when a query returns the entire local germ.
-/

namespace OMA.S_mo_486429
noncomputable section
open scoped ContDiff Topology

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev RationalPoint (n : ℕ) := Fin n → ℚ
abbrev Index (n : ℕ) := Fin n × Fin n × List (Fin n)

variable {n : ℕ}

def direction (i : Fin n) : Point n := Pi.single i 1

def d (f : Point n → ℝ) (i : Fin n) (x : Point n) : ℝ :=
  fderiv ℝ f x (direction i)

/-- Use the inverse metric density convention of mo-188326. In coordinates
A = √(det g) g⁻¹, so harmonicity is div(A grad f) = 0. The range consists
of all smooth positive definite A, with det A = 1 required in dimension
two. Indeed, take g = A⁻¹ in that dimension and otherwise take
g = (det A)^(1/(n-2)) A⁻¹. -/
def HarmonicMetric (f : Point n → ℝ) : Prop :=
  ∃ A : Point n → Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) ∧
    (∀ x, (A x).PosDef) ∧ (n = 2 → ∀ x, (A x).det = 1) ∧
    ∀ x, (∑ i, d (fun y => ∑ j, A y i j * d f j y) i x) = 0

/-- The word in an index lists ordered coordinate derivatives of entry ij.
Bounds are indexed by the integer radius of a ball and a derivative index. -/
abbrev Budget (n : ℕ) := ℕ → Index n → ℕ

abbrev Box (B : Budget n) (m : ℕ) :=
  (a : Index n) → Set.Icc (-(B m a : ℝ)) (B m a : ℝ)

def values {B : Budget n} {m : ℕ} (u : Box B m) (a : Index n) : ℝ := u a

def entries (u : Index n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => u (i, j, [])

def embed (q : RationalPoint n) : Point n := fun i => q i

/-- A pair of points in the open ball of radius r. Test positivity,
the expanded divergence equation and Taylor remainders through order r.
D controls the reciprocal determinant. -/
def PairTest (f : Point n → ℝ) (B : Budget n) (D : ℕ → ℕ) (r : ℕ)
    (x y : Point n) (u v : Index n → ℝ) : Prop :=
  ‖x‖ < r → ‖y‖ < r →
    (entries u).PosSemidef ∧ 1 ≤ (D r : ℝ) * (entries u).det ∧
    (n = 2 → (entries u).det = 1) ∧
    (∑ i, ∑ j, (u (i,j,[i]) * d f j x + u (i,j,[]) * d (d f j) i x)) = 0 ∧
    ∀ (i j : Fin n) (w : List (Fin n)), w.length ≤ r →
      ‖v (i,j,w) - u (i,j,w) - ∑ k, u (i,j,k::w) * (y - x) k‖ ≤
        (B r (i,j,w) : ℝ) * ‖y - x‖ ^ 2

/-- Each sample has an integer radius label m with the point inside
the m-ball, selecting a box of allowed values. With finite sample S and
cutoff N only the entries over S of orders ≤ N+1 are read. All other
entries of the table can be filled with zeros. -/
def FiniteTests (f : Point n → ℝ) : Prop :=
  ∃ (B : Budget n) (D : ℕ → ℕ), ∀ (S : Finset (ℕ × RationalPoint n)) (N : ℕ),
    ∃ U : (p : ℕ × RationalPoint n) → Box B p.1,
      ∀ p ∈ S, ∀ q ∈ S, ‖embed p.2‖ < p.1 → ‖embed q.2‖ < q.1 →
        ∀ r ≤ N, PairTest f B D r (embed p.2) (embed q.2) (values (U p)) (values (U q))

theorem main :
    (∀ (n : ℕ) (f : Point n → ℝ), ContDiff ℝ 2 f →
      (HarmonicMetric f ↔ FiniteTests f)) ∧
    (∀ n : ℕ, 0 < n → HarmonicMetric (fun _ : Point n => (0 : ℝ)) ∧
      ∀ S : Finset (Point n), ∃ g : Point n → ℝ, ContDiff ℝ ∞ g ∧
        (∀ x ∈ S, ∀ᶠ y in 𝓝 x, g y = 0) ∧ ¬ HarmonicMetric g) := by
  sorry

end
end OMA.S_mo_486429
