import Mathlib

/-!
# Characterize Brualdi's barycentric binary matrices

Source: https://yair-lavi.com/mincs-list/problem-15/ (R. A. Brualdi, 1985).
Credit: @asieke

The proposed characterization is spectral. Construct an ordered hypergraph
on the perfect matchings of the support. An edge records matchings from
which taking row i of matching i again yields a perfect matching.

Double each vertex occurrence in an edge. The resulting homogeneous form
of degree 2n has a real Z-spectrum, defined by the explicit normalized
eigen-equations below. The criterion compares that spectrum with the edge
density of the original hypergraph. It uses only the incidence structure,
and makes no efficiency claim.
-/

namespace OMA.S_minc_brualdi_characterize_barycentric_matrices

variable {n : ℕ}

/-- Perfect matchings of the bipartite support graph. -/
abbrev Matching (A : Matrix (Fin n) (Fin n) ℕ) :=
  {σ : Equiv.Perm (Fin n) // ∀ i, A i (σ i) = 1}

/-- The arithmetic mean of all permutation matrices supported by A. -/
noncomputable def barycenter (A : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (Fintype.card (Matching A) : ℝ)⁻¹ • ∑ σ : Matching A, σ.val.permMatrix ℝ

/-- Brualdi's definition, with no total support or indecomposability assumption. -/
def Barycentric (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, X ∈ doublyStochastic ℝ (Fin n) →
    (∀ i j, A i j = 0 → X i j = 0) → (barycenter A).permanent ≤ X.permanent

/-- An ordered edge selects distinct columns, one for each row. -/
noncomputable def edges (A : Matrix (Fin n) (Fin n) ℕ) : Finset (Fin n → Matching A) :=
  Finset.univ.filter fun e => Function.Injective (fun i => (e i).val i)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Adjacency form with every vertex occurrence doubled. -/
noncomputable def form (E : Finset (Fin n → V)) (x : V → ℝ) : ℝ :=
  ∑ e ∈ E, ∏ i, x (e i) ^ 2

/-- The link counts all occurrences of v, including multiplicities. -/
noncomputable def link (E : Finset (Fin n → V)) (x : V → ℝ) (v : V) : ℝ :=
  ∑ e ∈ E, ∑ i : Fin n, if e i = v then ∏ j ∈ Finset.univ.erase i, x (e j) ^ 2 else 0

/-- Real Z-eigenvalues. The gradient has coordinate 2 xᵥ linkᵥ.
We include the value equation so that the convention covers degree zero. -/
def zSpectrum (E : Finset (Fin n → V)) : Set ℝ :=
  {r | ∃ x : V → ℝ, (∑ v, x v ^ 2) = 1 ∧ form E x = r ∧
    ∀ v, x v * link E x v = (n : ℝ) * r * x v}

/-- A support is barycentric exactly when its matching hypergraph's edge
density equals the least real Z-eigenvalue of the doubled hypergraph. -/
theorem main :
    ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℕ, (∀ i j, A i j ≤ 1) → 0 < A.permanent →
      (Barycentric A ↔ IsLeast (zSpectrum (edges A))
        (((edges A).card : ℝ) / (Fintype.card (Matching A) : ℝ) ^ n)) := by
  sorry

end OMA.S_minc_brualdi_characterize_barycentric_matrices
