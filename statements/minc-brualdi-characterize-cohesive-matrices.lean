import Mathlib

/-!
# A spectral characterization of Brualdi's cohesive matrices

Source: https://yair-lavi.com/mincs-list/problem-14/ (R. A. Brualdi, 1985).
Credit: @asieke

The face consists of doubly stochastic matrices supported on A. Its relative
interior requires positivity at each active position, meaning one used by a
supported perfect matching. The statement also treats positivity at every
one in A, since some ones may belong to no perfect matching.

Use the same ordered matching hypergraph as in the companion characterization
of barycentric matrices (Minc problem 15). Cohesion asks if a least real
Z-eigenvalue of the doubled hypergraph admits an eigenvector with full
support. The stronger positivity convention also requires total support of A.
-/

namespace OMA.S_minc_brualdi_characterize_cohesive_matrices

variable {n : ℕ}

/-- Perfect matchings of the bipartite support graph. -/
abbrev Matching (A : Matrix (Fin n) (Fin n) ℕ) :=
  {σ : Equiv.Perm (Fin n) // ∀ i, A i (σ i) = 1}

/-- The face of the doubly stochastic polytope cut out by the zero positions. -/
def face (A : Matrix (Fin n) (Fin n) ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i j, A i j = 0 → X i j = 0

/-- Positions occurring in at least one perfect matching of the support. -/
def active (A : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) : Prop :=
  ∃ σ : Matching A, σ.val i = j

/-- A minimizing matrix positive on all positions prescribed by P. -/
def attained (A : Matrix (Fin n) (Fin n) ℕ) (P : Fin n → Fin n → Prop) : Prop :=
  ∃ X, face A X ∧ (∀ i j, P i j → 0 < X i j) ∧ ∀ Y, face A Y → X.permanent ≤ Y.permanent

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

/-- The least eigenvalue admits a real eigenvector with no zero coordinates. -/
def fullGroundState (E : Finset (Fin n → V)) : Prop :=
  ∃ x : V → ℝ, (∑ v, x v ^ 2) = 1 ∧ (∀ v, x v ≠ 0) ∧
    (∀ v, x v * link E x v = (n : ℝ) * form E x * x v) ∧
    ∀ r ∈ zSpectrum E, form E x ≤ r

theorem main :
    ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℕ, (∀ i j, A i j ≤ 1) → 0 < A.permanent →
      (attained A (active A) ↔ fullGroundState (edges A)) ∧
      (attained A (fun i j => A i j = 1) ↔
        (∀ i j, A i j = 1 → active A i j) ∧ fullGroundState (edges A)) := by
  sorry

end OMA.S_minc_brualdi_characterize_cohesive_matrices
