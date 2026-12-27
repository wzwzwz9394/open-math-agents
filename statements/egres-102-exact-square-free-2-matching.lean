import Mathlib

/-!
# Polynomial-time maximum square-free 2-matching in general graphs

Source: https://oldlemon.cs.elte.hu/egres/open/Maximum_square-free_2-matching
(EGRES Open Problem 102, Egerváry Research Group; see also Noguchi and Terao,
arXiv:2612.02081, Theorem 4).
Credit: @seionwon

Problem: Is there a deterministic polynomial-time algorithm that finds a maximum-size
square-free 2-matching in an arbitrary finite simple graph?

Definitions and conventions:
* An arbitrary finite simple undirected graph on `n` vertices is represented on `Fin n` by a
  symmetric, irreflexive Boolean adjacency matrix `G : Fin n → Fin n → Bool`.
* A subset of edges `F ⊆ E(G)` is represented by a symmetric, irreflexive Boolean matrix
  `F : Fin n → Fin n → Bool` with `F i j = true → G i j = true`.
* `F` is a *square-free 2-matching* of `G` when every vertex has degree at most `2` in `F` and
  `F` contains no cycle of length `4` (four pairwise distinct vertices `a, b, c, d` with
  `F a b`, `F b c`, `F c d`, `F d a` all `true`). Triangles and longer cycles are allowed.
  Since every vertex has degree at most `2` in `F`, forbidding a 4-cycle subgraph is equivalent
  to forbidding a 4-cycle component.
* The size of `F` is the number of undirected edges `|{ {i, j} : i < j, F i j = true }|`.
  `F` is a *maximum-size* square-free 2-matching of `G` if no square-free 2-matching of `G`
  has strictly more edges.
* A graph `(n, adj)` is encoded as the bit string consisting of `n` in unary (`n` copies of
  `true` followed by `false`) and the `n × n` matrix `adj` row by row (`n^2 + n + 1` bits,
  polynomially equivalent to any standard graph encoding).
* `PolyTimeFun f` means `f : List Bool → List Bool` is computed by a deterministic finite-alphabet
  TM2 machine in polynomial time (`Turing.TM2ComputableInPolyTime`, following
  `statements/e-det-exact-matching.lean`).
* `main` states that such a deterministic polynomial-time algorithm exists (outputting, on every
  valid graph encoding, the encoding of some maximum-size square-free 2-matching of that graph).
  By standard self-reducibility, this is polynomially equivalent to the corresponding decision
  problem being in `P`. A proof of the negation also answers the question.
-/

namespace OMA.S_egres_102_exact_square_free_2_matching

/-- `f : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- The rows of an `n × n` Boolean matrix, concatenated. -/
def matrixBits (n : ℕ) (M : Fin n → Fin n → Bool) : List Bool :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => M i j

/-- Bit encoding of an `n`-vertex graph given by its adjacency matrix. -/
def encodeGraph (n : ℕ) (adj : Fin n → Fin n → Bool) : List Bool :=
  List.replicate n true ++ [false] ++ matrixBits n adj

/-- `G` is the adjacency matrix of a finite simple undirected graph on `Fin n`. -/
def IsSimpleGraph (n : ℕ) (G : Fin n → Fin n → Bool) : Prop :=
  (∀ i j, G i j = G j i) ∧ (∀ i, G i i = false)

/-- `F` is a spanning subgraph of `G` (a subset of the edges of `G`). -/
def IsSubgraph (n : ℕ) (F G : Fin n → Fin n → Bool) : Prop :=
  IsSimpleGraph n F ∧ ∀ i j, F i j = true → G i j = true

/-- Degree of vertex `v` in `F`. -/
def deg (n : ℕ) (F : Fin n → Fin n → Bool) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n => F v w = true).card

/-- Number of undirected edges of `F`. -/
def edgeCount (n : ℕ) (F : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ F p.1 p.2 = true).card

/-- `F` contains a cycle of length `4` (a square). -/
def HasSquare (n : ℕ) (F : Fin n → Fin n → Bool) : Prop :=
  ∃ a b c d : Fin n,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    F a b = true ∧ F b c = true ∧ F c d = true ∧ F d a = true

/-- `F` is a square-free 2-matching of `G`: a subset of edges of `G` in which every vertex has
degree at most `2` and no 4-cycle occurs. -/
def IsSquareFree2Matching (n : ℕ) (G F : Fin n → Fin n → Bool) : Prop :=
  IsSubgraph n F G ∧ (∀ v : Fin n, deg n F v ≤ 2) ∧ ¬ HasSquare n F

/-- `F` is a maximum-size square-free 2-matching of `G`. -/
def IsMaxSquareFree2Matching (n : ℕ) (G F : Fin n → Fin n → Bool) : Prop :=
  IsSquareFree2Matching n G F ∧
    ∀ F' : Fin n → Fin n → Bool, IsSquareFree2Matching n G F' → edgeCount n F' ≤ edgeCount n F

/-- There exists a deterministic polynomial-time algorithm that, given any finite simple graph `G`,
outputs a maximum-size square-free 2-matching of `G`. (A proof of the negation also answers the
question.) -/
theorem main :
    ∃ f : List Bool → List Bool,
      PolyTimeFun f ∧
      ∀ (n : ℕ) (G : Fin n → Fin n → Bool), IsSimpleGraph n G →
        ∃ F : Fin n → Fin n → Bool,
          f (encodeGraph n G) = encodeGraph n F ∧ IsMaxSquareFree2Matching n G F := by
  sorry

end OMA.S_egres_102_exact_square_free_2_matching
