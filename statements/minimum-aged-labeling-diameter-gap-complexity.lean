import Mathlib

/-!
# Minimum Aged Labeling between the diameter and twice the diameter

Source: problem `minimum-aged-labeling-diameter-gap-complexity` of Left to Solve.

Is there a constant `c ≥ 1` and a deterministic algorithm that, given a finite connected simple
graph with at least two vertices, an integer `a` with `D + 1 ≤ a ≤ 2 D + 1` for `D` the diameter,
and an integer `k` with `0 ≤ k ≤ a |E|`, decides whether the minimum size of an age-`a` temporal
labeling making the graph temporally connected is at most `k`, in time `(|V| + |E|) ^ c`? (The
alternative is NP-hardness.)

Encoding. A graph on `n` vertices is a function `u` on the ordered pairs `i < j` saying which pairs
are edges, read as a symmetric adjacency function by `adj`. A walk is a list of vertices whose
consecutive pairs are edges; `D` is the diameter when every ordered pair is joined by a walk with at
most `D` edges and some pair by none shorter, which for a graph with at least two vertices also says
that the graph is connected.

An age-`a` temporal labeling gives every edge a finite set of times in `1, …, a` (and the empty set
off the edges); its size is the total number of labels. A strict temporal path from `x` to `y` is a
list of steps, each a next vertex and a time in the label of the edge used, with the times strictly
increasing along the path and no vertex repeated. The labeling is temporally connected when every
ordered pair of distinct vertices has such a path, and `κ(G, a) ≤ k` says that some temporally
connected labeling has size at most `k`.

The instance is a bit string: `code j` writes `j` in binary prefixed by its length in unary, giving
a prefix-free code, and the instance lists the number of vertices, the adjacency matrix row by row,
`a` and `k`. The algorithm is a deterministic multi-stack Turing machine (`Turing.TM2ComputableAux
Bool Bool` gives the machine with its two alphabet identifications, as in Mathlib's
`Turing.TM2Computable`) whose step count is bounded per instance by `Turing.TM2OutputsInTime`,
which is what makes the bound `(n + |E|) ^ c` expressible. `main` asserts the positive answer; a
proof of its negation says no such algorithm exists. -/

namespace OMA.S_minimum_aged_labeling_diameter_gap_complexity

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- The possible edges of a graph on `n` vertices. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The adjacency matrix of the graph with edge set `u`. -/
def adj {n : ℕ} (u : Edge n → Bool) : Fin n → Fin n → Bool :=
  fun i j => if h : i < j then u ⟨(i, j), h⟩ else if h' : j < i then u ⟨(j, i), h'⟩ else false

/-- The labels of the edge between two vertices, empty where there is no edge. -/
def labAt {n : ℕ} (lab : Edge n → Finset ℕ) : Fin n → Fin n → Finset ℕ :=
  fun i j => if h : i < j then lab ⟨(i, j), h⟩ else if h' : j < i then lab ⟨(j, i), h'⟩ else ∅

/-- The edges of the graph. -/
def edges {n : ℕ} (u : Edge n → Bool) : Finset (Edge n) := Finset.univ.filter fun e => u e = true

/-- The list of vertices is a walk from `x` to `y`. -/
def IsWalk {n : ℕ} (u : Edge n → Bool) : Fin n → Fin n → List (Fin n) → Prop
  | x, y, [] => x = y
  | x, y, z :: rest => adj u x z = true ∧ IsWalk u z y rest

/-- `D` is the diameter of the graph: every pair is joined by a walk of at most `D` edges and some
pair by no shorter one. -/
def IsDiam {n : ℕ} (u : Edge n → Bool) (D : ℕ) : Prop :=
  (∀ x y : Fin n, ∃ w : List (Fin n), IsWalk u x y w ∧ w.length ≤ D) ∧
    ∃ x y : Fin n, ∀ w : List (Fin n), IsWalk u x y w → D ≤ w.length

/-- The steps form a strictly increasing temporal walk from `x` to `y` after the time `t₀`. -/
def TempWalk {n : ℕ} (lab : Edge n → Finset ℕ) : Fin n → ℕ → Fin n → List (Fin n × ℕ) → Prop
  | x, _, y, [] => x = y
  | x, t₀, y, s :: rest => t₀ < s.2 ∧ s.2 ∈ labAt lab x s.1 ∧ TempWalk lab s.1 s.2 y rest

/-- There is a strict temporal path from `x` to `y`. -/
def HasTempPath {n : ℕ} (lab : Edge n → Finset ℕ) (x y : Fin n) : Prop :=
  ∃ p : List (Fin n × ℕ), TempWalk lab x 0 y p ∧ (x :: p.map Prod.fst).Nodup

/-- `lab` is an age-`a` labeling of the graph that makes it temporally connected. -/
def IsGoodLabeling {n : ℕ} (u : Edge n → Bool) (a : ℕ) (lab : Edge n → Finset ℕ) : Prop :=
  (∀ e, u e = false → lab e = ∅) ∧ (∀ e, ∀ t ∈ lab e, 1 ≤ t ∧ t ≤ a) ∧
    ∀ x y : Fin n, x ≠ y → HasTempPath lab x y

/-- The minimum size of such a labeling is at most `k`. -/
def KappaLE {n : ℕ} (u : Edge n → Bool) (a k : ℕ) : Prop :=
  ∃ lab : Edge n → Finset ℕ, IsGoodLabeling u a lab ∧ (∑ e, (lab e).card) ≤ k

/-- The instance: the vertices, the adjacency matrix, the age bound and the budget. -/
def instCode {n : ℕ} (u : Edge n → Bool) (a k : ℕ) : List Bool :=
  code n ++ (List.ofFn fun i => List.ofFn fun j => adj u i j).flatten ++ code a ++ code k

/-- Minimum Aged Labeling is solvable in polynomial time in the window above the diameter. -/
theorem main :
    ∃ (TM : Turing.TM2ComputableAux Bool Bool) (c : ℕ), 1 ≤ c ∧
      ∀ (n a k D : ℕ) (u : Edge n → Bool), 2 ≤ n → IsDiam u D → D + 1 ≤ a → a ≤ 2 * D + 1 →
        k ≤ a * (edges u).card →
          ∃ b : Bool, (b = true ↔ KappaLE u a k) ∧
            Nonempty (Turing.TM2OutputsInTime TM.tm
              (List.map TM.inputAlphabet.invFun (instCode u a k))
              (some (List.map TM.outputAlphabet.invFun (Computability.encodeBool b)))
              ((n + (edges u).card) ^ c)) := by
  sorry

end OMA.S_minimum_aged_labeling_diameter_gap_complexity
