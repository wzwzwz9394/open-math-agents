import Mathlib

/-!
# Complexity of deciding three-agent EF1 and transfer-stable allocation existence under graph cut valuations

Source: Hadi Hosseini, Shraddha Pathak, and Yu Zhou, "Fair and Stable Allocations under
Non-Monotone Cut Valuations" (arXiv:2511.03629 / AAAI 2026,
https://doi.org/10.1609/aaai.v40i20.38754), Section 5 (Concluding Remarks).
Credit: @seionwon

Problem: Given a finite simple undirected graph `G = (V, E)` with `|V| ≥ 3` and minimum degree
`δ(G) ≥ 1`, does there exist a deterministic polynomial-time algorithm deciding whether `V` admits
a 3-agent allocation `(A₁, A₂, A₃)` that is simultaneously envy-free up to one item (EF1) and
transfer stable (TS) under the graph cut valuation `v_G`, or is this decision problem NP-complete?

Definitions and conventions:
* A finite simple undirected graph on `n` vertices is represented on `Fin n` by a symmetric,
  irreflexive Boolean adjacency matrix `G : Fin n → Fin n → Bool`, with `3 ≤ n` and every vertex
  having at least one neighbor (`δ(G) ≥ 1`).
* For a bundle `S : Finset (Fin n)`, the cut valuation `cutVal n G S` counts the undirected edges
  of `G` with one endpoint in `S` and the other in `V \ S` (equivalently, ordered pairs `(u, w)`
  with `u ∈ S`, `w ∉ S`, and `G u w = true`).
* A 3-agent allocation is an ordered partition of `Fin n` into three pairwise disjoint (possibly
  empty) bundles, represented by `alloc : Fin n → Fin 3` with `bundle alloc i = {u | alloc u = i}`.
* `IsEF1`: for all `i, j : Fin 3`, if `v_G(A_i) < v_G(A_j)`, then there exists `o ∈ A_j` such
  that `v_G(A_j \ {o}) ≤ v_G(A_i)`.
* `IsTS`: there do not exist distinct agents `i ≠ j` and an item `o ∈ A_i` such that
  `v_G(A_i \ {o}) ≥ v_G(A_i)` and `v_G(A_j ∪ {o}) ≥ v_G(A_j)` with at least one inequality strict.
* Graphs are encoded as `List Bool` (`n` in unary followed by `false` and the `n × n` adjacency
  matrix row by row, polynomially equivalent to any standard graph encoding); bitstrings that do
  not encode a valid yes-instance are no-instances of the language `CutEF1TS`.
* `InP`, `InNP`, `PolyReduces`, and `NPHard` use Mathlib's `Turing.TM2ComputableInPolyTime` with
  finite stack alphabets, following `statements/beltway-ring-distances-polynomial-time.lean` and
  `statements/e-det-exact-matching.lean`.
* `main` states that `CutEF1TS` is either in `P` or `NP`-complete.
-/

namespace OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- `f : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Language `A ⊆ {0, 1}*` belongs to `P`. -/
def InP (A : List Bool → Prop) : Prop :=
  ∃ f : List Bool → Bool, PolyTimeBool f ∧ ∀ s, A s ↔ f s = true

/-- Prefix-free pairing of two bitstrings: `s` with each bit doubled, separator `[true, false]`,
then `c`. -/
def pairCode (s c : List Bool) : List Bool :=
  (s.flatMap fun b => [b, b]) ++ [true, false] ++ c

/-- Language `A ⊆ {0, 1}*` belongs to `NP`. -/
def InNP (A : List Bool → Prop) : Prop :=
  ∃ V : List Bool → Prop, InP V ∧ ∃ p : Polynomial ℕ,
    ∀ s, A s ↔ ∃ c : List Bool, c.length ≤ p.eval s.length ∧ V (pairCode s c)

/-- Polynomial-time many-one reduction from `A` to `B`. -/
def PolyReduces (A B : List Bool → Prop) : Prop :=
  ∃ f : List Bool → List Bool, PolyTimeFun f ∧ ∀ s, A s ↔ B (f s)

/-- Language `B` is `NP`-hard under polynomial-time many-one reductions. -/
def NPHard (B : List Bool → Prop) : Prop :=
  ∀ A, InNP A → PolyReduces A B

/-- The rows of an `n × n` Boolean matrix, concatenated. -/
def matrixBits (n : ℕ) (M : Fin n → Fin n → Bool) : List Bool :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => M i j

/-- Bit encoding of an `n`-vertex graph given by its adjacency matrix. -/
def encodeGraph (n : ℕ) (G : Fin n → Fin n → Bool) : List Bool :=
  List.replicate n true ++ [false] ++ matrixBits n G

/-- `G` is a finite simple undirected graph on `n ≥ 3` vertices with minimum degree `δ(G) ≥ 1`. -/
def IsValidGraph (n : ℕ) (G : Fin n → Fin n → Bool) : Prop :=
  3 ≤ n ∧
  (∀ u v : Fin n, G u v = G v u) ∧
  (∀ u : Fin n, G u u = false) ∧
  (∀ u : Fin n, ∃ v : Fin n, G u v = true)

/-- Graph cut valuation `v_G(S)`: number of undirected edges crossing `(S, V \ S)`. -/
def cutVal (n : ℕ) (G : Fin n → Fin n → Bool) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2 = true).card

/-- Bundle assigned to agent `i : Fin 3` under allocation `alloc : Fin n → Fin 3`. -/
def bundle {n : ℕ} (alloc : Fin n → Fin 3) (i : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n => alloc u = i

/-- `alloc` is envy-free up to one item (EF1) under `cutVal n G`. -/
def IsEF1 (n : ℕ) (G : Fin n → Fin n → Bool) (alloc : Fin n → Fin 3) : Prop :=
  ∀ i j : Fin 3,
    cutVal n G (bundle alloc i) < cutVal n G (bundle alloc j) →
    ∃ o ∈ bundle alloc j, cutVal n G ((bundle alloc j).erase o) ≤ cutVal n G (bundle alloc i)

/-- `alloc` is transfer stable (TS) under `cutVal n G`. -/
def IsTS (n : ℕ) (G : Fin n → Fin n → Bool) (alloc : Fin n → Fin 3) : Prop :=
  ¬ ∃ (i j : Fin 3) (o : Fin n),
    i ≠ j ∧ o ∈ bundle alloc i ∧
    cutVal n G (bundle alloc i) ≤ cutVal n G ((bundle alloc i).erase o) ∧
    cutVal n G (bundle alloc j) ≤ cutVal n G (insert o (bundle alloc j)) ∧
    (cutVal n G (bundle alloc i) < cutVal n G ((bundle alloc i).erase o) ∨
     cutVal n G (bundle alloc j) < cutVal n G (insert o (bundle alloc j)))

/-- `G` admits a 3-agent allocation that is both EF1 and transfer stable under `v_G`. -/
def HasEF1TS (n : ℕ) (G : Fin n → Fin n → Bool) : Prop :=
  ∃ alloc : Fin n → Fin 3, IsEF1 n G alloc ∧ IsTS n G alloc

/-- Language of valid graphs (`|V| ≥ 3`, `δ(G) ≥ 1`) admitting a 3-agent EF1 + TS allocation. -/
def CutEF1TS (x : List Bool) : Prop :=
  ∃ (n : ℕ) (G : Fin n → Fin n → Bool),
    IsValidGraph n G ∧ x = encodeGraph n G ∧ HasEF1TS n G

/-- Deciding 3-agent EF1 + TS allocation existence under graph cut valuations (for finite simple
graphs with `|V| ≥ 3` and `δ(G) ≥ 1`) is either in `P` or `NP`-complete. -/
theorem main : InP CutEF1TS ∨ (InNP CutEF1TS ∧ NPHard CutEF1TS) := by
  sorry

end OMA.S_cut_valuation_three_agent_ef1_transfer_stability_complexity
