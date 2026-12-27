import FormalConjectures.ErdosProblems.«743»
import Mathlib

-- Reduction Erdos743.erdos_743.R3: the tree packing conjecture of Gyárfás and Lehel.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- MAXIMUM DEGREE IS THE DIVIDING LINE IN THIS SUBJECT, AND NO REDUCTION HERE USES IT YET. Every
-- partial result on the tree packing conjecture is stated as a degree condition, not as a structural
-- classification of the trees: Joos, Kim, Kühn and Osthus pack trees of BOUNDED maximum degree; Allen,
-- Böttcher, Clemens, Hladký, Piguet and Taraz pack trees of maximum degree almost linear in `n`;
-- Janzer and Montgomery handle the largest trees. The reason is structural - a vertex of huge degree
-- consumes a large share of the available edges at one vertex of `K_n`, and the counting at that
-- vertex, not the global edge count, is what obstructs a packing. So this reduction splits exactly
-- there: all trees of maximum degree at most `√n`, or some tree with a vertex of larger degree.
--
-- WHY `√n` AND NOT A CONSTANT. A constant bound is the regime that is already a theorem for large `n`,
-- so putting the split there would leave almost everything on one side; a bound like `n / log n` is the
-- current frontier but awkward to state over the naturals. The square root is a clean, concrete
-- threshold strictly between the two, and it has a direct meaning: a vertex of degree above `√n` in a
-- tree on `k ≤ n` vertices has more than `√n` of the `n - 1` edges at its image vertex, so at most `√n`
-- such vertices can be packed at a single point of `K_n` - the high-degree side is a genuinely
-- different combinatorial problem, which is why it deserves to be its own step.
--
-- WHAT THE GLUE DOES. It disposes of the degenerate orders: for `n ≤ 1` the index set `Icc 2 n` is
-- EMPTY, so the packing exists vacuously, and the glue builds the empty family rather than asking a
-- step to. It then performs the degree dichotomy, so each step receives the hypothesis it needs and
-- never has to reason about the other regime.
--
-- WHAT THE PROBLEM REALLY IS, so the steps are not misjudged. The trees `T_2, …, T_n` have
-- `1 + 2 + … + (n-1) = C(n,2)` edges in total, exactly the number of edges of `K_n` - the statement
-- file proves this identity - so the packing must be PERFECT, with no room to spare. That is what makes
-- the conjecture hard: every greedy or absorption argument must end with zero slack, and it is why
-- results in the area either assume degree bounds, which let one spread the trees out, or pack only
-- part of the family. Note also what the formalisation asks: injective vertex maps with pairwise
-- edge-disjoint images, with no requirement that the maps be related to one another, so a prover is
-- free to choose each embedding independently.

namespace OMA.R_Erdos743_erdos_743_R3

open SimpleGraph Erdos743

/-- **The low-degree regime.** If every tree has maximum degree at most `√n`, the family packs.

This is the side the literature has advanced on: bounded maximum degree is a theorem for large `n`
(Joos-Kim-Kühn-Osthus), and almost-linear maximum degree is the current frontier
(Allen-Böttcher-Clemens-Hladký-Piguet-Taraz). Degrees are measured as `ncard` of the neighbour set, so
no decidability instance is needed. Orders `n ≤ 1` are excluded because the glue handles them. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    (∀ k ∈ Set.Icc 2 n, ∀ v : Fin k, ((T k).neighborSet v).ncard ≤ Nat.sqrt n) →
    IsPacking n (Set.Icc 2 n) T

/-- **The high-degree regime.** If some tree has a vertex of degree above `√n`, the family still
packs.

The other side, and a genuinely different problem: a vertex of degree above `√n` fixes a large star
inside one tree, so its image vertex in `K_n` is heavily loaded and the remaining trees must avoid that
load. The extreme case is the star on `n` vertices, which must occupy every edge at a single vertex;
that is the configuration all proofs in the area treat separately, and it is the reason the conjecture
cannot be approached by degree-uniform arguments alone. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    (∃ k ∈ Set.Icc 2 n, ∃ v : Fin k, Nat.sqrt n < ((T k).neighborSet v).ncard) →
    IsPacking n (Set.Icc 2 n) T

theorem main : H1 → H2 → type_of% @Erdos743.erdos_743 := by
  intro h1 h2 n T hT
  rcases Nat.lt_or_ge n 2 with hsmall | hn
  · -- `Icc 2 n` is empty, so the packing is the empty family
    refine ⟨fun k => (by exfalso; have := k.2; simp only [Set.mem_Icc] at this; omega), ?_, ?_⟩
    · intro k
      exact absurd k.2 (by simp only [Set.mem_Icc]; omega)
    · intro k
      exact absurd k.2 (by simp only [Set.mem_Icc]; omega)
  · by_cases hdeg : ∀ k ∈ Set.Icc 2 n, ∀ v : Fin k, ((T k).neighborSet v).ncard ≤ Nat.sqrt n
    · exact h1 n hn T hT hdeg
    · push_neg at hdeg
      obtain ⟨k, hk, v, hv⟩ := hdeg
      exact h2 n hn T hT ⟨k, hk, v, hv⟩

end OMA.R_Erdos743_erdos_743_R3
