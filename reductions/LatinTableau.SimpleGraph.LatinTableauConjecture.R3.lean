import FormalConjectures.Paper.LatinTableau
import Mathlib

-- Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R3.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- CDS-COLORABILITY IS AN EQUALITY, AND ONE OF ITS TWO INEQUALITIES IS AUTOMATIC. The conjecture asks
-- for a proper colouring of the cells of a Young diagram - adjacency being "same row or same
-- column", so independent sets are partial permutation matrices - such that for every `k` the number
-- of cells coloured below `k` equals the largest number of cells covered by `k` independent sets.
-- But the first `k` COLOUR CLASSES ARE THEMSELVES `k` INDEPENDENT SETS, and their union has exactly
-- that many cells, so the left-hand side can never exceed the right: `∑_{i<k} |class i| ≤ α_k(G)`
-- holds for EVERY proper colouring, of every graph, with no reference to Young diagrams. That is one
-- of my two steps, and it should merge at once.
--
-- SO THE CONJECTURE IS AN OPTIMALITY STATEMENT IN ONE DIRECTION ONLY: a single colouring whose
-- initial segments are SIMULTANEOUSLY extremal for every `k`. The difficulty is the word
-- simultaneously - for each fixed `k` an optimal family of `k` independent sets exists trivially,
-- and the content is that one colouring can realise all of them at once, which is why this is a
-- conjecture about the Greene-Kleitman style structure of the rook graph of a diagram rather than a
-- counting exercise.
--
-- THE GLUE DISPOSES OF ALL LARGE `k`, which is the part nobody should have to prove twice. My first
-- step is required to produce a colouring together with a BOUND `m` on the colours it uses, and the
-- equality only for `k ≤ m`. Beyond `m` the glue finishes: the classes above `m` are empty, so the
-- partial sums have already reached the total number of cells, while `α_k` can never exceed that
-- total - a union of sets in a finite type - and the two meet. I prove both halves of that in the
-- glue: the partial sum reaches the total by fibrewise counting over the colour classes, and `α_k`
-- is bounded by the total by a supremum argument whose witness set is nonempty because the empty
-- family contributes `0`. The research step therefore never has to think about `k` beyond the number
-- of colours it actually uses.
--
-- WHY A COLOUR BOUND RATHER THAN A FINITE COLOUR TYPE: the statement fixes colourings by natural
-- numbers, so a prover is free to use as many colours as convenient; demanding `m` costs nothing,
-- since the rook graph of a diagram is coloured by the first row's length, and it is exactly what
-- makes the large-`k` reduction available. For the record, a Young diagram's rook graph has
-- chromatic number equal to the length of its first row, by a diagonal colouring, so `m` can always
-- be taken to be that length.

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R3

open LatinTableau SimpleGraph

/-- **A colouring that is optimal up to its own number of colours.** Every Young diagram admits a
proper colouring using colours below some bound `m` whose initial segments reach the maximal union of
`k` independent sets, for every `k ≤ m`.

The open content. Only the inequality `α_k(G) ≤ ∑_{i<k} |class i|` is asked for, since the reverse
holds for every colouring and is the other step; and only for `k` up to the number of colours used,
since the glue settles larger `k`. The substance is simultaneity: a single colouring whose first `k`
classes cover as many cells as the best possible `k` independent sets, for all `k` at once. -/
def H1 : Prop :=
  ∀ μ : YoungDiagram, ∃ (C : μ.toSimpleGraph.Coloring ℕ) (m : ℕ), (∀ v, C v < m) ∧
    ∀ k ≤ m, indepNumK μ.toSimpleGraph k ≤ ∑ i < k, (C.colorClass i).ncard

/-- **Colour classes are independent sets, so the partial sums never exceed the optima.** For any
proper colouring of the rook graph of a Young diagram and any `k`, the number of cells coloured below
`k` is at most the largest number of cells covered by `k` independent sets.

Elementary, and true of every graph: the classes `0, …, k-1` of a proper colouring are `k` pairwise
disjoint independent sets, and the cardinality of their union is exactly the sum of their sizes, so
that value belongs to the set whose supremum is `α_k`. The only care needed is bookkeeping with
`ncard` on a finite type. This step should merge immediately and makes the equality in the conjecture
one-sided. -/
def H2 : Prop :=
  ∀ (μ : YoungDiagram) (C : μ.toSimpleGraph.Coloring ℕ) (k : ℕ),
    ∑ i < k, (C.colorClass i).ncard ≤ indepNumK μ.toSimpleGraph k

/-- Once `k` passes the number of colours used, the partial sums have counted every cell. -/
private lemma sum_eq_card {μ : YoungDiagram} {C : μ.toSimpleGraph.Coloring ℕ} {m k : ℕ}
    (hlt : ∀ v, C v < m) (hk : m ≤ k) :
    ∑ i < k, (C.colorClass i).ncard = Fintype.card μ.Cell := by
  have hmem : ∀ v ∈ (Finset.univ : Finset μ.Cell), C v ∈ Finset.Iio k := by
    intro v _
    exact Finset.mem_Iio.mpr (lt_of_lt_of_le (hlt v) hk)
  have hfib := Finset.card_eq_sum_card_fiberwise hmem
  have hcls : ∀ i : ℕ, (C.colorClass i).ncard
      = (Finset.univ.filter fun v : μ.Cell => C v = i).card := by
    intro i
    rw [SimpleGraph.Coloring.colorClass, Set.ncard_eq_toFinset_card']
    congr 1
    ext v
    simp
  rw [Finset.card_univ] at hfib
  simp only [hcls]
  exact hfib.symm

/-- The maximal union of `k` independent sets cannot exceed the number of cells. -/
private lemma indepNumK_le_card (μ : YoungDiagram) (k : ℕ) :
    indepNumK μ.toSimpleGraph k ≤ Fintype.card μ.Cell := by
  refine csSup_le ⟨0, ⟨fun _ => (∅ : Set μ.Cell), fun _ => by simp [SimpleGraph.IsIndepSet], by
    simp⟩⟩ ?_
  rintro n ⟨f, -, rfl⟩
  calc (⋃ i, f i).ncard ≤ (Set.univ : Set μ.Cell).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = Fintype.card μ.Cell := by simp [Set.ncard_univ]

theorem main : H1 → H2 → type_of% @LatinTableau.SimpleGraph.LatinTableauConjecture := by
  intro h1 h2 μ
  obtain ⟨C, m, hlt, hge⟩ := h1 μ
  refine ⟨C, fun k => ?_⟩
  rcases le_or_gt k m with hk | hk
  · exact le_antisymm (h2 μ C k) (hge k hk)
  · refine le_antisymm (h2 μ C k) ?_
    rw [sum_eq_card hlt hk.le]
    exact indepNumK_le_card μ k

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R3
