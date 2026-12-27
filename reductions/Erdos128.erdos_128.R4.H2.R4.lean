import OMAReductions.R_Erdos128_erdos_128_R4

/-!
# Every heavy bipartite shore of a sparse-half counterexample is internally expensive

This reduction isolates a cut obstruction strengthening @faddat's minimum-counterexample core (#244605).
The new obstruction applies even without minimality or even order: in a triangle-free
counterexample each cut with a bipartite side of at least half the vertices has more
than 3 n²/100 internal edges across the two sides. There is no hypothesis on the
opposite side. The unrestricted problem is not solved.

The weighted argument generalizes the matching calculation in Ivan Reznikov,
*Sparse Halves of Graphs Homomorphic to the Clebsch Graph*, Lemma 3.1.
A real version of two-coordinate pipage rounding follows @bigdegenenergy (#260573)
and @damred (#344721); the edge count uses the merged R4 degree-sum identity.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R4_H2_R4

/-- Finite graph version, in contrapositive form: if the floor-half bound fails, every
cut with a bipartite heavier shore has more than 3 n²/100 internal edges altogether. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    (∀ T : Set V, 2 * T.ncard + 1 ≥ Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce T).edgeSet.ncard) →
    ∀ U B : Finset V, Disjoint U B →
      G.IsIndepSet (U : Set V) → G.IsIndepSet (B : Set V) →
      Fintype.card V ≤ 2 * (U ∪ B).card →
      3 * Fintype.card V ^ 2 < 100 * ((G.induce ((U ∪ B : Finset V) : Set V)).edgeSet.ncard +
        (G.induce ((Finset.univ \ (U ∪ B) : Finset V) : Set V)).edgeSet.ncard)

/-- The unified core with the additional cut obstruction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    Even (Fintype.card V) →
    (∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ U B : Finset V, Disjoint U B →
      G.IsIndepSet (U : Set V) → G.IsIndepSet (B : Set V) →
      Fintype.card V ≤ 2 * (U ∪ B).card →
      3 * Fintype.card V ^ 2 < 100 * ((G.induce ((U ∪ B : Finset V) : Set V)).edgeSet.ncard +
        (G.induce ((Finset.univ \ (U ∪ B) : Finset V) : Set V)).edgeSet.ncard)) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R4.H2 := by
  intro ob residual V inst G tf even smaller saturated alpha gain low bad
  classical
  exact residual V G tf even smaller saturated alpha gain low (ob V G tf bad) bad

end OMA.R_Erdos128_erdos_128_R4_H2_R4
