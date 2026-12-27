import FormalConjectures.Wikipedia.ReconstructionConjecture

/-!
# Lovász (1972) dense-half reduction for Harary's edge reconstruction conjecture

Lovász (1972) proved via Kelly's edge-deletion counting lemma and inclusion–exclusion over
edge subsets that every finite simple graph on `n` vertices with more than `n.choose 2 / 2`
edges is determined up to isomorphism by its deck of edge-deleted subgraphs.

* `H1`: Lovász's (1972) dense-half theorem: if `(Fintype.card V).choose 2 < 2 * G.edgeSet.ncard`
  and `EdgeHypomorphic G H`, then `Nonempty (G ≃g H)`.
* `H2`: Open sparse-half core: every finite simple graph with `4 ≤ G.edgeSet.ncard` and
  `2 * G.edgeSet.ncard ≤ (Fintype.card V).choose 2` is edge-reconstructible.

`main` splits directly on whether `2 * G.edgeSet.ncard` exceeds `(Fintype.card V).choose 2`.
-/

namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2

/-- Lovász's (1972) dense-half theorem: graphs with more than half of all possible edges
are edge-reconstructible. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
    (Fintype.card V).choose 2 < 2 * G.edgeSet.ncard →
    ReconstructionConjecture.EdgeHypomorphic G H → Nonempty (G ≃g H)

/-- Sparse-half open core of Harary's edge reconstruction conjecture: at least four edges
and at most half of all possible edges. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
    4 ≤ G.edgeSet.ncard → 2 * G.edgeSet.ncard ≤ (Fintype.card V).choose 2 →
    ReconstructionConjecture.EdgeHypomorphic G H → Nonempty (G ≃g H)

theorem main : H1 → H2 → type_of% @ReconstructionConjecture.edge_reconstruction_conjecture := by
  intro hlov hsparse V _ G H hE hhyp
  by_cases hdense : (Fintype.card V).choose 2 < 2 * G.edgeSet.ncard
  · exact hlov G H hdense hhyp
  · exact hsparse G H hE (by omega) hhyp

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2
