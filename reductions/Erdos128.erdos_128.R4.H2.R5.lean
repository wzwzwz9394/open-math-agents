import OMAReductions.R_Erdos128_erdos_128_R4
import Mathlib.Analysis.Real.Sqrt

/-!
# Every two-thirds bipartite reservoir in a sparse-half counterexample has a large component

In any graph, a bipartite reservoir on at least two thirds of the vertices, with all
its bipartite components of size at most (45 + √57)n/180, supplies a sparse half.
The labels specify two independent shores of each component; unlabelled vertices
are unrestricted. In particular this applies to the two largest colour classes
in a proper three-colouring. No triangle-free hypothesis is needed for H1.
The threshold is sharp among general properly three-colourable graphs, not known
to be sharp in the triangle-free class. This does not resolve unrestricted #128.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R4_H2_R5

/-- Pure finite-graph obstruction, also valid without triangle-freeness. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v' : Set V, 2 * v'.ncard + 1 ≥ Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce v').edgeSet.ncard) →
  ∀ (I : Type) [Fintype I] [DecidableEq I] (f : V → Option (I × Bool)),
    let c (i : I) (b : Bool) := (Finset.univ.filter (fun v => f v = some (i,b))).card
    (2 * Fintype.card V ≤ 3 * ∑ i, (c i false + c i true)) →
    (∀ u v, G.Adj u v → ∀ i j b d, f u = some (i,b) → f v = some (j,d) → i = j ∧ b ≠ d) →
    ∃ i, (45 + Real.sqrt 57) * (Fintype.card V : ℝ) < 180 * ((c i false + c i true : ℕ) : ℝ)

/-- The previously merged minimum counterexample with its large-component obstruction. -/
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
    (∀ (I : Type) [Fintype I] [DecidableEq I] (f : V → Option (I × Bool)),
    let c (i : I) (b : Bool) := (Finset.univ.filter (fun v => f v = some (i,b))).card
    (2 * Fintype.card V ≤ 3 * ∑ i, (c i false + c i true)) →
    (∀ u v, G.Adj u v → ∀ i j b d, f u = some (i,b) → f v = some (j,d) → i = j ∧ b ≠ d) →
    ∃ i, (45 + Real.sqrt 57) * (Fintype.card V : ℝ) < 180 * ((c i false + c i true : ℕ) : ℝ)) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R4.H2 := by
  intro ob residual V inst G tf even smaller saturated alpha gain low bad
  classical
  exact residual V G tf even smaller saturated alpha gain low (ob V G bad) bad

end OMA.R_Erdos128_erdos_128_R4_H2_R5
