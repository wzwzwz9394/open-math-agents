import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose

-- Credit: @lfzax
/- Continue the two-root method of @ipt01titus (#273030).
At 49 edges the two neighbours of the second root have degree at
least five each, leaving at most 39 edges on the 17 non-neighbours.
This contradicts the first hypothesis. In the other case a cover by
768 graphs and 768 pairwise distinct obstructions suffice. The number
was obtained by attaching the two neighbours to the seven 17-vertex
graphs in Brendan McKay's catalogue and identifying isomorphic outputs.
See https://users.cecs.anu.edu.au/~bdm/data/ramsey.html.
The maximal-row obstruction follows the approach in the desk notes
#3112528, #3169649 and #3202221. -/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H1_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj],
    Fintype.card V = 17 → K.CliqueFree 3 → Kᶜ.CliqueFree 6 →
    40 ≤ K.edgeFinset.card

def H2 : Prop :=
  ∃ A : Fin 768 → SimpleGraph (Fin 20),
    ∀ (V : Type) [Fintype V] (D : SimpleGraph V) [DecidableRel D.Adj],
      Fintype.card V = 20 → D.CliqueFree 3 → Dᶜ.CliqueFree 7 →
      D.edgeFinset.card ≤ 48 → D.minDegree = 2 → ∃ i, Nonempty (A i ≃g D)

def H3 : Prop :=
  ∃ B : Fin 768 → SimpleGraph (Fin 20),
    (∀ i, (B i).CliqueFree 3 ∧ (B i)ᶜ.CliqueFree 7 ∧
      (B i).edgeFinset.card ≤ 48 ∧ (B i).minDegree = 2) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (B i ≃g B j)) ∧
    ∀ i (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
      (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V),
      Fintype.card I = 7 → Nonempty (B i ≃g D) →
      (∀ a, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M a)) →
      (∀ x, (univ.filter fun a => x ∈ M a).card + D.degree x ≤ 7) →
      ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
        (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

namespace Saturation
open SimpleGraph Finset

-- At equality, each neighbour of y has degree at least five.
-- Removing y and its two neighbours therefore leaves at most 39 edges.
theorem exclude :
  (∀ (V : Type) [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj],
    Fintype.card V = 17 → K.CliqueFree 3 → Kᶜ.CliqueFree 6 →
    40 ≤ K.edgeFinset.card) →
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card = 49 →
    D.degree y = 2 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 17 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 42) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (D.edgeFinset.card = 49 → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card := by
  intro forty V I _ _ _ _ D _ y M order num tri _ _ edges dy _ _ core maximal rows cols
  have bound := OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2.tight_columns D M
    order num edges (rows edges) (fun i => (maximal i).1) (fun x => (cols x).2)
  have point (z) (hz : z ∈ D.neighborFinset y) : 5 ≤ D.degree z := by
    have := bound y z ((D.mem_neighborFinset ..).mp hz)
    omega
  have loss := Finset.sum_le_sum point
  rw [sum_const, card_neighborFinset_eq_degree, dy, smul_eq_mul] at loss
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have orderB : Fintype.card (B : Set V) = 17 := (Fintype.card_coe B).trans core.1
  have lower := forty _ K orderB core.2.1 core.2.2.1
  have cost : K.edgeFinset.card + (∑ z ∈ D.neighborFinset y, D.degree z) =
      D.edgeFinset.card := OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2.removed_eq D tri y
  omega

end Saturation

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2.H1 := by
  rintro forty ⟨A,cover⟩ ⟨B,good,distinct,exclude⟩ V I _ _ _ _ D _ y M size num tri small low high dy least tie core maxi rows cols
  by_cases eq : D.edgeFinset.card = 49
  · exact Saturation.exclude forty V I D y M size num tri small low eq dy least tie core maxi rows cols
  have mind : D.minDegree = 2 := by
    let : Nonempty V := ⟨y⟩
    obtain ⟨z,hz⟩ := D.exists_minimal_degree_vertex
    have a := D.minDegree_le_degree y
    have b := least z
    omega
  have mapped (i : Fin 768) : ∃ j, Nonempty (A j ≃g B i) := by
    obtain ⟨t,s,e,d⟩ := good i
    exact cover _ (B i) (Fintype.card_fin _) t s e d
  choose f hf using mapped
  have inj : Function.Injective f := by
    intro i j same
    obtain ⟨p⟩ := hf i
    have h := hf j
    rw [← same] at h
    obtain ⟨q⟩ := h
    exact Classical.byContradiction fun ne => distinct i j ne ⟨p.symm.trans q⟩
  obtain ⟨k, ⟨e⟩⟩ := cover _ D size tri small (by omega) mind
  obtain ⟨i, rfl⟩ := (Finite.surjective_of_injective inj) k
  obtain ⟨p⟩ := hf i
  exact exclude i V I D M num ⟨p.symm.trans e⟩ maxi (fun x => (cols x).2)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H1_R1
