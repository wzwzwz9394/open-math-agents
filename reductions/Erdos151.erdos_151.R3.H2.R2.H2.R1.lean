import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2

-- Reduction Erdos151.erdos_151.R3.H2.R2.H2.R1 of step Erdos151.erdos_151.R3.H2.R2.H2
-- Credit: @ThatServerGuy

/-!
# Arbitrary exchanges at a Ramsey jump

Only maximal cliques with at least two vertices count. A set containing
none of them is free. Its complement is a transversal.

The first assertion concerns arbitrary finite graphs. In a graph whose
transversal number falls on reducing the triangle count, change all edges
meeting a set C that touches a triangle. A triangle-free template is allowed
whenever the exterior neighbors it gives each vertex of C are independent
in the old graph. Some nonempty independent part of C then combines with a
free set of the exterior to beat the old free-set maximum. The clique
maximality in that assertion is tested in the exterior before any further
vertices are excluded.

The second assertion is the remaining Ramsey problem, with the exchange
condition required just for sets occupying at most half of the graph. It
includes simultaneous exchanges at both ends of an edge and arbitrary
independent changes of one neighborhood. We minimize triangle count before
saturating, so these tests and diameter at most two hold on the same graph.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ D : SimpleGraph (Fin n), (D.cliqueFinset 3).card < (G.cliqueFinset 3).card →
      D.cliqueTransversalNumber < G.cliqueTransversalNumber) →
    ∀ (C : Finset (Fin n)),
    (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
    ∀ R : SimpleGraph (Fin n), R.CliqueFree 3 →
    (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
    ∃ S A : Finset (Fin n), S ⊆ Cᶜ ∧
      (∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
        ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) ∧
      A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set (Fin n)) ∧
      (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
      n < S.card + A.card + G.cliqueTransversalNumber

def H2 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (m+1))),
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ (u v : Fin (m+1)) (C : Finset (Fin (m+1))),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < Erdos151.H (m+1)) →
  61 ≤ m+1 → 13 ≤ Erdos151.H (m+1) →
  Erdos151.H m < Erdos151.H (m+1) →
  (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (m+1)) →
  (¬ ∃ F : SimpleGraph (Fin (m+1)), F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  (∃ U : Finset (Fin (m+1)), U.Nonempty ∧ ∀ v ∈ U,
    let N := U.filter (G.Adj v)
    2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) →
  (∀ S : Finset (Fin (m+1)),
    (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S) →
    (∀ T, (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ T) → T.card ≤ S.card) →
    6 * (m + 1 - S.card) + (∑ a ∈ S, (S.filter (G.Adj a)).card) ≤
      2 * ((Erdos151.H (m+1) - 1) * S.card) + 4 * (Sᶜ.filter fun x =>
        ∃ C, G.IsBigMaximalClique C ∧ C.card = 2 ∧ x ∈ C ∧ C.erase x ⊆ S).card) →
  (∀ (C : Finset (Fin (m+1))), 2 * C.card ≤ m+1 →
    (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
    ∀ R : SimpleGraph (Fin (m+1)), R.CliqueFree 3 →
    (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
    ∃ S A : Finset (Fin (m+1)), S ⊆ Cᶜ ∧
      (∀ t ⊆ S, G.IsClique (t : Set (Fin (m+1))) → 2 ≤ t.card →
        ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) ∧
      A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set (Fin (m+1))) ∧
      (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
      m+1 < S.card + A.card + G.cliqueTransversalNumber) →
  G.cliqueTransversalNumber ≤ (m+1) - Erdos151.H (m+1)

-- The saturation and two-neighborhood lemmas used below are from the
-- imported R3 reduction by @ellisjr and @sun-jiao.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1754c18909a09b22d7f1e5ea6935c3369721e1bd/reductions/Erdos151.erdos_151.R3.lean#L754-L805

lemma choose_graph {n : ℕ} (F : SimpleGraph (Fin n)) :
    ∃ G : SimpleGraph (Fin n), F.cliqueTransversalNumber ≤ G.cliqueTransversalNumber ∧
      (∀ D : SimpleGraph (Fin n), (D.cliqueFinset 3).card < (G.cliqueFinset 3).card →
        D.cliqueTransversalNumber < G.cliqueTransversalNumber) ∧
      (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) := by
  let pred := fun k => ∃ D : SimpleGraph (Fin n), (D.cliqueFinset 3).card = k ∧
    F.cliqueTransversalNumber ≤ D.cliqueTransversalNumber
  have ex : ∃ k, pred k := ⟨_,F,rfl,le_rfl⟩
  obtain ⟨D,he,ge⟩ := Nat.find_spec ex
  obtain ⟨G,_,old,keeps,diam⟩ := OMA.R_Erdos151_erdos_151_R3.saturate_triangles D
  have sub : G.cliqueFinset 3 ⊆ D.cliqueFinset 3 := by
    intro t ht
    obtain ⟨a,c,d,ac,ad,cd,eq⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    exact mem_cliqueFinset_iff.mpr (is3Clique_iff.mpr
      ⟨a,c,d,old ac ad cd,old ad ac cd.symm,old cd ac.symm ad.symm,eq⟩)
  have up := ge.trans (OMA.R_Erdos151_erdos_151_R3.transversal_mono_cliques D G keeps)
  refine ⟨G,up,?_,diam⟩
  intro J lt
  by_contra! high
  have lo := Nat.find_min' ex (m := (J.cliqueFinset 3).card) ⟨J,rfl,up.trans high⟩
  exact ((lt.trans_le (card_le_card sub)).trans_eq he).not_ge lo

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H2_R2.H2 := by
  intro exchange high m F _ _ hm hk jump _ _ _ _
  obtain ⟨G,up,crit,diam⟩ := choose_graph F
  apply up.trans
  by_contra! fail
  have deg (v : Fin (m+1)) : (univ.filter (G.Adj v)).card < Erdos151.H (m+1) := by
    by_contra! large
    exact fail.not_ge (OMA.R_Erdos151_erdos_151_R3.neighborhood_bound G v large)
  have nohit : ¬ ∃ R : SimpleGraph (Fin (m+1)), R.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, R.Adj x y := by
    rintro ⟨R,tf,hit⟩
    exact fail.not_ge (OMA.R_Erdos151_erdos_151_R3.bound_of_hitting G R tf hit)
  refine fail.not_ge (high m G diam ?_ hm hk jump deg nohit
    (OMA.R_Erdos151_erdos_151_R3.dense_triangle_core G nohit) ?_ ?_)
  · intro u v C cover
    by_contra! large
    exact fail.not_ge ((OMA.R_Erdos151_erdos_151_R3.union_of_two_neighbors G u v C cover).trans
      (Nat.sub_le_sub_left large _))
  · intro S hs hmax
    exact OMA.R_Erdos151_erdos_151_R3_H2_R2.count G S _ (fun v => Nat.le_sub_one_of_lt (deg v)) hs hmax
  · intro C _ hit R tf compat
    exact exchange _ G crit C hit R tf compat

end OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1
