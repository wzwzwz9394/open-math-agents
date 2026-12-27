import OMAReductions.R_opg_intersecting_two_perfect_matchings_R2_H1_R1

-- Step opg-intersecting-two-perfect-matchings.R2.H1.R1.H3: hypothesis H3 of reduction opg-intersecting-two-perfect-matchings.R2.H1.R1
-- Credit: @remuonageru

open OMA.S_opg_intersecting_two_perfect_matchings SimpleGraph Finset

namespace JoinCut

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma crossing (S : Set V) (u v : V) :
    s(u,v) ∈ edgeCut G S ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  constructor
  · rintro ⟨he, a, b, h, ha, hb⟩
    refine ⟨he, ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rcases h' with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨u, v, rfl, hu, hv⟩
    · exact ⟨v, u, Sym2.eq_swap, hv, hu⟩

/-- Sum the incidence matrix over the rows of S, modulo two.
Column sums detect the cut, whereas even row sums all vanish. -/
lemma even_cut (h : ∀ v, Even (G.degree v)) (S : Set V) :
    Even (edgeCut G S).ncard := by
  classical
  have col (e : Sym2 V) :
      (∑ v ∈ S.toFinset, G.incMatrix (ZMod 2) v e) =
        if e ∈ edgeCut G S then 1 else 0 := by
    refine e.ind ?_
    intro a b
    by_cases hab : G.Adj a b
    · have entry (v : V) : G.incMatrix (ZMod 2) v s(a,b) =
          (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
        rw [G.incMatrix_apply']
        by_cases h₁ : v = a
        · subst v
          simp [G.mk'_mem_incidenceSet_iff, hab, hab.ne]
        · simp [G.mk'_mem_incidenceSet_iff, hab, h₁]
      simp_rw [entry]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        simp [crossing, hab, ha, hb]
      decide
    · simp [G.incMatrix_apply', G.mk'_mem_incidenceSet_iff, hab, crossing]
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [Set.ncard_eq_toFinset_card', ← Set.filter_mem_univ_eq_toFinset, ← Finset.sum_boole]
  simp_rw [← col]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun v _ =>
    G.sum_incMatrix_apply.trans (ZMod.natCast_eq_zero_iff_even.mpr (h v))

end JoinCut

theorem OMA.solution : OMA.R_opg_intersecting_two_perfect_matchings_R2_H1_R1.H3 := by
  classical
  intro V _ G _ hG J hJ S ho
  by_contra hmiss
  let K := G.deleteEdges J.edgeSet
  have hk : ∀ u, Even (K.degree u) := by
    intro u
    rw [← K.card_neighborFinset_eq_degree]
    rcases hJ u with ⟨v, hv, hu⟩ | hall
    · have eq : K.neighborFinset u = (G.neighborFinset u).erase v := by
        ext w
        simp only [K, mem_neighborFinset, deleteEdges_adj, Subgraph.mem_edgeSet,
          Finset.mem_erase]
        exact ⟨fun h => ⟨fun e => h.2 (e.symm ▸ hv), h.1⟩,
          fun h => ⟨h.2, fun hj => h.1 (hu w hj)⟩⟩
      rw [eq, Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr (J.adj_sub hv)),
        G.card_neighborFinset_eq_degree, hG u]
      decide
    · have eq : K.neighborFinset u = ∅ := by
        ext w
        simp only [K, mem_neighborFinset, deleteEdges_adj, Subgraph.mem_edgeSet,
          Finset.notMem_empty, iff_false]
        exact fun h => h.2 (hall w h.1)
      rw [eq, Finset.card_empty]
      decide
  have same : edgeCut K S = edgeCut G S := by
    ext e
    change (e ∈ (G.deleteEdges J.edgeSet).edgeSet ∧ _) ↔ _
    rw [edgeSet_deleteEdges]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, fun he => hmiss ⟨e, h, he⟩⟩, h.2⟩⟩
  apply Nat.not_even_iff_odd.mpr ho
  rw [← same]
  exact JoinCut.even_cut K hk S
