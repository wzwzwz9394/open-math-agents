import OMAReductions.R_mo_251558_R3

-- Step mo-251558.R3.H1: hypothesis H1 of reduction mo-251558.R3
-- Credit: @amp2600
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)     [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),     G.Connected → G.minDegree = 3 → P.IsPath →     (∀ u v, G.Adj u v → s(u,v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →     (∃ v ∈ P.support, 3 < G.degree v) →     ∃ H : SimpleGraph V, H ≤ G ∧ ∀ [_d : DecidableRel H.Adj],       H.Connected ∧ H.minDegree = 3 ∧       ∃ J : H.Walk s t, J.IsPath ∧ J.edges = P.edges ∧ J.support = P.support ∧         ∀ x ∈ J.support, 3 < H.degree x → ∀ h, h ∉ J.support → H.Adj x h → H.degree h = 3

open Finset SimpleGraph

theorem OMA.solution : OMA.R_mo_251558_R3.H1 := by
  classical
  intro V _ _ G dec s t P _ deg path bip _
  let _ : Nonempty V := ⟨s⟩
  let ok (H : SimpleGraph V) : Prop := H ≤ G ∧ (∀ e ∈ P.edges, e ∈ H.edgeSet) ∧
    ∀ [_d : DecidableRel H.Adj], 3 ≤ H.minDegree
  have hg : ok G := by
    refine ⟨le_rfl, fun _ h => P.edges_subset_edgeSet h, ?_⟩
    intro d
    have he : d = dec := Subsingleton.elim _ _
    subst d
    exact deg.ge
  obtain ⟨H, ⟨sub, edges, bound⟩, minimal⟩ := exists_minimal_of_wellFoundedLT ok ⟨G,hg⟩
  refine ⟨H, sub, ?_⟩
  intro d
  have low : 3 ≤ H.minDegree := @bound d
  have keep : ∀ v, 3 ≤ H.degree v := fun v => low.trans (H.minDegree_le_degree v)
  let J := P.transfer H edges
  have js : J.support = P.support := P.support_transfer edges
  have onpath (v) (hv : v ∈ P.support) : H.Reachable s v :=
    ⟨J.takeUntil v (by rwa [js])⟩
  refine ⟨?_, le_antisymm ((minDegree_le_minDegree sub).trans deg.le) low,
    J, path.transfer edges, P.edges_transfer edges, js, ?_⟩
  · apply H.connected_iff_exists_forall_reachable.mpr
    refine ⟨s, fun v => ?_⟩
    by_cases hv : v ∈ P.support
    · exact onpath v hv
    obtain ⟨u, hu⟩ := (H.degree_pos_iff_exists_adj v).mp (lt_of_lt_of_le (by decide : 0 < 3) (keep v))
    have he : s(u,v) ∉ P.edges := fun h => hv
      (Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨_,h,Sym2.mem_mk_right ..⟩))
    exact (onpath u ((bip u v (sub hu.symm) he).mpr hv)).trans hu.symm.reachable
  · rw [js]
    intro x hx high y hy adj
    by_contra hn
    have high' : 3 < H.degree y := lt_of_le_of_ne (keep y) (Ne.symm hn)
    let D := H.deleteEdges {s(x,y)}
    have dh : D ≤ H := H.deleteEdges_le _
    have okD : ok D := by
      refine ⟨dh.trans sub, ?_, ?_⟩
      · intro e he
        unfold D
        rw [edgeSet_deleteEdges]
        refine ⟨edges e he, ?_⟩
        intro h
        have eq : e = s(x,y) := h
        subst e
        exact hy (Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨_,he,Sym2.mem_mk_right ..⟩))
      intro inst
      apply D.le_minDegree_of_forall_le_degree
      intro v
      by_cases endpt : v = x ∨ v = y
      · let z := if v = x then y else x
        have highv : 3 < H.degree v := endpt.elim (fun h => h.symm ▸ high) (fun h => h.symm ▸ high')
        have incl : (H.neighborFinset v).erase z ⊆ D.neighborFinset v := by
          intro w hw
          obtain ⟨hne,hmem⟩ := mem_erase.mp hw
          rw [mem_neighborFinset] at hmem ⊢
          refine deleteEdges_adj.mpr ⟨hmem, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          have hxy := adj.ne
          unfold z at hne
          split at hne <;> grind
        have hcard := card_le_card incl
        rw [card_erase_eq_ite, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
        split at hcard <;> omega
      · have incl : H.neighborFinset v ⊆ D.neighborFinset v := by
          intro w hw
          rw [mem_neighborFinset] at hw ⊢
          refine deleteEdges_adj.mpr ⟨hw, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          tauto
        exact (keep v).trans (card_le_card incl)
    exact (deleteEdges_adj.mp (minimal okD dh adj)).2 rfl
