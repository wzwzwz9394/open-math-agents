import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

open SimpleGraph
open OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

private abbrev LinkGraph {V : Type} (G : SimpleGraph V) (v : V) := G.induce (G.neighborSet v)

private abbrev Interior {V : Type} (G : SimpleGraph V) (v : V) :=
  G.induce {u | u ≠ v ∧ ¬ G.Adj v u}

private def NoNontrivialFiveCut {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (S : Finset V) (A B : Set V), S.card = 5 ∧ A.Nontrivial ∧ B.Nontrivial ∧ Disjoint A B ∧
    (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

private def TwoTriangles {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v x, G.Adj v x → (Finset.univ.filter (fun u => G.Adj v u ∧ G.Adj x u)).card = 2

private theorem regular_five_cycle {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : Fintype.card V = 5) (hdeg : ∀ u, G.degree u = 2) :
    cycleGraph 5 ⊑ G := by
  classical
  let closed (x : V) := insert x (G.neighborFinset x)
  have closed_card (x : V) : (closed x).card = 3 := by
    change (insert x (G.neighborFinset x)).card = 3
    rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hdeg]
  have reach (x y : V) : G.Reachable x y := by
    by_contra h
    have hd : Disjoint (closed x) (closed y) := by
      refine Finset.disjoint_left.mpr (fun {z} hx hy => h ?_)
      have reach_of (a b : V) (hb : b ∈ closed a) : G.Reachable a b := by
        rcases Finset.mem_insert.mp hb with rfl | hh
        · exact Reachable.rfl
        · exact ((G.mem_neighborFinset a b).mp hh).reachable
      exact (reach_of x z hx).trans (reach_of y z hy).symm
    have hub := Finset.card_le_univ (closed x ∪ closed y)
    rw [Finset.card_union_of_disjoint hd, closed_card, closed_card, hcard] at hub
    omega
  have hc : G.IsCycles := by
    intro u _
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree, hdeg]
  obtain ⟨r⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn : (G.neighborFinset r).Nonempty := Finset.card_pos.mp (by
    rw [card_neighborFinset_eq_degree, hdeg]; decide +kernel)
  obtain ⟨p, hp, hs⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk r) ConnectedComponent.connectedComponentMk_mem
    (by obtain ⟨s, hs⟩ := hn; exact ⟨s, (G.mem_neighborFinset r s).mp hs⟩)
  have hall (u : V) : u ∈ p.toSubgraph.verts := by
    rw [hs, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact reach u r
  have heq : p.support.tail.toFinset = Finset.univ := by
    ext u
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    have hu := p.mem_verts_toSubgraph.mp (hall u)
    rw [← p.cons_tail_support, List.mem_cons] at hu
    rcases hu with rfl | hu
    · rw [← p.support_tail_of_not_nil hp.not_nil]
      exact p.tail.end_mem_support
    · exact hu
  have hlen : p.length = 5 := by
    have h := congrArg Finset.card heq
    rw [List.toFinset_card_of_nodup hp.support_nodup, Finset.card_univ, hcard] at h
    rw [List.length_tail, p.length_support] at h
    omega
  exact (cycleGraph_isContained_iff (by decide +kernel)).mpr ⟨r, p, hp, hlen⟩

private theorem ring_five {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (htri : TwoTriangles G) (v : V) (hd : G.degree v = 5) :
    Nonempty (cycleGraph 5 ≃g LinkGraph G v) := by
  let : DecidableRel (LinkGraph G v).Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
  have hcard : Fintype.card (G.neighborSet v) = 5 := by
    rw [card_neighborSet_eq_degree, hd]
  have hdeg (x : G.neighborSet v) : (LinkGraph G v).degree x = 2 := by
    rw [← card_neighborSet_eq_degree]
    let common := Finset.univ.filter (fun u => G.Adj v u ∧ G.Adj x.val u)
    let e : (LinkGraph G v).neighborSet x ≃ ↥common :=
      { toFun := fun a => ⟨a.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.val.prop, a.prop⟩⟩
        invFun := fun a =>
          let h := (Finset.mem_filter.mp a.prop).2
          ⟨⟨a.val, h.1⟩, h.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
    exact htri v x.val x.prop
  obtain ⟨f⟩ := regular_five_cycle (LinkGraph G v) hcard hdeg
  have bijective : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simpa using hcard.symm⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f bijective, map_rel_iff' := ?_ }⟩
  intro a b
  change (LinkGraph G v).Adj (f a) (f b) ↔ (cycleGraph 5).Adj a b
  refine ⟨fun h => ?_, fun h => f.toHom.map_rel h⟩
  have surj : Function.Surjective (f.mapNeighborSet a) := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(f.mapNeighborSet a).injective, ?_⟩).2
    rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree, hdeg, cycleGraph_degree_three_le]
  obtain ⟨x, hx⟩ := surj ⟨f b, h⟩
  have e : x.val = b := f.injective (congrArg Subtype.val hx)
  exact e ▸ x.prop

private theorem interior_connected {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 12 ≤ Fintype.card V)
    (hcut : NoNontrivialFiveCut G) (v : V) (hd : G.degree v = 5) :
    (Interior G v).Preconnected := by
  classical
  let S := G.neighborFinset v
  have hS : S.card = 5 := hd
  let I : Set V := {u | u ≠ v ∧ ¬ G.Adj v u}
  let H := Interior G v
  have contradiction_of (x y z : I) (hxy : ¬ H.Reachable x y)
      (hxz : ¬ H.Reachable x z) (hyz : y ≠ z) : False := by
    let A : Set V := {u | u = v ∨ ∃ p : I, p.val = u ∧ H.Reachable x p}
    let B : Set V := {u | ∃ p : I, p.val = u ∧ ¬ H.Reachable x p}
    have inter (p q : I) (e : p.val = q.val) : p = q := Subtype.ext e
    refine hcut ⟨S, A, B, hS, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨v, Or.inl rfl, x.val, Or.inr ⟨x, rfl, Reachable.rfl⟩, x.prop.1.symm⟩
    · exact ⟨y.val, ⟨y, rfl, hxy⟩, z.val, ⟨z, rfl, hxz⟩, fun e => hyz (inter y z e)⟩
    · apply Set.disjoint_left.mpr
      rintro u (hu | ⟨p, hp, hr⟩) ⟨q, hq, hn⟩
      · exact q.prop.1 (hq.trans hu)
      · exact hn (inter p q (hp.trans hq.symm) ▸ hr)
    · intro u
      constructor
      · intro hu
        by_cases h : u = v
        · exact Or.inl (Or.inl h)
        · let p : I := ⟨u, h, fun e => hu ((G.mem_neighborFinset v u).mpr e)⟩
          by_cases hr : H.Reachable x p
          · exact Or.inl (Or.inr ⟨p, rfl, hr⟩)
          · exact Or.inr ⟨p, rfl, hr⟩
      · rintro ((ev | ⟨p, rfl, _⟩) | ⟨p, rfl, _⟩)
        · exact fun h => G.loopless.irrefl v (ev ▸ (G.mem_neighborFinset v u).mp h)
        · exact fun h => p.prop.2 ((G.mem_neighborFinset v p.val).mp h)
        · exact fun h => p.prop.2 ((G.mem_neighborFinset v p.val).mp h)
    · rintro u (rfl | ⟨p, rfl, hp⟩) _ ⟨q, rfl, hq⟩ e
      · exact q.prop.2 e
      · exact hq (hp.trans (show H.Adj p q from e).reachable)
  intro x y
  by_contra hxy
  let T := insert x.val (insert y.val (insert v S))
  have hT : T.card ≤ 8 := by
    dsimp [T]
    have t₁ := Finset.card_insert_le v S
    have t₂ := Finset.card_insert_le y.val (insert v S)
    have t₃ := Finset.card_insert_le x.val (insert y.val (insert v S))
    omega
  have hnotall : T ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ] at hT
    omega
  obtain ⟨z, hz⟩ : ∃ u, u ∉ T := by
    by_contra! hall
    exact hnotall (Finset.eq_univ_of_forall hall)
  have hzn : z ≠ x.val ∧ z ≠ y.val ∧ z ≠ v ∧ z ∉ S := by
    simpa only [T, Finset.mem_insert, not_or] using hz
  let w : I := ⟨z, hzn.2.2.1, fun e => hzn.2.2.2 ((G.mem_neighborFinset v z).mpr e)⟩
  by_cases hxw : H.Reachable x w
  · exact contradiction_of y x w (fun e => hxy e.symm)
      (fun e => hxy (hxw.trans e.symm)) (fun e => hzn.1 (congrArg Subtype.val e).symm)
  · exact contradiction_of x y w hxy hxw (fun e => hzn.2.1 (congrArg Subtype.val e).symm)

end OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro V _ G _ htri hcut hcard v hd
  exact ⟨OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.ring_five G htri v hd, OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.interior_connected G hcard hcut v hd⟩
