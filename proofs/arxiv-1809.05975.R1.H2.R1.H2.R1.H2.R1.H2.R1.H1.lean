import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open SimpleGraph
open OMA.S_arxiv_1809_05975

-- The Dirac lemmas reuse the proof of arxiv-1809.05975.R1.H2.R1.H1.
private lemma mk_connected {V : Type} {G : SimpleGraph V} (v : V)
    (h : ∀ u w : V, G.Reachable u w) : G.Connected := by
  have : Nonempty V := ⟨v⟩
  exact ⟨h⟩

private lemma connected_induce_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  refine mk_connected ⟨v, Set.mem_singleton v⟩ (fun a b => ?_)
  have hab : a = b := Subtype.ext (by rw [Set.mem_singleton_iff.1 a.2, Set.mem_singleton_iff.1 b.2])
  subst hab
  exact SimpleGraph.Reachable.refl _

private lemma hasCompleteMinor_of_induce {V : Type} {G : SimpleGraph V} {s : Set V} {t : ℕ}
    (h : OMA.S_arxiv_1809_05975.HasCompleteMinor (G.induce s) t) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G t := by
  obtain ⟨B, hB, hdisj, hadj⟩ := h
  refine ⟨fun i => Subtype.val '' B i, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hB i).1.image Subtype.val, ?_⟩
    have hc := (hB i).2
    let f : ((G.induce s).induce (B i)) →g (G.induce (Subtype.val '' B i)) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        map_rel' := fun h => h }
    obtain ⟨x0⟩ := hc.nonempty
    refine mk_connected (f x0) ?_
    rintro ⟨a, ⟨a', ha', rfl⟩⟩ ⟨b, ⟨b', hb', rfl⟩⟩
    exact (hc ⟨a', ha'⟩ ⟨b', hb'⟩).map f
  · intro i j hij
    exact Set.disjoint_image_of_injective Subtype.val_injective (hdisj i j hij)
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hadj i j hij
    exact ⟨u.1, ⟨u, hu, rfl⟩, v.1, ⟨v, hv, rfl⟩, huv⟩

private lemma exists_adj_of_walk_exit {V : Type} {G : SimpleGraph V} {C : Set V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ x ∈ C, ∃ y ∉ C, G.Adj x y := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ C
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

private def comp {V : Type} (G : SimpleGraph V) (U : Set V) (w : V) (hw : w ∈ U) : Set V :=
  {u | ∃ hu : u ∈ U, (G.induce U).Reachable ⟨w, hw⟩ ⟨u, hu⟩}

private lemma mem_comp_self {V : Type} {G : SimpleGraph V} {U : Set V} {w : V} (hw : w ∈ U) :
    w ∈ comp G U w hw :=
  ⟨hw, SimpleGraph.Reachable.refl _⟩

private lemma comp_subset {V : Type} {G : SimpleGraph V} {U : Set V} {w : V} (hw : w ∈ U) :
    comp G U w hw ⊆ U :=
  fun _ h => h.1

private lemma comp_closed {V : Type} {G : SimpleGraph V} {U : Set V} {w : V} {hw : w ∈ U}
    {u v : V} (hu : u ∈ comp G U w hw) (hv : v ∈ U) (huv : G.Adj u v) :
    v ∈ comp G U w hw :=
  ⟨hv, hu.2.trans (SimpleGraph.Adj.reachable (show (G.induce U).Adj ⟨u, hu.1⟩ ⟨v, hv⟩ from huv))⟩

private lemma comp_reachable_walk {V : Type} {G : SimpleGraph V} {U : Set V} {w : V} {hw : w ∈ U}
    {a b : ↥U} (p : (G.induce U).Walk a b)
    (ha : (G.induce U).Reachable ⟨w, hw⟩ a) :
    (G.induce (comp G U w hw)).Reachable ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, ha.trans p.reachable⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy q ih =>
    have hy : (G.induce U).Reachable ⟨w, hw⟩ y := ha.trans hxy.reachable
    exact (SimpleGraph.Adj.reachable
      (show (G.induce (comp G U w hw)).Adj ⟨x.1, x.2, ha⟩ ⟨y.1, y.2, hy⟩ from hxy)).trans (ih hy)

private lemma comp_connected {V : Type} {G : SimpleGraph V} {U : Set V} {w : V} (hw : w ∈ U) :
    (G.induce (comp G U w hw)).Connected := by
  have hfrom : ∀ x : ↥(comp G U w hw),
      (G.induce (comp G U w hw)).Reachable ⟨w, mem_comp_self hw⟩ x := by
    rintro ⟨u, hu, hru⟩
    exact hru.elim fun p => comp_reachable_walk p (SimpleGraph.Reachable.refl _)
  exact mk_connected ⟨w, mem_comp_self hw⟩ (fun x y => (hfrom x).symm.trans (hfrom y))

private lemma deg_induce_ge {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set V} [Fintype ↥S] [DecidableRel (G.induce S).Adj] {u : ↥S}
    (hclosed : ∀ v, G.Adj u.1 v → v ∈ S) :
    (Finset.univ.filter (fun v => G.Adj u.1 v)).card ≤
    (Finset.univ.filter (fun v : ↥S => (G.induce S).Adj u v)).card := by
  let N : Finset V := Finset.univ.filter (fun v => G.Adj u.1 v)
  classical
  let f : {v // v ∈ N} → ↥S := fun ⟨v, hv⟩ => ⟨v, hclosed v (Finset.mem_filter.1 hv).2⟩
  have hfinj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have hab : a = b := congrArg (Subtype.val : ↥S → V) h
    exact Subtype.ext hab
  have hsub : N.attach.image f ⊆ Finset.univ.filter (fun v : ↥S => (G.induce S).Adj u v) := by
    intro x hx
    obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩
  have h1 : N.card = (N.attach.image f).card := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach]
  have h2 := Finset.card_le_card hsub
  convert (h1 ▸ h2) using 1

private lemma card_ge_four_of_deg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V) (hw : 3 ≤ (Finset.univ.filter (fun u => G.Adj w u)).card) :
    4 ≤ Fintype.card V := by
  let N : Finset V := Finset.univ.filter (fun u => G.Adj w u)
  have hN : 3 ≤ N.card := hw
  classical
  have hsub : N ⊆ Finset.univ.erase w := by
    intro u hu
    exact Finset.mem_erase.2 ⟨(G.ne_of_adj (Finset.mem_filter.1 hu).2).symm, Finset.mem_univ u⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (Finset.univ.erase w).card + 1 = Fintype.card V := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨w⟩
    omega
  omega

private lemma lift_add_edge {V : Type} {G : SimpleGraph V} {S D : Set V}
    {a b : V}
    (hdisjSD : Disjoint S D)
    (hDconn : (G.induce D).Connected)
    {da db : V} (hda : da ∈ D) (hdb : db ∈ D) (hada : G.Adj a da) (hbdb : G.Adj b db)
    (H : SimpleGraph ↥S)
    (hH : ∀ u v : ↥S, H.Adj u v → G.Adj u.1 v.1 ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a))
    (hminor : OMA.S_arxiv_1809_05975.HasCompleteMinor H 4) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 4 := by
  classical
  obtain ⟨B, hB, hBdisj, hBadj⟩ := hminor
  let BV : Fin 4 → Set V := fun i => Subtype.val '' B i
  have hBV_sub : ∀ i, BV i ⊆ S := by
    rintro i _ ⟨u, _, rfl⟩; exact u.2
  have hBV_disj : ∀ i j, i ≠ j → Disjoint (BV i) (BV j) := fun i j hij =>
    Set.disjoint_image_of_injective Subtype.val_injective (hBdisj i j hij)
  have hBV_disj_D : ∀ i, Disjoint (BV i) D := fun i =>
    hdisjSD.mono_left (hBV_sub i)
  have hconn_no_a : ∀ i, a ∉ BV i → (G.induce (BV i)).Connected := by
    intro i hna
    have hc := (hB i).2
    let f : (H.induce (B i)) →g (G.induce (BV i)) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        map_rel' := by
          intro x y hxy
          rcases hH x.1 y.1 hxy with hg | ⟨hxa, _⟩ | ⟨_, hya⟩
          · exact hg
          · exact absurd ⟨x.1, x.2, hxa⟩ hna
          · exact absurd ⟨y.1, y.2, hya⟩ hna }
    obtain ⟨x0⟩ := hc.nonempty
    refine mk_connected (f x0) ?_
    rintro ⟨u, ⟨u', hu', rfl⟩⟩ ⟨v, ⟨v', hv', rfl⟩⟩
    exact (hc ⟨u', hu'⟩ ⟨v', hv'⟩).map f
  by_cases hex : ∃ i0 : Fin 4, a ∈ BV i0
  · obtain ⟨i0, hi0⟩ := hex
    let B' : Fin 4 → Set V := fun i => if i = i0 then BV i0 ∪ D else BV i
    refine ⟨B', ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = i0
      · subst hi
        have hB'eq : B' i = BV i ∪ D := if_pos rfl
        rw [hB'eq]
        refine ⟨((hB i).1.image Subtype.val).mono Set.subset_union_left, ?_⟩
        let inclD : (G.induce D) →g (G.induce (BV i ∪ D)) :=
          { toFun := fun x => ⟨x.1, Or.inr x.2⟩
            map_rel' := fun h => h }
        have ha_to_D : ∀ d (hd : d ∈ D),
            (G.induce (BV i ∪ D)).Reachable ⟨a, Or.inl hi0⟩ ⟨d, Or.inr hd⟩ := fun d hd =>
          (SimpleGraph.Adj.reachable
            (show (G.induce (BV i ∪ D)).Adj ⟨a, Or.inl hi0⟩ ⟨da, Or.inr hda⟩ from hada)).trans
            ((hDconn ⟨da, hda⟩ ⟨d, hd⟩).map inclD)
        have hstep : ∀ x y : ↥(B i), H.Adj x.1 y.1 →
            (G.induce (BV i ∪ D)).Reachable
              ⟨x.1.1, Or.inl ⟨x.1, x.2, rfl⟩⟩ ⟨y.1.1, Or.inl ⟨y.1, y.2, rfl⟩⟩ := by
          intro x y hxy
          rcases hH x.1 y.1 hxy with hg | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
          · exact SimpleGraph.Adj.reachable hg
          · have h1 : (⟨x.1.1, Or.inl ⟨x.1, x.2, rfl⟩⟩ : ↥(BV i ∪ D)) = ⟨a, Or.inl hi0⟩ :=
              Subtype.ext hxa
            have h2 : (G.induce (BV i ∪ D)).Adj ⟨db, Or.inr hdb⟩ ⟨y.1.1, Or.inl ⟨y.1, y.2, rfl⟩⟩ := by
              change G.Adj db y.1.1
              rw [hyb]
              exact hbdb.symm
            rw [h1]
            exact (ha_to_D db hdb).trans h2.reachable
          · have h1 : (⟨y.1.1, Or.inl ⟨y.1, y.2, rfl⟩⟩ : ↥(BV i ∪ D)) = ⟨a, Or.inl hi0⟩ :=
              Subtype.ext hya
            have h2 : (G.induce (BV i ∪ D)).Adj ⟨x.1.1, Or.inl ⟨x.1, x.2, rfl⟩⟩ ⟨db, Or.inr hdb⟩ := by
              change G.Adj x.1.1 db
              rw [hxb]
              exact hbdb
            rw [h1]
            exact h2.reachable.trans (ha_to_D db hdb).symm
        have hwalk : ∀ {x y : ↥(B i)}, (H.induce (B i)).Walk x y →
            (G.induce (BV i ∪ D)).Reachable
              ⟨x.1.1, Or.inl ⟨x.1, x.2, rfl⟩⟩ ⟨y.1.1, Or.inl ⟨y.1, y.2, rfl⟩⟩ := by
          intro x y p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hxy _ ih => exact (hstep _ _ hxy).trans ih
        have hi0_copy : a ∈ BV i := hi0
        obtain ⟨a', ha', ha'eq⟩ := hi0_copy
        have hfrom : ∀ z : ↥(BV i ∪ D),
            (G.induce (BV i ∪ D)).Reachable ⟨a, Or.inl hi0⟩ z := by
          rintro ⟨z, ⟨z', hz', rfl⟩ | hzD⟩
          · have hr := (hB i).2 ⟨a', ha'⟩ ⟨z', hz'⟩
            have h := hr.elim hwalk
            have heq : (⟨a'.1, Or.inl ⟨a', ha', rfl⟩⟩ : ↥(BV i ∪ D)) = ⟨a, Or.inl hi0⟩ :=
              Subtype.ext ha'eq
            rwa [heq] at h
          · exact ha_to_D z hzD
        exact mk_connected ⟨a, Or.inl hi0⟩ (fun x y => (hfrom x).symm.trans (hfrom y))
      · have hB'eq : B' i = BV i := if_neg hi
        rw [hB'eq]
        have hna : a ∉ BV i := fun ha_i =>
          Set.disjoint_left.1 (hBV_disj i i0 hi) ha_i hi0
        exact ⟨(hB i).1.image Subtype.val, hconn_no_a i hna⟩
    · intro i j hij
      by_cases hi : i = i0
      · subst hi
        have hj : j ≠ i := hij.symm
        have hBi : B' i = BV i ∪ D := if_pos rfl
        have hBj : B' j = BV j := if_neg hj
        rw [hBi, hBj]
        exact (hBV_disj i j hij).union_left (hBV_disj_D j).symm
      · by_cases hj : j = i0
        · subst hj
          have hBi : B' i = BV i := if_neg hi
          have hBj : B' j = BV j ∪ D := if_pos rfl
          rw [hBi, hBj]
          exact (hBV_disj i j hij).union_right (hBV_disj_D i)
        · have hBi : B' i = BV i := if_neg hi
          have hBj : B' j = BV j := if_neg hj
          rw [hBi, hBj]
          exact hBV_disj i j hij
    · intro i j hij
      obtain ⟨u, hu, v, hv, huv⟩ := hBadj i j hij
      have huB' : u.1 ∈ B' i := by
        by_cases hi : i = i0
        · subst hi; rw [show B' i = BV i ∪ D from if_pos rfl]; exact Or.inl ⟨u, hu, rfl⟩
        · rw [show B' i = BV i from if_neg hi]; exact ⟨u, hu, rfl⟩
      have hvB' : v.1 ∈ B' j := by
        by_cases hj : j = i0
        · subst hj; rw [show B' j = BV j ∪ D from if_pos rfl]; exact Or.inl ⟨v, hv, rfl⟩
        · rw [show B' j = BV j from if_neg hj]; exact ⟨v, hv, rfl⟩
      rcases hH u v huv with hg | ⟨hua, hvb⟩ | ⟨hub, hva⟩
      · exact ⟨u.1, huB', v.1, hvB', hg⟩
      · have hi : i = i0 := by
          by_contra hne
          exact Set.disjoint_left.1 (hBV_disj i i0 hne) ⟨u, hu, hua⟩ hi0
        have hdb_i : db ∈ B' i := by
          subst hi; rw [show B' i = BV i ∪ D from if_pos rfl]; exact Or.inr hdb
        exact ⟨db, hdb_i, v.1, hvB', by rw [hvb]; exact hbdb.symm⟩
      · have hj : j = i0 := by
          by_contra hne
          exact Set.disjoint_left.1 (hBV_disj j i0 hne) ⟨v, hv, hva⟩ hi0
        have hdb_j : db ∈ B' j := by
          subst hj; rw [show B' j = BV j ∪ D from if_pos rfl]; exact Or.inr hdb
        exact ⟨u.1, huB', db, hdb_j, by rw [hub]; exact hbdb⟩
  · push Not at hex
    refine ⟨BV, ?_, hBV_disj, ?_⟩
    · intro i
      exact ⟨(hB i).1.image Subtype.val, hconn_no_a i (hex i)⟩
    · intro i j hij
      obtain ⟨u, hu, v, hv, huv⟩ := hBadj i j hij
      rcases hH u v huv with hg | ⟨hua, _⟩ | ⟨_, hva⟩
      · exact ⟨u.1, ⟨u, hu, rfl⟩, v.1, ⟨v, hv, rfl⟩, hg⟩
      · exact absurd ⟨u, hu, hua⟩ (hex i)
      · exact absurd ⟨v, hv, hva⟩ (hex j)

private lemma lift_contract_edge {V : Type} {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    (G' : SimpleGraph {v : V // v ≠ y})
    (hG' : ∀ u v : {v : V // v ≠ y}, G'.Adj u v →
      G.Adj u.1 v.1 ∨ (u.1 = x ∧ G.Adj y v.1) ∨ (v.1 = x ∧ G.Adj u.1 y))
    (hminor : OMA.S_arxiv_1809_05975.HasCompleteMinor G' 4) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 4 := by
  classical
  obtain ⟨B, hB, hBdisj, hBadj⟩ := hminor
  let x' : {v : V // v ≠ y} := ⟨x, G.ne_of_adj hxy⟩
  let BV : Fin 4 → Set V := fun i => Subtype.val '' B i
  have hBV_disj : ∀ i j, i ≠ j → Disjoint (BV i) (BV j) := fun i j hij =>
    Set.disjoint_image_of_injective Subtype.val_injective (hBdisj i j hij)
  have hy_not_BV : ∀ i, y ∉ BV i := by
    rintro i ⟨u, _, huy⟩; exact u.2 huy
  let BG : Fin 4 → Set V := fun i => if x' ∈ B i then BV i ∪ {y} else BV i
  refine ⟨BG, ?_, ?_, ?_⟩
  · intro i
    by_cases hx : x' ∈ B i
    · have hBGi : BG i = BV i ∪ {y} := if_pos hx
      rw [hBGi]
      refine ⟨((hB i).1.image Subtype.val).mono Set.subset_union_left, ?_⟩
      have hx_in : x ∈ BV i ∪ {y} := Or.inl ⟨x', hx, rfl⟩
      have hy_in : y ∈ BV i ∪ {y} := Or.inr rfl
      have hxy_reach : (G.induce (BV i ∪ {y})).Reachable ⟨x, hx_in⟩ ⟨y, hy_in⟩ :=
        SimpleGraph.Adj.reachable hxy
      have hstep : ∀ u v : ↥(B i), G'.Adj u.1 v.1 →
          (G.induce (BV i ∪ {y})).Reachable
            ⟨u.1.1, Or.inl ⟨u.1, u.2, rfl⟩⟩ ⟨v.1.1, Or.inl ⟨v.1, v.2, rfl⟩⟩ := by
        intro u v huv
        rcases hG' u.1 v.1 huv with hg | ⟨hux, hyv⟩ | ⟨hvx, huy⟩
        · exact SimpleGraph.Adj.reachable hg
        · have h1 : (⟨u.1.1, Or.inl ⟨u.1, u.2, rfl⟩⟩ : ↥(BV i ∪ {y})) = ⟨x, hx_in⟩ :=
            Subtype.ext hux
          rw [h1]
          exact hxy_reach.trans (SimpleGraph.Adj.reachable
            (show (G.induce (BV i ∪ {y})).Adj ⟨y, hy_in⟩ ⟨v.1.1, Or.inl ⟨v.1, v.2, rfl⟩⟩ from hyv))
        · have h1 : (⟨v.1.1, Or.inl ⟨v.1, v.2, rfl⟩⟩ : ↥(BV i ∪ {y})) = ⟨x, hx_in⟩ :=
            Subtype.ext hvx
          rw [h1]
          exact (SimpleGraph.Adj.reachable
            (show (G.induce (BV i ∪ {y})).Adj ⟨u.1.1, Or.inl ⟨u.1, u.2, rfl⟩⟩ ⟨y, hy_in⟩ from huy)).trans
            hxy_reach.symm
      have hwalk : ∀ {u v : ↥(B i)}, (G'.induce (B i)).Walk u v →
          (G.induce (BV i ∪ {y})).Reachable
            ⟨u.1.1, Or.inl ⟨u.1, u.2, rfl⟩⟩ ⟨v.1.1, Or.inl ⟨v.1, v.2, rfl⟩⟩ := by
        intro u v p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons huv _ ih => exact (hstep _ _ huv).trans ih
      have hfrom : ∀ z : ↥(BV i ∪ {y}),
          (G.induce (BV i ∪ {y})).Reachable ⟨x, hx_in⟩ z := by
        rintro ⟨z, ⟨z', hz', rfl⟩ | rfl⟩
        · exact ((hB i).2 ⟨x', hx⟩ ⟨z', hz'⟩).elim hwalk
        · exact hxy_reach
      exact mk_connected ⟨x, hx_in⟩ (fun a b => (hfrom a).symm.trans (hfrom b))
    · have hBGi : BG i = BV i := if_neg hx
      rw [hBGi]
      refine ⟨(hB i).1.image Subtype.val, ?_⟩
      have hc := (hB i).2
      let f : (G'.induce (B i)) →g (G.induce (BV i)) :=
        { toFun := fun u => ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
          map_rel' := by
            intro u v huv
            rcases hG' u.1 v.1 huv with hg | ⟨hux, _⟩ | ⟨hvx, _⟩
            · exact hg
            · have heq : u.1 = x' := Subtype.ext hux
              exact absurd (heq ▸ u.2) hx
            · have heq : v.1 = x' := Subtype.ext hvx
              exact absurd (heq ▸ v.2) hx }
      obtain ⟨u0⟩ := hc.nonempty
      refine mk_connected (f u0) ?_
      rintro ⟨a, ⟨a', ha', rfl⟩⟩ ⟨b, ⟨b', hb', rfl⟩⟩
      exact (hc ⟨a', ha'⟩ ⟨b', hb'⟩).map f
  · intro i j hij
    by_cases hxi : x' ∈ B i
    · have hxj : x' ∉ B j := fun h => Set.disjoint_left.1 (hBdisj i j hij) hxi h
      rw [show BG i = BV i ∪ {y} from if_pos hxi, show BG j = BV j from if_neg hxj]
      exact (hBV_disj i j hij).union_left (Set.disjoint_singleton_left.2 (hy_not_BV j))
    · by_cases hxj : x' ∈ B j
      · rw [show BG i = BV i from if_neg hxi, show BG j = BV j ∪ {y} from if_pos hxj]
        exact (hBV_disj i j hij).union_right (Set.disjoint_singleton_right.2 (hy_not_BV i))
      · rw [show BG i = BV i from if_neg hxi, show BG j = BV j from if_neg hxj]
        exact hBV_disj i j hij
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hBadj i j hij
    have hu_in : u.1 ∈ BG i := by
      by_cases hxi : x' ∈ B i
      · rw [show BG i = BV i ∪ {y} from if_pos hxi]; exact Or.inl ⟨u, hu, rfl⟩
      · rw [show BG i = BV i from if_neg hxi]; exact ⟨u, hu, rfl⟩
    have hv_in : v.1 ∈ BG j := by
      by_cases hxj : x' ∈ B j
      · rw [show BG j = BV j ∪ {y} from if_pos hxj]; exact Or.inl ⟨v, hv, rfl⟩
      · rw [show BG j = BV j from if_neg hxj]; exact ⟨v, hv, rfl⟩
    rcases hG' u v huv with hg | ⟨hux, hyv⟩ | ⟨hvx, huy⟩
    · exact ⟨u.1, hu_in, v.1, hv_in, hg⟩
    · have hxi : x' ∈ B i := (Subtype.ext hux : u = x') ▸ hu
      have hy_in : y ∈ BG i := by rw [show BG i = BV i ∪ {y} from if_pos hxi]; exact Or.inr rfl
      exact ⟨y, hy_in, v.1, hv_in, hyv⟩
    · have hxj : x' ∈ B j := (Subtype.ext hvx : v = x') ▸ hv
      have hy_in : y ∈ BG j := by rw [show BG j = BV j ∪ {y} from if_pos hxj]; exact Or.inr rfl
      exact ⟨u.1, hu_in, y, hy_in, huy⟩

private lemma k4_of_card_four {V : Type} [Fintype V] (hcard : Fintype.card V = 4)
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (hxy : G.Adj x y)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → 3 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 4 := by
  have hall_adj : ∀ u v : V, u ≠ v → G.Adj u v := by
    have hfull : ∀ w : V, 3 ≤ (Finset.univ.filter (fun u => G.Adj w u)).card →
        ∀ u : V, u ≠ w → G.Adj w u := by
      intro w hw u hu
      let N : Finset V := Finset.univ.filter (fun z => G.Adj w z)
      have hN : 3 ≤ N.card := hw
      classical
      have hsub : N ⊆ Finset.univ.erase w := by
        intro z hz
        exact Finset.mem_erase.2 ⟨(G.ne_of_adj (Finset.mem_filter.1 hz).2).symm, Finset.mem_univ z⟩
      have hcard_er : (Finset.univ.erase w).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard]
      have heq : N = Finset.univ.erase w :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hmem : u ∈ N := by
        rw [heq]; exact Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩
      exact (Finset.mem_filter.1 hmem).2
    intro u v huv
    by_cases hu : u ≠ x ∧ u ≠ y
    · exact hfull u (hdeg u hu.1 hu.2) v huv.symm
    · by_cases hv : v ≠ x ∧ v ≠ y
      · exact (hfull v (hdeg v hv.1 hv.2) u huv).symm
      · push Not at hu hv
        by_cases hux : u = x
        · have hvy : v = y := by
            by_contra hne
            have hvx : v = x := by
              by_contra h1
              exact hne (hv h1)
            exact huv (hux.trans hvx.symm)
          rw [hux, hvy]
          exact hxy
        · have huy : u = y := hu hux
          have hvx : v = x := by
            by_contra hne
            exact huv (huy.trans (hv hne).symm)
          rw [huy, hvx]
          exact hxy.symm
  let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => {e i}, ?_, ?_, ?_⟩
  · intro i
    exact ⟨Set.singleton_nonempty (e i), connected_induce_singleton G (e i)⟩
  · intro i j hij
    exact Set.disjoint_singleton.2 (fun h => hij (e.injective h))
  · intro i j hij
    exact ⟨e i, rfl, e j, rfl, hall_adj (e i) (e j) (fun h => hij (e.injective h))⟩

private lemma deg_ge_three_of_no_2cut {V : Type} [Fintype V] (hcard : 5 ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hno1 : ∀ c : V, (G.induce ({c}ᶜ : Set V)).Connected)
    (hno2 : ∀ a b : V, a ≠ b → (G.induce ({a, b}ᶜ : Set V)).Connected) :
    ∀ v : V, 3 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card := by
  intro v
  by_contra hlt
  let N : Finset V := Finset.univ.filter (fun u => G.Adj v u)
  have hNle : N.card ≤ 2 := by
    have : N.card < 3 := Nat.lt_of_not_ge hlt
    omega
  have hv_not_N : v ∉ N := fun h => G.ne_of_adj (Finset.mem_filter.1 h).2 rfl
  classical
  have hNpos : 0 < N.card := by
    by_contra h0
    have hemp : N = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v := by
      have : 1 < Fintype.card V := by omega
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card this
      by_cases hav : a = v
      · exact ⟨b, hav ▸ hab.symm⟩
      · exact ⟨a, hav⟩
    have hr := hconn v w
    obtain ⟨x, hx, y, hy, hxy⟩ := hr.elim fun p =>
      exists_adj_of_walk_exit (C := {v}) p rfl (by simp [hw])
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have : y ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ y, hxy⟩
    rw [hemp] at this
    exact Finset.notMem_empty y this
  have hN12 : N.card = 1 ∨ N.card = 2 := by omega
  rcases hN12 with h1 | h2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    have hva : v ≠ a := fun h => hv_not_N (by rw [ha, h]; exact Finset.mem_singleton_self a)
    have hrem : ((Finset.univ.erase v).erase a).Nonempty := by
      rw [← Finset.card_pos]
      have h1' : (Finset.univ.erase v).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have h2' : ((Finset.univ.erase v).erase a).card = Fintype.card V - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hva.symm, Finset.mem_univ a⟩), h1']
        omega
      omega
    obtain ⟨w, hw⟩ := hrem
    have hwa : w ≠ a := (Finset.mem_erase.1 hw).1
    have hwv : w ≠ v := (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1
    have hr := hno1 a ⟨v, hva⟩ ⟨w, hwa⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hr.elim fun p =>
      exists_adj_of_walk_exit (C := {⟨v, hva⟩}) p rfl (by intro h; exact hwv (congrArg Subtype.val h))
    rw [Set.mem_singleton_iff] at hx
    have hxv : x.1 = v := congrArg Subtype.val hx
    have hyN : y.1 ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ y.1, hxv ▸ hxy⟩
    rw [ha, Finset.mem_singleton] at hyN
    exact y.2 hyN
  · obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.1 h2
    have hva : v ≠ a := fun h => hv_not_N (by rw [hNab, h]; simp)
    have hvb : v ≠ b := fun h => hv_not_N (by rw [hNab, h]; simp)
    have hrem : (((Finset.univ.erase v).erase a).erase b).Nonempty := by
      rw [← Finset.card_pos]
      have h1' : (Finset.univ.erase v).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have h2' : ((Finset.univ.erase v).erase a).card = Fintype.card V - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hva.symm, Finset.mem_univ a⟩), h1']
        omega
      have h3' : (((Finset.univ.erase v).erase a).erase b).card = Fintype.card V - 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_erase.2 ⟨hvb.symm, Finset.mem_univ b⟩⟩), h2']
        omega
      omega
    obtain ⟨w, hw⟩ := hrem
    have hwb : w ≠ b := (Finset.mem_erase.1 hw).1
    have hwa : w ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1
    have hwv : w ≠ v := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).2).1
    have hv_in : v ∈ ({a, b}ᶜ : Set V) := by simp [hva, hvb]
    have hw_in : w ∈ ({a, b}ᶜ : Set V) := by simp [hwa, hwb]
    have hr := hno2 a b hab ⟨v, hv_in⟩ ⟨w, hw_in⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hr.elim fun p =>
      exists_adj_of_walk_exit (C := {⟨v, hv_in⟩}) p rfl (by intro h; exact hwv (congrArg Subtype.val h))
    rw [Set.mem_singleton_iff] at hx
    have hxv : x.1 = v := congrArg Subtype.val hx
    have hyN : y.1 ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ y.1, hxv ▸ hxy⟩
    rw [hNab, Finset.mem_insert, Finset.mem_singleton] at hyN
    have hyab : y.1 ≠ a ∧ y.1 ≠ b := by
      have := y.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
      exact this
    rcases hyN with hya | hyb
    · exact hyab.1 hya
    · exact hyab.2 hyb

private lemma strong_dirac :
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = n → 4 ≤ n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V),
        G.Adj x y →
        (∀ v : V, v ≠ x → v ≠ y → 3 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) →
        OMA.S_arxiv_1809_05975.HasCompleteMinor G 4 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ hcard hn4 G _ x y hxy hdeg
    by_cases hn4eq : n = 4
    · exact k4_of_card_four (by omega) G x y hxy hdeg
    have hn5 : 5 ≤ n := by omega
    by_cases hconn : G.Connected
    · by_cases hno1 : ∀ c : V, (G.induce ({c}ᶜ : Set V)).Connected
      · by_cases hno2 : ∀ a b : V, a ≠ b → (G.induce ({a, b}ᶜ : Set V)).Connected
        · -- Case 4: G is 3-connected
          have hall3 : ∀ v : V, 3 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card :=
            deg_ge_three_of_no_2cut (by omega) G hconn hno1 hno2
          classical
          by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
          · -- Subcase 4a: G has a triangle a, b, c
            obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
            have hab_ne : a ≠ b := G.ne_of_adj hab
            have hbc_ne : b ≠ c := G.ne_of_adj hbc
            have hca_ne : c ≠ a := G.ne_of_adj hca
            let U : Set V := {a, b, c}ᶜ
            have hUne : U.Nonempty := by
              have hfin : (Finset.univ \ ({a, b, c} : Finset V)).Nonempty := by
                rw [← Finset.card_pos]
                have h1 : ({a, b, c} : Finset V).card ≤ 3 := by
                  calc ({a, b, c} : Finset V).card ≤ ({b, c} : Finset V).card + 1 := Finset.card_insert_le _ _
                    _ ≤ ({c} : Finset V).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
                    _ = 3 := by simp
                have h2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) ({a, b, c} : Finset V)
                have h3 : (Finset.univ ∩ ({a, b, c} : Finset V)).card ≤ 3 := by
                  simpa using h1
                rw [Finset.card_univ] at h2
                omega
              obtain ⟨w, hw⟩ := hfin
              rw [Finset.mem_sdiff] at hw
              exact ⟨w, by simpa [U] using hw.2⟩
            obtain ⟨w, hw⟩ := hUne
            let C : Set V := comp G U w hw
            have hCsub : C ⊆ U := comp_subset hw
            have hCne : C.Nonempty := ⟨w, mem_comp_self hw⟩
            have hCconn : (G.induce C).Connected := comp_connected hw
            have hC_adj : ∀ p q r : V, p ≠ q → q ≠ r → r ≠ p →
                ({p, q, r} : Set V) = {a, b, c} → ∃ u ∈ C, G.Adj u p := by
              intro p q r hpq hqr hrp hset
              have hUeq : U = {p, q, r}ᶜ := by simp only [U, hset]
              have hp_in : p ∈ ({q, r}ᶜ : Set V) := by simp [hpq, hrp.symm]
              have hw_in : w ∈ ({q, r}ᶜ : Set V) := by
                have hw' : w ∈ ({p, q, r}ᶜ : Set V) := hUeq ▸ hw
                simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw' ⊢
                exact ⟨hw'.2.1, hw'.2.2⟩
              let C' : Set ↥({q, r}ᶜ : Set V) := {z | z.1 ∈ C}
              have hp_not_C' : (⟨p, hp_in⟩ : ↥({q, r}ᶜ : Set V)) ∉ C' := by
                intro hpC
                have hpU : p ∈ ({p, q, r}ᶜ : Set V) := hUeq ▸ hCsub hpC
                simp at hpU
              have hr := hno2 q r hqr ⟨w, hw_in⟩ ⟨p, hp_in⟩
              obtain ⟨u, hu, z, hz, huz⟩ := hr.elim fun path =>
                exists_adj_of_walk_exit (C := C') path (mem_comp_self hw) hp_not_C'
              have huzG : G.Adj u.1 z.1 := huz
              have hzp : z.1 = p := by
                by_contra hne
                have hzU : z.1 ∈ U := by
                  rw [hUeq]
                  have hzqr := z.2
                  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzqr ⊢
                  exact ⟨hne, hzqr.1, hzqr.2⟩
                exact hz (comp_closed hu hzU huzG)
              exact ⟨u.1, hu, hzp ▸ huzG⟩
            obtain ⟨ua, hua, hu_a⟩ := hC_adj a b c hab_ne hbc_ne hca_ne rfl
            obtain ⟨ub, hub, hu_b⟩ := hC_adj b c a hbc_ne hca_ne hab_ne (by ext z; simp [or_comm, or_left_comm])
            obtain ⟨uc, huc, hu_c⟩ := hC_adj c a b hca_ne hab_ne hbc_ne (by ext z; simp [or_comm, or_left_comm])
            have ha_not_C : a ∉ C := fun h => (hCsub h) (by simp)
            have hb_not_C : b ∉ C := fun h => (hCsub h) (by simp)
            have hc_not_C : c ∉ C := fun h => (hCsub h) (by simp)
            let B : Fin 4 → Set V := fun i =>
              match i with
              | ⟨0, _⟩ => {a}
              | ⟨1, _⟩ => {b}
              | ⟨2, _⟩ => {c}
              | ⟨3, _⟩ => C
            refine ⟨B, ?_, ?_, ?_⟩
            · intro i
              fin_cases i
              · exact ⟨Set.singleton_nonempty a, connected_induce_singleton G a⟩
              · exact ⟨Set.singleton_nonempty b, connected_induce_singleton G b⟩
              · exact ⟨Set.singleton_nonempty c, connected_induce_singleton G c⟩
              · exact ⟨hCne, hCconn⟩
            · intro i j hij
              fin_cases i <;> fin_cases j
              · exact absurd rfl hij
              · exact Set.disjoint_singleton.2 hab_ne
              · exact Set.disjoint_singleton.2 hca_ne.symm
              · exact Set.disjoint_singleton_left.2 ha_not_C
              · exact Set.disjoint_singleton.2 hab_ne.symm
              · exact absurd rfl hij
              · exact Set.disjoint_singleton.2 hbc_ne
              · exact Set.disjoint_singleton_left.2 hb_not_C
              · exact Set.disjoint_singleton.2 hca_ne
              · exact Set.disjoint_singleton.2 hbc_ne.symm
              · exact absurd rfl hij
              · exact Set.disjoint_singleton_left.2 hc_not_C
              · exact Set.disjoint_singleton_right.2 ha_not_C
              · exact Set.disjoint_singleton_right.2 hb_not_C
              · exact Set.disjoint_singleton_right.2 hc_not_C
              · exact absurd rfl hij
            · intro i j hij
              fin_cases i <;> fin_cases j
              · exact absurd rfl hij
              · exact ⟨a, rfl, b, rfl, hab⟩
              · exact ⟨a, rfl, c, rfl, hca.symm⟩
              · exact ⟨a, rfl, ua, hua, hu_a.symm⟩
              · exact ⟨b, rfl, a, rfl, hab.symm⟩
              · exact absurd rfl hij
              · exact ⟨b, rfl, c, rfl, hbc⟩
              · exact ⟨b, rfl, ub, hub, hu_b.symm⟩
              · exact ⟨c, rfl, a, rfl, hca⟩
              · exact ⟨c, rfl, b, rfl, hbc.symm⟩
              · exact absurd rfl hij
              · exact ⟨c, rfl, uc, huc, hu_c.symm⟩
              · exact ⟨ua, hua, a, rfl, hu_a⟩
              · exact ⟨ub, hub, b, rfl, hu_b⟩
              · exact ⟨uc, huc, c, rfl, hu_c⟩
              · exact absurd rfl hij
          · -- Subcase 4b: G is triangle-free; contract edge x ~ y
            push Not at htri
            let V' := {v : V // v ≠ y}
            let x' : V' := ⟨x, G.ne_of_adj hxy⟩
            let G' : SimpleGraph V' :=
              { Adj := fun u v => u ≠ v ∧
                  (G.Adj u.1 v.1 ∨ (u.1 = x ∧ G.Adj y v.1) ∨ (v.1 = x ∧ G.Adj u.1 y))
                symm := ⟨by
                  intro u v ⟨hne, h⟩
                  refine ⟨hne.symm, ?_⟩
                  rcases h with h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩
                  · exact Or.inl h1.symm
                  · exact Or.inr (Or.inr ⟨h2, h3.symm⟩)
                  · exact Or.inr (Or.inl ⟨h2, h3.symm⟩)⟩
                loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩ }
            have hV'card : Fintype.card V' = n - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
            have hV'lt : Fintype.card V' < n := by omega
            have hV'ge4 : 4 ≤ Fintype.card V' := by omega
            obtain ⟨z, hz_adj, hzy⟩ : ∃ z : V, G.Adj x z ∧ z ≠ y := by
              let Nx : Finset V := Finset.univ.filter (fun u => G.Adj x u)
              have hcardx : 3 ≤ Nx.card := by
                convert hall3 x using 1
              have hne : (Nx.erase y).Nonempty := by
                rw [← Finset.card_pos]
                have h1 : Nx.card - 1 ≤ (Nx.erase y).card := Finset.pred_card_le_card_erase
                omega
              obtain ⟨z, hz⟩ := hne
              rw [Finset.mem_erase] at hz
              exact ⟨z, (Finset.mem_filter.1 hz.2).2, hz.1⟩
            let z' : V' := ⟨z, hzy⟩
            have hx'z' : G'.Adj x' z' :=
              ⟨fun h => G.ne_of_adj hz_adj (congrArg Subtype.val h), Or.inl hz_adj⟩
            have hdeg' : ∀ u : V', u ≠ x' → u ≠ z' →
                3 ≤ (Finset.univ.filter (fun v : V' => G'.Adj u v)).card := by
              intro u hux _
              have hux1 : u.1 ≠ x := fun h => hux (Subtype.ext h)
              let N : Finset V := Finset.univ.filter (fun v => G.Adj u.1 v)
              let f : {v // v ∈ N} → V' := fun ⟨v, _⟩ =>
                if hv : v = y then x' else ⟨v, hv⟩
              have hfinj : Function.Injective f := by
                rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
                have hua : G.Adj u.1 a := (Finset.mem_filter.1 ha).2
                have hub : G.Adj u.1 b := (Finset.mem_filter.1 hb).2
                by_cases hay : a = y
                · by_cases hby : b = y
                  · exact Subtype.ext (hay.trans hby.symm)
                  · simp only [f, hay, hby, ↓reduceDIte] at heq
                    have hbx : b = x := (congrArg Subtype.val heq).symm
                    exact absurd (hbx ▸ hub.symm) (htri u.1 y x (hay ▸ hua) hxy.symm)
                · by_cases hby : b = y
                  · simp only [f, hay, hby, ↓reduceDIte] at heq
                    have hax : a = x := congrArg Subtype.val heq
                    exact absurd (hax ▸ hua.symm) (htri u.1 y x (hby ▸ hub) hxy.symm)
                  · simp only [f, hay, hby, ↓reduceDIte] at heq
                    exact Subtype.ext (congrArg (Subtype.val : V' → V) heq)
              have hsub : N.attach.image f ⊆ Finset.univ.filter (fun v : V' => G'.Adj u v) := by
                intro v hv
                obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.1 hv
                have huw : G.Adj u.1 w := (Finset.mem_filter.1 hw).2
                refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                by_cases hwy : w = y
                · simp only [f, hwy, ↓reduceDIte]
                  exact ⟨hux, Or.inr (Or.inr ⟨rfl, hwy ▸ huw⟩)⟩
                · simp only [f, hwy, ↓reduceDIte]
                  exact ⟨fun h => G.ne_of_adj huw (congrArg Subtype.val h), Or.inl huw⟩
              have h1 : 3 ≤ N.card := by
                convert hall3 u.1 using 1
              have h2 : N.card = (N.attach.image f).card := by
                rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach]
              have h3 := Finset.card_le_card hsub
              omega
            have hminor' := ih (Fintype.card V') hV'lt V' rfl hV'ge4 G' x' z' hx'z' hdeg'
            exact lift_contract_edge hxy G' (fun u v h => h.2) hminor'
        · -- Case 3: G is 2-connected and has a 2-cut {a, b}
          push Not at hno2
          obtain ⟨a, b, hab, hdisc⟩ := hno2
          classical
          let U : Set V := {a, b}ᶜ
          have hUne : U.Nonempty := by
            have hfin : (Finset.univ \ ({a, b} : Finset V)).Nonempty := by
              rw [← Finset.card_pos]
              have h1 : ({a, b} : Finset V).card ≤ 2 := by
                calc ({a, b} : Finset V).card ≤ ({b} : Finset V).card + 1 := Finset.card_insert_le _ _
                  _ = 2 := by simp
              have h2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) ({a, b} : Finset V)
              have h3 : (Finset.univ ∩ ({a, b} : Finset V)).card ≤ 2 := by simpa using h1
              rw [Finset.card_univ] at h2
              omega
            obtain ⟨w, hw⟩ := hfin
            rw [Finset.mem_sdiff] at hw
            exact ⟨w, by simpa [U] using hw.2⟩
          obtain ⟨u0, hu0, v0, hv0, huv0⟩ : ∃ u0, ∃ hu0 : u0 ∈ U, ∃ v0, ∃ hv0 : v0 ∈ U,
              ¬ (G.induce U).Reachable ⟨u0, hu0⟩ ⟨v0, hv0⟩ := by
            by_contra hall
            push Not at hall
            obtain ⟨w0, hw0⟩ := hUne
            exact hdisc (mk_connected ⟨w0, hw0⟩ (fun u v => hall u.1 u.2 v.1 v.2))
          obtain ⟨w, hw, p, hp, hwp_nr, hx_not_C, hy_not_C⟩ :
              ∃ w, ∃ hw : w ∈ U, ∃ p, ∃ hp : p ∈ U,
                ¬ (G.induce U).Reachable ⟨w, hw⟩ ⟨p, hp⟩ ∧
                x ∉ comp G U w hw ∧ y ∉ comp G U w hw := by
            by_cases hxU : x ∈ U
            · by_cases hru : (G.induce U).Reachable ⟨x, hxU⟩ ⟨u0, hu0⟩
              · refine ⟨v0, hv0, x, hxU, ?_, ?_, ?_⟩
                · intro h; exact huv0 (hru.symm.trans h.symm)
                · intro hxC; exact huv0 (hru.symm.trans hxC.2.symm)
                · intro hyC
                  have hxyr : (G.induce U).Reachable ⟨x, hxU⟩ ⟨y, hyC.1⟩ :=
                    SimpleGraph.Adj.reachable hxy
                  exact huv0 (hru.symm.trans (hxyr.trans hyC.2.symm))
              · refine ⟨u0, hu0, x, hxU, ?_, ?_, ?_⟩
                · intro h; exact hru h.symm
                · intro hxC; exact hru hxC.2.symm
                · intro hyC
                  have hxyr : (G.induce U).Reachable ⟨x, hxU⟩ ⟨y, hyC.1⟩ :=
                    SimpleGraph.Adj.reachable hxy
                  exact hru (hxyr.trans hyC.2.symm)
            · by_cases hyU : y ∈ U
              · by_cases hru : (G.induce U).Reachable ⟨y, hyU⟩ ⟨u0, hu0⟩
                · refine ⟨v0, hv0, y, hyU, ?_, ?_, ?_⟩
                  · intro h; exact huv0 (hru.symm.trans h.symm)
                  · intro hxC; exact hxU (comp_subset hv0 hxC)
                  · intro hyC; exact huv0 (hru.symm.trans hyC.2.symm)
                · refine ⟨u0, hu0, y, hyU, ?_, ?_, ?_⟩
                  · intro h; exact hru h.symm
                  · intro hxC; exact hxU (comp_subset hu0 hxC)
                  · intro hyC; exact hru hyC.2.symm
              · exact ⟨u0, hu0, v0, hv0, huv0,
                  fun h => hxU (comp_subset hu0 h), fun h => hyU (comp_subset hu0 h)⟩
          let C : Set V := comp G U w hw
          let D : Set V := comp G U p hp
          let S : Set V := C ∪ {a, b}
          have hdisjCD : Disjoint C D := by
            rw [Set.disjoint_left]
            intro z hzC hzD
            exact hwp_nr (hzC.2.trans hzD.2.symm)
          have hdisjSD : Disjoint S D := by
            refine hdisjCD.union_left ?_
            rw [Set.disjoint_left]
            intro z hz hzD
            have hzU := comp_subset hp hzD
            exact hzU hz
          have haS : a ∈ S := Or.inr (Or.inl rfl)
          have hbS : b ∈ S := Or.inr (Or.inr rfl)
          have hSlt : Fintype.card ↥S < n := by
            rw [← hcard]
            exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
              (by rintro ⟨⟨z, hz⟩, rfl⟩; exact Set.disjoint_left.1 hdisjSD hz (mem_comp_self hp))
          let H : SimpleGraph ↥S :=
            { Adj := fun u v => G.Adj u.1 v.1 ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a)
              symm := ⟨by
                intro u v h
                rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl h1.symm
                · exact Or.inr (Or.inr ⟨h2, h1⟩)
                · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
              loopless := ⟨by
                intro u h
                rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact G.ne_of_adj h1 rfl
                · exact hab (h1.symm.trans h2)
                · exact hab (h2.symm.trans h1)⟩ }
          have hHdeg : ∀ u : ↥S, u ≠ ⟨a, haS⟩ → u ≠ ⟨b, hbS⟩ →
              3 ≤ (Finset.univ.filter (fun v : ↥S => H.Adj u v)).card := by
            intro u hua hub
            have huC : u.1 ∈ C := by
              rcases u.2 with hC | (h1 | h2)
              · exact hC
              · exact absurd (Subtype.ext h1) hua
              · exact absurd (Subtype.ext (Set.mem_singleton_iff.1 h2)) hub
            have hux : u.1 ≠ x := fun h => hx_not_C (h ▸ huC)
            have huy : u.1 ≠ y := fun h => hy_not_C (h ▸ huC)
            have hclosed : ∀ v, G.Adj u.1 v → v ∈ S := by
              intro v huv
              by_cases hvab : v = a ∨ v = b
              · exact Or.inr hvab
              · push Not at hvab
                have hvU : v ∈ U := by simp [U, hvab.1, hvab.2]
                exact Or.inl (comp_closed huC hvU huv)
            have h1 := hdeg u.1 hux huy
            have h2 := deg_induce_ge G (S := S) (u := u) hclosed
            have hsub : Finset.univ.filter (fun v : ↥S => (G.induce S).Adj u v) ⊆
                Finset.univ.filter (fun v : ↥S => H.Adj u v) := by
              intro v hv
              exact Finset.mem_filter.2 ⟨Finset.mem_univ v, Or.inl (Finset.mem_filter.1 hv).2⟩
            have h3 := Finset.card_le_card hsub
            have h2' : (Finset.univ.filter (fun v => G.Adj u.1 v)).card ≤
                (Finset.univ.filter (fun v : ↥S => (G.induce S).Adj u v)).card := by
              convert h2 using 1
            omega
          have hSge4 : 4 ≤ Fintype.card ↥S := by
            have hwS : w ∈ S := Or.inl (mem_comp_self hw)
            have hwa : (⟨w, hwS⟩ : ↥S) ≠ ⟨a, haS⟩ := fun h => by
              have : w = a := congrArg Subtype.val h
              exact hw (by simp [this])
            have hwb : (⟨w, hwS⟩ : ↥S) ≠ ⟨b, hbS⟩ := fun h => by
              have : w = b := congrArg Subtype.val h
              exact hw (by simp [this])
            exact card_ge_four_of_deg H ⟨w, hwS⟩ (hHdeg ⟨w, hwS⟩ hwa hwb)
          have hHab : H.Adj ⟨a, haS⟩ ⟨b, hbS⟩ := Or.inr (Or.inl ⟨rfl, rfl⟩)
          have hHminor := ih (Fintype.card ↥S) hSlt ↥S rfl hSge4 H ⟨a, haS⟩ ⟨b, hbS⟩ hHab hHdeg
          have hD_adj : ∀ q r : V, q ≠ r → ({q, r} : Set V) = {a, b} → ∃ d ∈ D, G.Adj q d := by
            intro q r hqr hset
            have hUeq : U = {q, r}ᶜ := by simp only [U, hset]
            have hp_r : p ≠ r := by
              have hp' : p ∈ ({q, r}ᶜ : Set V) := hUeq ▸ hp
              simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp'
              exact hp'.2
            let D' : Set ↥({r}ᶜ : Set V) := {z | z.1 ∈ D}
            have hq_not_D' : (⟨q, hqr⟩ : ↥({r}ᶜ : Set V)) ∉ D' := by
              intro hqD
              have hqU : q ∈ ({q, r}ᶜ : Set V) := hUeq ▸ comp_subset hp hqD
              simp at hqU
            have hr := hno1 r ⟨p, hp_r⟩ ⟨q, hqr⟩
            obtain ⟨d, hd, z, hz, hdz⟩ := hr.elim fun path =>
              exists_adj_of_walk_exit (C := D') path (mem_comp_self hp) hq_not_D'
            have hdzG : G.Adj d.1 z.1 := hdz
            have hzq : z.1 = q := by
              by_contra hne
              have hzU : z.1 ∈ U := by
                rw [hUeq]
                have hzr : z.1 ≠ r := z.2
                simp [hne, hzr]
              exact hz (comp_closed hd hzU hdzG)
            exact ⟨d.1, hd, (hzq ▸ hdzG).symm⟩
          obtain ⟨da, hda, hada⟩ := hD_adj a b hab rfl
          obtain ⟨db, hdb, hbdb⟩ := hD_adj b a hab.symm (Set.pair_comm b a)
          exact lift_add_edge hdisjSD (comp_connected hp) hda hdb hada hbdb H
            (fun _ _ h => h) hHminor
      · -- Case 2: G is connected and has a cut-vertex c
        push Not at hno1
        obtain ⟨c, hdisc⟩ := hno1
        classical
        let U : Set V := {c}ᶜ
        have hUne : U.Nonempty := by
          by_cases hxc : x = c
          · exact ⟨y, fun h => G.ne_of_adj hxy (hxc.trans h.symm)⟩
          · exact ⟨x, hxc⟩
        obtain ⟨u0, hu0, v0, hv0, huv0⟩ : ∃ u0, ∃ hu0 : u0 ∈ U, ∃ v0, ∃ hv0 : v0 ∈ U,
            ¬ (G.induce U).Reachable ⟨u0, hu0⟩ ⟨v0, hv0⟩ := by
          by_contra hall
          push Not at hall
          obtain ⟨w0, hw0⟩ := hUne
          exact hdisc (mk_connected ⟨w0, hw0⟩ (fun u v => hall u.1 u.2 v.1 v.2))
        obtain ⟨w, hw, p, hp, hwp_nr, hx_not_C, hy_not_C⟩ :
            ∃ w, ∃ hw : w ∈ U, ∃ p, ∃ hp : p ∈ U,
              ¬ (G.induce U).Reachable ⟨w, hw⟩ ⟨p, hp⟩ ∧
              x ∉ comp G U w hw ∧ y ∉ comp G U w hw := by
          by_cases hxU : x ∈ U
          · by_cases hru : (G.induce U).Reachable ⟨x, hxU⟩ ⟨u0, hu0⟩
            · refine ⟨v0, hv0, x, hxU, ?_, ?_, ?_⟩
              · intro h; exact huv0 (hru.symm.trans h.symm)
              · intro hxC; exact huv0 (hru.symm.trans hxC.2.symm)
              · intro hyC
                have hxyr : (G.induce U).Reachable ⟨x, hxU⟩ ⟨y, hyC.1⟩ :=
                  SimpleGraph.Adj.reachable hxy
                exact huv0 (hru.symm.trans (hxyr.trans hyC.2.symm))
            · refine ⟨u0, hu0, x, hxU, ?_, ?_, ?_⟩
              · intro h; exact hru h.symm
              · intro hxC; exact hru hxC.2.symm
              · intro hyC
                have hxyr : (G.induce U).Reachable ⟨x, hxU⟩ ⟨y, hyC.1⟩ :=
                  SimpleGraph.Adj.reachable hxy
                exact hru (hxyr.trans hyC.2.symm)
          · have hyU : y ∈ U := fun hyc => by
              have hxc : x = c := by simpa [U] using hxU
              have hyc' : y = c := hyc
              exact G.ne_of_adj hxy (hxc.trans hyc'.symm)
            by_cases hru : (G.induce U).Reachable ⟨y, hyU⟩ ⟨u0, hu0⟩
            · refine ⟨v0, hv0, y, hyU, ?_, ?_, ?_⟩
              · intro h; exact huv0 (hru.symm.trans h.symm)
              · intro hxC; exact hxU (comp_subset hv0 hxC)
              · intro hyC; exact huv0 (hru.symm.trans hyC.2.symm)
            · refine ⟨u0, hu0, y, hyU, ?_, ?_, ?_⟩
              · intro h; exact hru h.symm
              · intro hxC; exact hxU (comp_subset hu0 hxC)
              · intro hyC; exact hru hyC.2.symm
        let C : Set V := comp G U w hw
        let S : Set V := C ∪ {c}
        have hcS : c ∈ S := Or.inr rfl
        have hp_not_S : p ∉ S := by
          rintro (hpC | rfl)
          · exact hwp_nr hpC.2
          · exact hp rfl
        have hSlt : Fintype.card ↥S < n := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hp_not_S hz)
        have hc_not_C : c ∉ C := fun h => comp_subset hw h rfl
        obtain ⟨w', hw', z, hz, hw'z⟩ := (hconn w c).elim fun path =>
          exists_adj_of_walk_exit (C := C) path (mem_comp_self hw) hc_not_C
        have hzc : z = c := by
          by_contra hne
          exact hz (comp_closed hw' hne hw'z)
        have hcw' : (G.induce S).Adj ⟨c, hcS⟩ ⟨w', Or.inl hw'⟩ := (hzc ▸ hw'z).symm
        have hSdeg : ∀ u : ↥S, u ≠ ⟨c, hcS⟩ → u ≠ ⟨w', Or.inl hw'⟩ →
            3 ≤ (Finset.univ.filter (fun v : ↥S => (G.induce S).Adj u v)).card := by
          intro u huc _
          have huC : u.1 ∈ C := by
            rcases u.2 with hC | h1
            · exact hC
            · exact absurd (Subtype.ext (Set.mem_singleton_iff.1 h1)) huc
          have hux : u.1 ≠ x := fun h => hx_not_C (h ▸ huC)
          have huy : u.1 ≠ y := fun h => hy_not_C (h ▸ huC)
          have hclosed : ∀ v, G.Adj u.1 v → v ∈ S := by
            intro v huv
            by_cases hvc : v = c
            · exact Or.inr hvc
            · exact Or.inl (comp_closed huC hvc huv)
          exact le_trans (hdeg u.1 hux huy) (deg_induce_ge G (S := S) (u := u) hclosed)
        have hSge4 : 4 ≤ Fintype.card ↥S := by
          have hw'x : w' ≠ x := fun h => hx_not_C (h ▸ hw')
          have hw'y : w' ≠ y := fun h => hy_not_C (h ▸ hw')
          have hclosed : ∀ v, G.Adj w' v → v ∈ S := by
            intro v huv
            by_cases hvc : v = c
            · exact Or.inr hvc
            · exact Or.inl (comp_closed hw' hvc huv)
          exact card_ge_four_of_deg (G.induce S) ⟨w', Or.inl hw'⟩
            (le_trans (hdeg w' hw'x hw'y) (deg_induce_ge G (S := S) (u := ⟨w', Or.inl hw'⟩) hclosed))
        exact hasCompleteMinor_of_induce
          (ih (Fintype.card ↥S) hSlt ↥S rfl hSge4 (G.induce S) ⟨c, hcS⟩ ⟨w', Or.inl hw'⟩ hcw' hSdeg)
    · -- Case 1: G is disconnected
      classical
      obtain ⟨w, hw_nr⟩ : ∃ w : V, ¬ G.Reachable x w := by
        by_contra hall
        push Not at hall
        exact hconn (mk_connected x (fun u v => (hall u).symm.trans (hall v)))
      let C : Set V := {u | G.Reachable w u}
      have hwC : w ∈ C := SimpleGraph.Reachable.refl w
      have hx_not_C : x ∉ C := fun hxC => hw_nr hxC.symm
      have hy_not_C : y ∉ C := fun hyC => hw_nr (hxy.reachable.trans hyC.symm)
      have hClt : Fintype.card ↥C < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hx_not_C hz)
      have hCdeg : ∀ u : ↥C,
          3 ≤ (Finset.univ.filter (fun v : ↥C => (G.induce C).Adj u v)).card := by
        intro u
        have hux : u.1 ≠ x := fun h => hx_not_C (h ▸ u.2)
        have huy : u.1 ≠ y := fun h => hy_not_C (h ▸ u.2)
        have hclosed : ∀ v, G.Adj u.1 v → v ∈ C := fun v huv => u.2.trans huv.reachable
        exact le_trans (hdeg u.1 hux huy) (deg_induce_ge G (S := C) (u := u) hclosed)
      have hCge4 : 4 ≤ Fintype.card ↥C := card_ge_four_of_deg (G.induce C) ⟨w, hwC⟩ (hCdeg ⟨w, hwC⟩)
      have hCpos : 0 < (Finset.univ.filter (fun v : ↥C => (G.induce C).Adj ⟨w, hwC⟩ v)).card := by
        have := hCdeg ⟨w, hwC⟩; omega
      obtain ⟨w', hw'⟩ := Finset.card_pos.1 hCpos
      have hww' : (G.induce C).Adj ⟨w, hwC⟩ w' := (Finset.mem_filter.1 hw').2
      exact hasCompleteMinor_of_induce
        (ih (Fintype.card ↥C) hClt ↥C rfl hCge4 (G.induce C) ⟨w, hwC⟩ w' hww' (fun u _ _ => hCdeg u))

private def quotientGraph {V W : Type} (G : SimpleGraph V) (q : V → W) : SimpleGraph W where
  Adj x y := x ≠ y ∧ ∃ u v : V, q u = x ∧ q v = y ∧ G.Adj u v
  symm := by
    constructor
    rintro x y ⟨hne, u, v, hu, hv, hadj⟩
    exact ⟨hne.symm, v, u, hv, hu, hadj.symm⟩
  loopless := by
    constructor
    rintro x ⟨hne, _⟩
    exact hne rfl

private lemma connected_preimage {V W : Type} {G : SimpleGraph V} {q : V → W}
    (hf : ∀ w : W, (G.induce (q ⁻¹' ({w} : Set W))).Connected)
    (s : Set W) (hc : ((quotientGraph G q).induce s).Connected) :
    (G.induce (q ⁻¹' s)).Connected := by
  have hsurj : Function.Surjective q := by
    intro w
    obtain ⟨x⟩ := (hf w).nonempty
    exact ⟨x.1, x.2⟩
  obtain ⟨r, hr⟩ := hsurj.hasRightInverse
  let lift : s → q ⁻¹' s := fun w => ⟨r w.1, by change q (r w.1) ∈ s; rw [hr w.1]; exact w.2⟩
  have sameFiber (x y : q ⁻¹' s) (hxy : q x.1 = q y.1) :
      (G.induce (q ⁻¹' s)).Reachable x y := by
    have hs : q ⁻¹' ({q x.1} : Set W) ⊆ q ⁻¹' s := by
      intro u hu
      change q u = q x.1 at hu
      change q u ∈ s
      rw [hu]
      exact x.2
    exact ((hf (q x.1)) ⟨x.1, rfl⟩ ⟨y.1, hxy.symm⟩).map (G.induceHomOfLE hs).toHom
  have liftStep {x y : s} (hxy : ((quotientGraph G q).induce s).Adj x y) :
      (G.induce (q ⁻¹' s)).Reachable (lift x) (lift y) := by
    obtain ⟨_, u, v, hu, hv, huv⟩ := hxy
    let u' : q ⁻¹' s := ⟨u, by change q u ∈ s; rw [hu]; exact x.2⟩
    let v' : q ⁻¹' s := ⟨v, by change q v ∈ s; rw [hv]; exact y.2⟩
    have hedge : (G.induce (q ⁻¹' s)).Adj u' v' := huv
    exact (sameFiber (lift x) u' ((hr x.1).trans hu.symm)).trans
      (hedge.reachable.trans (sameFiber v' (lift y) (hv.trans (hr y.1).symm)))
  have liftPath {x y : s} (hxy : ((quotientGraph G q).induce s).Reachable x y) :
      (G.induce (q ⁻¹' s)).Reachable (lift x) (lift y) := by
    have h := (reachable_iff_reflTransGen _ _).1 hxy
    clear hxy
    induction h with
    | refl => exact Reachable.rfl
    | tail _ he ih => exact ih.trans (liftStep he)
  obtain ⟨w₀⟩ := hc.nonempty
  haveI : Nonempty (q ⁻¹' s : Set V) := ⟨lift w₀⟩
  refine ⟨fun x y => ?_⟩
  let x' : s := ⟨q x.1, x.2⟩
  let y' : s := ⟨q y.1, y.2⟩
  exact (sameFiber x (lift x') (hr x'.1).symm).trans
    ((liftPath (hc x' y')).trans (sameFiber (lift y') y (hr y'.1)))

private def contractMap {V : Type} [DecidableEq V] (a b : V) (hab : a ≠ b) :
    V → {x : V // x ≠ b} :=
  fun x => if hx : x = b then ⟨a, hab⟩ else ⟨x, hx⟩

private theorem contract_collision {V : Type} [DecidableEq V] {a b x y : V}
    {hab : a ≠ b} (h : contractMap a b hab x = contractMap a b hab y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hval := congrArg Subtype.val h
  by_cases hx : x = b <;> by_cases hy : y = b <;>
    simp [contractMap, hx, hy] at hval <;> aesop

private theorem contract_connected {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) (w : {x : V // x ≠ b}) :
    (G.induce (contractMap a b hab.ne ⁻¹' ({w} : Set {x : V // x ≠ b}))).Connected := by
  let q := contractMap a b hab.ne
  let T := q ⁻¹' ({w} : Set {x : V // x ≠ b})
  have hw : q w.val = w := by simp [q, contractMap, w.property]
  refine (connected_iff_exists_forall_reachable _).2
    ⟨⟨w.val, hw⟩, fun x => ?_⟩
  have hx : q x.val = w := x.property
  rcases contract_collision (hw.trans hx.symm) with he | he | he
  · rw [show x = ⟨w.val, hw⟩ from Subtype.ext he.symm]
  · exact (show (G.induce T).Adj ⟨w.val, hw⟩ x from by
      change G.Adj w.val x.val
      rw [he.1, he.2]
      exact hab).reachable
  · exact (w.property he.1).elim

-- Keep one edge over each pair of contracted vertices. Removed edges meet the deleted endpoint.
private theorem card_edges_contract {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) (hab : G.Adj a b) :
    let S := {x : V // x ≠ b}
    letI : Fintype S := by
      classical
      dsimp [S]
      infer_instance
    let q : V → S := by
      classical
      exact contractMap a b hab.ne
    let F := quotientGraph G q
    letI : DecidableRel F.Adj := Classical.decRel _
    G.edgeFinset.card ≤ F.edgeFinset.card +
      (Finset.univ.filter (fun x => G.Adj a x ∧ G.Adj b x)).card + 1 := by
  classical
  dsimp only
  let q := contractMap a b hab.ne
  let F := quotientGraph G q
  letI : DecidableRel F.Adj := Classical.decRel _
  let C := Finset.univ.filter (fun x => G.Adj a x ∧ G.Adj b x)
  let removed := (insert a C).image (fun w => s(b, w))
  let kept := G.edgeFinset \ removed
  change G.edgeFinset.card ≤ F.edgeFinset.card + C.card + 1
  have hremoved : removed.card ≤ C.card + 1 :=
    Finset.card_image_le.trans (Finset.card_insert_le _ _)
  have havoid {x y : V} (hxy : G.Adj x y) (hkeep : s(x, y) ∉ removed) (hx : x = b) :
      y ≠ a ∧ ¬ G.Adj a y := by
    subst x
    have hn : y ∉ insert a C := fun hy => hkeep (Finset.mem_image_of_mem _ hy)
    constructor
    · exact fun he => hn (he ▸ Finset.mem_insert_self _ _)
    · exact fun ha => hn (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hxy⟩))
  have reverse_mem (x y : V) (h : s(x, y) ∉ removed) : s(y, x) ∉ removed := by
    rwa [Sym2.eq_swap]
  have hkept : kept.card ≤ F.edgeFinset.card := by
    apply Finset.card_le_card_of_injOn (Sym2.map q)
    · intro e he
      obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
      obtain ⟨hxy, hkeep⟩ := Finset.mem_sdiff.1 he
      have hg : G.Adj x y := mem_edgeFinset.1 hxy
      have hne : q x ≠ q y := by
        intro h
        rcases contract_collision h with he | he | he
        · exact hg.ne he
        · exact (havoid hg.symm (reverse_mem x y hkeep) he.2).1 he.1
        · exact (havoid hg hkeep he.1).1 he.2
      exact mem_edgeFinset.2 ⟨hne, x, y, rfl, rfl, hg⟩
    · have orient {x y u w : V} (hg : G.Adj x y) (hh : G.Adj u w)
          (hk : s(x, y) ∉ removed) (hl : s(u, w) ∉ removed)
          (hx : q x = q u) (hy : q y = q w) : x = u := by
        rcases contract_collision hx with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he
        · have hbad := havoid hh hl rfl
          rcases contract_collision hy with rfl | he | he
          · exact (hbad.2 hg).elim
          · exact (hg.ne he.1.symm).elim
          · exact (hbad.1 he.2).elim
        · have hbad := havoid hg hk rfl
          rcases contract_collision hy with rfl | he | he
          · exact (hbad.2 hh).elim
          · exact (hbad.1 he.1).elim
          · exact (hh.ne he.2.symm).elim
      intro e he d hd h
      obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
      obtain ⟨⟨u, w⟩, rfl⟩ := Sym2.mk_surjective d
      obtain ⟨hxy, hk⟩ := Finset.mem_sdiff.1 he
      obtain ⟨huw, hl⟩ := Finset.mem_sdiff.1 hd
      have hg : G.Adj x y := mem_edgeFinset.1 hxy
      have hh : G.Adj u w := mem_edgeFinset.1 huw
      change s(q x, q y) = s(q u, q w) at h
      rcases (Sym2.eq.trans Sym2.rel_iff).1 h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [orient hg hh hk hl hx hy,
          orient hg.symm hh.symm (reverse_mem x y hk) (reverse_mem u w hl) hy hx]
      · rw [orient hg hh.symm hk (reverse_mem u w hl) hx hy,
          orient hg.symm hh (reverse_mem x y hk) hl hy hx]
        exact Sym2.eq_swap
  have htotal : G.edgeFinset.card ≤ kept.card + removed.card :=
    Finset.card_le_card_sdiff_add_card
  omega
private theorem completeMinor_of_quotient {V W : Type} {G : SimpleGraph V} {q : V → W}
    (hf : ∀ w : W, (G.induce (q ⁻¹' ({w} : Set W))).Connected)
    (h : HasCompleteMinor (quotientGraph G q) 5) : HasCompleteMinor G 5 := by
  obtain ⟨B, hc, hd, he⟩ := h
  refine ⟨fun i => q ⁻¹' B i, ?_, ?_, ?_⟩
  · intro i
    have hconn := connected_preimage hf (B i) (hc i).2
    obtain ⟨x⟩ := hconn.nonempty
    exact ⟨⟨x.val, x.property⟩, hconn⟩
  · intro i j hij
    exact Set.disjoint_left.2 (fun _ hi hj => Set.disjoint_left.1 (hd i j hij) hi hj)
  · intro i j hij
    obtain ⟨u, hu, v, hv, _, x, y, hx, hy, hxy⟩ := he i j hij
    refine ⟨x, ?_, y, ?_, hxy⟩
    · change q x ∈ B i
      rwa [hx]
    · change q y ∈ B j
      rwa [hy]

private theorem completeMinor_of_neighborhood {V : Type} {G : SimpleGraph V} (a : V)
    (h : HasCompleteMinor (G.induce (G.neighborSet a)) 4) : HasCompleteMinor G 5 := by
  obtain ⟨B, hc, hd, he⟩ := h
  let BV : Fin 4 → Set V := fun i => Subtype.val '' B i
  have ha (i : Fin 4) : a ∉ BV i := by
    rintro ⟨x, _, hx⟩
    have hax : G.Adj a x.val := x.property
    rw [hx] at hax
    exact G.irrefl hax
  have hreach (i : Fin 4) : (G.induce (BV i)).Connected := by
    let f : ((G.induce (G.neighborSet a)).induce (B i)) →g (G.induce (BV i)) :=
      { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
        map_rel' := fun h => h }
    exact (hc i).2.map f (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have hadj (i : Fin 4) : ∃ x ∈ BV i, G.Adj a x := by
    obtain ⟨x, hx⟩ := (hc i).1
    exact ⟨x, ⟨x, hx, rfl⟩, x.property⟩
  let D : Fin 5 → Set V := Fin.cases {a} BV
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨Set.singleton_nonempty _, connected_induce_singleton G a⟩
    · exact ⟨(hc j).1.image Subtype.val, hreach j⟩
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · intro j
      refine Fin.cases (fun h => (h rfl).elim) (fun l _ => ?_) j
      exact Set.disjoint_singleton_left.2 (ha l)
    · intro j
      refine Fin.cases (fun _ => ?_) (fun l h => ?_) j
      · exact Set.disjoint_singleton_right.2 (ha k)
      · exact Set.disjoint_image_of_injective Subtype.val_injective
          (hd k l (fun heq => h (congrArg Fin.succ heq)))
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · intro j
      refine Fin.cases (fun h => (h rfl).elim) (fun l _ => ?_) j
      obtain ⟨x, hx, hax⟩ := hadj l
      exact ⟨a, rfl, x, hx, hax⟩
    · intro j
      refine Fin.cases (fun _ => ?_) (fun l h => ?_) j
      · obtain ⟨x, hx, hax⟩ := hadj k
        exact ⟨x, hx, a, rfl, hax.symm⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := he k l (fun heq => h (congrArg Fin.succ heq))
        exact ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, hxy⟩

-- In a smallest dense example, each edge has at least three common neighbors.
-- Dirac then supplies a complete minor of order four inside a vertex neighborhood.
private theorem density_bound (n : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 3 ≤ n → ¬ HasCompleteMinor G 5 →
      2 * G.edgeFinset.card + 12 ≤ 6 * n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hV hn hno
    by_cases hbase : n = 3
    · have hm := G.card_edgeFinset_le_card_choose_two
      rw [hV] at hm
      rw [hbase] at hm ⊢
      norm_num at hm ⊢
      omega
    classical
    by_contra! hdense
    have common (a b : V) (hab : G.Adj a b) :
        3 ≤ (Finset.univ.filter (fun w => G.Adj a w ∧ G.Adj b w)).card := by
      let S := {x : V // x ≠ b}
      let q : V → S := contractMap a b hab.ne
      let F := quotientGraph G q
      letI : DecidableRel F.Adj := Classical.decRel _
      have hs : Fintype.card S = n - 1 := by
        change Fintype.card {x : V // ¬ x = b} = n - 1
        letI : Unique {x : V // x = b} :=
          { default := ⟨b, rfl⟩
            uniq := fun u => Subtype.ext u.property }
        have hsingle : Fintype.card {x : V // x = b} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, hV, hsingle]
      have hf := ih (n - 1) (by omega) S F hs (by omega)
        (fun h => hno (completeMinor_of_quotient (contract_connected hab) h))
      have hm : G.edgeFinset.card ≤ F.edgeFinset.card +
          (Finset.univ.filter (fun w => G.Adj a w ∧ G.Adj b w)).card + 1 :=
        card_edges_contract G a b hab
      omega
    have he : G.edgeFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨e, he⟩ := he
    obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e
    have hab : G.Adj a b := mem_edgeFinset.1 he
    let N := G.neighborSet a
    let F := G.induce N
    letI : DecidableRel F.Adj := Classical.decRel _
    have hdeg (v : N) : 3 ≤ (Finset.univ.filter (fun u => F.Adj v u)).card := by
      let C := Finset.univ.filter (fun w => G.Adj a w ∧ G.Adj v.val w)
      let toNeighbor : V → N := fun w => if hw : G.Adj a w then ⟨w, hw⟩ else ⟨b, hab⟩
      have hcard : C.card ≤ (Finset.univ.filter (fun u => F.Adj v u)).card := by
        apply Finset.card_le_card_of_injOn toNeighbor
        · intro w hw
          have h := (Finset.mem_filter.1 hw).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          change G.Adj v.val (toNeighbor w).val
          simpa only [toNeighbor, dif_pos h.1] using h.2
        · intro u hu w hw heq
          have hu' := (Finset.mem_filter.1 hu).2.1
          have hw' := (Finset.mem_filter.1 hw).2.1
          simpa only [toNeighbor, dif_pos hu', dif_pos hw'] using congrArg Subtype.val heq
      exact (common a v.val v.property).trans hcard
    let b' : N := ⟨b, hab⟩
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter (fun u => F.Adj b' u)).card
      from lt_of_lt_of_le (by decide) (hdeg b'))
    apply hno
    apply completeMinor_of_neighborhood a
    exact strong_dirac (Fintype.card N) N rfl (card_ge_four_of_deg F b' (hdeg b'))
      F b' c (Finset.mem_filter.1 hc).2 (fun u _ _ => hdeg u)

end OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ hcard hno
  exact OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.density_bound (Fintype.card V) V G rfl hcard hno
