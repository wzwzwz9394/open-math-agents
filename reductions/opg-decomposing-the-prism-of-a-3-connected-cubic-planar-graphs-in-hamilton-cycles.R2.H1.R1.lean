import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2
import Mathlib

-- Credit: @Qwert-ly
-- Reduction target: https://lefttosolve.com/p/opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R2.H1

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H1_R1

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

def H1 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → m < 19 →
    ∀ (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
      IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
      (¬ ∃ a b c : Fin (2 * m), G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
      (∃ a b c d : Fin (2 * m), a ≠ c ∧ b ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
        ∃ (x : Fin (2 * m)) (c : G.Walk x x), c.IsHamiltonianCycle

def H2 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → m < 19 →
    ∀ (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
      IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
      (¬ ∃ a b c : Fin (2 * m), G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
      (¬ ∃ a b c d : Fin (2 * m), a ≠ c ∧ b ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
        ∃ (x : Fin (2 * m)) (c : G.Walk x x), c.IsHamiltonianCycle

section Helpers

private lemma iso_isKVertexConnected {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {k : ℕ}
    (hconn : IsKVertexConnected H k) : IsKVertexConnected G k := by
  refine ⟨?_, ?_⟩
  · simpa [Fintype.card_congr f.toEquiv] using hconn.1
  · intro X hX
    let Y : Finset W := X.map f.toEquiv.toEmbedding
    have hYcard : Y.card < k := by simpa [Y] using hX
    have hYconn : (H.induce ((Y : Set W)ᶜ)).Connected := hconn.2 Y hYcard
    have hmem_iff : ∀ v : V, v ∈ ((X : Set V)ᶜ) ↔ f v ∈ ((Y : Set W)ᶜ) := by
      intro v
      simp [Y]
    have hmem_symm : ∀ w : W, w ∈ ((Y : Set W)ᶜ) ↔ f.symm w ∈ ((X : Set V)ᶜ) := by
      intro w
      simpa using (hmem_iff (f.symm w)).symm
    have : Nonempty ↥((X : Set V)ᶜ) := by
      obtain ⟨⟨w, hw⟩⟩ := hYconn.nonempty
      exact ⟨⟨f.symm w, (hmem_symm w).mp hw⟩⟩
    refine SimpleGraph.Connected.mk ?_
    intro u v
    have hreach : (H.induce ((Y : Set W)ᶜ)).Reachable
        ⟨f u.1, (hmem_iff u.1).mp u.2⟩ ⟨f v.1, (hmem_iff v.1).mp v.2⟩ :=
      hYconn.preconnected _ _
    obtain ⟨p⟩ := hreach
    let φ : (H.induce ((Y : Set W)ᶜ)) →g (G.induce ((X : Set V)ᶜ)) :=
      { toFun := fun w => ⟨f.symm w.1, (hmem_symm w.1).mp w.2⟩
        map_rel' := by
          intro a b hab
          change G.Adj (f.symm a.1) (f.symm b.1)
          exact f.symm.map_rel_iff.mpr hab }
    have hp := p.map φ
    have hu : φ ⟨f u.1, (hmem_iff u.1).mp u.2⟩ = u := by
      ext
      simp [φ]
    have hv : φ ⟨f v.1, (hmem_iff v.1).mp v.2⟩ = v := by
      ext
      simp [φ]
    exact ⟨hp.copy hu hv⟩

private lemma iso_isRegularOfDegree {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) {d : ℕ} (hreg : H.IsRegularOfDegree d) : G.IsRegularOfDegree d := by
  intro v
  have hdeg : G.degree v = H.degree (f v) := by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    exact Finset.card_bij (fun x _ => f x)
      (fun x hx => by
        rw [SimpleGraph.mem_neighborFinset] at hx ⊢
        exact f.map_rel_iff.mpr hx)
      (fun x₁ _ x₂ _ h => f.injective h)
      (fun y hy => by
        rw [SimpleGraph.mem_neighborFinset] at hy
        refine ⟨f.symm y, ?_, by simp⟩
        rw [SimpleGraph.mem_neighborFinset]
        simpa using f.symm.map_rel_iff.mpr hy)
  rw [hdeg]
  exact hreg (f v)

private lemma iso_isPlanar {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hplan : IsPlanar H) : IsPlanar G := by
  obtain ⟨pos, arc, hpos, harc_inj, harc_end, harc_vert, harc_disj⟩ := hplan
  let mapE : G.edgeSet → H.edgeSet := fun e =>
    ⟨Sym2.map f e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        simpa [SimpleGraph.mem_edgeSet] using f.map_rel_iff.mpr he⟩
  have hmapE_inj : Function.Injective mapE := by
    intro e₁ e₂ h
    apply Subtype.ext
    have h1 : Sym2.map f e₁.1 = Sym2.map f e₂.1 := congrArg Subtype.val h
    exact (Sym2.map.injective f.injective) h1
  refine ⟨pos ∘ f, fun e => arc (mapE e), hpos.comp f.injective, ?_, ?_, ?_, ?_⟩
  · intro e
    exact harc_inj (mapE e)
  · intro e
    simpa [mapE, Sym2.map_map] using harc_end (mapE e)
  · intro e t ht v
    exact harc_vert (mapE e) t ht (f v)
  · intro e₁ e₂ hne s t hs ht
    exact harc_disj (mapE e₁) (mapE e₂) (fun h => hne (hmapE_inj h)) s t hs ht

private lemma iso_isHamiltonianCycle {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {x : V} {c : G.Walk x x}
    (hc : c.IsHamiltonianCycle) : (c.map f.toHom).IsHamiltonianCycle := by
  refine ⟨?_, ?_⟩
  · exact hc.1.map f.injective
  · intro w
    cases c with
    | nil => exact False.elim (hc.1.ne_nil rfl)
    | cons h p =>
      have hcount : p.support.count (f.symm w) = 1 := by
        simpa using hc.2 (f.symm w)
      have h1 : (p.support.map f).count (f (f.symm w)) = p.support.count (f.symm w) :=
        List.count_map_of_injective p.support f f.injective (f.symm w)
      simpa [Walk.support_map, hcount] using h1


variable {V W : Type} {G : SimpleGraph V}

private def route (G : SimpleGraph V) (x : V) (l : List V) (y : V) : Prop :=
  match l with
  | [] => G.Adj x y
  | z :: t => G.Adj x z ∧ route G z t y

private lemma splice {x y z : V} {l r : List V} :
    route G x (l ++ z :: r) y ↔ route G x l z ∧ route G z r y := by
  induction l generalizing x with
  | nil => simp [route]
  | cons a l ih => simp [route, ih, and_assoc]

private lemma readWalk {x y : V} (p : G.Walk x y) :
    (x = y ∧ p.support = [y]) ∨
    ∃ l, p.support = x :: (l ++ [y]) ∧ route G x l y := by
  induction p with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons u v w h p ih =>
    right
    rcases ih with ⟨rfl,he⟩ | ⟨l,he,hr⟩
    · exact ⟨[], by simp [he], h⟩
    · exact ⟨v :: l, by simp [he], h,hr⟩

private lemma writeRoute {x y : V} {l : List V} (h : route G x l y)
    (nd : (x :: (l ++ [y])).Nodup) :
    ∃ p : G.Walk x y, p.support = x :: (l ++ [y]) ∧ p.edges.Nodup ∧
      ∀ e ∈ p.edges, ∃ u ∈ x :: l, ∃ v ∈ l ++ [y], e = s(u,v) := by
  induction l generalizing x with
  | nil =>
    change G.Adj x y at h
    refine ⟨.cons h .nil,rfl,by simp,?_⟩
    simp
  | cons z l ih =>
    rw [List.nodup_cons] at nd
    rw [route] at h
    obtain ⟨p,hp,hn,hm⟩ := ih h.2 nd.2
    refine ⟨.cons h.1 p,by simp [hp],?_,?_⟩
    · change (s(x,z) :: p.edges).Nodup
      refine List.nodup_cons.mpr ⟨?_,hn⟩
      intro he
      obtain ⟨u,hu,v,hv,eq⟩ := hm _ he
      rw [Sym2.eq_iff] at eq
      simp at hu hv nd
      grind
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨x,by simp,z,by simp,rfl⟩
      obtain ⟨u,hu,v,hv,eq⟩ := hm e he
      exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,eq⟩

variable [Fintype V] [DecidableEq V]

private def ham (G : SimpleGraph V) : Prop :=
  ∃ x, ∃ p : G.Walk x x, p.IsHamiltonianCycle

private def ringAt (G : SimpleGraph V) (x : V) : Prop :=
  ∃ l : List V, route G x l x ∧ (x :: l).Nodup ∧ (x :: l).length = Fintype.card V

private lemma fullList {l : List V} (nd : l.Nodup) (sz : l.length = Fintype.card V)
    (v : V) : v ∈ l := by
  have he : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_card l.toFinset (by rw [List.toFinset_card_of_nodup nd,sz])
  simpa using (show v ∈ l.toFinset by rw [he]; simp)

private lemma closeRing {x : V} (size : 3 ≤ Fintype.card V) (h : ringAt G x) : ham G := by
  obtain ⟨l,hr,nd,sz⟩ := h
  match l with
  | [] => simp at sz; omega
  | [a] => simp at sz; omega
  | a :: b :: l =>
    rw [route,route] at hr
    have nt : (b :: (l ++ [x])).Nodup := by
      simp [List.nodup_append] at nd ⊢
      grind [List.disjoint_left]
    obtain ⟨p,hp,hn,hm⟩ := writeRoute hr.2.2 nt
    have ha : a ∉ b :: (l ++ [x]) := by simp at nd ⊢; grind
    have hx : x ∉ b :: l := by simp at nd ⊢; grind
    have ne : ∀ z, s(a,z) ∉ p.edges := by
      intro z he
      obtain ⟨u,hu,v,hv,eq⟩ := hm _ he
      rw [Sym2.eq_iff] at eq
      simp at hu hv ha
      grind
    let c : G.Walk x x := .cons hr.1 (.cons hr.2.1 p)
    have hn' : c.edges.Nodup := by
      change (s(x,a) :: s(a,b) :: p.edges).Nodup
      rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
      have hxa : s(x,a) ∉ p.edges := by rw [Sym2.eq_swap]; exact ne x
      have hab := ne b
      simp only [Sym2.eq_iff]
      simp at nd
      grind
    have hs : c.support.tail = (a :: b :: l) ++ [x] := by simp [c,hp]
    have nn : c.support.tail.Nodup := by
      rw [hs]
      exact List.nodup_cons.mpr ⟨ha,nt⟩
    refine ⟨x,c,⟨⟨⟨hn'⟩,by simp [c]⟩,nn⟩,?_⟩
    intro v
    have hv := fullList nd sz v
    have hm' : v ∈ c.support.tail := by rw [hs]; simp at hv ⊢; tauto
    exact (List.nodup_iff_count_eq_one.mp nn) v hm'

private lemma readRing (h : ham G) (x : V) : ringAt G x := by
  obtain ⟨y,c,hc⟩ := h
  cases c with
  | nil => exact (hc.1.ne_nil rfl).elim
  | @cons _ z _ hy p =>
    have hcount : ∀ v, p.support.count v = 1 := by
      intro v
      simpa using hc.2 v
    have nd : p.support.Nodup := (List.nodup_iff_count_le_one.mpr fun v => by rw [hcount])
    have hs : p.support.length = Fintype.card V := by
      have he : p.support.toFinset = Finset.univ := by
        ext v
        simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
        exact List.count_pos_iff.mp (by rw [hcount]; decide)
      rw [← List.toFinset_card_of_nodup nd,he,Finset.card_univ]
    rcases readWalk p with ⟨eq,_⟩ | ⟨l,he,hr⟩
    · exact (hy.ne eq.symm).elim
    rw [he] at nd hs
    have perm : (y :: z :: l).Perm (z :: (l ++ [y])) :=
      by simpa using (List.perm_append_comm : ([y] ++ (z :: l)).Perm ((z :: l) ++ [y]))
    have nr := perm.nodup_iff.mpr nd
    have sr := perm.length_eq.trans hs
    have r : route G y (z :: l) y := ⟨hy,hr⟩
    by_cases e : x = y
    · subst x; exact ⟨_,r,nr,sr⟩
    have mem := (List.mem_cons.mp (fullList nr sr x)).resolve_left e
    obtain ⟨u,v,eq⟩ := List.append_of_mem mem
    rw [eq] at r nr sr
    have rr := splice.mp r
    have pm : (x :: (v ++ y :: u)).Perm (y :: (u ++ x :: v)) := by
      simpa using (List.perm_append_comm : ((x :: v) ++ y :: u).Perm ((y :: u) ++ x :: v))
    exact ⟨_,splice.mpr ⟨rr.2,rr.1⟩,pm.nodup_iff.mpr nr,pm.length_eq.trans sr⟩

private lemma bridge (size : 3 ≤ Fintype.card V) (x : V) : ham G ↔ ringAt G x :=
  ⟨fun h => readRing h x,closeRing size⟩


private lemma bound {s : Finset V} (h : s.card < Fintype.card V) : ∃ v, v ∉ s := by
  by_contra! hn
  have : s = Finset.univ := Finset.eq_univ_of_forall hn
  simp [this] at h

private lemma propagate (hc : IsKVertexConnected G 3) (s : Finset V) (hs : s.card < 3)
    (C : V → Prop) (h : ∀ u v, u ∉ s → v ∉ s → G.Adj u v → C u → C v)
    (u v : V) (hu : u ∉ s) (hv : v ∉ s) : C u → C v := by
  let U := ↥((s : Set V)ᶜ)
  have step : ∀ a b : U, (G.induce ((s : Set V)ᶜ)).Walk a b → C a.val → C b.val := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons i j _ e _ ih => exact fun ha => ih (h i.val j.val i.property j.property e ha)
  obtain ⟨p⟩ := (hc.2 s hs).preconnected ⟨u,hu⟩ ⟨v,hv⟩
  exact step _ _ p

private lemma connectedByColor (sz : 3 < Fintype.card V)
    (test : ∀ s : Finset V, s.card < 3 → ∀ C : V → Prop,
      (∀ u v, u ∉ s → v ∉ s → G.Adj u v → C u → C v) →
      ∀ u v, u ∉ s → v ∉ s → C u → C v) : IsKVertexConnected G 3 := by
  refine ⟨sz,?_⟩
  intro s hs
  obtain ⟨x,hx⟩ := bound (hs.trans sz)
  have : Nonempty ↥((s : Set V)ᶜ) := ⟨⟨x,hx⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro a b
  let H := G.induce ((s : Set V)ᶜ)
  let C := fun v => ∃ hv : v ∉ s, H.Reachable a ⟨v,hv⟩
  have step : ∀ u v, u ∉ s → v ∉ s → G.Adj u v → C u → C v := by
    rintro u v hu hv e ⟨_,p⟩
    have he : H.Adj ⟨u,hu⟩ ⟨v,hv⟩ := e
    exact ⟨hv,p.trans he.reachable⟩
  exact (test s hs C step a.val b.val a.property b.property ⟨a.property,⟨.nil⟩⟩).choose_spec

private lemma third [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : b ≠ c) :
    ∃ d, d ≠ b ∧ d ≠ c ∧ G.Adj a d ∧ ∀ v, G.Adj a v → v = b ∨ v = c ∨ v = d := by
  have sz : (G.neighborFinset a).card = 3 := reg a
  have sub : ({b,c} : Finset V) ⊆ G.neighborFinset a := by
    simp [Finset.insert_subset_iff,ab,ac]
  obtain ⟨d,hd,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({b,c} : Finset V).card < (G.neighborFinset a).card by simp [bc,sz])
  have he := Finset.eq_of_subset_of_card_le (Finset.insert_subset hd sub)
    (by simp [hn,bc,sz])
  simp at hn
  refine ⟨d,hn.1,hn.2,by simpa using hd,?_⟩
  intro v hv
  rw [← mem_neighborFinset,← he] at hv
  simp at hv
  tauto

private structure Tri (G : SimpleGraph V) where
  t : Finset V
  card : t.card = 3
  clique : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y
  port : V → V
  out : ∀ x ∈ t, port x ∉ t
  edge : ∀ x ∈ t, G.Adj x (port x)
  only : ∀ x ∈ t, ∀ y, y ∉ t → G.Adj x y → port x = y
  inj : Set.InjOn port (↑t : Set V)

private lemma triangle [DecidableRel G.Adj] (sz : 6 ≤ Fintype.card V)
    (hc : IsKVertexConnected G 3) (reg : G.IsRegularOfDegree 3)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    Nonempty (Tri G) := by
  let t : Finset V := {a,b,c}
  have na := ab.ne
  have nb := bc.ne
  have nc := ca.ne
  have st : t.card = 3 := by simp [t,na,nb,Ne.symm nc]
  have cl : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y := by
    have ba := ab.symm
    have cb := bc.symm
    have ac := ca.symm
    simp only [t,Finset.mem_insert,Finset.mem_singleton]
    grind
  have two : ∀ x ∈ t, ∃ y z, t = {x,y,z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro x hx
    simp [t] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨b,c,rfl,na,nc.symm,nb⟩
    · exact ⟨a,c,by ext; simp [t]; tauto,na.symm,nb,nc.symm⟩
    · exact ⟨a,b,by ext; simp [t]; tauto,nc,nb.symm,na⟩
  have ex : ∀ x, ∃ p, x ∈ t → p ∉ t ∧ G.Adj x p ∧ ∀ y, y ∉ t → G.Adj x y → p = y := by
    intro x
    by_cases hx : x ∈ t
    · obtain ⟨y,z,et,nxy,nxz,nyz⟩ := two x hx
      obtain ⟨p,py,pz,ep,all⟩ := third reg (cl x hx y (by rw [et]; simp) nxy)
        (cl x hx z (by rw [et]; simp) nxz) nyz
      refine ⟨p,fun _ => ⟨by rw [et]; simp [py,pz,ep.ne.symm],ep,?_⟩⟩
      intro w hw ew
      rw [et] at hw
      simp at hw
      specialize all w ew
      grind
    exact ⟨x,fun h => (hx h).elim⟩
  choose p hp using ex
  refine ⟨⟨t,st,cl,p,fun x h => (hp x h).1,fun x h => (hp x h).2.1,
    fun x h => (hp x h).2.2,?_⟩⟩
  intro x hx y hy eq
  change x ∈ t at hx
  change y ∈ t at hy
  by_contra ne
  let s := insert (p x) ((t.erase x).erase y)
  have hs : s.card < 3 := by
    have h := Finset.card_insert_le (p x) ((t.erase x).erase y)
    rw [Finset.card_erase_of_mem (by simp [hy,Ne.symm ne] : y ∈ t.erase x),
      Finset.card_erase_of_mem hx,st] at h
    unfold s
    omega
  have po := (hp x hx).1
  obtain ⟨v,hv⟩ := bound (show (insert (p x) t).card < Fintype.card V by
    rw [Finset.card_insert_of_notMem po,st]; omega)
  simp at hv
  have step : ∀ u w, u ∉ s → w ∉ s → G.Adj u w → u ∈ t → w ∈ t := by
    intro u w hu hw e ht
    by_contra hn
    have ee := (hp u ht).2.2 w hn e
    have hxy : u = x ∨ u = y := by
      by_contra h
      push_neg at h
      exact hu (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, ht⟩⟩))
    have hpw : p x = w := by
      rcases hxy with rfl | rfl
      · exact ee
      · exact eq.trans ee
    exact hw (hpw ▸ Finset.mem_insert_self _ _)
  exact hv.2 (propagate hc s hs (· ∈ t) step x v
    (by simp [s,show x ≠ p x from (hp x hx).2.1.ne])
    (by simp [s,hv.1,hv.2]) hx)

namespace Tri

variable (D : Tri G)

private abbrev O := {v : V // v ∉ D.t}
private abbrev Q := Option D.O

private def graph : SimpleGraph D.Q where
  Adj
    | none, none => False
    | some x, some y => G.Adj x.val y.val
    | none, some y => ∃ i ∈ D.t, D.port i = y.val
    | some x, none => ∃ i ∈ D.t, D.port i = x.val
  symm := by
    constructor
    intro x y h
    cases x <;> cases y <;> first | exact h | exact (show G.Adj _ _ from h).symm
  loopless := by
    constructor
    intro x
    cases x with
    | none => exact id
    | some x => exact fun h => (show G.Adj x.val x.val from h).ne rfl

private def collapse (x : V) : D.Q :=
  if h : x ∈ D.t then none else some ⟨x,h⟩

private def rep (a : V) : D.Q → V
  | none => a
  | some x => x.val

private lemma sectionRep {a : V} (ha : a ∈ D.t) (u : D.Q) :
    D.collapse (D.rep a u) = u := by
  cases u with
  | none => simp [rep,collapse,ha]
  | some x => simp [rep,collapse,x.property]

private lemma order : Fintype.card D.Q + 2 = Fintype.card V := by
  have h := Fintype.card_subtype_compl (fun v => v ∈ D.t)
  have ht : Fintype.card {v // v ∈ D.t} = 3 := (Fintype.card_coe D.t).trans D.card
  have hl := Fintype.card_le_of_injective (fun x : {v // v ∈ D.t} => x.val) Subtype.val_injective
  rw [ht] at h hl
  change Fintype.card (Option {v // v ∉ D.t}) + 2 = _
  rw [Fintype.card_option,h]
  omega

private lemma regular [DecidableRel G.Adj] [DecidableRel D.graph.Adj]
    (reg : G.IsRegularOfDegree 3) : D.graph.IsRegularOfDegree 3 := by
  intro x
  rw [degree]
  cases x with
  | none =>
    rw [← D.card]
    symm
    refine Finset.card_bij (fun i hi => some ⟨D.port i,D.out i hi⟩) ?_ ?_ ?_
    · intro i hi
      rw [mem_neighborFinset]
      exact ⟨i,hi,rfl⟩
    · intro i hi j hj e
      exact D.inj hi hj (congrArg Subtype.val (Option.some.inj e))
    · intro u hu
      rw [mem_neighborFinset] at hu
      cases u with
      | none => exact (show False from hu).elim
      | some v =>
        obtain ⟨i,hi,e⟩ := (show ∃ i ∈ D.t, D.port i = v.val from hu)
        exact ⟨i,hi,congrArg some (Subtype.ext e)⟩
  | some x =>
    rw [← reg.degree_eq x.val,degree]
    symm
    refine Finset.card_bij (fun i _ => D.collapse i) ?_ ?_ ?_
    · intro i hi
      rw [mem_neighborFinset] at hi ⊢
      unfold collapse
      split
      next h => exact ⟨i,h,D.only i h _ x.property hi.symm⟩
      next => exact hi
    · intro i hi j hj e
      rw [mem_neighborFinset] at hi hj
      by_cases h : i ∈ D.t <;> by_cases k : j ∈ D.t <;> simp [collapse,h,k] at e
      · exact D.inj h k ((D.only i h _ x.property hi.symm).trans
          (D.only j k _ x.property hj.symm).symm)
      · exact e
    · intro u hu
      rw [mem_neighborFinset] at hu
      cases u with
      | none =>
        obtain ⟨i,hi,e⟩ := (show ∃ i ∈ D.t, D.port i = x.val from hu)
        refine ⟨i,?_,by simp [collapse,hi]⟩
        rw [mem_neighborFinset,← e]
        exact (D.edge i hi).symm
      | some v => exact ⟨v.val, by rwa [mem_neighborFinset], by simp [collapse,v.property]⟩


private lemma connected (sz : 6 ≤ Fintype.card V) (hc : IsKVertexConnected G 3) :
    IsKVertexConnected D.graph 3 := by
  classical
  have ord := D.order
  apply connectedByColor (by omega)
  intro s hs C step u v hu hv cu
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < D.t.card by rw [D.card]; decide)
  let Y := (s.erase none).image (D.rep a)
  have mem : ∀ x, x ∈ Y ↔ x ∉ D.t ∧ D.collapse x ∈ s := by
    intro x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
      rw [D.sectionRep ha]
      rcases Finset.mem_erase.mp hw with ⟨hn,hm⟩
      cases w with
      | none => contradiction
      | some w => exact ⟨w.property,hm⟩
    · rintro ⟨hn,hm⟩
      exact Finset.mem_image.mpr ⟨D.collapse x,Finset.mem_erase.mpr
        ⟨by simp [collapse,hn],hm⟩,by simp [collapse,hn,rep]⟩
  have le : Y.card ≤ (s.erase none).card := Finset.card_image_le
  have cross : ∀ x y, x ∉ D.t → y ∉ D.t → x ∉ Y → y ∉ Y →
      G.Adj x y → C (D.collapse x) → C (D.collapse y) := by
    intro x y hx hy nx ny e
    exact step _ _ (fun h => nx ((mem x).mpr ⟨hx,h⟩))
      (fun h => ny ((mem y).mpr ⟨hy,h⟩)) (by simp only [collapse,dif_neg hx,dif_neg hy]; exact e)
  by_cases ht : (none : D.Q) ∈ s
  · rw [Finset.card_erase_of_mem ht] at le
    cases u with
    | none => contradiction
    | some u =>
      cases v with
      | none => contradiction
      | some v =>
        let P := fun i => C (D.collapse (D.port i))
        obtain ⟨B,hB⟩ : ∃ B : Prop, (D.t.filter fun i => ¬ (P i ↔ B)).card ≤ 1 := by
          have h : (D.t.filter P).card + (D.t.filter fun i => ¬ P i).card = D.t.card := by
            have dis : Disjoint (D.t.filter P) (D.t.filter fun i => ¬ P i) := by
              rw [Finset.disjoint_left]
              intro i hi hj
              exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
            rw [← Finset.card_union_of_disjoint dis]
            congr 1
            ext i
            simp only [Finset.mem_union,Finset.mem_filter]
            tauto
          rw [D.card] at h
          by_cases k : (D.t.filter P).card ≤ 1
          · exact ⟨False,by simpa using k⟩
          exact ⟨True,by simpa using (show (D.t.filter fun i => ¬ P i).card ≤ 1 by omega)⟩
        let X := Y ∪ D.t.filter (fun i => ¬ (P i ↔ B))
        have lx : X.card < 3 := by
          have := Finset.card_union_le Y (D.t.filter fun i => ¬ (P i ↔ B))
          unfold X
          omega
        let F := fun i => if i ∈ D.t then B else C (D.collapse i)
        have keep : ∀ w : D.O, some w ∉ s → w.val ∉ X := by
          intro w hw
          simp [X,mem,w.property,collapse,hw]
        have link : ∀ i j, i ∈ D.t → j ∉ D.t → i ∉ X → G.Adj i j → (F i ↔ F j) := by
          intro i j hi hj nx e
          have hp : P i ↔ B := by
            by_contra h
            exact nx (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩))
          unfold P at hp
          rw [D.only i hi j hj e] at hp
          simpa [F,hi,hj] using hp.symm
        have ok : ∀ i j, i ∉ X → j ∉ X → G.Adj i j → F i → F j := by
          intro i j ni nj e
          by_cases hi : i ∈ D.t <;> by_cases hj : j ∈ D.t
          · simp [F,hi,hj]
          · exact (link i j hi hj ni e).mp
          · exact (link j i hj hi nj e.symm).mpr
          · simpa only [F,if_neg hi,if_neg hj] using cross i j hi hj
              (fun h => ni (Finset.mem_union_left _ h)) (fun h => nj (Finset.mem_union_left _ h)) e
        have imp := propagate hc X lx F ok _ _ (keep u hu) (keep v hv)
        simpa [F,u.property,v.property,collapse] using
          imp (by simpa [F,u.property,collapse] using cu)
  · rw [Finset.erase_eq_of_notMem ht] at le
    have safe : ∀ i, i ∉ Y ↔ D.collapse i ∉ s := by
      intro i
      rw [mem]
      by_cases h : i ∈ D.t <;> simp [collapse,h,ht]
    have ok : ∀ i j, i ∉ Y → j ∉ Y → G.Adj i j →
        C (D.collapse i) → C (D.collapse j) := by
      intro i j ni nj e
      by_cases hi : i ∈ D.t <;> by_cases hj : j ∈ D.t
      · simp [collapse,hi,hj]
      · apply step _ _ ((safe i).mp ni) ((safe j).mp nj)
        simp only [collapse,dif_pos hi,dif_neg hj]
        exact ⟨i,hi,D.only i hi _ hj e⟩
      · apply step _ _ ((safe i).mp ni) ((safe j).mp nj)
        simp only [collapse,dif_neg hi,dif_pos hj]
        exact ⟨j,hj,D.only j hj _ hi e.symm⟩
      · exact cross i j hi hj ni nj e
    have imp := propagate hc Y (by omega) (fun i => C (D.collapse i)) ok
      (D.rep a u) (D.rep a v) (by rw [safe,D.sectionRep ha]; exact hu)
      (by rw [safe,D.sectionRep ha]; exact hv)
    rw [D.sectionRep ha,D.sectionRep ha] at imp
    exact imp cu

private lemma strip {x y : D.O} {l : List D.O}
    (h : route D.graph (some x) (l.map some) (some y)) :
    route G x.val (l.map Subtype.val) y.val := by
  induction l generalizing x with
  | nil => exact h
  | cons z l ih =>
    simp only [List.map_cons,route] at h ⊢
    exact ⟨h.1,ih h.2⟩

private lemma lift (sz : 6 ≤ Fintype.card V) (h : ham D.graph) : ham G := by
  obtain ⟨l,hr,nd,len⟩ := readRing h none
  rw [List.nodup_cons] at nd
  obtain ⟨w,rfl⟩ : ∃ w : List D.O, w.map some = l := by
    have hn := nd.1
    clear hr nd len
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons x l ih =>
      cases x with
      | none => simp at hn
      | some x =>
        obtain ⟨w,rfl⟩ := ih (by simp at hn; exact hn)
        exact ⟨x :: w,rfl⟩
  have ord := D.order
  have hcard := D.card
  simp only [List.length_cons,List.length_map] at len
  obtain ⟨x,l,rfl⟩ : ∃ x l, w = x :: l := by
    cases w with
    | nil => simp at len; omega
    | cons x l => exact ⟨_,_,rfl⟩
  obtain ⟨m,y,rfl⟩ : ∃ m y, l = m ++ [y] := by
    cases l using List.reverseRecOn with
    | nil => simp at len; omega
    | append_singleton l y => exact ⟨_,_,rfl⟩
  simp only [List.map_cons,List.map_append,List.map_nil,route] at hr
  have rr := splice.mp hr.2
  obtain ⟨i,hi,ei⟩ := (show ∃ i ∈ D.t, D.port i = x.val from hr.1)
  obtain ⟨j,hj,ej⟩ := (show ∃ j ∈ D.t, D.port j = y.val from rr.2)
  have nw : (x :: (m ++ [y])).Nodup := List.Nodup.of_map _ nd.2
  have xy : x ≠ y := by
    intro e
    exact (List.nodup_cons.mp nw).1 (by simp [e])
  have ij : i ≠ j := fun e => xy (Subtype.ext (ei.symm.trans (by rw [e,ej])))
  obtain ⟨k,hk,nk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset V).card < D.t.card by simp [D.card,ij])
  simp at nk
  have ix := D.edge i hi
  have jy := D.edge j hj
  rw [ei] at ix
  rw [ej] at jy
  apply closeRing (by omega : 3 ≤ Fintype.card V) (x := i)
  refine ⟨x.val :: (m.map Subtype.val ++ y.val :: [j,k]),⟨ix,splice.mpr
    ⟨D.strip rr.1,jy.symm,D.clique j hj k hk (Ne.symm nk.2),D.clique k hk i hi nk.1⟩⟩,?_,?_⟩
  · have no := nw.map (show Function.Injective (fun v : D.O => v.val) from Subtype.val_injective)
    have dis : ∀ v ∈ (x :: (m ++ [y])).map Subtype.val, v ∉ D.t := by
      intro v hv
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
      exact z.property
    have nl : ((x :: (m ++ [y])).map Subtype.val ++ [j,k,i]).Nodup := by
      rw [List.nodup_append]
      refine ⟨no,by simp [nk.1,Ne.symm nk.2,ij.symm],?_⟩
      intro v hv w hw heq
      subst heq
      simp at hw
      rcases hw with rfl | rfl | rfl
      · exact dis _ hv hj
      · exact dis _ hv hk
      · exact dis _ hv hi
    have pm : (i :: (((x :: (m ++ [y])).map Subtype.val) ++ [j,k])).Perm
        (((x :: (m ++ [y])).map Subtype.val ++ [j,k]) ++ [i]) := by
      simpa using
        (List.perm_append_comm : ([i] ++ ((x :: (m ++ [y])).map Subtype.val ++ [j,k])).Perm
          (((x :: (m ++ [y])).map Subtype.val ++ [j,k]) ++ [i]))
    simpa using pm.nodup_iff.mpr (by simpa using nl)
  · have := D.card
    simp at len ⊢
    omega

end Tri

private abbrev I := unitInterval
private abbrev Pt := ℝ × ℝ
private abbrev Arc := C(I, Pt)
private def inside (t : I) := (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1

private structure Segment (p q : Pt) (A : Pt → Prop) where
  f : Arc
  inj : Function.Injective f
  start : f 0 = p
  stop : f 1 = q
  mid : ∀ t, inside t → A (f t)

private noncomputable def clip (x : ℝ) : I :=
  ⟨max 0 (min x 1),le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

private lemma clipped {x : ℝ} (h : 0 ≤ x) (k : x ≤ 1) : (clip x : ℝ) = x :=
  (max_eq_right (le_min h zero_le_one)).trans (min_eq_left k)

private lemma joinArc {p q r : Pt} {A B : Pt → Prop}
    (f : Segment p q A) (g : Segment q r B)
    (pr : p ≠ r) (ap : ¬ B p) (br : ¬ A r) (ab : ∀ z, A z → ¬ B z) :
    Nonempty (Segment p r (fun z => A z ∨ z = q ∨ B z)) := by
  let L := fun t : I => clip (2 * t.val)
  let R := fun t : I => clip (2 * t.val - 1)
  have lc : Continuous L := by unfold L clip; fun_prop
  have rc : Continuous R := by unfold R clip; fun_prop
  have ll : ∀ t : I, 2 * t.val ≤ 1 → (L t).val = 2 * t.val :=
    fun t ht => clipped (by linarith [t.property.1]) ht
  have rr : ∀ t : I, 1 ≤ 2 * t.val → (R t).val = 2 * t.val - 1 :=
    fun t ht => clipped (by linarith) (by linarith [t.property.2])
  have l1 : ∀ t : I, 2 * t.val = 1 → L t = 1 :=
    fun t h => Subtype.ext ((ll t h.le).trans h)
  have r0 : ∀ t : I, 2 * t.val = 1 → R t = 0 := by
    intro t h
    apply Subtype.ext
    change (R t).val = 0
    rw [rr t h.ge,h,sub_self]
  let F : Arc := ⟨fun t => if 2 * t.val ≤ 1 then f.f (L t) else g.f (R t), by
    apply continuous_if_le (by fun_prop) continuous_const
      (f.f.continuous.comp lc).continuousOn
      (g.f.continuous.comp rc).continuousOn
    intro t ht
    change f.f (L t) = g.f (R t)
    rw [l1 t ht,r0 t ht,f.stop,g.start]⟩
  have left : ∀ t : I, 2 * t.val ≤ 1 → F t = f.f (L t) := fun _ h => if_pos h
  have right : ∀ t : I, ¬ 2 * t.val ≤ 1 → F t = g.f (R t) := fun _ h => if_neg h
  have apart : ∀ s t : I, 2 * s.val ≤ 1 → ¬ 2 * t.val ≤ 1 → F s ≠ F t := by
    intro s t hs ht e
    rw [left s hs,right t ht] at e
    have rt : 0 < (R t).val := by rw [rr t (by linarith)]; linarith
    have nq : f.f (L s) ≠ q := by
      intro eq
      have hh := g.inj (e.symm.trans (eq.trans g.start.symm))
      rw [hh] at rt
      exact lt_irrefl _ rt
    have ls : (L s).val < 1 := lt_of_le_of_ne (L s).property.2
      (fun h => nq (by rw [show L s = 1 from Subtype.ext h,f.stop]))
    have ha : f.f (L s) = p ∨ A (f.f (L s)) := by
      rcases (L s).property.1.eq_or_lt with h|h
      · left; rw [show L s = 0 from Subtype.ext h.symm,f.start]
      exact .inr (f.mid _ ⟨h,ls⟩)
    have hb : g.f (R t) = r ∨ B (g.f (R t)) := by
      rcases (R t).property.2.eq_or_lt with h|h
      · left; rw [show R t = 1 from Subtype.ext h,g.stop]
      exact .inr (g.mid _ ⟨rt,h⟩)
    rw [e] at ha
    specialize ab (g.f (R t))
    grind
  refine ⟨⟨F,?_,?_,?_,?_⟩⟩
  · intro s t e
    by_cases hs : 2 * s.val ≤ 1 <;> by_cases ht : 2 * t.val ≤ 1
    · rw [left s hs,left t ht] at e
      have h := congrArg Subtype.val (f.inj e)
      rw [ll s hs,ll t ht] at h
      exact Subtype.ext (by linarith)
    · exact (apart s t hs ht e).elim
    · exact (apart t s ht hs e.symm).elim
    · rw [right s hs,right t ht] at e
      have h := congrArg Subtype.val (g.inj e)
      rw [rr s (by linarith),rr t (by linarith)] at h
      exact Subtype.ext (by linarith)
  · rw [left 0 (by norm_num),show L 0 = 0 by apply Subtype.ext; norm_num [L,clip],f.start]
  · rw [right 1 (by norm_num),show R 1 = 1 by apply Subtype.ext; norm_num [R,clip],g.stop]
  · intro t ht
    obtain ⟨h,k⟩ := ht
    rcases lt_trichotomy (2 * t.val) 1 with e|e|e
    · rw [left t e.le]
      left
      apply f.mid
      change 0 < (L t).val ∧ (L t).val < 1
      rw [ll t e.le]
      constructor <;> linarith
    · rw [left t e.le,l1 t e,f.stop]
      exact .inr (.inl rfl)
    · rw [right t (not_le.mpr e)]
      right; right
      apply g.mid
      change 0 < (R t).val ∧ (R t).val < 1
      rw [rr t e.le]
      constructor <;> linarith

private structure Drawing (G : SimpleGraph V) where
  pos : V → Pt
  arc : G.edgeSet → Arc
  inj : Function.Injective pos
  simple : ∀ e, Function.Injective (arc e)
  ends : ∀ e, Sym2.map pos e.val = s(arc e 0,arc e 1)
  avoids : ∀ e t, inside t → ∀ v, arc e t ≠ pos v
  apart : ∀ e f, e ≠ f → ∀ s t, inside s → inside t → arc e s ≠ arc f t

namespace Drawing
variable (d : Drawing G)

private def openArc (e : G.edgeSet) (z : Pt) := ∃ t, inside t ∧ d.arc e t = z

private lemma avoid (e : G.edgeSet) (v : V) : ¬ d.openArc e (d.pos v) := by
  rintro ⟨t,ht,h⟩
  exact d.avoids e t ht v h

private lemma unique {e f : G.edgeSet} {z : Pt} (h : d.openArc e z) (k : d.openArc f z) :
    e = f := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,he⟩ := k
  exact Classical.byContradiction fun ne => d.apart e f ne s t hs ht he.symm

private lemma oriented {x y : V} (h : G.Adj x y) :
    Nonempty (Segment (d.pos x) (d.pos y) (d.openArc ⟨s(x,y),h⟩)) := by
  let e : G.edgeSet := ⟨s(x,y),h⟩
  have he : s(d.pos x,d.pos y) = s(d.arc e 0,d.arc e 1) := d.ends e
  rcases Sym2.eq_iff.mp he with ⟨h0,h1⟩|⟨h1,h0⟩
  · exact ⟨⟨d.arc e,d.simple e,h0.symm,h1.symm,fun t ht => ⟨t,ht,rfl⟩⟩⟩
  let rev := fun t : I => (⟨1 - t.val,by linarith [t.property.2],by linarith [t.property.1]⟩ : I)
  have hin : Function.Injective rev := by
    intro s t eq
    have ee : 1 - s.val = 1 - t.val := congrArg Subtype.val eq
    exact Subtype.ext (by linarith)
  refine ⟨⟨⟨fun t => d.arc e (rev t),(d.arc e).continuous.comp
    (show Continuous rev by unfold rev; fun_prop)⟩,(d.simple e).comp hin,?_,?_,?_⟩⟩
  · change d.arc e (rev 0) = _
    rw [show rev 0 = 1 by apply Subtype.ext; simp [rev],h1]
  · change d.arc e (rev 1) = _
    rw [show rev 1 = 0 by apply Subtype.ext; simp [rev],h0]
  · rintro t ⟨a,b⟩
    refine ⟨rev t,?_,rfl⟩
    change 0 < 1 - t.val ∧ 1 - t.val < 1
    constructor <;> linarith

end Drawing

namespace Tri
variable (D : Tri G)

private def joinKey (i : V) : Sym2 D.Q := s(none,D.collapse (D.port i))

private def key (e : G.edgeSet) (a : V) : Sym2 D.Q :=
  if Sym2.map D.collapse e.val = s(none,none) then
    Sym2.map (fun i => if i = a then none else D.collapse (D.port i)) e.val
  else Sym2.map D.collapse e.val

private def owns (d : Drawing G) (a : V) (e : Sym2 D.Q) (z : Pt) : Prop :=
  (∃ f, D.key f a = e ∧ d.openArc f z) ∨
  (∃ i ∈ D.t, i ≠ a ∧ D.joinKey i = e ∧ d.pos i = z)

private lemma single (d : Drawing G) (a : V) {x y : V} (h : G.Adj x y)
    (ny : y ∉ D.t) :
    Nonempty (Segment (d.pos x) (d.pos y) (D.owns d a s(D.collapse x,D.collapse y))) := by
  obtain ⟨f⟩ := d.oriented h
  refine ⟨⟨f.f,f.inj,f.start,f.stop,fun t ht => .inl ⟨⟨s(x,y),h⟩,?_,f.mid t ht⟩⟩⟩
  unfold key
  rw [if_neg]
  · rfl
  change s(D.collapse x,D.collapse y) ≠ s(none,none)
  simp [Sym2.eq_iff,collapse,ny]

private lemma spoke (d : Drawing G) {a : V} (ha : a ∈ D.t) (y : D.O)
    (h : D.graph.Adj none (some y)) :
    Nonempty (Segment (d.pos a) (d.pos y.val) (D.owns d a s(none,some y))) := by
  obtain ⟨i,hi,ei⟩ := (show ∃ i ∈ D.t, D.port i = y.val from h)
  have iy := D.edge i hi
  rw [ei] at iy
  have cy : D.collapse y.val = some y := by simp [collapse,y.property]
  have ca : D.collapse a = none := by simp [collapse,ha]
  by_cases e : i = a
  · subst i
    rw [← ca,← cy]
    exact D.single d a iy y.property
  have ai := D.clique a ha i hi (Ne.symm e)
  let u : G.edgeSet := ⟨s(a,i),ai⟩
  let v : G.edgeSet := ⟨s(i,y.val),iy⟩
  obtain ⟨f⟩ := d.oriented ai
  obtain ⟨g⟩ := d.oriented iy
  have ay : a ≠ y.val := fun eq => y.property (eq ▸ ha)
  have uv : u ≠ v := by
    intro eq
    have he : s(a,i) = s(i,y.val) := congrArg Subtype.val eq
    simp [Sym2.eq_iff,ay,Ne.symm e] at he
  obtain ⟨p⟩ := joinArc f g (d.inj.ne ay) (d.avoid v a) (d.avoid u y.val)
    (fun _ hu hv => uv (d.unique hu hv))
  have ci : D.collapse i = none := by simp [collapse,hi]
  refine ⟨⟨p.f,p.inj,p.start,p.stop,?_⟩⟩
  intro t ht
  rcases p.mid t ht with hu|hm|hv
  · left
    refine ⟨u,?_,hu⟩
    simp [key,u,ca,ci,e,ei,cy]
  · exact .inr ⟨i,hi,e,by rw [joinKey,ei,cy],hm.symm⟩
  · left
    refine ⟨v,?_,hv⟩
    simp [key,v,ci,cy,Sym2.eq_iff]

private lemma planar (hp : IsPlanar G) : IsPlanar D.graph := by
  classical
  obtain ⟨pos,arc,inj,simple,ends,avoid,apart⟩ := hp
  let d : Drawing G := ⟨pos,arc,inj,simple,ends,avoid,apart⟩
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < D.t.card by rw [D.card]; decide)
  let p := d.pos ∘ D.rep a
  have ex : ∀ e : D.graph.edgeSet, ∃ f : Arc, Function.Injective f ∧
      Sym2.map p e.val = s(f 0,f 1) ∧ ∀ t, inside t → D.owns d a e.val (f t) := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at he
      cases x with
      | none =>
        cases y with
        | none => exact (he.ne rfl).elim
        | some y =>
          obtain ⟨f⟩ := D.spoke d ha y he
          exact ⟨f.f,f.inj,by rw [f.start,f.stop]; rfl,f.mid⟩
      | some x =>
        cases y with
        | none =>
          obtain ⟨f⟩ := D.spoke d ha x he.symm
          refine ⟨f.f,f.inj,?_,?_⟩
          · rw [f.start,f.stop]
            exact Sym2.eq_swap
          · change ∀ t, inside t → D.owns d a s(some x,none) (f.f t)
            rw [Sym2.eq_swap]
            exact f.mid
        | some y =>
          obtain ⟨f⟩ := D.single d a (show G.Adj x.val y.val from he) y.property
          refine ⟨f.f,f.inj,by rw [f.start,f.stop]; rfl,?_⟩
          simpa only [collapse,dif_neg x.property,dif_neg y.property] using f.mid
  choose F hF eF mF using ex
  refine ⟨p,F,d.inj.comp (Function.LeftInverse.injective (D.sectionRep ha)),hF,eF,?_,?_⟩
  · intro e t ht w eq
    rcases mF e t ht with ⟨f,_,hf⟩|⟨i,hi,ne,_,ei⟩
    · rw [eq] at hf
      exact d.avoid f (D.rep a w) hf
    · have h := d.inj (ei.trans eq)
      cases w with
      | none => exact ne h
      | some w =>
        change i = w.val at h
        exact w.property (h ▸ hi)
  · intro e f ne s t hs ht eq
    have h := mF e s hs
    rw [eq] at h
    rcases h with ⟨u,eu,hu⟩|⟨i,_,_,ei,hi⟩ <;>
      rcases mF f t ht with ⟨v,ev,hv⟩|⟨j,_,_,ej,hj⟩
    · exact ne (Subtype.ext (eu.symm.trans ((congrArg (fun w => D.key w a)
        (d.unique hu hv)).trans ev)))
    · rw [← hj] at hu
      exact d.avoid u j hu
    · rw [← hi] at hv
      exact d.avoid v i hv
    · have ij := d.inj (hi.trans hj.symm)
      subst j
      exact ne (Subtype.ext (ei.symm.trans ej))

end Tri

variable [DecidableRel G.Adj]

private lemma neighbors3 (reg : G.IsRegularOfDegree 3) (a : V) :
    ∃ b c d, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj a d := by
  obtain ⟨b,c,d,hbc,hbd,hcd,eq⟩ := Finset.card_eq_three.mp
    (show (G.neighborFinset a).card = 3 from reg a)
  exact ⟨b,c,d,hbc,hbd,hcd,by rw [← mem_neighborFinset,eq]; simp,
    by rw [← mem_neighborFinset,eq]; simp,by rw [← mem_neighborFinset,eq]; simp⟩

private def free (G : SimpleGraph V) : Prop :=
  ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a

private def square (G : SimpleGraph V) : Prop :=
  ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

private lemma four (sz : Fintype.card V = 4) (reg : G.IsRegularOfDegree 3) : ham G := by
  have all : ∀ x y : V, x ≠ y → G.Adj x y := by
    intro x y ne
    have nx : x ∉ G.neighborFinset x := by simp
    have he : insert x (G.neighborFinset x) = Finset.univ :=
      Finset.eq_univ_of_card (insert x (G.neighborFinset x)) <| by
        rw [Finset.card_insert_of_notMem nx, sz, show (G.neighborFinset x).card = 3 from reg x]
    have hy : y ∈ insert x (G.neighborFinset x) := by rw [he]; simp
    exact (G.mem_neighborFinset ..).mp ((Finset.mem_insert.mp hy).resolve_left ne.symm)
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨b,c,d,bc,bd,cd,ab,ac,ad⟩ := neighbors3 reg a
  exact closeRing (by omega : 3 ≤ Fintype.card V) (x := a)
    ⟨[b,c,d],⟨ab,all b c bc,all c d cd,ad.symm⟩,
      by simp [ab.ne,ac.ne,ad.ne,bc,bd,cd],by simp [sz]⟩

private lemma getSquare (sz : 6 ≤ Fintype.card V) (le : Fintype.card V ≤ 8)
    (reg : G.IsRegularOfDegree 3) (tf : free G) : square G := by
  by_contra ns
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨b,c,d,bc,bd,cd,ab,ac,ad⟩ := neighbors3 reg a
  have branch : ∀ x, G.Adj a x → ∃ u v, u ≠ v ∧ u ≠ a ∧ v ≠ a ∧ G.Adj x u ∧ G.Adj x v := by
    intro x ax
    obtain ⟨u,v,w,uv,uw,vw,xu,xv,xw⟩ := neighbors3 reg x
    by_cases e : u = a
    · exact ⟨v,w,vw,by grind,by grind,xv,xw⟩
    by_cases f : v = a
    · exact ⟨u,w,uw,e,by grind,xu,xw⟩
    exact ⟨u,v,uv,e,f,xu,xv⟩
  obtain ⟨p,q,pq,pa,qa,bp,bq⟩ := branch b ab
  obtain ⟨r,s,rs,ra,sa,cr,cs⟩ := branch c ac
  obtain ⟨t,u,tu,ta,ua,dt,du⟩ := branch d ad
  have gap : ∀ x y z, G.Adj a x → G.Adj x y → G.Adj a z → y ≠ z := by
    rintro x y _ ax xy az rfl
    exact tf ⟨a,x,y,ax,xy,az.symm⟩
  have sep : ∀ x y z w, G.Adj a x → G.Adj x y → G.Adj a z → G.Adj z w →
      x ≠ z → y ≠ a → y ≠ w := by
    rintro x y z _ ax xy az zw xz ya rfl
    exact ns ⟨a,x,y,z,ya.symm,xz,ax,xy,zw.symm,az.symm⟩
  have na := ab.ne
  have nb := ac.ne
  have nc := ad.ne
  have npb := gap b p b ab bp ab
  have npc := gap b p c ab bp ac
  have npd := gap b p d ab bp ad
  have npr := sep b p c r ab bp ac cr bc pa
  have nps := sep b p c s ab bp ac cs bc pa
  have npt := sep b p d t ab bp ad dt bd pa
  have npu := sep b p d u ab bp ad du bd pa
  have nqb := gap b q b ab bq ab
  have nqc := gap b q c ab bq ac
  have nqd := gap b q d ab bq ad
  have nqr := sep b q c r ab bq ac cr bc qa
  have nqs := sep b q c s ab bq ac cs bc qa
  have nqt := sep b q d t ab bq ad dt bd qa
  have nqu := sep b q d u ab bq ad du bd qa
  have nrb := gap c r b ac cr ab
  have nrc := gap c r c ac cr ac
  have nrd := gap c r d ac cr ad
  have nrt := sep c r d t ac cr ad dt cd ra
  have nru := sep c r d u ac cr ad du cd ra
  have nsb := gap c s b ac cs ab
  have nsc := gap c s c ac cs ac
  have nsd := gap c s d ac cs ad
  have nst := sep c s d t ac cs ad dt cd sa
  have nsu := sep c s d u ac cs ad du cd sa
  have ntb := gap d t b ad dt ab
  have ntc := gap d t c ad dt ac
  have ntd := gap d t d ad dt ad
  have nub := gap d u b ad du ab
  have nuc := gap d u c ad du ac
  have nud := gap d u d ad du ad
  have nd : [a,b,c,d,p,q,r,s,t,u].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  have h := Finset.card_le_univ ([a,b,c,d,p,q,r,s,t,u].toFinset)
  rw [List.toFinset_card_of_nodup nd] at h
  simp at h
  omega

private lemma squarePort (reg : G.IsRegularOfDegree 3) (tf : free G)
    {a b c d : V} (bd : b ≠ d) (ab : G.Adj a b) (bc : G.Adj b c) (da : G.Adj d a) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ G.Adj a x ∧
      ∀ v, G.Adj a v → v = b ∨ v = d ∨ v = x := by
  obtain ⟨x,xb,xd,ax,h⟩ := third reg ab da.symm bd
  exact ⟨x,ax.ne.symm,xb,fun e => tf ⟨a,b,c,ab,bc,by rw [← e]; exact ax.symm⟩,xd,ax,h⟩

private lemma completeList {l : List V} (nd : l.Nodup)
    (sz : Fintype.card V = l.length + 2) :
    ∃ x y, (x :: y :: l).Nodup ∧ ∀ v : V, v ∈ x :: y :: l := by
  obtain ⟨y,hy⟩ := bound (show l.toFinset.card < Fintype.card V by
    rw [List.toFinset_card_of_nodup nd]; omega)
  have ny := List.nodup_cons.mpr ⟨List.mem_toFinset.not.mp hy,nd⟩
  obtain ⟨x,hx⟩ := bound (show (y :: l).toFinset.card < Fintype.card V by
    rw [List.toFinset_card_of_nodup ny,List.length_cons]; omega)
  have nx := List.nodup_cons.mpr ⟨List.mem_toFinset.not.mp hx,ny⟩
  exact ⟨x,y,nx,fullList nx (by simp [sz])⟩


-- The only possible neighbors are two square vertices and three outside vertices.
private lemma outsideBounds (reg : G.IsRegularOfDegree 3) (v a b x y z : V)
    (P Q : Prop) (h : ∀ w, G.Adj v w →
      (w = a ∧ P) ∨ (w = b ∧ Q) ∨ w = x ∨ w = y ∨ w = z) :
    (G.Adj v x ∨ G.Adj v y ∨ G.Adj v z) ∧
    ((¬ P ∨ ¬ Q) → (G.Adj v x ∨ G.Adj v y) ∧
      (G.Adj v x ∨ G.Adj v z) ∧ (G.Adj v y ∨ G.Adj v z)) ∧
    (¬ P → ¬ Q → G.Adj v x ∧ G.Adj v y ∧ G.Adj v z) := by
  obtain ⟨i,j,k,ij,ik,jk,vi,vj,vk⟩ := neighbors3 reg v
  have hi := h i vi
  have hj := h j vj
  have hk := h k vk
  clear h
  grind (splits := 1000)


private lemma smallFree (sz : Fintype.card V = 6 ∨ Fintype.card V = 8)
    (reg : G.IsRegularOfDegree 3) (tf : free G) : ham G := by
  obtain ⟨a,b,c,d,ac,bd,ab,bc,cd,da⟩ := getSquare (by omega) (by omega) reg tf
  obtain ⟨x,xa,xb,xc,xd,ax,ha⟩ := squarePort reg tf bd ab bc da
  obtain ⟨y,yb,yc,yd,ya,by',hb⟩ := squarePort reg tf ac.symm bc cd ab
  obtain ⟨p,pc,pd,pa,pb,cp,hc⟩ := squarePort reg tf bd.symm cd da bc
  obtain ⟨q,qd,qa,qb,qc,dq,hd⟩ := squarePort reg tf ac da ab cd
  have xy : x ≠ y := fun e => tf ⟨a,b,y,ab,by',by rw [← e]; exact ax.symm⟩
  have yp : y ≠ p := fun e => tf ⟨b,c,p,bc,cp,by rw [← e]; exact by'.symm⟩
  have pq : p ≠ q := fun e => tf ⟨c,d,q,cd,dq,by rw [← e]; exact cp.symm⟩
  have xq : x ≠ q := fun e => tf ⟨d,a,x,da,ax,by rw [e]; exact dq.symm⟩
  have nd : [x,y,a,b,c,d].Nodup := by
    simp [xy,xa,xb,xc,xd,ya,yb,yc,yd,ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne]
  rcases sz with sz|sz
  · have all := fullList nd (by simp [sz])
    have hp := all p
    have hq := all q
    simp at hp hq
    have ep : p = x := by grind
    have eq : q = y := by grind
    subst p; subst q
    exact closeRing (by omega : 3 ≤ Fintype.card V) (x := a)
      ⟨[x,c,b,y,d],⟨ax,cp.symm,bc.symm,by',dq.symm,da⟩,
        by simp at nd ⊢; grind,by simp [sz]⟩
  obtain ⟨z,w,n8,all⟩ := completeList nd (by simp [sz])
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at n8
  simp only [List.mem_cons,List.not_mem_nil] at all
  have hp : p = x ∨ p = z ∨ p = w := by specialize all p; grind
  have hq : q = y ∨ q = z ∨ q = w := by specialize all q; grind
  have Bx := outsideBounds reg x a c y z w (True) (p = x) (by
    intro u e
    have eu := e.symm
    have nu := e.ne
    have mem := all u
    have ea : u = a → x = b ∨ x = d ∨ x = x := fun h => ha _ (h ▸ eu)
    have eb : u = b → x = c ∨ x = a ∨ x = y := fun h => hb _ (h ▸ eu)
    have ec : u = c → x = d ∨ x = b ∨ x = p := fun h => hc _ (h ▸ eu)
    have ed : u = d → x = a ∨ x = c ∨ x = q := fun h => hd _ (h ▸ eu)
    grind)
  have By := outsideBounds reg y b d x z w (True) (q = y) (by
    intro u e
    have eu := e.symm
    have nu := e.ne
    have mem := all u
    have ea : u = a → y = b ∨ y = d ∨ y = x := fun h => ha _ (h ▸ eu)
    have eb : u = b → y = c ∨ y = a ∨ y = y := fun h => hb _ (h ▸ eu)
    have ec : u = c → y = d ∨ y = b ∨ y = p := fun h => hc _ (h ▸ eu)
    have ed : u = d → y = a ∨ y = c ∨ y = q := fun h => hd _ (h ▸ eu)
    grind)
  have Bz := outsideBounds reg z c d x y w (p = z) (q = z) (by
    intro u e
    have eu := e.symm
    have nu := e.ne
    have mem := all u
    have ea : u = a → z = b ∨ z = d ∨ z = x := fun h => ha _ (h ▸ eu)
    have eb : u = b → z = c ∨ z = a ∨ z = y := fun h => hb _ (h ▸ eu)
    have ec : u = c → z = d ∨ z = b ∨ z = p := fun h => hc _ (h ▸ eu)
    have ed : u = d → z = a ∨ z = c ∨ z = q := fun h => hd _ (h ▸ eu)
    grind)
  have Bw := outsideBounds reg w c d x y z (p = w) (q = w) (by
    intro u e
    have eu := e.symm
    have nu := e.ne
    have mem := all u
    have ea : u = a → w = b ∨ w = d ∨ w = x := fun h => ha _ (h ▸ eu)
    have eb : u = b → w = c ∨ w = a ∨ w = y := fun h => hb _ (h ▸ eu)
    have ec : u = c → w = d ∨ w = b ∨ w = p := fun h => hc _ (h ▸ eu)
    have ed : u = d → w = a ∨ w = c ∨ w = q := fun h => hd _ (h ▸ eu)
    grind)
  have revxy : G.Adj y x ↔ G.Adj x y := ⟨Adj.symm,Adj.symm⟩
  have revxz : G.Adj z x ↔ G.Adj x z := ⟨Adj.symm,Adj.symm⟩
  have revxw : G.Adj w x ↔ G.Adj x w := ⟨Adj.symm,Adj.symm⟩
  have revyz : G.Adj z y ↔ G.Adj y z := ⟨Adj.symm,Adj.symm⟩
  have revyw : G.Adj w y ↔ G.Adj y w := ⟨Adj.symm,Adj.symm⟩
  have revzw : G.Adj w z ↔ G.Adj z w := ⟨Adj.symm,Adj.symm⟩
  simp only [revyz,revxy,revxz,revxw,revyw,revzw] at By Bz Bw
  have Tx : ¬ (G.Adj y z ∧ G.Adj y w ∧ G.Adj z w) :=
    fun h => tf ⟨y,z,w,h.1,h.2.2,h.2.1.symm⟩
  have Ty : ¬ (G.Adj x z ∧ G.Adj x w ∧ G.Adj z w) :=
    fun h => tf ⟨x,z,w,h.1,h.2.2,h.2.1.symm⟩
  have Tz : ¬ (G.Adj x y ∧ G.Adj x w ∧ G.Adj y w) :=
    fun h => tf ⟨x,y,w,h.1,h.2.2,h.2.1.symm⟩
  have Tw : ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) :=
    fun h => tf ⟨x,y,z,h.1,h.2.2,h.2.1.symm⟩
  have cyc : (G.Adj y z ∧ G.Adj z w ∧ G.Adj x w) ∨
      (G.Adj y w ∧ G.Adj z w ∧ G.Adj x z) ∨
      (q = z ∧ G.Adj y z ∧ G.Adj y w ∧ G.Adj x w) ∨
      (q = w ∧ G.Adj y w ∧ G.Adj y z ∧ G.Adj x z) := by
    clear all ha hb hc hd
    grind (splits := 2000)
  apply closeRing (by omega : 3 ≤ Fintype.card V) (x := a)
  rcases cyc with ⟨h,i,j⟩|⟨h,i,j⟩|⟨eq,h,i,j⟩|⟨eq,h,i,j⟩
  · exact ⟨[d,c,b,y,z,w,x],⟨da.symm,cd.symm,bc.symm,by',h,i,j.symm,ax.symm⟩,
      by simp; grind,by simp [sz]⟩
  · exact ⟨[d,c,b,y,w,z,x],⟨da.symm,cd.symm,bc.symm,by',h,i.symm,j.symm,ax.symm⟩,
      by simp; grind,by simp [sz]⟩
  · rw [← eq] at h
    exact ⟨[b,c,d,q,y,w,x],⟨ab,bc,cd,dq,h.symm,i,j.symm,ax.symm⟩,
      by simp; grind,by simp [sz]⟩
  · rw [← eq] at h
    exact ⟨[b,c,d,q,y,z,x],⟨ab,bc,cd,dq,h.symm,i,j.symm,ax.symm⟩,
      by simp; grind,by simp [sz]⟩


private lemma smallOrder (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 4) (sz : Fintype.card V = 2*m)
    (hc : IsKVertexConnected G 3) (reg : G.IsRegularOfDegree 3) : ham G := by
  induction m using Nat.strong_induction_on generalizing V with
  | h m ih =>
    by_cases e : m = 2
    · exact four (by omega) reg
    by_cases tf : free G
    · exact smallFree (by omega) reg tf
    unfold free at tf
    obtain ⟨a,b,c,ab,bc,ca⟩ := not_not.mp tf
    obtain ⟨D⟩ := triangle (by omega) hc reg ab bc ca
    classical
    have ord := D.order
    apply D.lift (by omega)
    exact ih (m-1) (by omega) (by omega) (by omega) (by omega)
      (D.connected (by omega) hc) (D.regular reg)

private lemma relabel {m : ℕ} (sz : Fintype.card V = 2*m)
    (hc : IsKVertexConnected G 3) (reg : G.IsRegularOfDegree 3) (hp : IsPlanar G)
    (solve : ∀ H : SimpleGraph (Fin (2*m)), ∀ [DecidableRel H.Adj],
      IsKVertexConnected H 3 → H.IsRegularOfDegree 3 → IsPlanar H → ham H) : ham G := by
  classical
  let e : Fin (2*m) ≃ V := (Fintype.equivFinOfCardEq sz).symm
  let H : SimpleGraph (Fin (2*m)) := G.comap e
  let f : H ≃g G := { toEquiv := e, map_rel_iff' := by intro x y; rfl }
  obtain ⟨x,c,h⟩ := solve H (iso_isKVertexConnected f hc)
    (iso_isRegularOfDegree f reg) (iso_isPlanar f hp)
  exact ⟨f x,c.map f.toHom,iso_isHamiltonianCycle f h⟩

private theorem parent_iff_children : OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2.H1 ↔ (H1 ∧ H2) := by
  constructor
  · intro h
    constructor <;> intro m lo hi G inst hc reg hp _ _ <;>
      exact h m (by omega) hi G hc reg hp
  rintro ⟨one,two⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro lo hi G inst hc reg hp
    have sz : Fintype.card (Fin (2*m)) = 2*m := Fintype.card_fin _
    by_cases sm : m ≤ 4
    · exact smallOrder m lo sm sz hc reg
    by_cases tf : free G
    · by_cases sq : square G
      · exact one m (by omega) hi G hc reg hp tf sq
      · exact two m (by omega) hi G hc reg hp tf sq
    unfold free at tf
    obtain ⟨a,b,c,ab,bc,ca⟩ := not_not.mp tf
    obtain ⟨D⟩ := triangle (by omega) hc reg ab bc ca
    classical
    have ord := D.order
    apply D.lift (by omega)
    exact relabel (m := m-1) (by omega) (D.connected (by omega) hc)
      (D.regular reg) (D.planar hp) (ih (m-1) (by omega) (by omega) (by omega))

end Helpers

theorem main : H1 → H2 → OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2.H1 :=
  fun h₁ h₂ => parent_iff_children.mpr ⟨h₁,h₂⟩

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H1_R1
