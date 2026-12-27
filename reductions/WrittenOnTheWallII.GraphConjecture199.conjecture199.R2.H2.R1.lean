import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# WOWII 199 H2: independence after degree-sum closure

We reuse the accepted path closure of erubboli (PR #363814) and
the Chvátal–Erdős traceability proof by ali-hamdan-007 from the accepted R1.H2.R1
reduction. The latter is included below because the parent-first
submission format disallows an additional sibling import.

Accepted source snapshot (Apache-2.0):
https://github.com/lefttosolve2/open-math-agents/blob/d444a7f51545bd8af8d563a8baa3c229b022040b/reductions/WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.lean
The connected-after-deletion lemma comes from the accepted R1 reduction by ali-hamdan-007.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2_H2_R1
open SimpleGraph
open scoped Classical

namespace Parent
export OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2 (insert_safe conn_mono)
end Parent

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Removing fewer vertices than the vertex connectivity leaves a connected graph. -/
theorem connected_of_card_lt_vertexConnectivity (T : Finset V)
    (hT : T.card < vertexConnectivity G) :
    (G.induce ((T : Set V)ᶜ)).Connected := by
  classical
  by_contra hn
  have hk : vertexConnectivity G ≤ T.card := by
    unfold vertexConnectivity
    split_ifs
    · omega
    · exact csInf_le' ⟨T, rfl, Or.inl hn⟩
  omega


end

section

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

private theorem chain_join {L R : List V} {x y : V}
    (hL : L.IsChain G.Adj) (hR : R.IsChain G.Adj)
    (hx : L.getLast? = some x) (hy : R.head? = some y) (hxy : G.Adj x y) :
    (L ++ R).IsChain G.Adj := by
  apply hL.append hR
  intro a ha b hb
  have he : x = a := by simpa [hx] using ha
  have he' : y = b := by simpa [hy] using hb
  exact he ▸ he' ▸ hxy

/-- A longest vertex list may be chosen by maximizing its length. -/
theorem exists_longest_chain [Fintype V] [Nonempty V] :
    ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length := by
  classical
  let T : Set ℕ := {n | ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = n}
  have hf : T.Finite := (Set.finite_le_nat (Fintype.card V)).subset (by
    rintro _ ⟨l,hl,_,rfl⟩
    change l.length ≤ _
    simpa only [List.toFinset_card_of_nodup hl] using card_le_univ l.toFinset)
  let x : V := Classical.choice (inferInstance : Nonempty V)
  obtain ⟨n,⟨L,hn,hc,hlen⟩,hmax⟩ := hf.exists_maximal
    ⟨1,[x],by simp,List.IsChain.singleton x,rfl⟩
  refine ⟨L,?_,hn,hc,?_⟩
  · intro he
    have hh : n ≤ 1 → 1 ≤ n := hmax ⟨[x],by simp,List.IsChain.singleton x,rfl⟩
    simp [he] at hlen
    omega
  · intro Q hQn hQc
    have hh := hmax ⟨Q,hQn,hQc,rfl⟩
    omega

/-- Neither endpoint of a longest path has a neighbor off the path. -/
theorem longest_chain_endpoints {L : List V} (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    {x : V} (hx : x ∉ L) :
    (∀ a ∈ L.head?, ¬ G.Adj a x) ∧ (∀ a ∈ L.getLast?, ¬ G.Adj a x) := by
  constructor
  · intro a ha hax
    have h := hm (x :: L) (List.nodup_cons.mpr ⟨hx,hn⟩) (hc.cons (by
      intro b hb
      rw [ha] at hb
      have he : a = b := by simpa using hb
      exact he ▸ hax.symm))
    simp at h
  · intro a ha hax
    have hn' : (L ++ [x]).Nodup := by
      refine List.nodup_append.mpr ⟨hn,by simp,?_⟩
      intro y hy z hz
      have he : z = x := by simpa using hz
      exact fun h => hx ((h.trans he) ▸ hy)
    have hc' := chain_join hc (List.IsChain.singleton x)
      ha (by simp : ([x] : List V).head? = some x) hax
    have h := hm (L ++ [x]) hn' hc'
    simp at h

/-- The start of a longest path cannot see the successor of a vertex with an
off-path neighbor. -/
theorem longest_chain_head_misses_successor (P B : List V) (a x y c : V)
    (hhead : (P ++ x :: y :: B).head? = some a)
    (hn : (P ++ x :: y :: B).Nodup) (hc : (P ++ x :: y :: B).IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ (P ++ x :: y :: B).length)
    (hco : c ∉ P ++ x :: y :: B) (hxc : G.Adj x c) : ¬ G.Adj a y := by
  intro hay
  let A := P ++ [x]
  let D := y :: B
  have hsplit : A ++ D = P ++ x :: y :: B := by simp [A,D,List.append_assoc]
  have hAn : A.Nodup := (hsplit ▸ hn : (A ++ D).Nodup).of_append_left
  have hDn : D.Nodup := (hsplit ▸ hn : (A ++ D).Nodup).of_append_right
  have hAc : A.IsChain G.Adj := (hsplit ▸ hc : (A ++ D).IsChain G.Adj).left_of_append
  have hDc : D.IsChain G.Adj := (hsplit ▸ hc : (A ++ D).IsChain G.Adj).right_of_append
  have hAl : A.getLast? = some x := by simp [A]
  have hAh : A.head? = some a := by
    have hAne : A ≠ [] := by simp [A]
    rw [← List.head?_append_of_ne_nil _ hAne, hsplit, hhead]
  have hR : A.reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (hAc.imp fun _ _ h => h.symm)
  have hR' : (A.reverse ++ D).IsChain G.Adj :=
    chain_join hR hDc (by simpa using hAh) rfl hay
  have hc' : (c :: (A.reverse ++ D)).IsChain G.Adj := by
    apply hR'.cons
    intro z hz
    have hAne : A.reverse ≠ [] := by simp [A]
    rw [List.head?_append_of_ne_nil _ hAne, List.head?_reverse, hAl] at hz
    have he : x = z := by simpa using hz
    exact he ▸ hxc.symm
  have hn' : (A.reverse ++ D).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hAn,hDn,?_⟩
    intro u hu z hz
    exact (List.nodup_append.mp (hsplit ▸ hn : (A ++ D).Nodup)).2.2
      u (List.mem_reverse.mp hu) z hz
  have hcc : c ∉ A.reverse ++ D := by
    simpa only [List.mem_append,List.mem_reverse,hsplit.symm] using hco
  have hh := hm _ (List.nodup_cons.mpr ⟨hcc,hn'⟩) hc'
  rw [← hsplit] at hh
  simp at hh

/-- An off-path connecting path may replace any split into two consecutive
pieces, contradicting maximality. -/
theorem longest_chain_no_detour_gap {A D M : List V} {x y c d : V}
    (hAn : A.Nodup) (hDn : D.Nodup) (hMn : M.Nodup)
    (hAc : A.IsChain G.Adj) (hDc : D.IsChain G.Adj) (hMc : M.IsChain G.Adj)
    (hAD : A.Disjoint D) (hAM : A.Disjoint M) (hMD : M.Disjoint D)
    (hAl : A.getLast? = some x) (hDh : D.head? = some y)
    (hMh : M.head? = some c) (hMl : M.getLast? = some d)
    (hxc : G.Adj x c) (hdy : G.Adj d y)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ (A ++ D).length) : False := by
  have hAMn := hAn.append hMn hAM
  have hAMc := chain_join hAc hMc hAl hMh hxc
  have hAMl : (A ++ M).getLast? = some d := by simp [hMl]
  have hAMD : (A ++ M).Disjoint D := by
    intro z hz hz'
    exact (List.mem_append.mp hz).elim (fun h => hAD h hz') (fun h => hMD h hz')
  have h := hm ((A ++ M) ++ D) (hAMn.append hDn hAMD)
    (chain_join hAMc hDc hAMl hDh hdy)
  have hne : M ≠ [] := by intro he; simp [he] at hMh
  have hp : 0 < M.length := List.length_pos_iff.mpr hne
  simp only [List.length_append] at h
  omega

/-- The successors of two separated attachments cannot see each other. A
detour joins the attachments and the intervening piece is traversed backwards. -/
theorem longest_chain_no_detour_chord {A B D M : List V} {x y z t c d : V}
    (hA : A.getLast? = some x) (hB : B.head? = some y) (hB' : B.getLast? = some z)
    (hD : D.head? = some t) (hM : M.head? = some c) (hM' : M.getLast? = some d)
    (hn : ((A ++ B) ++ D).Nodup) (hc : ((A ++ B) ++ D).IsChain G.Adj)
    (hMn : M.Nodup) (hMc : M.IsChain G.Adj)
    (hdis : M.Disjoint ((A ++ B) ++ D)) (hxc : G.Adj x c) (hdz : G.Adj d z)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj →
      Q.length ≤ ((A ++ B) ++ D).length) : ¬ G.Adj y t := by
  intro hyt
  have hAc := hc.left_of_append.left_of_append
  have hBc := hc.left_of_append.right_of_append
  have hDc := hc.right_of_append
  have hR : B.reverse.IsChain G.Adj := List.isChain_reverse.mpr (hBc.imp fun _ _ h => h.symm)
  have hAMc := chain_join hAc hMc hA hM hxc
  have hAMl : (A ++ M).getLast? = some d := by simp [hM']
  have hARc := chain_join hAMc hR hAMl (by simpa using hB') hdz
  have hARl : ((A ++ M) ++ B.reverse).getLast? = some y := by simp [hB]
  have hnewc := chain_join hARc hDc hARl hD hyt
  have hperm : (((A ++ M) ++ B.reverse) ++ D).Perm (((A ++ B) ++ D) ++ M) := by
    calc
      (((A ++ M) ++ B.reverse) ++ D).Perm (((A ++ M) ++ B) ++ D) :=
        ((List.reverse_perm B).append_left (A ++ M)).append_right D
      _ = A ++ (M ++ (B ++ D)) := by simp [List.append_assoc]
      (A ++ (M ++ (B ++ D))).Perm (A ++ ((B ++ D) ++ M)) := (show (M ++ (B ++ D)).Perm ((B ++ D) ++ M) from List.perm_append_comm).append_left A
      _ = (((A ++ B) ++ D) ++ M) := by simp [List.append_assoc]
  have hnewn := hperm.nodup_iff.mpr (hn.append hMn hdis.symm)
  have h := hm _ hnewn hnewc
  have hne : M ≠ [] := by intro he; simp [he] at hM
  have hp : 0 < M.length := List.length_pos_iff.mpr hne
  simp only [List.length_append,List.length_reverse] at h
  omega

end

section

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private theorem pathSuccGivesMem {L : List V} {x y : V} (h : (∃ P B : List _, L = P ++ x :: y :: B)) :
    x ∈ L ∧ y ∈ L := by
  obtain ⟨P,B,rfl⟩ := h
  simp

omit [Fintype V] in
private theorem pathSuccIndex {L : List V} (hn : L.Nodup) {x y : V}
    (h : (∃ P B : List _, L = P ++ x :: y :: B)) : L.idxOf y = L.idxOf x + 1 := by
  obtain ⟨P,B,rfl⟩ := h
  have hp := List.nodup_append.mp hn
  have hx : x ∉ P := fun h => hp.2.2 x h x (by simp) rfl
  have hy : y ∉ P := fun h => hp.2.2 y h y (by simp) rfl
  have hxy : x ≠ y := fun h => (List.nodup_cons.mp hp.2.1).1 (by simp [h])
  rw [List.idxOf_append_of_notMem hx,List.idxOf_append_of_notMem hy]
  simp [List.idxOf_cons_ne _ hxy]

omit [Fintype V] in
private theorem eq_of_same_idx {L : List V} {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) (h : L.idxOf x = L.idxOf y) : x = y := by
  have hx' := List.getElem?_idxOf hx
  have hy' := List.getElem?_idxOf hy
  rw [h,hy'] at hx'
  exact (Option.some.inj hx').symm

omit [Fintype V] in
private theorem pathSuccRightUnique {L : List V} (hn : L.Nodup) {x y z : V}
    (h : (∃ P B : List _, L = P ++ x :: y :: B)) (h' : (∃ P B : List _, L = P ++ x :: z :: B)) : y = z :=
  eq_of_same_idx (pathSuccGivesMem h).2 (pathSuccGivesMem h').2
    ((pathSuccIndex hn h).trans (pathSuccIndex hn h').symm)

omit [Fintype V] in
private theorem pathSuccLeftUnique {L : List V} (hn : L.Nodup) {x y z : V}
    (h : (∃ P B : List _, L = P ++ x :: z :: B)) (h' : (∃ P B : List _, L = P ++ y :: z :: B)) : x = y := by
  apply eq_of_same_idx (pathSuccGivesMem h).1 (pathSuccGivesMem h').1
  have hx := pathSuccIndex hn h
  have hy := pathSuccIndex hn h'
  omega

omit [Fintype V] [DecidableEq V] in
private theorem outside_path_list {C : Set V} (hc : (G.induce C).Connected)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.head? = some a ∧
      L.getLast? = some b ∧ (∀ x ∈ L, x ∈ C) := by
  obtain ⟨p,hp⟩ := (hc ⟨a,ha⟩ ⟨b,hb⟩).exists_isPath
  let q := p.map (SimpleGraph.Embedding.induce C).toHom
  refine ⟨q.support, ?_, q.isChain_adj_support, ?_, ?_, ?_⟩
  · rw [Walk.support_map]
    exact hp.support_nodup.map Subtype.val_injective
  · rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
    rfl
  · rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
    rfl
  · intro x hx
    rw [Walk.support_map,List.mem_map] at hx
    obtain ⟨z,_,rfl⟩ := hx
    exact z.property

/-- A vertex separator surrounding an off-path component has at least κ
vertices. -/
theorem longest_chain_attachment_card (L : List V) (C : Set V) (a : V)
    (hC : C.Nonempty) (hdis : ∀ x ∈ C, x ∉ L)
    (hclosed : ∀ x ∈ C, ∀ y ∉ L, G.Adj x y → y ∈ C)
    (ha : a ∈ L) (hna : ∀ x ∈ C, ¬ G.Adj a x)
    (S : Finset V) (hS : ∀ x, x ∈ S ↔ x ∈ L ∧ ∃ y ∈ C, G.Adj x y) :
    vertexConnectivity G ≤ S.card := by
  by_contra! hlt
  have hConn := connected_of_card_lt_vertexConnectivity S hlt
  obtain ⟨c,hc⟩ := hC
  have hcs : c ∉ S := fun h => hdis c hc ((hS c).mp h).1
  have has : a ∉ S := by
    intro hs
    obtain ⟨_,hx,hax⟩ := ((hS a).mp hs).2
    exact hna _ hx hax
  let W := ↥((S : Set V)ᶜ)
  let K := G.induce ((S : Set V)ᶜ)
  let c' : W := ⟨c,hcs⟩
  let a' : W := ⟨a,has⟩
  have chain_closed {y : W} (hy : Relation.ReflTransGen K.Adj c' y) : y.val ∈ C := by
    induction hy with
    | refl => exact hc
    | tail _ hxy ih =>
      rename_i x y _
      have he : G.Adj x.val y.val := hxy
      have hyL : y.val ∉ L := fun h => y.property ((hS y.val).mpr ⟨h,x.val,ih,he.symm⟩)
      exact hclosed _ ih _ hyL he
  exact hdis a (chain_closed ((K.reachable_iff_reflTransGen _ _).mp (hConn c' a'))) ha

omit [Fintype V] [DecidableEq V] in
private theorem pathSucc_of_attachment {L : List V} {C : Set V} {x : V}
    (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    (hdis : ∀ x ∈ C, x ∉ L) (hx : x ∈ L) (hxc : ∃ c ∈ C, G.Adj x c) :
    ∃ y, (∃ P B : List _, L = P ++ x :: y :: B) := by
  obtain ⟨P,B,hL⟩ := List.append_of_mem hx
  obtain ⟨c,hcC,hAdj⟩ := hxc
  cases B with
  | nil =>
    have hl : L.getLast? = some x := by simp [hL]
    exact ((longest_chain_endpoints hn hc hm (hdis c hcC)).2 _ hl hAdj).elim
  | cons y B => exact ⟨y,P,B,hL⟩

omit [Fintype V] [DecidableEq V] in
private theorem pathSucc_not_attachment {L : List V} {C : Set V} {x y : V}
    (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    (hC : (G.induce C).Connected) (hdis : ∀ x ∈ C, x ∉ L)
    (hs : (∃ P B : List _, L = P ++ x :: y :: B)) (hx : ∃ c ∈ C, G.Adj x c) :
    ¬ ∃ d ∈ C, G.Adj y d := by
  intro hy
  obtain ⟨P,B,rfl⟩ := hs
  obtain ⟨c,hcC,hxc⟩ := hx
  obtain ⟨d,hdC,hyd⟩ := hy
  obtain ⟨M,hMn,hMc,hMh,hMl,hMC⟩ := outside_path_list hC hcC hdC
  let A := P ++ [x]
  let D := y :: B
  have hL : A ++ D = P ++ x :: y :: B := by simp [A,D,List.append_assoc]
  have hADn : (A ++ D).Nodup := by rwa [hL]
  have hADc : (A ++ D).IsChain G.Adj := by rwa [hL]
  have hDM : M.Disjoint (A ++ D) := by
    intro z hz hz'
    exact hdis z (hMC z hz) (hL ▸ hz')
  exact longest_chain_no_detour_gap hADn.of_append_left hADn.of_append_right hMn
    hADc.left_of_append hADc.right_of_append hMc hADn.disjoint
    (fun _ ha hm => hDM hm (List.mem_append_left _ ha))
    (fun _ hm hd => hDM hm (List.mem_append_right _ hd))
    (by simp [A]) rfl hMh hMl hxc hyd.symm (by rw [hL]; exact hm)

omit [Fintype V] in
private theorem pathSucc_pair_no_adjacency_aux {L : List V} {C : Set V} {x x' y y' : V}
    (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    (hC : (G.induce C).Connected) (hdis : ∀ x ∈ C, x ∉ L)
    (hs : (∃ P B : List _, L = P ++ x :: y :: B)) (hs' : (∃ P B : List _, L = P ++ x' :: y' :: B))
    (hx : ∃ c ∈ C, G.Adj x c) (hx' : ∃ d ∈ C, G.Adj x' d)
    (hind : L.idxOf x < L.idxOf x') :
    ¬ G.Adj y y' := by
  have hney : x' ≠ y := fun he => pathSucc_not_attachment hn hc hm hC hdis hs hx (he ▸ hx')
  have hne : x' ≠ x := fun he => (Nat.ne_of_lt hind) (congrArg L.idxOf he).symm
  obtain ⟨P,B,hP⟩ := hs
  have hmem := (pathSuccGivesMem hs').1
  have hnod : (P ++ x :: y :: B).Nodup := hP ▸ hn
  have hnot : x' ∉ P := by
    intro hp
    have hxP : x ∉ P := fun h =>
      (List.nodup_append.mp hnod).2.2 _ h _ (by simp) rfl
    have hxi : L.idxOf x = P.length := by
      rw [hP,List.idxOf_append_of_notMem hxP]
      simp
    have hl : P.idxOf x' < P.length := List.idxOf_lt_length_iff.mpr hp
    rw [hxi,hP,List.idxOf_append_of_mem hp] at hind
    omega
  have hxB : x' ∈ B := by
    rw [hP,List.mem_append,List.mem_cons,List.mem_cons] at hmem
    exact ((hmem.resolve_left hnot).resolve_left hne).resolve_left hney
  obtain ⟨Q,R,hBR⟩ := List.append_of_mem hxB
  have hR : R ≠ [] := by
    intro he
    have hl : L.getLast? = some x' := by
      rw [hP,hBR,he]
      simp [List.getLast?_cons]
    obtain ⟨d,hd,hdx⟩ := hx'
    exact (longest_chain_endpoints hn hc hm (hdis d hd)).2 _ hl hdx
  cases R with
  | nil => contradiction
  | cons t D =>
    let A := P ++ [x]
    let B' := (y :: Q) ++ [x']
    have hEq : L = (A ++ B') ++ t :: D := by
      simp only [hP,hBR,A,B',List.append_assoc,List.cons_append,List.nil_append]
    have hsT : (∃ P B : List _, L = P ++ x' :: t :: B) := by
      refine ⟨P ++ [x,y] ++ Q,D,?_⟩
      simp [hP,hBR,List.append_assoc]
    have he : t = y' := pathSuccRightUnique hn hsT hs'
    obtain ⟨c,hcC,hxc⟩ := hx
    obtain ⟨d,hdC,hxd⟩ := hx'
    obtain ⟨M,hMn,hMc,hMh,hMl,hMC⟩ := outside_path_list hC hcC hdC
    have hdisM : M.Disjoint ((A ++ B') ++ t :: D) :=
      fun z hz hz' => hdis z (hMC z hz) (hEq.symm ▸ hz')
    rw [← he]
    exact longest_chain_no_detour_chord (by simp [A]) (by simp [B'])
      (by change ((y :: Q) ++ [x']).getLast? = some x';
          simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or])
      rfl hMh hMl (hEq ▸ hn) (hEq ▸ hc) hMn hMc hdisM hxc hxd.symm
      (by rw [← hEq]; exact hm)

/-- A longest path with an outside component forces an independent set of at
least two more vertices than the vertex connectivity. -/
theorem indepNum_at_least_of_longest_outside (L : List V) (a : V) (C : Set V)
    (hhead : L.head? = some a) (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    (hC : (G.induce C).Connected) (hdis : ∀ x ∈ C, x ∉ L)
    (hclosed : ∀ x ∈ C, ∀ y ∉ L, G.Adj x y → y ∈ C) :
    vertexConnectivity G + 2 ≤ G.indepNum := by
  classical
  let S := L.toFinset.filter (fun x => ∃ y ∈ C, G.Adj x y)
  have hS (x : V) : x ∈ S ↔ x ∈ L ∧ ∃ y ∈ C, G.Adj x y := by simp [S]
  have haL : a ∈ L := List.mem_of_mem_head? hhead
  have hna (x : V) (hx : x ∈ C) : ¬ G.Adj a x :=
    (longest_chain_endpoints hn hc hm (hdis x hx)).1 _ hhead
  obtain ⟨c⟩ := hC.nonempty
  have hκ := longest_chain_attachment_card L C a ⟨c.val,c.property⟩ hdis hclosed haL hna S hS
  have hsucc (x : S) : ∃ y, (∃ P B : List _, L = P ++ x.val :: y :: B) :=
    pathSucc_of_attachment hn hc hm hdis ((hS x.val).mp x.property).1 ((hS x.val).mp x.property).2
  choose f hf using hsucc
  have hfi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact pathSuccLeftUnique hn (hf x) (he ▸ hf y)
  let Y := S.attach.image f
  have hY : Y.card = S.card := by simp [Y,card_image_of_injective _ hfi]
  have hfL (x : V) (hx : x ∈ Y) : x ∈ L := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact (pathSuccGivesMem (hf y)).2
  have hfc (x : V) (hx : x ∈ Y) : ¬ G.Adj x c.val := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    intro he
    exact pathSucc_not_attachment hn hc hm hC hdis (hf y) ((hS y.val).mp y.property).2
      ⟨c.val,c.property,he⟩
  have hfa (x : V) (hx : x ∈ Y) : ¬ G.Adj a x := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    obtain ⟨P,B,hPB⟩ := hf y
    obtain ⟨z,hz,haz⟩ := ((hS y.val).mp y.property).2
    apply longest_chain_head_misses_successor P B a y.val (f y) z
    · rwa [← hPB]
    · rwa [← hPB]
    · rwa [← hPB]
    · rw [← hPB]; exact hm
    · rw [← hPB]; exact hdis z hz
    · exact haz
  have hYa : a ∉ Y := by
    intro he
    obtain ⟨x,_,hfx⟩ := mem_image.mp he
    have hidx := pathSuccIndex hn (hf x)
    rw [hfx] at hidx
    have ha0 : L.idxOf a = 0 := by
      cases L with
      | nil => simp at hhead
      | cons h t =>
        have he : h = a := Option.some.inj hhead
        subst h
        simp
    omega
  have hYc : c.val ∉ Y := fun h => hdis c.val c.property (hfL _ h)
  have hYind : G.IsIndepSet (Y : Set V) := by
    intro x hx y hy hne
    obtain ⟨x',_,rfl⟩ := mem_image.mp hx
    obtain ⟨y',_,rfl⟩ := mem_image.mp hy
    have hxc := ((hS x'.val).mp x'.property).2
    have hyc := ((hS y'.val).mp y'.property).2
    rcases lt_trichotomy (L.idxOf x'.val) (L.idxOf y'.val) with h | h | h
    · exact pathSucc_pair_no_adjacency_aux hn hc hm hC hdis (hf x') (hf y') hxc hyc h
    · have hxy : x' = y' := Subtype.ext (eq_of_same_idx
        (pathSuccGivesMem (hf x')).1 (pathSuccGivesMem (hf y')).1 h)
      exact (hne (congrArg f hxy)).elim
    · exact fun he => pathSucc_pair_no_adjacency_aux hn hc hm hC hdis (hf y') (hf x') hyc hxc h he.symm
  have hI : G.IsIndepSet (↑(insert c.val Y) : Set V) := by
    rw [coe_insert]
    apply Set.Pairwise.insert_of_notMem hYc hYind
    intro x hx
    exact ⟨fun he => hfc x hx he.symm,hfc x hx⟩
  have hca : a ≠ c.val := fun he => hdis c.val c.property (he ▸ haL)
  have haI : a ∉ insert c.val Y := by simp [hca,hYa]
  have hI' : G.IsIndepSet (↑(insert a (insert c.val Y)) : Set V) := by
    rw [coe_insert]
    apply Set.Pairwise.insert_of_notMem haI hI
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨hna _ c.property,fun h => hna _ c.property h.symm⟩
    · exact ⟨hfa x hx,fun h => hfa x hx h.symm⟩
  have hbig := hI'.card_le_indepNum
  rw [card_insert_of_notMem haI,card_insert_of_notMem hYc,hY] at hbig
  omega

/-- The traceability form of the Chvátal–Erdős theorem. -/
theorem hamiltonian_of_indepNum_le_vertexConnectivity_add_one
    (hG : G.Connected) (hα : G.indepNum ≤ vertexConnectivity G + 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let _ : Nonempty V := hG.nonempty
  obtain ⟨L,hLe,hn,hc,hm⟩ := exists_longest_chain (G := G)
  let a := L.head hLe
  have ha : L.head? = some a := List.head?_eq_some_head hLe
  let p := Walk.ofSupport L hLe hc
  have hp : p.support = L := Walk.support_ofSupport hLe hc
  have hpath : p.IsPath := by
    apply Walk.IsPath.mk'
    rwa [hp]
  refine ⟨_,_,p,hpath.isHamiltonian_of_mem ?_⟩
  intro x
  rw [hp]
  by_contra hx
  let T := {x | x ∉ L}
  let K := G.induce T
  let q : T := ⟨x,hx⟩
  let i := K.connectedComponentMk q
  let C : Set V := Subtype.val '' i.supp
  have hdis (z : V) (hz : z ∈ C) : z ∉ L := by
    obtain ⟨y,_,rfl⟩ := hz
    exact y.property
  have hclosed (z : V) (hz : z ∈ C) (y : V) (hy : y ∉ L) (he : G.Adj z y) : y ∈ C := by
    obtain ⟨s,hs,rfl⟩ := hz
    let t : T := ⟨y,hy⟩
    have hst : K.Adj s t := he
    exact ⟨t,i.mem_supp_of_adj_mem_supp hs hst,rfl⟩
  have hC : (G.induce C).Connected := by
    let f : i.supp → C := fun x => ⟨x.val.val,x.val,x.property,rfl⟩
    have hinj : Function.Injective f := by
      intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun x : C => x.val) h))
    have hsurj : Function.Surjective f := by
      rintro ⟨x,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    let iso : K.induce i.supp ≃g G.induce C :=
      ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩, by intro a b; rfl⟩
    exact iso.connected_iff.mp i.maximal_connected_induce_supp.1
  have h := indepNum_at_least_of_longest_outside L a C ha hn hc hm hC hdis hclosed
  omega

end

private theorem degree_le_of_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (sub : G ≤ H) (v : V) : G.degree v ≤ H.degree v := by
  apply Finset.card_le_card
  intro w hw
  rw [mem_neighborFinset] at hw ⊢
  exact sub hw

/-- The least degree-sum closure preserves traceability. -/
theorem exists_least_closed_traceable_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ J : SimpleGraph V, G ≤ J ∧ (∀ x y, x ≠ y → ¬ J.Adj x y → J.degree x + J.degree y + 1 < Fintype.card V) ∧
      (∀ K : SimpleGraph V, G ≤ K → (∀ x y, x ≠ y → ¬ K.Adj x y → K.degree x + K.degree y + 1 < Fintype.card V) → J ≤ K) ∧
      ((∃ a b : V, ∃ p : J.Walk a b, p.IsHamiltonian) ↔
        ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) := by
  classical
  let candidates := {H : SimpleGraph V | G ≤ H ∧
    (∀ K : SimpleGraph V, G ≤ K → (∀ x y, x ≠ y → ¬ K.Adj x y → K.degree x + K.degree y + 1 < Fintype.card V) → H ≤ K) ∧
    ((∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian) ↔
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)}
  obtain ⟨J, ⟨above, least, paths⟩, maximal⟩ :=
    (Set.toFinite candidates).exists_maximal ⟨G, le_rfl, fun _ h _ => h, Iff.rfl⟩
  refine ⟨J, above, ?_, least, paths⟩
  intro x y ne missing
  by_contra! high
  have link : (edge x y).Adj x y := (edge_adj x y x y).mpr ⟨Or.inl ⟨rfl, rfl⟩, ne⟩
  have extend : J ⊔ edge x y ∈ candidates := by
    refine ⟨above.trans le_sup_left, ?_, ?_⟩
    · intro K sub closed
      have jk := least K sub closed
      refine sup_le jk ?_
      have adj : K.Adj x y := by
        by_contra missingK
        have dx := degree_le_of_le jk x
        have dy := degree_le_of_le jk y
        have bound := closed x y ne missingK
        omega
      intro a b hab
      rcases ((edge_adj x y a b).mp hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact adj
      · exact adj.symm
    · exact ⟨fun h => paths.mp (Parent.insert_safe J x y high h),
        fun h => (paths.mpr h).elim fun a h => h.elim fun b h => h.elim fun w hw =>
          ⟨a, b, w.map (.ofLE le_sup_left), hw.map (.ofLE le_sup_left) Function.bijective_id⟩⟩
  exact missing ((maximal extend le_sup_left) (Or.inr link))

/-- The least closure preserves connectivity and fails the traceability independence test. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G J : SimpleGraph V), G.Connected → G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity →
    (∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧ Fintype.card V ≤ G.degree x + G.degree y + 1) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y + 1 →
      ∃ S : Finset V, x ∈ S ∧ y ∈ S ∧ (∀ z ∈ S, z ∉ G.commonNeighbors x y) ∧
        (G ⊔ edge x y).vertexConnectivity + 3 ≤ S.card ∧
        ((G ⊔ edge x y).induce (S : Set V)).IsTree) →
    G ≤ J →
    (∀ x y, x ≠ y → ¬ J.Adj x y → J.degree x + J.degree y + 1 < Fintype.card V) →
    (∀ K : SimpleGraph V, G ≤ K →
      (∀ x y, x ≠ y → ¬ K.Adj x y → K.degree x + K.degree y + 1 < Fintype.card V) →
      J ≤ K) →
    J.vertexConnectivity + 2 ≤ J.indepNum →
    J.vertexConnectivity = G.vertexConnectivity →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The least closure raises connectivity and fails the traceability independence test. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G J : SimpleGraph V), G.Connected → G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity →
    (∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧ Fintype.card V ≤ G.degree x + G.degree y + 1) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y + 1 →
      ∃ S : Finset V, x ∈ S ∧ y ∈ S ∧ (∀ z ∈ S, z ∉ G.commonNeighbors x y) ∧
        (G ⊔ edge x y).vertexConnectivity + 3 ≤ S.card ∧
        ((G ⊔ edge x y).induce (S : Set V)).IsTree) →
    G ≤ J →
    (∀ x y, x ≠ y → ¬ J.Adj x y → J.degree x + J.degree y + 1 < Fintype.card V) →
    (∀ K : SimpleGraph V, G ≤ K →
      (∀ x y, x ≠ y → ¬ K.Adj x y → K.degree x + K.degree y + 1 < Fintype.card V) →
      J ≤ K) →
    J.vertexConnectivity + 2 ≤ J.indepNum →
    G.vertexConnectivity < J.vertexConnectivity →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2.H2 := by
  intro h1 h2 V _ _ _ G connected cap existsHigh witnesses
  classical
  by_contra missing
  obtain ⟨J, sub, closed, least, paths⟩ := exists_least_closed_traceable_iff G
  have deficit : J.vertexConnectivity + 2 ≤ J.indepNum := by
    by_contra! hb
    exact missing (paths.mp
      (hamiltonian_of_indepNum_le_vertexConnectivity_add_one (connected.mono sub) (by omega)))
  have monotone := Parent.conn_mono G J sub
  rcases eq_or_lt_of_le monotone with equal | rises
  · exact missing (h1 G J connected cap existsHigh witnesses sub closed least deficit equal.symm)
  · exact missing (h2 G J connected cap existsHigh witnesses sub closed least deficit rises)

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2_H2_R1
