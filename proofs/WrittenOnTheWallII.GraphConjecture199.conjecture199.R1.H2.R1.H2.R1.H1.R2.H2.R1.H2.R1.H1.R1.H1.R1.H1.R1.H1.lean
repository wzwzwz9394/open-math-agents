import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Conjecture 199 k = 7 missed pentagons: initial 10-trees and rounds 0..13 -> 12 live seeds.

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
-/

namespace OMA

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private theorem singleton_isTree (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  have hmem : ∀ x : ↥(↑({v} : Finset V) : Set V), x.val = v :=
    fun x => Finset.mem_singleton.mp x.property
  let _ : Nonempty ↥(↑({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  let _ : Subsingleton ↥(↑({v} : Finset V) : Set V) :=
    ⟨fun x y => Subtype.ext ((hmem x).trans (hmem y).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem tree_add_unique_leaves (T S : Finset V)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hdis : Disjoint S T)
    (hi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ v ∈ T, G.Adj x v ∧ ∀ y ∈ T, G.Adj x y → y = v) :
    (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S haS ih =>
    have hST : Disjoint S T := hdis.mono_left (subset_insert _ _)
    have hSi : G.IsIndepSet (S : Set V) :=
      hi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have htree := ih hST hSi (fun x hx => huniq x (mem_insert_of_mem hx))
    obtain ⟨v, hvT, hav, hvuniq⟩ := huniq a (mem_insert_self a S)
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hdis (mem_insert_self _ _) h
    have haU : a ∉ (T ∪ S) := by simp [haS, haT]
    have hvU : v ∈ T ∪ S := mem_union.mpr (Or.inl hvT)
    have hnew := htree.induce_insert_of_unique_adj haU hvU hav (by
      intro y hy hay
      rcases mem_union.mp hy with hyT | hyS
      · exact hvuniq y hyT hay
      · exact (hi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [union_insert]

omit [Fintype V] in
private lemma no_triangle (htf : G.CliqueFree 3) {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  apply htf {x, y, z}
  constructor
  · intro a ha b hb hn
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hn rfl).elim | exact xy | exact xy.symm | exact xz | exact xz.symm |
        exact yz | exact yz.symm
  · simp [xy.ne, xz.ne, yz.ne]

private lemma deg_le_eight [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (ht : largestInducedTreeSize G ≤ 9) (v : V) :
    (G.neighborFinset v).card ≤ 8 := by
  let S := G.neighborFinset v
  have hdis : Disjoint S {v} := by
    rw [disjoint_singleton_right]
    simp [S]
  have hi : G.IsIndepSet (S : Set V) := by
    intro x hx y hy _ hxy
    exact no_triangle htf ((G.mem_neighborFinset v x).mp hx)
      ((G.mem_neighborFinset v y).mp hy) hxy
  have htree := tree_add_unique_leaves {v} S (singleton_isTree v) hdis hi (by
    intro x hx
    refine ⟨v, mem_singleton_self v, ((G.mem_neighborFinset v x).mp hx).symm, ?_⟩
    intro y hy _
    exact mem_singleton.mp hy)
  have hc := (card_le_largestInducedTreeSize htree).trans ht
  rw [card_union_of_disjoint hdis.symm, card_singleton] at hc
  dsimp only [S] at hc
  omega

omit [Fintype V] in
/- Joining two disjoint induced trees across a unique bridge edge yields an induced tree. -/
omit [Fintype V] in
private def liftWalk {S T : Finset V} (hST : S ⊆ T) :
    ∀ {x y : ↥(↑S : Set V)}, (G.induce (↑S : Set V)).Walk x y →
      (G.induce (↑T : Set V)).Walk ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩
  | _, _, .nil => .nil
  | x, _, .cons (v := z) h q =>
    .cons (show (G.induce (↑T : Set V)).Adj ⟨x.1, hST x.2⟩ ⟨z.1, hST z.2⟩ from h) (liftWalk hST q)

omit [Fintype V] in
private lemma walk_no_cross {A B : Finset V} (_hdis : Disjoint A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v) :
    let H := G.induce (↑(A ∪ B) : Set V)
    let u' : ↥(↑(A ∪ B) : Set V) := ⟨u, mem_union_left B hu⟩
    let v' : ↥(↑(A ∪ B) : Set V) := ⟨v, mem_union_right A hv⟩
    ∀ {x y : ↥(↑(A ∪ B) : Set V)} (q : H.Walk x y),
      s(u', v') ∉ q.edges → (x.1 ∈ A ↔ y.1 ∈ A) := by
  intro H u' v' x y q hne
  induction q with
  | nil => exact Iff.rfl
  | @cons a b c hab q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hne
    have hstep : a.1 ∈ A ↔ b.1 ∈ A := by
      constructor
      · intro haA
        by_contra hbA
        have hbB : b.1 ∈ B := (mem_union.mp b.2).resolve_left hbA
        obtain ⟨rfl, rfl⟩ := huniq a.1 haA b.1 hbB hab
        exact hne.1 rfl
      · intro hbA
        by_contra haA
        have haB : a.1 ∈ B := (mem_union.mp a.2).resolve_left haA
        obtain ⟨rfl, rfl⟩ := huniq b.1 hbA a.1 haB hab.symm
        exact hne.1 Sym2.eq_swap
    exact hstep.trans (ih hne.2)

omit [Fintype V] in
private lemma split_walk_at_edge {W : Type} {K : SimpleGraph W} {e : Sym2 W} :
    ∀ {x y : W} (p : K.Walk x y), p.edges.Nodup → e ∈ p.edges →
      ∃ a b : W, s(a, b) = e ∧
        (∃ q1 : K.Walk x a, e ∉ q1.edges) ∧
        (∃ q2 : K.Walk b y, e ∉ q2.edges)
  | _, _, .nil, _, he => by simp at he
  | x, _, .cons (v := z) h q, hnd, he => by
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · exact ⟨x, z, rfl, ⟨.nil, by simp⟩, ⟨q, hnd.1⟩⟩
    · obtain ⟨a, b, hab, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := split_walk_at_edge q hnd.2 hmem
      have hxz : e ≠ s(x, z) := fun hs => hnd.1 (hs ▸ hmem)
      exact ⟨a, b, hab, ⟨.cons h q1, by rw [Walk.edges_cons, List.mem_cons, not_or]; exact ⟨hxz, hq1⟩⟩, ⟨q2, hq2⟩⟩

omit [Fintype V] in
private lemma support_mem_of_not_edge {A B : Finset V} (hdis : Disjoint A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v) :
    let H := G.induce (↑(A ∪ B) : Set V)
    let u' : ↥(↑(A ∪ B) : Set V) := ⟨u, mem_union_left B hu⟩
    let v' : ↥(↑(A ∪ B) : Set V) := ⟨v, mem_union_right A hv⟩
    ∀ {x y : ↥(↑(A ∪ B) : Set V)} (q : H.Walk x y),
      s(u', v') ∉ q.edges → ∀ z ∈ q.support, (z.1 ∈ A ↔ x.1 ∈ A) := by
  intro H u' v' x y q hne
  induction q with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact Iff.rfl
  | @cons a b c hab q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hne
    have hstep : b.1 ∈ A ↔ a.1 ∈ A :=
      (walk_no_cross hdis hu hv huniq (.cons hab .nil)
        (by rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]; exact hne.1)).symm
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Iff.rfl
    · exact (ih hne.2 z hz').trans hstep

omit [Fintype V] [DecidableEq V] in
private def restrictWalk {S T : Finset V} :
    ∀ {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
      (hp : ∀ z ∈ p.support, z.1 ∈ S),
      (G.induce (↑S : Set V)).Walk
        ⟨x.1, hp x (Walk.start_mem_support p)⟩
        ⟨y.1, hp y (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | x, _, .cons (v := z) h q, hp =>
    .cons (show (G.induce (↑S : Set V)).Adj ⟨x.1, hp x (Walk.start_mem_support (.cons h q))⟩
        ⟨z.1, hp z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q))⟩ from h)
      (restrictWalk q (fun w hw => hp w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw)))

omit [Fintype V] [DecidableEq V] in
private lemma restrictWalk_support_map {S T : Finset V}
    {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) :
    (restrictWalk p hp).support.map Subtype.val = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [restrictWalk, Walk.support_cons, List.map_cons]
    congr 1
    exact ih _

omit [Fintype V] [DecidableEq V] in
private lemma restrictWalk_edges_map {S T : Finset V}
    {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) :
    (restrictWalk p hp).edges.map (Sym2.map Subtype.val) = p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [restrictWalk, Walk.edges_cons, List.map_cons]
    congr 1
    exact ih _

omit [Fintype V] [DecidableEq V] in
private lemma restrictWalk_length {S T : Finset V}
    {x y : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x y)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) :
    (restrictWalk p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [restrictWalk, Walk.length_cons]
    congr 1
    exact ih _

omit [Fintype V] [DecidableEq V] in
private lemma isCycle_restrictWalk {S T : Finset V}
    {x : ↥(↑T : Set V)} (p : (G.induce (↑T : Set V)).Walk x x)
    (hp : ∀ z ∈ p.support, z.1 ∈ S) (hcyc : p.IsCycle) :
    (restrictWalk p hp).IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · have hmap := restrictWalk_edges_map p hp
    have hnd : (p.edges.map (Sym2.map Subtype.val)).Nodup :=
      hcyc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
    rw [← hmap] at hnd
    exact List.Nodup.of_map _ hnd
  · intro hnil
    have hl := restrictWalk_length p hp
    rw [hnil, Walk.length_nil] at hl
    cases p with
    | nil => exact hcyc.ne_nil rfl
    | cons _ _ => simp at hl
  · have hmap : (restrictWalk p hp).support.tail.map Subtype.val = p.support.tail.map Subtype.val := by
      rw [List.map_tail, List.map_tail, restrictWalk_support_map p hp]
    have hnd : (p.support.tail.map Subtype.val).Nodup :=
      hcyc.support_nodup.map Subtype.val_injective
    rw [← hmap] at hnd
    exact List.Nodup.of_map _ hnd

omit [Fintype V] in
private theorem isTree_union_bridge {A B : Finset V} (hdis : Disjoint A B)
    (hA : (G.induce (↑A : Set V)).IsTree) (hB : (G.induce (↑B : Set V)).IsTree)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (huv : G.Adj u v)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v) :
    (G.induce (↑(A ∪ B) : Set V)).IsTree := by
  let H := G.induce (↑(A ∪ B) : Set V)
  let u' : ↥(↑(A ∪ B) : Set V) := ⟨u, mem_union_left B hu⟩
  let v' : ↥(↑(A ∪ B) : Set V) := ⟨v, mem_union_right A hv⟩
  let _ : Nonempty ↥(↑(A ∪ B) : Set V) := ⟨u'⟩
  have hreach_u : ∀ x : ↥(↑(A ∪ B) : Set V), H.Reachable x u' := by
    intro x
    rcases mem_union.mp x.2 with hxA | hxB
    · obtain ⟨q⟩ := hA.connected ⟨x.1, hxA⟩ ⟨u, hu⟩
      exact ⟨liftWalk subset_union_left q⟩
    · obtain ⟨q⟩ := hB.connected ⟨x.1, hxB⟩ ⟨v, hv⟩
      have q' : H.Walk x v' := liftWalk subset_union_right q
      exact ⟨q'.append (.cons (show H.Adj v' u' from huv.symm) .nil)⟩
  refine ⟨⟨fun x y => (hreach_u x).trans (hreach_u y).symm⟩, ?_⟩
  intro w p hp
  by_cases he : s(u', v') ∈ p.edges
  · obtain ⟨a, b, hab, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := split_walk_at_edge p hp.edges_nodup he
    have hq21 : s(u', v') ∉ (q2.append q1).edges := by
      rw [Walk.edges_append, List.mem_append, not_or]
      exact ⟨hq2, hq1⟩
    have hiff := walk_no_cross hdis hu hv huniq (q2.append q1) hq21
    have hne : ¬ (u ∈ A ↔ v ∈ A) := by
      intro h
      exact Finset.disjoint_left.mp hdis (h.mp hu) hv
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne hiff.symm
    · exact hne hiff
  · have hsame := support_mem_of_not_edge hdis hu hv huniq p he
    rcases mem_union.mp w.2 with hwA | hwB
    · have hall : ∀ z ∈ p.support, z.1 ∈ A := fun z hz => (hsame z hz).mpr hwA
      exact hA.isAcyclic _ (isCycle_restrictWalk p hall hp)
    · have hwNA : w.1 ∉ A := fun h => Finset.disjoint_left.mp hdis h hwB
      have hall : ∀ z ∈ p.support, z.1 ∈ B := fun z hz =>
        (mem_union.mp z.2).resolve_left (fun h => hwNA ((hsame z hz).mp h))
      exact hB.isAcyclic _ (isCycle_restrictWalk p hall hp)


variable [DecidableRel G.Adj]

/- Dihedral action on C5 contact masks and canonical missed-seed tuples. -/
private def validMasks : List ℕ := [0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20]
private def singMasks  : List ℕ := [0, 1, 2, 4, 8, 16]
private def dom1Masks  : List ℕ := [2, 4, 8, 10, 16, 18, 20]
private def dom2Masks  : List ℕ := [2, 8, 10, 16, 18]

private def dih (a : Fin 5) (flip : Bool) (i : Fin 5) : Fin 5 :=
  if flip then a - i else a + i

private theorem dih_inj : ∀ a : Fin 5, ∀ flip : Bool, Function.Injective (dih a flip) := by
  intro a flip i j h
  fin_cases a <;> cases flip <;> fin_cases i <;> fin_cases j <;> simp [dih] at h ⊢

private theorem dih_adj : ∀ a : Fin 5, ∀ flip : Bool, ∀ i j : Fin 5,
    (dih a flip j = dih a flip i + 1 ∨ dih a flip i = dih a flip j + 1) ↔
      (j = i + 1 ∨ i = j + 1) := by
  decide +kernel

private def pullRot1 : ℕ → ℕ
  | 0 => 0 | 1 => 16 | 2 => 1 | 4 => 2 | 5 => 18 | 8 => 4
  | 9 => 20 | 10 => 5 | 16 => 8 | 18 => 9 | 20 => 10 | _ => 0

private def pullFlip0 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 16 | 4 => 8 | 5 => 9 | 8 => 4
  | 9 => 5 | 10 => 20 | 16 => 2 | 18 => 18 | 20 => 10 | _ => 0

private def pullRot : ℕ → ℕ → ℕ
  | 0, m => m
  | 1, m => pullRot1 m
  | 2, m => pullRot1 (pullRot1 m)
  | 3, m => pullRot1 (pullRot1 (pullRot1 m))
  | 4, m => pullRot1 (pullRot1 (pullRot1 (pullRot1 m)))
  | _, _ => 0

private def pullMask (a : ℕ) (flip : Bool) (m : ℕ) : ℕ :=
  let r := pullRot a m
  if flip then pullFlip0 r else r

private def dihActions : List (ℕ × Bool) :=
  [(0, false), (1, false), (2, false), (3, false), (4, false),
   (0, true), (1, true), (2, true), (3, true), (4, true)]

private lemma nat_beq_true (a : ℕ) : Nat.beq a a = true := Nat.beq_eq.mpr rfl
private lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (Nat.beq_eq.mp h')
private lemma nat_ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (Nat.ble_eq.mp h')

private def insertSort (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertSort x ys

private def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSort x (sortList xs)

private def insertBy {α : Type} (key : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

private def sortByKey {α : Type} (key : α → ℕ) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (sortByKey key xs)

private lemma perm_insertBy {α : Type} (key : α → ℕ) (x : α) (l : List α) :
    (insertBy key x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma perm_sortByKey {α : Type} (key : α → ℕ) (l : List α) :
    (sortByKey key l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (perm_insertBy key x (sortByKey key xs)).trans (ih.cons x)

private lemma map_insertBy {α : Type} (key : α → ℕ) (x : α) (l : List α) :
    (insertBy key x l).map key = insertSort (key x) (l.map key) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertBy, List.map_cons, insertSort]
    by_cases h : key x ≤ key y
    · simp [h, Nat.ble_eq]
    · have hf : Nat.ble (key x) (key y) = false := nat_ble_false h
      simp [h, hf, ih]

private lemma map_sortByKey {α : Type} (key : α → ℕ) (l : List α) :
    (sortByKey key l).map key = sortList (l.map key) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortByKey, List.map_cons, sortList, map_insertBy, ih]

private def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if Nat.beq x y then lexLe xs ys else Nat.ble x y

private def minLex : List (List ℕ) → List ℕ
  | [] => []
  | [x] => x
  | x :: xs =>
    let m := minLex xs
    if lexLe x m then x else m

private def canon6 (xs : List ℕ) : List ℕ :=
  minLex (dihActions.map fun p => sortList (xs.map (pullMask p.1 p.2)))


/- 44-bit packed histogram keys for O(1) sub-multiset testing in checkMissFast. -/
private def maskWeight : ℕ → ℕ
  | 0 => 0x1 | 1 => 0x10 | 2 => 0x100 | 4 => 0x1000 | 5 => 0x10000
  | 8 => 0x100000 | 9 => 0x1000000 | 10 => 0x10000000 | 16 => 0x100000000
  | 18 => 0x1000000000 | 20 => 0x10000000000 | _ => 0

private def maskKey : List ℕ → ℕ
  | [] => 0
  | m :: ms => maskWeight m + maskKey ms

private def subKey (a b : ℕ) : Bool :=
  Nat.beq ((b + 0x88888888888 - a) &&& 0x88888888888) 0x88888888888


private lemma pullMask_inv : ∀ a : Fin 5, ∀ flip : Bool,
    ∃ p ∈ dihActions, ∀ m ∈ validMasks, pullMask p.1 p.2 (pullMask a.val flip m) = m := by
  decide +kernel

private lemma pullMask_valid : ∀ a : Fin 5, ∀ flip : Bool, ∀ m ∈ validMasks,
    pullMask a.val flip m ∈ validMasks := by
  decide +kernel

private lemma pullMask_sing : ∀ a : Fin 5, ∀ m ∈ singMasks,
    pullMask a.val false m ∈ singMasks := by
  decide +kernel

private lemma pullMask_pair_to_five : ∀ m ∈ validMasks, m ∉ singMasks →
    ∃ a : Fin 5, pullMask a.val false m = 5 := by
  decide +kernel

private lemma pullMask_sing_to_one : ∀ m ∈ singMasks, m ≠ 0 →
    ∃ a : Fin 5, pullMask a.val false m = 1 := by
  decide +kernel

private lemma minLex_mem : ∀ {l : List (List ℕ)}, l ≠ [] → minLex l ∈ l
  | [], h => (h rfl).elim
  | [x], _ => List.mem_singleton_self x
  | x :: y :: xs, _ => by
    simp only [minLex]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (minLex_mem (List.cons_ne_nil y xs))

private lemma canon6_mem (xs : List ℕ) :
    ∃ p ∈ dihActions, canon6 xs = sortList (xs.map (pullMask p.1 p.2)) := by
  have hne : (dihActions.map fun p => sortList (xs.map (pullMask p.1 p.2))) ≠ [] := by
    simp [dihActions]
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (minLex_mem hne)
  exact ⟨p, hp, he.symm⟩

private lemma count_insertSort (x a : ℕ) (l : List ℕ) :
    (insertSort x l).count a = (x :: l).count a := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSort]
    split
    · rfl
    · simp only [List.count_cons, ih]
      omega

private lemma count_sortList (a : ℕ) (l : List ℕ) : (sortList l).count a = l.count a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sortList, count_insertSort, List.count_cons, List.count_cons, ih]

private lemma length_insertSort (x : ℕ) (l : List ℕ) : (insertSort x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSort]
    split
    · rfl
    · simp [ih]

private lemma length_sortList (l : List ℕ) : (sortList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [sortList, length_insertSort, ih, List.length_cons]

private lemma mem_insertSort {x a : ℕ} {l : List ℕ} :
    a ∈ insertSort x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertSort]
  | cons y ys ih =>
    simp only [insertSort]
    split
    · simp
    · simp [ih, or_left_comm]

private lemma mem_sortList {a : ℕ} {l : List ℕ} : a ∈ sortList l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => simp [sortList, mem_insertSort, ih]

private lemma sorted_insertSort {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertSort x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSort]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    simp only [insertSort]
    split
    · rename_i hxy
      have hle : x ≤ y := Nat.ble_eq.mp hxy
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hle
      · exact hle.trans (hl.1 z hz')
    · rename_i hxy
      have hgt : y < x := by
        have hnf : ¬ x ≤ y := fun h => hxy (Nat.ble_eq.mpr h)
        omega
      rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      rcases mem_insertSort.mp hz with rfl | hz'
      · omega
      · exact hl.1 z hz'

private lemma sorted_sortList (l : List ℕ) : (sortList l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => exact sorted_insertSort ih

private lemma sortList_perm_eq {xs ys : List ℕ} (h : xs.Perm ys) :
    sortList xs = sortList ys := by
  have hcnt : ∀ a, (sortList xs).count a = (sortList ys).count a := by
    intro a
    rw [count_sortList, count_sortList]
    exact List.perm_iff_count.mp h a
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (sorted_sortList _) (sorted_sortList _) (List.perm_iff_count.mpr hcnt)

private lemma canon6_perm {xs ys : List ℕ} (h : xs.Perm ys) : canon6 xs = canon6 ys := by
  unfold canon6
  congr 1
  apply List.map_congr_left
  intro p _
  exact sortList_perm_eq (h.map _)

private lemma lexLe_refl (l : List ℕ) : lexLe l l = true := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [lexLe, ih]

private lemma lexLe_trans {a b c : List ℕ} (h1 : lexLe a b = true) (h2 : lexLe b c = true) :
    lexLe a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLe] at h1
    | cons y ys =>
      cases c with
      | nil => simp [lexLe] at h2
      | cons z zs =>
        simp only [lexLe] at h1 h2 ⊢
        by_cases hxy : x = y
        · subst hxy
          simp only [nat_beq_true, ↓reduceIte] at h1
          by_cases hyz : x = z
          · subst hyz
            simp only [nat_beq_true, ↓reduceIte] at h2 ⊢
            exact ih h1 h2
          · simp only [nat_beq_false hyz, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
            exact h2
        · simp only [nat_beq_false hxy, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h1
          by_cases hyz : y = z
          · subst hyz
            simp only [nat_beq_false hxy, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq]
            exact h1
          · simp only [nat_beq_false hyz, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h2
            have hxz : x ≠ z := by omega
            simp only [nat_beq_false hxz, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq]
            omega

private lemma lexLe_total (a b : List ℕ) : lexLe a b = true ∨ lexLe b a = true := by
  induction a generalizing b with
  | nil => left; rfl
  | cons x xs ih =>
    cases b with
    | nil => right; rfl
    | cons y ys =>
      simp only [lexLe]
      by_cases hxy : x = y
      · subst hxy; simp only [nat_beq_true, ↓reduceIte]; exact ih ys
      · simp only [nat_beq_false hxy, nat_beq_false (Ne.symm hxy), Bool.false_eq_true,
          ↓reduceIte, Nat.ble_eq]
        omega

private lemma lexLe_antisymm {a b : List ℕ} (h1 : lexLe a b = true) (h2 : lexLe b a = true) :
    a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp [lexLe] at h2
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLe] at h1
    | cons y ys =>
      simp only [lexLe] at h1 h2
      by_cases hxy : x = y
      · subst hxy
        simp only [nat_beq_true, ↓reduceIte] at h1 h2
        rw [ih h1 h2]
      · simp only [nat_beq_false hxy, nat_beq_false (Ne.symm hxy), Bool.false_eq_true,
          ↓reduceIte, Nat.ble_eq] at h1 h2
        omega

private lemma minLex_le : ∀ {l : List (List ℕ)} {x : List ℕ}, x ∈ l → lexLe (minLex l) x = true
  | [], _, hx => by simp at hx
  | [a], x, hx => by
    rw [List.mem_singleton.mp hx]; exact lexLe_refl a
  | a :: b :: xs, x, hx => by
    simp only [minLex]
    rcases List.mem_cons.mp hx with rfl | hx'
    · split
      · exact lexLe_refl _
      · rename_i h
        rcases lexLe_total _ (minLex (b :: xs)) with h1 | h2
        · exact (h h1).elim
        · exact h2
    · have hm := minLex_le hx'
      split
      · rename_i h; exact lexLe_trans h hm
      · exact hm

private lemma pullMask_comp : ∀ p ∈ dihActions, ∀ q ∈ dihActions,
    ∃ r ∈ dihActions, ∀ m ∈ validMasks, pullMask p.1 p.2 (pullMask q.1 q.2 m) = pullMask r.1 r.2 m := by
  decide +kernel

private lemma canon6_dih_inv {xs : List ℕ} (hxs : ∀ m ∈ xs, m ∈ validMasks)
    (a : Fin 5) (flip : Bool) :
    canon6 (xs.map (pullMask a.val flip)) = canon6 xs := by
  have ha_mem : (a.val, flip) ∈ dihActions := by
    fin_cases a <;> cases flip <;> decide
  have hle1 : lexLe (canon6 xs) (canon6 (xs.map (pullMask a.val flip))) = true := by
    obtain ⟨p, hp, hcp⟩ := canon6_mem (xs.map (pullMask a.val flip))
    obtain ⟨r, hr, hcomp⟩ := pullMask_comp p hp (a.val, flip) ha_mem
    have hEq : canon6 (xs.map (pullMask a.val flip)) = sortList (xs.map (pullMask r.1 r.2)) := by
      rw [hcp, List.map_map]
      congr 1
      exact List.map_congr_left fun m hm => hcomp m (hxs m hm)
    rw [hEq]
    exact minLex_le (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hle2 : lexLe (canon6 (xs.map (pullMask a.val flip))) (canon6 xs) = true := by
    obtain ⟨q, hq, hcq⟩ := canon6_mem xs
    obtain ⟨inv, hinv_mem, hinv_eq⟩ := pullMask_inv a flip
    obtain ⟨r, hr, hcomp⟩ := pullMask_comp q hq inv hinv_mem
    have hEq : canon6 xs = sortList ((xs.map (pullMask a.val flip)).map (pullMask r.1 r.2)) := by
      rw [hcq, List.map_map]
      congr 1
      apply List.map_congr_left
      intro m hm
      have hvm := pullMask_valid a flip m (hxs m hm)
      simp only [Function.comp_apply]
      rw [← hcomp _ hvm, hinv_eq m (hxs m hm)]
    rw [hEq]
    exact minLex_le (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact lexLe_antisymm hle2 hle1


private lemma maskKey_eq_sum (xs : List ℕ) (hxs : ∀ m ∈ xs, m ∈ validMasks) :
    maskKey xs = ∑ i : Fin 11, xs.count (validMasks.getD i.val 0) * 16 ^ i.val := by
  induction xs with
  | nil => simp [maskKey]
  | cons m ms ih =>
    have h1 : maskWeight m =
        ∑ i : Fin 11, (if m == validMasks.getD i.val 0 then 1 else 0) * 16 ^ i.val := by
      have hm := hxs m List.mem_cons_self
      simp only [validMasks, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [maskWeight, Fin.sum_univ_succ, validMasks]
    rw [maskKey, h1, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [List.count_cons, Nat.add_mul]
    by_cases he : m = validMasks.getD i.val 0
    · simp [he]; omega
    · simp [Nat.add_comm]

private lemma subKey_of_count_le {a b : List ℕ}
    (ha : ∀ m ∈ a, m ∈ validMasks) (hb : ∀ m ∈ b, m ∈ validMasks)
    (hle : ∀ m ∈ validMasks, a.count m ≤ b.count m) (hblen : b.length ≤ 7) :
    subKey (maskKey a) (maskKey b) = true := by
  let c : ℕ → ℕ := fun i => 8 + b.count (validMasks.getD i 0) - a.count (validMasks.getD i 0)
  have hvm_all : ∀ i < 11, validMasks.getD i 0 ∈ validMasks := by
    intro i hi; interval_cases i <;> decide
  have hc_bd : ∀ i < 11, 8 ≤ c i ∧ c i < 16 := by
    intro i hi
    have h1 := hle _ (hvm_all i hi)
    have h2 : b.count (validMasks.getD i 0) ≤ 7 := (List.count_le_length).trans hblen
    dsimp only [c]
    omega
  have h8 : (0x88888888888 : ℕ) = ∑ i ∈ range 11, 8 * 16 ^ i := by
    norm_num [Finset.sum_range_succ]
  have hka : maskKey a = ∑ i ∈ range 11, a.count (validMasks.getD i 0) * 16 ^ i := by
    rw [maskKey_eq_sum a ha, Fin.sum_univ_eq_sum_range (fun i => a.count (validMasks.getD i 0) * 16 ^ i)]
  have hkb : maskKey b = ∑ i ∈ range 11, b.count (validMasks.getD i 0) * 16 ^ i := by
    rw [maskKey_eq_sum b hb, Fin.sum_univ_eq_sum_range (fun i => b.count (validMasks.getD i 0) * 16 ^ i)]
  have hdiff : maskKey b + 0x88888888888 - maskKey a = ∑ i ∈ range 11, c i * 16 ^ i := by
    rw [hkb, h8, hka, ← sum_add_distrib]
    apply Nat.sub_eq_of_eq_add
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi11 : i < 11 := mem_range.mp hi
    have hle_i := hle _ (hvm_all i hi11)
    dsimp only [c]
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1; omega
  unfold subKey
  rw [Nat.beq_eq, hdiff]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and]
  by_cases ht : (0x88888888888 : ℕ).testBit t = true
  · rw [ht, Bool.and_true]
    have ht_lt : t < 44 := by
      by_contra hge
      have hlt : (0x88888888888 : ℕ) < 2 ^ 44 := by norm_num
      rw [Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at ht
      simp at ht
    have ht_mod : t % 4 = 3 := by
      have hdec : (List.range 44).all (fun k => !(0x88888888888 : ℕ).testBit k || (k % 4 == 3)) = true := by
        decide +kernel
      have hmem := (List.all_eq_true.mp hdec) t (List.mem_range.mpr ht_lt)
      simpa [ht] using hmem
    set q := t / 4
    have hq : q < 11 := by omega
    have ht_eq : t = 4 * q + 3 := by omega
    have hlow : ∑ i ∈ range q, c i * 16 ^ i < 16 ^ q := by
      have aux : ∀ m ≤ 11, ∑ i ∈ range m, c i * 16 ^ i < 16 ^ m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [sum_range_succ]
          have hcm := (hc_bd m (by omega)).2
          have hprev := ihm (by omega)
          have hpow : 16 ^ (m + 1) = 16 ^ m * 16 := Nat.pow_succ 16 m
          have hle : c m * 16 ^ m ≤ 15 * 16 ^ m := Nat.mul_le_mul_right (16 ^ m) (by omega)
          omega
      exact aux q hq.le
    have hsplit : ∑ i ∈ range 11, c i * 16 ^ i =
        (∑ i ∈ range q, c i * 16 ^ i) + c q * 16 ^ q +
        16 ^ (q + 1) * (∑ j ∈ range (11 - (q + 1)), c (q + 1 + j) * 16 ^ j) := by
      have h1 : ∑ i ∈ range 11, c i * 16 ^ i =
          (∑ i ∈ range (q + 1), c i * 16 ^ i) +
          ∑ j ∈ range (11 - (q + 1)), c (q + 1 + j) * 16 ^ (q + 1 + j) := by
        rw [← sum_range_add, Nat.add_sub_cancel' (by omega)]
      rw [h1, sum_range_succ, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.pow_add]; ring
    rw [hsplit, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ht_eq]
    have h2p : 2 ^ (4 * q + 3) = 8 * 16 ^ q := by
      rw [Nat.pow_add, Nat.pow_mul]; norm_num; ring
    have h16p : 16 ^ (q + 1) = 2 * (8 * 16 ^ q) := by
      rw [Nat.pow_succ]; ring
    rw [h2p, h16p]
    set L := ∑ i ∈ range q, c i * 16 ^ i
    set H := ∑ j ∈ range (11 - (q + 1)), c (q + 1 + j) * 16 ^ j
    have hcq := hc_bd q hq
    have hdiv : (L + c q * 16 ^ q + 2 * (8 * 16 ^ q) * H) / (8 * 16 ^ q) = 1 + 2 * H := by
      have hpos : 0 < 8 * 16 ^ q := by positivity
      have heq : L + c q * 16 ^ q + 2 * (8 * 16 ^ q) * H =
          (L + (c q - 8) * 16 ^ q) + (8 * 16 ^ q) * (1 + 2 * H) := by
        have : c q * 16 ^ q = (c q - 8) * 16 ^ q + 8 * 16 ^ q := by
          rw [← Nat.add_mul]; congr 1; omega
        linarith
      rw [heq, Nat.add_mul_div_left _ _ hpos]
      have hrem : L + (c q - 8) * 16 ^ q < 8 * 16 ^ q := by nlinarith
      rw [Nat.div_eq_of_lt hrem, Nat.zero_add]
    rw [hdiv]
    omega
  · have htf : (0x88888888888 : ℕ).testBit t = false := Bool.eq_false_iff.mpr ht
    simp [htf]


/- Finite labelled graphs, trees, forests, and fast kernel certificate verifier for k = 6. -/
private abbrev Rows := ℕ → ℕ

private def extend (r : Rows) (n m : ℕ) : Rows :=
  fun j => if Nat.beq j n then m else r j

private def edge (r : Rows) (i j : ℕ) : Bool :=
  if Nat.beq i j then false
  else if Nat.ble i j then (r j).testBit i
  else (r i).testBit j

private def neighbours (r : Rows) (n u : ℕ) : List ℕ :=
  (List.range n).filter (edge r u)

private def nbMask (r : Rows) (n i : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j => if edge r i j then acc ||| 2 ^ j else acc) 0

private def unpack5 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, w => (w % 32) :: unpack5 d (w / 32)

private lemma length_unpack5 (d w : ℕ) : (unpack5 d w).length = d := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => simp [unpack5, ih]

private def isTreeOrder (r : Rows) (n : ℕ) : List ℕ → Bool
  | [] => false
  | i :: rest => Nat.ble (i + 1) n &&
    (rest.isEmpty || (!rest.contains i &&
      ((rest.filter (edge r i)).length == 1) && isTreeOrder r n rest))

private def nodupB : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

private lemma nodup_of_nodupB {l : List ℕ} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, ih h.2⟩

private def splitByMask (b : ℕ) : ℕ → List ℕ → List ℕ → List (List ℕ)
  | _, [], acc => [acc.reverse]
  | _, [x], acc => [(x :: acc).reverse]
  | p, x :: xs, acc =>
    if b.testBit p then (x :: acc).reverse :: splitByMask b (p + 1) xs []
    else splitByMask b (p + 1) xs (x :: acc)

private def unpackForest9 (code : ℕ) : List (List ℕ) :=
  splitByMask (code / 35184372088832) 0 (unpack5 9 (code % 35184372088832)) []

private lemma flatten_splitByMask (b : ℕ) :
    ∀ (p : ℕ) (xs acc : List ℕ), (splitByMask b p xs acc).flatten.length = acc.length + xs.length
  | _, [], acc => by simp [splitByMask]
  | _, [x], acc => by simp [splitByMask]
  | p, x :: y :: ys, acc => by
    simp only [splitByMask]
    split
    · simp only [List.flatten_cons, List.length_append, List.length_reverse, List.length_cons]
      rw [flatten_splitByMask b (p + 1) (y :: ys) []]
      simp; omega
    · rw [flatten_splitByMask b (p + 1) (y :: ys) (x :: acc)]
      simp; omega

private lemma length_flatten_unpackForest9 (code : ℕ) :
    (unpackForest9 code).flatten.length = 9 := by
  unfold unpackForest9
  rw [flatten_splitByMask, length_unpack5]
  rfl

private def noCrossEdges (r : Rows) : List (List ℕ) → Bool
  | [] => true
  | c :: cs =>
    cs.all (fun c' => c.all fun x => c'.all fun y => !edge r x y) && noCrossEdges r cs

private def validForest (r : Rows) (n : ℕ) (comps : List (List ℕ)) : Bool :=
  nodupB comps.flatten &&
  comps.all (isTreeOrder r n) &&
  noCrossEdges r comps

private def compMask (c : List ℕ) : ℕ :=
  c.foldl (fun a v => a ||| 2 ^ v) 0

private def forestKillsMask (fms : List ℕ) (m : ℕ) : Bool :=
  fms.all fun cm =>
    let x := m &&& cm
    !Nat.beq x 0 && Nat.beq (x &&& (x - 1)) 0

private def forestKills (comps : List (List ℕ)) (m : ℕ) : Bool :=
  comps.all fun c => (c.filter fun v => m.testBit v).length == 1

private def popCountAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, m, acc => popCountAux n (m / 2) (acc + m % 2)

private def twinReqFor (nbs : List ℕ) (u i : ℕ) : ℕ :=
  let ni := nbs.getD i 0
  (List.range i).foldl (fun acc j =>
    if !Nat.beq j u && Nat.beq (nbs.getD j 0) ni then acc ||| 2 ^ j else acc) 0

private def masksFast (dom : Bool) (r : Rows) (nbs : List ℕ) (forb u : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0)]
  | i + 1 =>
    let prev := masksFast dom r nbs forb u i
    let cur :=
      if Nat.beq i u then
        let ri := r i
        let bit := 2 ^ i
        prev.flatMap fun mc =>
          if Nat.ble (mc.2 + 1) 8 && Nat.beq (ri &&& mc.1) 0 then [(mc.1 ||| bit, mc.2 + 1)] else []
      else if forb.testBit i then
        prev
      else
        let ri := r i
        let bit := 2 ^ i
        let treq := twinReqFor nbs u i
        prev.flatMap fun mc =>
          if Nat.ble (mc.2 + 1) 8 && Nat.beq (ri &&& mc.1) 0 && Nat.beq (mc.1 &&& treq) treq then
            [mc, (mc.1 ||| bit, mc.2 + 1)]
          else [mc]
    if dom && Nat.beq i 4 then cur.filter fun mc => !Nat.beq mc.1 0 else cur

private def forbMaskFast (nbs : List ℕ) (n u : ℕ) : ℕ :=
  let nu := nbs.getD u 0
  (List.range n).foldl (fun acc i =>
    if Nat.ble 8 (popCountAux n (nbs.getD i 0) 0) || nu.testBit i then acc ||| 2 ^ i else acc) 0

private def isTwinCanonWith (nbs : List ℕ) (n u m : ℕ) : Bool :=
  (List.range n).all fun i =>
    if i == u || !m.testBit i then true
    else
      let ni := nbs.getD i 0
      (List.range i).all fun j =>
        if j == u || nbs.getD j 0 != ni then true else m.testBit j

private def isTwinCanon (r : Rows) (n u m : ℕ) : Bool :=
  isTwinCanonWith ((List.range n).map (nbMask r n)) n u m

private def validCanonMasks (dom : Bool) (r : Rows) (n u : ℕ) : List ℕ :=
  let nbs := (List.range n).map (nbMask r n)
  let forb := forbMaskFast nbs n u
  (masksFast dom r nbs forb u n).map Prod.fst

private def contactOn (r : Rows) (c0 c1 c2 c3 c4 w : ℕ) : ℕ :=
  (if edge r w c0 then 1 else 0) +
  (if edge r w c1 then 2 else 0) +
  (if edge r w c2 then 4 else 0) +
  (if edge r w c3 then 8 else 0) +
  (if edge r w c4 then 16 else 0)

private def checkMissFast (dom : Bool) (live : List (List ℕ)) (liveKeys : List ℕ) (r : Rows) (n pk : ℕ) : Bool :=
  let c0 := pk % 32
  let c1 := (pk / 32) % 32
  let c2 := (pk / 1024) % 32
  let c3 := (pk / 32768) % 32
  let c4 := (pk / 1048576) % 32
  let u  := (pk / 33554432) % 32
  let dr := (pk / 1073741824) % 32
  let cyc := [c0, c1, c2, c3, c4]
  cyc.all (fun x => Nat.ble (x + 1) n) &&
  nodupB cyc &&
  edge r c0 c1 && edge r c1 c2 && edge r c2 c3 && edge r c3 c4 && edge r c4 c0 &&
  Nat.ble (u + 1) n &&
  cyc.all (fun x => !edge r u x) &&
  if dom then true
  else
    let nbs := neighbours r n u
    if Nat.ble nbs.length 7 then
      let M := nbs.map (contactOn r c0 c1 c2 c3 c4)
      let mKeys := dihActions.map fun p => maskKey (M.map (pullMask p.1 p.2))
      M.any (fun m => !Nat.beq m 0) && !mKeys.any fun mk => liveKeys.any fun sk => subKey mk sk
    else if Nat.beq nbs.length 8 then
      Nat.ble (dr + 1) 8 &&
      let M := (nbs.eraseIdx dr).map (contactOn r c0 c1 c2 c3 c4)
      M.any (fun m => !Nat.beq m 0) && !live.contains (canon6 M)
    else false

private inductive FTree
  | L (v : ℕ)
  | N (l r : FTree)

private def FTree.get : FTree → ℕ → ℕ
  | .L v, _ => v
  | .N l r, i => if Nat.beq (i % 2) 0 then l.get (i / 2) else r.get (i / 2)

private inductive Cert
  | M (pack : ℕ)
  | A (vertex : ℕ) (forests : List ℕ) (subtrees : List Cert)

private def covered {α : Type} (p : ℕ → α → Bool) : List ℕ → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | [m], c :: _ => p m c
  | m :: ms, c :: cs => p m c && covered p ms cs

private def verifyAux (ft : FTree) (dom : Bool) (live : List (List ℕ)) (liveKeys : List ℕ) :
    ℕ → Rows → ℕ → Cert → Bool
  | 0, _, _, _ => false
  | _ + 1, r, n, .M pk => checkMissFast dom live liveKeys r n pk
  | d + 1, r, n, .A u fs cs =>
    Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 7 &&
    let fComps := fs.map fun idx => unpackForest9 (ft.get idx)
    fComps.all (validForest r n) &&
    let fMasks := fComps.map (·.map compMask)
    let surv := (validCanonMasks dom r n u).filter fun m =>
      !fMasks.any fun fm => forestKillsMask fm m
    covered (fun m c => verifyAux ft dom live liveKeys d (extend r n m) (n + 1) c) surv cs

private def verify (ft : FTree) (dom : Bool) (live : List (List ℕ)) (d : ℕ) (r : Rows) (n : ℕ) (c : Cert) : Bool :=
  verifyAux ft dom live (if dom then [] else live.map maskKey) d r n c

private lemma verify_ask_split {ft : FTree} {dom : Bool} {live : List (List ℕ)} {d : ℕ} {r : Rows} {n u : ℕ}
    {fs : List ℕ} {cs : List Cert} {surv : List ℕ}
    (hhead : (Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 7 &&
      (fs.map fun idx => unpackForest9 (ft.get idx)).all (validForest r n)) = true)
    (hsurv : ((validCanonMasks dom r n u).filter fun m =>
      !((fs.map fun idx => unpackForest9 (ft.get idx)).map (·.map compMask)).any fun fm => forestKillsMask fm m) = surv)
    (hcov : covered (fun m c => verify ft dom live d (extend r n m) (n + 1) c) surv cs = true) :
    verify ft dom live (d + 1) r n (.A u fs cs) = true := by
  change (Nat.ble (u + 1) n && Nat.ble ((neighbours r n u).length + 1) 7 &&
    ((fs.map fun idx => unpackForest9 (ft.get idx)).all (validForest r n) &&
     covered (fun m c => verify ft dom live d (extend r n m) (n + 1) c)
       ((validCanonMasks dom r n u).filter fun m =>
         !((fs.map fun idx => unpackForest9 (ft.get idx)).map (·.map compMask)).any fun fm => forestKillsMask fm m) cs)) = true
  rw [hsurv, hcov, Bool.and_true]
  exact hhead

private inductive InitCert
  | T (order : ℕ)
  | S
  | B (cs : List InitCert)

private def verifyInitGo (rec : Rows → ℕ → List ℕ → List ℕ → InitCert → Bool)
    (r : Rows) (n : ℕ) (chosen : List ℕ) : List ℕ → List InitCert → Bool
  | [], [] => true
  | m :: ms, c :: cs =>
    rec (extend r n (m + 32)) (n + 1) (m :: chosen) (m :: ms) c &&
    verifyInitGo rec r n chosen ms cs
  | _, _ => false

private def verifyInit (live : List (List ℕ)) :
    ℕ → Rows → ℕ → List ℕ → List ℕ → InitCert → Bool
  | _, r, n, _, _, .T w => isTreeOrder r n (unpack5 10 w)
  | 0, _, _, chosen, _, .S => live.contains (canon6 chosen)
  | _ + 1, _, _, _, _, .S => false
  | 0, _, _, _, _, .B _ => false
  | rem + 1, r, n, chosen, alpha, .B cs =>
    verifyInitGo (verifyInit live rem) r n chosen alpha cs

private def verifyInitDomGo (rec : Rows → ℕ → List ℕ → List ℕ → InitCert → Bool)
    (r : Rows) (n : ℕ) (chosen : List ℕ) : List ℕ → List InitCert → Bool
  | [], [] => true
  | m :: ms, c :: cs =>
    rec (extend r n m) (n + 1) (m :: chosen) (m :: ms) c &&
    verifyInitDomGo rec r n chosen ms cs
  | _, _ => false

private def verifyInitDom (surv : List (List ℕ)) :
    ℕ → Rows → ℕ → List ℕ → List ℕ → InitCert → Bool
  | _, r, n, _, _, .T w => isTreeOrder r n (unpack5 10 w)
  | 0, _, _, chosen, _, .S => surv.contains chosen.reverse
  | _ + 1, _, _, _, _, .S => false
  | 0, _, _, _, _, .B _ => false
  | rem + 1, r, n, chosen, alpha, .B cs =>
    verifyInitDomGo (verifyInitDom surv rem) r n chosen alpha cs

/- Soundness of Labelled embeddings, trees, forests, twin symmetry, and checkMissFast. -/
private structure Labelled (G : SimpleGraph V) (r : Rows) (n : ℕ) (f : ℕ → V) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  adj : ∀ i < n, ∀ j < n, edge r i j = true ↔ G.Adj (f i) (f j)

private lemma edge_self (r : Rows) (i : ℕ) : edge r i i = false := by
  simp [edge]

private lemma edge_of_lt (r : Rows) {i j : ℕ} (h : i < j) :
    edge r i j = (r j).testBit i := by
  have h1 : Nat.beq i j = false := nat_beq_false (Nat.ne_of_lt h)
  have h2 : Nat.ble i j = true := Nat.ble_eq.mpr h.le
  simp [edge, h1, h2]

private lemma edge_symm (r : Rows) (i j : ℕ) : edge r i j = edge r j i := by
  unfold edge
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hle : i ≤ j
    · have h1 : Nat.beq i j = false := nat_beq_false hij
      have h2 : Nat.beq j i = false := nat_beq_false (Ne.symm hij)
      have h3 : Nat.ble i j = true := Nat.ble_eq.mpr hle
      have h4 : Nat.ble j i = false := nat_ble_false (by omega)
      simp [h1, h2, h3, h4]
    · have h1 : Nat.beq i j = false := nat_beq_false hij
      have h2 : Nat.beq j i = false := nat_beq_false (Ne.symm hij)
      have h3 : Nat.ble i j = false := nat_ble_false (by omega)
      have h4 : Nat.ble j i = true := Nat.ble_eq.mpr (by omega)
      simp [h1, h2, h3, h4]

private lemma extend_self (r : Rows) (n m : ℕ) : extend r n m n = m := by
  simp [extend]

private lemma extend_ne (r : Rows) {n j : ℕ} (h : j ≠ n) (m : ℕ) : extend r n m j = r j := by
  simp [extend, nat_beq_false h]

private lemma edge_extend_lt (r : Rows) {n i j : ℕ} (hi : i < n) (hj : j < n) (m : ℕ) :
    edge (extend r n m) i j = edge r i j := by
  simp [edge, extend_ne r hi.ne, extend_ne r hj.ne]

private lemma foldl_or_bit (p : ℕ → Bool) :
    ∀ (l : List ℕ) (acc i : ℕ),
      (l.foldl (fun a j => if p j then a ||| 2 ^ j else a) acc).testBit i =
        (acc.testBit i || (l.contains i && p i)) := by
  intro l
  induction l with
  | nil => intro acc i; simp
  | cons x xs ih =>
    intro acc i
    simp only [List.foldl_cons, ih]
    by_cases hpx : p x = true
    · rw [if_pos hpx, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hxi : x = i
      · subst hxi; simp [hpx]
      · simp [hxi, Ne.symm hxi]
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      rw [if_neg hpx]
      by_cases hxi : x = i
      · subst hxi; simp [hpxf]
      · simp [Ne.symm hxi]

private lemma nbMask_testBit (r : Rows) (n i j : ℕ) :
    (nbMask r n i).testBit j = (decide (j < n) && edge r i j) := by
  unfold nbMask
  rw [foldl_or_bit (edge r i) (List.range n) 0 j]
  simp [List.mem_range]

private lemma testBit_div_two (m j : ℕ) : (m / 2).testBit j = m.testBit (j + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_div_eq_div_mul, Nat.pow_succ']

private lemma popCountAux_eq : ∀ (k m acc : ℕ),
    popCountAux k m acc = acc + ((List.range k).filter fun j => m.testBit j).length
  | 0, _, acc => by simp [popCountAux]
  | k + 1, m, acc => by
    rw [popCountAux, popCountAux_eq k (m / 2), List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    have hmap : ((List.range k).filter (fun j => m.testBit (j + 1))).length =
        ((List.range k).filter (fun j => (m / 2).testBit j)).length := by
      congr 1
      apply List.filter_congr
      intro j _
      exact (testBit_div_two m j).symm
    cases Nat.mod_two_eq_zero_or_one m with
    | inl h =>
      have h0 : m.testBit 0 = false := by rw [Nat.testBit_zero, h]; rfl
      simp [h, h0, Function.comp_def, hmap]
    | inr h =>
      have h0 : m.testBit 0 = true := by rw [Nat.testBit_zero, h]; rfl
      simp [h, h0, Function.comp_def, hmap]; omega

private lemma popCountAux_nbMask (r : Rows) (n i : ℕ) :
    popCountAux n (nbMask r n i) 0 = (neighbours r n i).length := by
  rw [popCountAux_eq, Nat.zero_add]
  unfold neighbours
  congr 1
  apply List.filter_congr
  intro j hj
  rw [nbMask_testBit, decide_eq_true (List.mem_range.mp hj), Bool.true_and]

private lemma forbMaskFast_testBit (r : Rows) (n u i : ℕ) (hu : u < n) :
    let nbs := (List.range n).map (nbMask r n)
    (forbMaskFast nbs n u).testBit i = true ↔
      i < n ∧ (8 ≤ (neighbours r n i).length ∨ edge r u i = true) := by
  intro nbs
  unfold forbMaskFast
  rw [foldl_or_bit _ (List.range n) 0 i]
  have hget : ∀ k < n, nbs.getD k 0 = nbMask r n k := fun k hk => by
    simp [nbs, List.getD_eq_getElem?_getD, hk]
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem,
    List.mem_range, Bool.or_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨hi, h⟩
    rw [hget i hi, hget u hu, popCountAux_nbMask, nbMask_testBit, decide_eq_true hi, Bool.true_and] at h
    exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    rw [hget i hi, hget u hu, popCountAux_nbMask, nbMask_testBit, decide_eq_true hi, Bool.true_and]
    exact h

private lemma twinReqFor_testBit (r : Rows) (n u i j : ℕ) (hi : i < n) :
    let nbs := (List.range n).map (nbMask r n)
    (twinReqFor nbs u i).testBit j = true ↔
      j < i ∧ j ≠ u ∧ nbMask r n j = nbMask r n i := by
  intro nbs
  unfold twinReqFor
  rw [foldl_or_bit _ (List.range i) 0 j]
  have hget : ∀ k < n, nbs.getD k 0 = nbMask r n k := fun k hk => by
    simp [nbs, List.getD_eq_getElem?_getD, hk]
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem,
    List.mem_range, Bool.not_eq_true', Nat.beq_eq]
  constructor
  · rintro ⟨hj, hju, hnb⟩
    rw [hget i hi, hget j (by omega)] at hnb
    exact ⟨hj, fun h => by subst h; simp at hju, hnb⟩
  · rintro ⟨hj, hju, hnb⟩
    refine ⟨hj, nat_beq_false hju, ?_⟩
    rw [hget i hi, hget j (by omega)]
    exact hnb

private lemma compMask_testBit (c : List ℕ) (v : ℕ) :
    (compMask c).testBit v = true ↔ v ∈ c := by
  unfold compMask
  have h := foldl_or_bit (fun _ => true) c 0 v
  simp only [Nat.zero_testBit, Bool.false_or, Bool.and_true, ite_true] at h
  rw [h, List.contains_iff_mem]

private lemma unique_bit_of_pow2 : ∀ (x : ℕ), x ≠ 0 → x &&& (x - 1) = 0 →
    ∀ a b : ℕ, x.testBit a = true → x.testBit b = true → a = b := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx hand a b ha hb
    by_cases hx1 : x = 1
    · subst hx1
      have h0 : ∀ t, (1 : ℕ).testBit t = true → t = 0 := fun t ht => by
        cases t with
        | zero => rfl
        | succ t =>
          have hlt : (1 : ℕ) < 2 ^ (t + 1) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le t))
            omega
          rw [Nat.testBit_lt_two_pow hlt] at ht; simp at ht
      exact (h0 a ha).trans (h0 b hb).symm
    · have hmod : x % 2 = 0 := by
        by_contra hne
        have hdiv : (x - 1) / 2 = x / 2 := by omega
        have hpos : x / 2 ≠ 0 := by omega
        have h0 : (x &&& (x - 1)) / 2 = 0 := by rw [hand]
        have hbit : ∀ t, ((x &&& (x - 1)) / 2).testBit t = (x / 2).testBit t := by
          intro t
          rw [testBit_div_two, Nat.testBit_and, ← testBit_div_two, ← testBit_div_two, hdiv, Bool.and_self]
        apply hpos
        apply Nat.eq_of_testBit_eq
        intro t
        rw [← hbit t, h0, Nat.zero_testBit]
      have hkx : x / 2 < x := Nat.div_lt_self (by omega) (by decide)
      have hk0 : x / 2 ≠ 0 := by omega
      have hkand : (x / 2) &&& (x / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro t
        have hsub : (x - 1) / 2 = x / 2 - 1 := by omega
        rw [Nat.zero_testBit, Nat.testBit_and, ← hsub, testBit_div_two, testBit_div_two,
          ← Nat.testBit_and, hand, Nat.zero_testBit]
      have ha0 : a ≠ 0 := by
        intro hz; subst hz; rw [Nat.testBit_zero, hmod] at ha; simp at ha
      have hb0 : b ≠ 0 := by
        intro hz; subst hz; rw [Nat.testBit_zero, hmod] at hb; simp at hb
      have ha' : (x / 2).testBit (a - 1) = true := by
        rw [testBit_div_two, show a - 1 + 1 = a by omega]; exact ha
      have hb' : (x / 2).testBit (b - 1) = true := by
        rw [testBit_div_two, show b - 1 + 1 = b by omega]; exact hb
      have heq := ih (x / 2) hkx hk0 hkand (a - 1) (b - 1) ha' hb'
      omega

private lemma forestKills_of_mask {comps : List (List ℕ)} {m : ℕ}
    (hnd : comps.flatten.Nodup) (hk : forestKillsMask (comps.map compMask) m = true) :
    forestKills comps m = true := by
  unfold forestKills
  rw [List.all_eq_true]
  intro c hc
  rw [beq_iff_eq]
  unfold forestKillsMask at hk
  rw [List.all_eq_true] at hk
  have hcm := hk (compMask c) (List.mem_map_of_mem hc)
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hcm
  set x := m &&& compMask c
  have hx0 : x ≠ 0 := fun h => by rw [h] at hcm; simp at hcm
  have hex : ∃ v, x.testBit v = true := by
    by_contra hnone; push Not at hnone
    apply hx0; apply Nat.eq_of_testBit_eq; intro v
    rw [Nat.zero_testBit, Bool.eq_false_iff]; exact hnone v
  obtain ⟨v, hv⟩ := hex
  have hmem : ∀ w, w ∈ c.filter (fun u => m.testBit u) ↔ w = v := by
    intro w
    rw [List.mem_filter, ← compMask_testBit c w, ← Bool.and_eq_true, ← Nat.testBit_and]
    constructor
    · intro hw
      have hxw : x.testBit w = true := by
        dsimp only [x]; rw [Nat.testBit_and, Bool.and_eq_true]
        rw [Nat.testBit_and, Bool.and_eq_true] at hw
        exact ⟨hw.2, hw.1⟩
      exact unique_bit_of_pow2 x hx0 hcm.2 w v hxw hv
    · rintro rfl
      rw [Nat.testBit_and, Bool.and_eq_true]
      dsimp only [x] at hv
      rw [Nat.testBit_and, Bool.and_eq_true] at hv
      exact ⟨hv.2, hv.1⟩
  have hc_nd : c.Nodup := by
    clear hk hcm hx0 hv hmem
    induction comps with
    | nil => simp at hc
    | cons a as ih =>
      rw [List.flatten_cons, List.nodup_append] at hnd
      rcases List.mem_cons.mp hc with rfl | hcas
      · exact hnd.1
      · exact ih hnd.2.1 hcas
  have hf_nd : (c.filter fun u => m.testBit u).Nodup := hc_nd.filter _
  cases hf : c.filter (fun u => m.testBit u) with
  | nil =>
    have : v ∈ ([] : List ℕ) := hf ▸ (hmem v).mpr rfl
    simp at this
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l' =>
      rw [hf, List.nodup_cons] at hf_nd
      have ha : a = v := (hmem a).mp (by rw [hf]; simp)
      have hb : b = v := (hmem b).mp (by rw [hf]; simp)
      subst ha; subst hb
      exact (hf_nd.1 List.mem_cons_self).elim

private lemma pullMask_testBit (a : Fin 5) (flip : Bool) {m : ℕ} (hm : m ∈ validMasks) (i : ℕ) :
    (pullMask a.val flip m).testBit i =
      (decide (i < 5) && m.testBit (if flip then (a.val + 5 - i) % 5 else (a.val + i) % 5)) := by
  by_cases hi : i < 5
  · have hdec : ∀ (a : Fin 5) (flip : Bool), ∀ m ∈ validMasks, ∀ i : Fin 5,
        (pullMask a.val flip m).testBit i.val =
          m.testBit (if flip then (a.val + 5 - i.val) % 5 else (a.val + i.val) % 5) := by
      decide +kernel
    simpa [hi] using hdec a flip m hm ⟨i, hi⟩
  · have hlt : ∀ (a : Fin 5) (flip : Bool), ∀ m ∈ validMasks, pullMask a.val flip m < 2 ^ 5 := by
      decide +kernel
    rw [decide_eq_false hi, Bool.false_and,
      Nat.testBit_lt_two_pow ((hlt a flip m hm).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma dih_val (a : Fin 5) (flip : Bool) (i : Fin 5) :
    (dih a flip i).val = if flip then (a.val + 5 - i.val) % 5 else (a.val + i.val) % 5 := by
  fin_cases a <;> cases flip <;> fin_cases i <;> decide

omit [Fintype V] [DecidableRel G.Adj] in
private lemma tree_of_order {n : ℕ} {r : Rows} {f : ℕ → V} (hl : Labelled G r n f)
    (l : List ℕ) (ht : isTreeOrder r n l = true) :
    (∀ i ∈ l, i < n) ∧ (l.toFinset.image f).card = l.length ∧
      (G.induce (↑(l.toFinset.image f) : Set V)).IsTree := by
  induction l with
  | nil => simp [isTreeOrder] at ht
  | cons i l ih =>
    rw [isTreeOrder, Bool.and_eq_true, Nat.ble_eq] at ht
    obtain ⟨hi, ht⟩ := ht
    have hi' : i < n := by omega
    by_cases h : l = []
    · subst l
      rw [show [i].toFinset = {i} by ext; simp, image_singleton]
      simpa [hi'] using singleton_isTree (G := G) (f i)
    have hempty : l.isEmpty = false := by simpa using h
    simp only [hempty, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ht
    obtain ⟨⟨hnot, hone⟩, hl'⟩ := ht
    have hne : i ∉ l := by simpa using hnot
    obtain ⟨hb, hc, htree⟩ := ih hl'
    have hn : f i ∉ l.toFinset.image f := by
      intro hm
      obtain ⟨j, hj, he⟩ := mem_image.mp hm
      have hj' := List.mem_toFinset.mp hj
      exact hne ((hl.inj j (hb j hj') i hi' he) ▸ hj')
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact hi'
      · exact hb _ hm
    · rw [List.toFinset_cons, image_insert, card_insert_of_notMem hn, hc, List.length_cons]
    · obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hone
      have hj' : j ∈ l.filter (edge r i) := by rw [hj]; simp
      obtain ⟨hm, he⟩ := List.mem_filter.mp hj'
      rw [List.toFinset_cons, image_insert]
      apply htree.induce_insert_of_unique_adj hn
        (mem_image_of_mem _ (List.mem_toFinset.mpr hm)) ((hl.adj _ hi' j (hb j hm)).mp he)
      intro y hy hay
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      have hk' := List.mem_toFinset.mp hk
      have hm' : k ∈ l.filter (edge r i) :=
        List.mem_filter.mpr ⟨hk', (hl.adj i hi' k (hb k hk')).mpr hay⟩
      rw [hj, List.mem_singleton] at hm'
      rw [hm']

private def Outside (n : ℕ) (f : ℕ → V) (x : V) := ∀ i < n, f i ≠ x

private def observe (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (y : V) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if G.Adj y (f k) then observe G f y k ||| 2 ^ k else observe G f y k

omit [Fintype V] [DecidableEq V] in
private lemma observe_bit (f : ℕ → V) (y : V) (k i : ℕ) :
    (observe G f y k).testBit i = true ↔ i < k ∧ G.Adj y (f i) := by
  induction k with
  | zero => simp [observe]
  | succ k ih =>
    rw [observe]
    split
    · rename_i hk
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
      by_cases he : k = i
      · subst i; simp [hk]
      · rw [or_iff_left he, show (i < k + 1) = (i < k) by apply propext; omega]
    · rename_i hk
      rw [ih]
      by_cases he : k = i
      · subst i; simp [hk]
      · rw [show (i < k + 1) = (i < k) by apply propext; omega]

omit [Fintype V] [DecidableEq V] in
private lemma observe_lt_two_pow (f : ℕ → V) (y : V) (k : ℕ) :
    observe G f y k < 2 ^ k := by
  induction k with
  | zero => simp [observe]
  | succ k ih =>
    rw [observe]
    have hlt : observe G f y k < 2 ^ (k + 1) :=
      ih.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
    split
    · exact Nat.or_lt_two_pow hlt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
    · exact hlt

omit [Fintype V] [DecidableEq V] in
private lemma observe_five (f : ℕ → V) (y : V) {n : ℕ} (hn : 5 ≤ n) :
    observe G f y n % 32 = observe G f y 5 := by
  change observe G f y n % 2 ^ 5 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
    observe_bit, observe_bit]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.trans_le hn, h.2⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma observe_dih (v : Fin 5 → V) (a : Fin 5) (flip : Bool) (y : V)
    (hm : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5 ∈ validMasks) :
    observe G (fun i => v (dih a flip ⟨i % 5, Nat.mod_lt _ (by decide)⟩)) y 5 =
      pullMask a.val flip (observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, observe_bit, pullMask_testBit a flip hm i, Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hadj⟩
    refine ⟨hi, ?_⟩
    rw [observe_bit]
    have hlt : (dih a flip ⟨i, hi⟩).val < 5 := (dih a flip ⟨i, hi⟩).isLt
    rw [← dih_val a flip ⟨i, hi⟩]
    refine ⟨hlt, ?_⟩
    have hmod : i % 5 = i := Nat.mod_eq_of_lt hi
    have hmod2 : (dih a flip ⟨i, hi⟩).val % 5 = (dih a flip ⟨i, hi⟩).val := Nat.mod_eq_of_lt hlt
    simpa [Fin.ext_iff, hmod, hmod2] using hadj
  · rintro ⟨hi, hbit⟩
    rw [← dih_val a flip ⟨i, hi⟩, observe_bit] at hbit
    refine ⟨hi, ?_⟩
    have hmod : i % 5 = i := Nat.mod_eq_of_lt hi
    have hmod2 : (dih a flip ⟨i, hi⟩).val % 5 = (dih a flip ⟨i, hi⟩).val :=
      Nat.mod_eq_of_lt (dih a flip ⟨i, hi⟩).isLt
    simpa [Fin.ext_iff, hmod, hmod2] using hbit.2

omit [Fintype V] in
private lemma forestKills_tree {r : Rows} {n : ℕ} {f : ℕ → V} {y : V}
    (hl : Labelled G r n f) (ho : Outside n f y)
    (comps : List (List ℕ)) (hvf : validForest r n comps = true)
    (hk : forestKillsMask (comps.map compMask) (observe G f y n) = true) :
    let T := insert y (comps.flatten.toFinset.image f)
    T.card = comps.flatten.length + 1 ∧ (G.induce (↑T : Set V)).IsTree := by
  simp only [validForest, Bool.and_eq_true, List.all_eq_true] at hvf
  obtain ⟨⟨hndB, htrees⟩, hnc⟩ := hvf
  have hnd := nodup_of_nodupB hndB
  have hk' := forestKills_of_mask hnd hk
  simp only [forestKills, List.all_eq_true, beq_iff_eq] at hk'
  have aux : ∀ (cs : List (List ℕ)),
      cs.flatten.Nodup →
      (∀ c ∈ cs, isTreeOrder r n c = true) →
      noCrossEdges r cs = true →
      (∀ c ∈ cs, (c.filter fun v => (observe G f y n).testBit v).length = 1) →
      (∀ i ∈ cs.flatten, i < n) ∧
      (insert y (cs.flatten.toFinset.image f)).card = cs.flatten.length + 1 ∧
      (G.induce (↑(insert y (cs.flatten.toFinset.image f)) : Set V)).IsTree := by
    intro cs
    induction cs with
    | nil =>
      intro _ _ _ _
      refine ⟨by simp, by simp, ?_⟩
      simpa using singleton_isTree (G := G) y
    | cons c cs ih =>
      intro hndc htc hncc hkc
      rw [List.flatten_cons, List.nodup_append] at hndc
      rw [noCrossEdges, Bool.and_eq_true, List.all_eq_true] at hncc
      obtain ⟨hbd_c, hcard_c, htree_c⟩ := tree_of_order hl c (htc c List.mem_cons_self)
      obtain ⟨hbd_cs, hcard_cs, htree_cs⟩ := ih hndc.2.1
        (fun c' hc' => htc c' (List.mem_cons_of_mem _ hc')) hncc.2
        (fun c' hc' => hkc c' (List.mem_cons_of_mem _ hc'))
      let A := insert y (cs.flatten.toFinset.image f)
      let B := c.toFinset.image f
      have hdis : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hzB
        have hjc : j ∈ c := List.mem_toFinset.mp hj
        rcases mem_insert.mp hzA with hzy | hzcs
        · exact ho j (hbd_c j hjc) hzy
        · obtain ⟨i, hi, hij⟩ := mem_image.mp hzcs
          have hics : i ∈ cs.flatten := List.mem_toFinset.mp hi
          have heq : j = i := hl.inj j (hbd_c j hjc) i (hbd_cs i hics) hij.symm
          exact hndc.2.2 j hjc i hics heq
      obtain ⟨a, ha_eq⟩ := List.length_eq_one_iff.mp (hkc c List.mem_cons_self)
      have ha_mem : a ∈ c.filter (fun v => (observe G f y n).testBit v) := by rw [ha_eq]; simp
      obtain ⟨hac, hab⟩ := List.mem_filter.mp ha_mem
      have hy_a : G.Adj y (f a) := ((observe_bit f y n a).mp hab).2
      have huniq : ∀ x ∈ A, ∀ z ∈ B, G.Adj x z → x = y ∧ z = f a := by
        intro x hxA z hzB hxz
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hzB
        have hjc : j ∈ c := List.mem_toFinset.mp hj
        rcases mem_insert.mp hxA with hxy | hxcs
        · rw [hxy] at hxz ⊢
          have hjf : j ∈ c.filter (fun v => (observe G f y n).testBit v) :=
            List.mem_filter.mpr ⟨hjc, (observe_bit f y n j).mpr ⟨hbd_c j hjc, hxz⟩⟩
          rw [ha_eq, List.mem_singleton] at hjf
          exact ⟨rfl, congrArg f hjf⟩
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hxcs
          have hics : i ∈ cs.flatten := List.mem_toFinset.mp hi
          obtain ⟨c', hc's, hic'⟩ := List.mem_flatten.mp hics
          have hno := hncc.1 c' hc's
          simp only [List.all_eq_true, Bool.not_eq_true'] at hno
          have hf1 := hno j hjc i hic'
          have hf2 := (hl.adj j (hbd_c j hjc) i (hbd_cs i hics)).mpr hxz.symm
          rw [hf1] at hf2; simp at hf2
      have hunion : insert y ((c :: cs).flatten.toFinset.image f) = A ∪ B := by
        ext z
        simp only [A, B, List.flatten_cons, List.toFinset_append, image_union, mem_insert,
          mem_union]
        tauto
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [List.flatten_cons, List.mem_append] at hi
        rcases hi with hic | hics
        · exact hbd_c i hic
        · exact hbd_cs i hics
      · rw [hunion, card_union_of_disjoint hdis, hcard_cs, hcard_c, List.flatten_cons,
          List.length_append]
        omega
      · rw [hunion]
        exact isTree_union_bridge hdis htree_cs htree_c (mem_insert_self y _)
          (mem_image_of_mem _ (List.mem_toFinset.mpr hac)) hy_a huniq
  have hres := aux comps hnd htrees hnc hk'
  exact ⟨hres.2.1, hres.2.2⟩

omit [Fintype V] in
private lemma valid_c5_mask (htf : G.CliqueFree 3) (v : Fin 5 → V)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) (y : V) :
    observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5 ∈ validMasks := by
  have hlt : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) y 5 < 32 :=
    observe_lt_two_pow _ y 5
  have hna : ∀ i : Fin 5,
      (observe G (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) y 5).testBit i.val = true →
      (observe G (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) y 5).testBit (i + 1).val = false := by
    intro i hi
    rw [Bool.eq_false_iff]
    intro hi1
    have h1 := ((observe_bit _ y 5 i.val).mp hi).2
    have h2 := ((observe_bit _ y 5 (i + 1).val).mp hi1).2
    have hm1 : (⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hm2 : (⟨(i + 1).val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i + 1 :=
      Fin.ext (Nat.mod_eq_of_lt (i + 1).isLt)
    rw [hm1] at h1; rw [hm2] at h2
    exact no_triangle htf h1 h2 ((ha i (i + 1)).mpr (Or.inl rfl))
  have hdec : ∀ m : Fin 32,
      (∀ i : Fin 5, m.val.testBit i.val = true → m.val.testBit (i + 1).val = false) →
      m.val ∈ validMasks := by decide +kernel
  exact hdec ⟨_, hlt⟩ hna

/- Swap two twins i, j != u in a Labelled embedding to reach twin-canonicality by descent on observe. -/
private def swapFn (f : ℕ → V) (i j : ℕ) : ℕ → V :=
  fun k => if k = i then f j else if k = j then f i else f k

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma labelled_swap {r : Rows} {n i j : ℕ} {f : ℕ → V}
    (hl : Labelled G r n f) (hi : i < n) (hj : j < n)
    (heq : nbMask r n i = nbMask r n j) :
    Labelled G r n (swapFn f i j) := by
  by_cases hij : i = j
  · subst hij
    have hfn : swapFn f i i = f := by funext k; by_cases hk : k = i <;> simp [swapFn, hk]
    rw [hfn]; exact hl
  have hnb : ∀ k < n, edge r i k = edge r j k := by
    intro k hk
    have hb := congrArg (fun m => m.testBit k) heq
    rw [nbMask_testBit, nbMask_testBit] at hb
    simpa [hk] using hb
  let sw : ℕ → ℕ := fun k => if k = i then j else if k = j then i else k
  have hsw_fn : ∀ k, swapFn f i j k = f (sw k) := fun k => by
    simp only [swapFn, sw]; split_ifs <;> rfl
  have hsw_inv : ∀ k, sw (sw k) = k := fun k => by
    simp only [sw]
    by_cases hki : k = i
    · rw [hki]; simp [Ne.symm hij]
    · by_cases hkj : k = j
      · rw [hkj]; simp [Ne.symm hij]
      · simp [hki, hkj]
  have hsw_lt : ∀ k < n, sw k < n := fun k hk => by
    simp only [sw]; split_ifs <;> assumption
  have hsw_edge : ∀ a < n, ∀ b < n, edge r (sw a) (sw b) = edge r a b := by
    intro a ha b hb
    by_cases hai : a = i
    · by_cases hbi : b = i
      · simp [sw, hai, hbi, edge_self]
      · by_cases hbj : b = j
        · simp [sw, hai, hbj, Ne.symm hij, edge_symm]
        · simp [sw, hai, hbi, hbj, (hnb b hb).symm]
    · by_cases haj : a = j
      · by_cases hbi : b = i
        · simp [sw, haj, hbi, Ne.symm hij, edge_symm]
        · by_cases hbj : b = j
          · simp [sw, haj, hbj, Ne.symm hij, edge_self]
          · simp [sw, haj, Ne.symm hij, hbi, hbj, hnb b hb]
      · by_cases hbi : b = i
        · simp only [sw, hai, haj, hbi, ↓reduceIte]
          rw [edge_symm r a j, ← hnb a ha, edge_symm r i a]
        · by_cases hbj : b = j
          · simp only [sw, hai, haj, hbj, Ne.symm hij, ↓reduceIte]
            rw [edge_symm r a i, hnb a ha, edge_symm r j a]
          · simp [sw, hai, haj, hbi, hbj]
  constructor
  · intro a ha b hb hab
    rw [hsw_fn, hsw_fn] at hab
    have h := hl.inj (sw a) (hsw_lt a ha) (sw b) (hsw_lt b hb) hab
    have h2 := congrArg sw h
    rwa [hsw_inv, hsw_inv] at h2
  · intro a ha b hb
    rw [hsw_fn, hsw_fn, ← hsw_edge a ha b hb]
    exact hl.adj (sw a) (hsw_lt a ha) (sw b) (hsw_lt b hb)

omit [Fintype V] [DecidableEq V] in
private lemma outside_swap {n i j : ℕ} {f : ℕ → V} {y : V}
    (hi : i < n) (hj : j < n) (ho : Outside n f y) :
    Outside n (swapFn f i j) y := by
  intro k hk
  simp only [swapFn]
  split
  · exact ho j hj
  · split
    · exact ho i hi
    · exact ho k hk

private lemma or_two_pow_eq_add {a k : ℕ} (ha : a < 2 ^ k) : a ||| 2 ^ k = a + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases htk : t < k
  · have hne : k ≠ t := by omega
    simp only [decide_eq_false hne, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ t * 2 ^ (k - t) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' htk.le]
    have hdiv : (a + 2 ^ k) / 2 ^ t = a / 2 ^ t + 2 ^ (k - t) := by
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
    have heven : 2 ^ (k - t) % 2 = 0 := by
      have hk1 : k - t = (k - t - 1) + 1 := by omega
      rw [hk1, Nat.pow_succ']
      omega
    rw [hdiv]
    have hmod : (a / 2 ^ t + 2 ^ (k - t)) % 2 = a / 2 ^ t % 2 := by omega
    rw [hmod]
  · by_cases hteq : t = k
    · subst hteq
      simp only [decide_true, Bool.or_true]
      symm
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
        Nat.add_div_right a (Nat.two_pow_pos t), Nat.div_eq_of_lt ha]
    · have hne : k ≠ t := by omega
      have hlt1 : a < 2 ^ t := ha.trans (Nat.pow_lt_pow_right (by decide) (by omega))
      have hlt2 : a + 2 ^ k < 2 ^ t := by
        have h2 : 2 ^ (k + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ'] at h2
        omega
      rw [decide_eq_false hne, Bool.or_false, Nat.testBit_lt_two_pow hlt1,
        Nat.testBit_lt_two_pow hlt2]

omit [Fintype V] [DecidableEq V] in
private lemma observe_succ_eq_add (f : ℕ → V) (y : V) (k : ℕ) :
    observe G f y (k + 1) = observe G f y k + if G.Adj y (f k) then 2 ^ k else 0 := by
  rw [observe]
  split
  · exact or_two_pow_eq_add (observe_lt_two_pow f y k)
  · simp

omit [Fintype V] [DecidableEq V] in
private lemma observe_swap_lt {n i j : ℕ} {f : ℕ → V} {y : V}
    (hj : j < i) (hi : i < n)
    (hbi : (observe G f y n).testBit i = true)
    (hbj : (observe G f y n).testBit j = false) :
    observe G (swapFn f i j) y n < observe G f y n := by
  have h1 : G.Adj y (f i) := ((observe_bit f y n i).mp hbi).2
  have h2 : ¬ G.Adj y (f j) := fun h => by
    have := (observe_bit f y n j).mpr ⟨by omega, h⟩
    rw [hbj] at this; simp at this
  have hbal : ∀ k, observe G (swapFn f i j) y k + (if i < k then 2 ^ i else 0) =
      observe G f y k + (if j < k then 2 ^ j else 0) := by
    intro k
    induction k with
    | zero => simp [observe]
    | succ k ih =>
      rw [observe_succ_eq_add, observe_succ_eq_add]
      by_cases hkj : k = j
      · rw [hkj] at ih ⊢
        have hji : j ≠ i := by omega
        have hfn : swapFn f i j j = f i := by simp [swapFn, hji]
        rw [hfn]
        simp only [if_pos h1, if_neg h2,
          if_neg (show ¬ i < j by omega), if_neg (show ¬ i < j + 1 by omega),
          if_neg (show ¬ j < j by omega), if_pos (show j < j + 1 by omega)] at ih ⊢
        omega
      · by_cases hki : k = i
        · rw [hki] at ih ⊢
          have hfn : swapFn f i j i = f j := by simp [swapFn]
          rw [hfn]
          simp only [if_neg h2, if_pos h1,
            if_neg (show ¬ i < i by omega), if_pos (show i < i + 1 by omega),
            if_pos hj, if_pos (show j < i + 1 by omega)] at ih ⊢
          omega
        · have hfn : swapFn f i j k = f k := by simp [swapFn, hki, hkj]
          rw [hfn]
          have hi_iff : (i < k + 1) ↔ (i < k) := by omega
          have hj_iff : (j < k + 1) ↔ (j < k) := by omega
          simp only [hi_iff, hj_iff]
          omega
  have hfinal := hbal n
  simp only [if_pos hi, if_pos (hj.trans hi)] at hfinal
  have hpow : 2 ^ j < 2 ^ i := Nat.pow_lt_pow_right (by decide) hj
  omega

omit [Fintype V] [DecidableEq V] in
private lemma make_twin_canon_inv {r : Rows} {n u : ℕ} {f : ℕ → V} {y : V}
    (P : (ℕ → V) → Prop)
    (hP_swap : ∀ g i j, i < n → j < n → nbMask r n i = nbMask r n j → P g → P (swapFn g i j))
    (hPf : P f)
    (hl : Labelled G r n f) (ho : Outside n f y) (hu : u < n) (huy : G.Adj (f u) y) :
    ∃ f' : ℕ → V, P f' ∧ Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧
      isTwinCanon r n u (observe G f' y n) = true := by
  suffices ∀ M : ℕ, ∀ f : ℕ → V, observe G f y n ≤ M → P f →
      Labelled G r n f → Outside n f y → G.Adj (f u) y →
      ∃ f' : ℕ → V, P f' ∧ Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧
        isTwinCanon r n u (observe G f' y n) = true by
    exact this (observe G f y n) f le_rfl hPf hl ho huy
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro f hle hPf hl ho huy
    by_cases hc : isTwinCanon r n u (observe G f y n) = true
    · exact ⟨f, hPf, hl, ho, huy, hc⟩
    · have hfalse : isTwinCanon r n u (observe G f y n) = false := Bool.eq_false_iff.mpr hc
      unfold isTwinCanon isTwinCanonWith at hfalse
      simp only [List.all_eq_false, List.mem_range] at hfalse
      obtain ⟨i, hi, hi_bad⟩ := hfalse
      by_cases hiu : i = u
      · subst hiu; simp at hi_bad
      by_cases hbi : (observe G f y n).testBit i = true
      · have hci : (i == u || !(observe G f y n).testBit i) = false := by simp [hiu, hbi]
        rw [hci] at hi_bad
        simp only [Bool.false_eq_true, ↓reduceIte] at hi_bad
        have hi_bad' := Bool.eq_false_iff.mpr hi_bad
        simp only [List.all_eq_false, List.mem_range] at hi_bad'
        obtain ⟨j, hj, hj_bad⟩ := hi_bad'
        by_cases hju : j = u
        · subst hju; simp at hj_bad
        have hget : ∀ k < n, ((List.range n).map (nbMask r n)).getD k 0 = nbMask r n k := by
          intro k hk
          simp [List.getD_eq_getElem?_getD, hk]
        rw [hget i hi, hget j (by omega)] at hj_bad
        by_cases hnb : nbMask r n j = nbMask r n i
        · have hcj : (j == u || (nbMask r n j != nbMask r n i)) = false := by simp [hju, hnb]
          rw [hcj] at hj_bad
          simp only [Bool.false_eq_true, ↓reduceIte] at hj_bad
          have hj_bad' : (observe G f y n).testBit j = false := Bool.eq_false_iff.mpr hj_bad
          have hlt := observe_swap_lt (G := G) hj hi hbi hj_bad'
          have hl' := labelled_swap hl hi (by omega) hnb.symm
          have ho' := outside_swap (i := i) (j := j) hi (by omega) ho
          have huy' : G.Adj (swapFn f i j u) y := by
            simp only [swapFn, Ne.symm hiu, Ne.symm hju, ↓reduceIte]; exact huy
          exact ih (observe G (swapFn f i j) y n) (hlt.trans_le hle) (swapFn f i j) le_rfl (hP_swap f i j hi (by omega) hnb.symm hPf) hl' ho' huy'
        · simp [hnb] at hj_bad
      · simp [hbi] at hi_bad

omit [Fintype V] [DecidableEq V] in
private lemma make_twin_canon {r : Rows} {n u : ℕ} {f : ℕ → V} {y : V}
    (hl : Labelled G r n f) (ho : Outside n f y) (hu : u < n) (huy : G.Adj (f u) y) :
    ∃ f' : ℕ → V, Labelled G r n f' ∧ Outside n f' y ∧ G.Adj (f' u) y ∧
      isTwinCanon r n u (observe G f' y n) = true := by
  obtain ⟨f', _, h⟩ := make_twin_canon_inv (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) trivial hl ho hu huy
  exact ⟨f', h⟩

private def more (f : ℕ → V) (n : ℕ) (y : V) : ℕ → V := fun i => if i = n then y else f i

omit [Fintype V] [DecidableEq V] in
private lemma labelled_more {r : Rows} {n : ℕ} {f : ℕ → V} {y : V}
    (hl : Labelled G r n f) (ho : Outside n f y) :
    Labelled G (extend r n (observe G f y n)) (n + 1) (more f n y) := by
  constructor
  · intro i hi j hj he
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hi <;>
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hj
    · rfl
    · simp [more, hj.ne, (ho j hj).symm] at he
    · simp [more, hi.ne, ho i hi] at he
    · exact hl.inj i hi j hj (by simpa [more, hi.ne, hj.ne] using he)
  · intro i hi j hj
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hi <;>
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hj
    · simp [edge_self, more]
    · rw [edge_symm, edge_of_lt _ hj, extend_self]
      simp [more, hj.ne, observe_bit, hj]
    · rw [edge_of_lt _ hi, extend_self]
      simp [more, hi.ne, observe_bit, hi, adj_comm]
    · rw [edge_extend_lt r hi hj]
      simpa [more, hi.ne, hj.ne] using hl.adj i hi j hj

private lemma new_neighbour (hdeg : ∀ x : V, 7 ≤ (G.neighborFinset x).card)
    {r : Rows} {n u : ℕ} {f : ℕ → V}
    (hl : Labelled G r n f) (hu : u < n) (hsmall : (neighbours r n u).length < 7) :
    ∃ y, Outside n f y ∧ G.Adj (f u) y := by
  let S := (neighbours r n u).toFinset.image f
  have hs : S.card < (G.neighborFinset (f u)).card :=
    (card_image_le.trans (List.toFinset_card_le _)).trans_lt (hsmall.trans_le (hdeg _))
  obtain ⟨y, hy, hny⟩ := exists_mem_notMem_of_card_lt_card hs
  have he := (G.mem_neighborFinset _ _).mp hy
  refine ⟨y, ?_, he⟩
  intro i hi hei
  subst y
  apply hny
  exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_range.mpr hi, (hl.adj _ hu i hi).mpr he⟩))

private lemma masksFast_cover (htf : G.CliqueFree 3)
    (hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 8)
    {dom : Bool} {r : Rows} {n u : ℕ} {f : ℕ → V} {y : V}
    (hn5 : 5 ≤ n) (hl : Labelled G r n f) (ho : Outside n f y) (hu : u < n)
    (huy : G.Adj (f u) y) (htc : isTwinCanon r n u (observe G f y n) = true)
    (hdom_nz : dom = true → observe G f y n % 32 ≠ 0) :
    let nbs := (List.range n).map (nbMask r n)
    ∀ k ≤ n, (observe G f y k, ((List.range k).filter fun i => G.Adj y (f i)).length) ∈
      masksFast dom r nbs (forbMaskFast nbs n u) u k := by
  intro nbs k hk
  induction k with
  | zero => exact List.mem_singleton.mpr rfl
  | succ k ih =>
    have hprev := ih (by omega)
    rw [masksFast]
    have hstep_adj (hyk : G.Adj y (f k)) :
        ((List.range k).filter fun i => G.Adj y (f i)).length < 8 ∧
        r k &&& observe G f y k = 0 ∧
        (forbMaskFast nbs n u).testBit k = false := by
      have hlen : ((List.range k).filter fun i => G.Adj y (f i)).length < 8 := by
        let S := ((List.range k).filter fun i => G.Adj y (f i)).toFinset.image f
        have hsub : insert (f k) S ⊆ G.neighborFinset y := by
          intro z hz
          rw [G.mem_neighborFinset]
          rcases mem_insert.mp hz with rfl | hzS
          · exact hyk
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hzS
            exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
        have hfk : f k ∉ S := by
          intro h
          obtain ⟨i, hi, heq⟩ := mem_image.mp h
          have hik : i < k := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
          have := hl.inj i (by omega) k (by omega) heq
          omega
        have hcardS : S.card = ((List.range k).filter fun i => G.Adj y (f i)).length := by
          dsimp only [S]
          rw [card_image_of_injOn (fun a ha b hb hab =>
            hl.inj a (by have := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1; omega)
              b (by have := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1; omega) hab)]
          rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        have hle := (card_le_card hsub).trans (hdeg_hi y)
        rw [card_insert_of_notMem hfk, hcardS] at hle
        omega
      have hband : r k &&& observe G f y k = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, observe_bit]
        simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false]
        rintro ⟨hb, hi, hyi⟩
        have he : edge r i k = true := by rw [edge_of_lt r hi]; exact hb
        exact no_triangle htf hyi hyk ((hl.adj i (by omega) k (by omega)).mp he)
      have hforb : (forbMaskFast nbs n u).testBit k = false := by
        rw [Bool.eq_false_iff]
        intro hf
        obtain ⟨_, h7 | huk⟩ := (forbMaskFast_testBit r n u k hu).mp hf
        · let Sn := (neighbours r n k).toFinset.image f
          have hsub : insert y Sn ⊆ G.neighborFinset (f k) := by
            intro z hz
            rw [G.mem_neighborFinset]
            rcases mem_insert.mp hz with rfl | hzS
            · exact hyk.symm
            · obtain ⟨i, hi, rfl⟩ := mem_image.mp hzS
              have hfi := List.mem_filter.mp (List.mem_toFinset.mp hi)
              exact (hl.adj k (by omega) i (List.mem_range.mp hfi.1)).mp hfi.2
          have hySn : y ∉ Sn := by
            intro h
            obtain ⟨i, hi, heq⟩ := mem_image.mp h
            exact ho i (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1) heq
          have hcardSn : Sn.card = (neighbours r n k).length := by
            dsimp only [Sn, neighbours]
            rw [card_image_of_injOn (fun a ha b hb hab =>
              hl.inj a (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1)
                b (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1) hab)]
            rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          have hle := (card_le_card hsub).trans (hdeg_hi (f k))
          rw [card_insert_of_notMem hySn, hcardSn] at hle
          omega
        · exact no_triangle htf huy.symm hyk ((hl.adj u hu k (by omega)).mp huk)
      exact ⟨hlen, hband, hforb⟩
    have hcur_mem : (observe G f y (k + 1),
        ((List.range (k + 1)).filter fun i => G.Adj y (f i)).length) ∈
        (if Nat.beq k u then
          let ri := r k
          let bit := 2 ^ k
          (masksFast dom r nbs (forbMaskFast nbs n u) u k).flatMap fun mc =>
            if Nat.ble (mc.2 + 1) 8 && Nat.beq (ri &&& mc.1) 0 then [(mc.1 ||| bit, mc.2 + 1)] else []
        else if (forbMaskFast nbs n u).testBit k then
          masksFast dom r nbs (forbMaskFast nbs n u) u k
        else
          let ri := r k
          let bit := 2 ^ k
          let treq := twinReqFor nbs u k
          (masksFast dom r nbs (forbMaskFast nbs n u) u k).flatMap fun mc =>
            if Nat.ble (mc.2 + 1) 8 && Nat.beq (ri &&& mc.1) 0 && Nat.beq (mc.1 &&& treq) treq then
              [mc, (mc.1 ||| bit, mc.2 + 1)]
            else [mc]) := by
      rw [observe, List.range_succ, List.filter_append]
      by_cases hku : k = u
      · subst hku
        have hyk : G.Adj y (f k) := huy.symm
        obtain ⟨hlen, hband, _⟩ := hstep_adj hyk
        simp only [nat_beq_true, ↓reduceIte, List.mem_flatMap]
        refine ⟨(observe G f y k, ((List.range k).filter fun i => G.Adj y (f i)).length), hprev, ?_⟩
        have hble : Nat.ble (((List.range k).filter fun i => G.Adj y (f i)).length + 1) 8 = true :=
          Nat.ble_eq.mpr (by omega)
        simp [hyk, hble, hband]
      · simp only [nat_beq_false hku, Bool.false_eq_true, ↓reduceIte]
        by_cases hforb : (forbMaskFast nbs n u).testBit k = true
        · simp only [hforb, ↓reduceIte]
          have hny : ¬ G.Adj y (f k) := fun hyk => by
            have := (hstep_adj hyk).2.2; rw [hforb] at this; simp at this
          simpa [hny] using hprev
        · have hforbf : (forbMaskFast nbs n u).testBit k = false := Bool.eq_false_iff.mpr hforb
          simp only [hforbf, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
          refine ⟨(observe G f y k, ((List.range k).filter fun i => G.Adj y (f i)).length), hprev, ?_⟩
          by_cases hyk : G.Adj y (f k)
          · obtain ⟨hlen, hband, _⟩ := hstep_adj hyk
            have hble : Nat.ble (((List.range k).filter fun i => G.Adj y (f i)).length + 1) 8 = true :=
              Nat.ble_eq.mpr (by omega)
            have htreq : observe G f y k &&& twinReqFor nbs u k = twinReqFor nbs u k := by
              apply Nat.eq_of_testBit_eq
              intro j
              rw [Nat.testBit_and]
              by_cases hj : (twinReqFor nbs u k).testBit j = true
              · rw [hj, Bool.and_true]
                obtain ⟨hjk, hju, hnb_eq⟩ := (twinReqFor_testBit r n u k j (by omega)).mp hj
                unfold isTwinCanon isTwinCanonWith at htc
                rw [List.all_eq_true] at htc
                have hk_ok := htc k (List.mem_range.mpr (by omega))
                have hbitk : (observe G f y n).testBit k = true :=
                  (observe_bit f y n k).mpr ⟨by omega, hyk⟩
                have hci : (k == u || !(observe G f y n).testBit k) = false := by simp [hku, hbitk]
                rw [hci] at hk_ok
                simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hk_ok
                have hj_ok := hk_ok j (List.mem_range.mpr hjk)
                have hget : ∀ t < n, ((List.range n).map (nbMask r n)).getD t 0 = nbMask r n t :=
                  fun t ht => by simp [List.getD_eq_getElem?_getD, ht]
                rw [hget k (by omega), hget j (by omega), hnb_eq] at hj_ok
                have hcj : (j == u || (nbMask r n k != nbMask r n k)) = false := by simp [hju]
                rw [hcj] at hj_ok
                simp only [Bool.false_eq_true, ↓reduceIte] at hj_ok
                exact (observe_bit f y k j).mpr ⟨hjk, ((observe_bit f y n j).mp hj_ok).2⟩
              · have hjf : (twinReqFor nbs u k).testBit j = false := Bool.eq_false_iff.mpr hj
                simp [hjf]
            simp [hyk, hble, hband, htreq]
          · simp only [if_neg hyk, List.filter_singleton, decide_eq_false hyk]
            split <;> simp
    by_cases hdom4 : dom = true ∧ k = 4
    · rcases hdom4 with ⟨rfl, rfl⟩
      simp only [nat_beq_true, Bool.and_self, ↓reduceIte, List.mem_filter, Bool.not_eq_true']
      refine ⟨hcur_mem, nat_beq_false ?_⟩
      rw [← observe_five f y hn5]
      exact hdom_nz rfl
    · have hf : (dom && Nat.beq k 4) = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [Bool.and_eq_true, Nat.beq_eq] at h
        exact hdom4 h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact hcur_mem

private lemma covered_mem {α : Type} {p : ℕ → α → Bool} {l : List ℕ} {cs : List α}
    (h : covered p l cs = true) {m : ℕ} (hm : m ∈ l) : ∃ c, p m c = true := by
  induction l generalizing cs with
  | nil => simp at hm
  | cons a l ih =>
    cases cs with
    | nil => simp [covered] at h
    | cons c cs =>
      cases l with
      | nil =>
        simp only [covered] at h
        rw [List.mem_singleton.mp hm]
        exact ⟨c, h⟩
      | cons a' l' =>
        simp only [covered, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hm with rfl | hs
        · exact ⟨c, h.1⟩
        · exact ih h.2 hs

/- Round invariant I(live): every missed-pentagon 6-neighbor tuple has canon6 in live. -/
private def RoundInv (G : SimpleGraph V) [DecidableRel G.Adj] (live : List (List ℕ)) : Prop :=
  ∀ (v : Fin 5 → V), Function.Injective v →
    (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
    ∀ (x : V), (∀ i, ¬ G.Adj x (v i)) →
    ∀ (W : List V), W.Nodup → W.length = 7 → (∀ w ∈ W, G.Adj x w) →
      (∃ w ∈ W, ∃ i, G.Adj w (v i)) →
      canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) ∈ live

private def AllPentagonsDom (G : SimpleGraph V) : Prop :=
  ∀ (v : Fin 5 → V), Function.Injective v →
    (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
    ∀ x : V, ∃ i, G.Adj x (v i)

omit [Fintype V] [DecidableEq V] in
private lemma contactOn_eq_observe {r : Rows} {n c0 c1 c2 c3 c4 w : ℕ} {f : ℕ → V}
    (hl : Labelled G r n f) (h0 : c0 < n) (h1 : c1 < n) (h2 : c2 < n) (h3 : c3 < n) (h4 : c4 < n)
    (hw : w < n) :
    let v : Fin 5 → V := ![f c0, f c1, f c2, f c3, f c4]
    contactOn r c0 c1 c2 c3 c4 w =
      observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (f w) 5 := by
  intro v
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · rw [Bool.eq_iff_iff, observe_bit]
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    have hbit : ∀ (b0 b1 b2 b3 b4 : Bool) (k : Fin 5),
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0)).testBit k.val =
        ![b0, b1, b2, b3, b4] k := by decide +kernel
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 0
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 0 = edge r w c0 at hb
      rw [hb]; simp [v, hl.adj w hw c0 h0]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 1
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 1 = edge r w c1 at hb
      rw [hb]; simp [v, hl.adj w hw c1 h1]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 2
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 2 = edge r w c2 at hb
      rw [hb]; simp [v, hl.adj w hw c2 h2]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 3
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 3 = edge r w c3 at hb
      rw [hb]; simp [v, hl.adj w hw c3 h3]
    · have hb := hbit (edge r w c0) (edge r w c1) (edge r w c2) (edge r w c3) (edge r w c4) 4
      change (contactOn r c0 c1 c2 c3 c4 w).testBit 4 = edge r w c4 at hb
      rw [hb]; simp [v, hl.adj w hw c4 h4]
  · have hlt1 : contactOn r c0 c1 c2 c3 c4 w < 2 ^ 5 := by
      unfold contactOn
      split <;> split <;> split <;> split <;> split <;> omega
    have hlt2 : observe G (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) (f w) 5 < 2 ^ 5 :=
      observe_lt_two_pow _ (f w) 5
    rw [Nat.testBit_lt_two_pow (hlt1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (hlt2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma checkMiss_sound (hdeg : ∀ x : V, 7 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) {dom : Bool} {live : List (List ℕ)}
    (hinv : if dom then AllPentagonsDom G else RoundInv G live)
    {r : Rows} {n pk : ℕ} {f : ℕ → V} (hl : Labelled G r n f)
    (hm : checkMissFast dom live (if dom then [] else live.map maskKey) r n pk = true) : False := by
  unfold checkMissFast at hm
  set c0 := pk % 32
  set c1 := (pk / 32) % 32
  set c2 := (pk / 1024) % 32
  set c3 := (pk / 32768) % 32
  set c4 := (pk / 1048576) % 32
  set u  := (pk / 33554432) % 32
  set dr := (pk / 1073741824) % 32
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    Nat.ble_eq, Bool.not_eq_true'] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbd, hndB⟩, he01⟩, he12⟩, he23⟩, he34⟩, he40⟩, hu'⟩, hmiss⟩, hrest⟩ := hm
  have h0 : c0 < n := by have := hbd c0 (Or.inl rfl); omega
  have h1 : c1 < n := by have := hbd c1 (Or.inr (Or.inl rfl)); omega
  have h2 : c2 < n := by have := hbd c2 (Or.inr (Or.inr (Or.inl rfl))); omega
  have h3 : c3 < n := by have := hbd c3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
  have h4 : c4 < n := by have := hbd c4 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))); omega
  have hu : u < n := by omega
  have hnd := nodup_of_nodupB hndB
  let v : Fin 5 → V := ![f c0, f c1, f c2, f c3, f c4]
  have hvinj : Function.Injective v := by
    intro i j hij
    have hneq : ∀ a b : Fin 5, a ≠ b → ![c0, c1, c2, c3, c4] a ≠ ![c0, c1, c2, c3, c4] b := by
      intro a b hab
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> tauto
    by_contra hne
    have hlt : ∀ a : Fin 5, ![c0, c1, c2, c3, c4] a < n := by
      intro a; fin_cases a <;> assumption
    have hv_eq : ∀ a : Fin 5, v a = f (![c0, c1, c2, c3, c4] a) := by
      intro a; fin_cases a <;> rfl
    rw [hv_eq, hv_eq] at hij
    exact hneq i j hne (hl.inj _ (hlt i) _ (hlt j) hij)
  have hv_adj_succ : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
    intro i
    fin_cases i
    · exact (hl.adj c0 h0 c1 h1).mp he01
    · exact (hl.adj c1 h1 c2 h2).mp he12
    · exact (hl.adj c2 h2 c3 h3).mp he23
    · exact (hl.adj c3 h3 c4 h4).mp he34
    · exact (hl.adj c4 h4 c0 h0).mp he40
  have hv_no_two : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := by
    intro i hadj
    have h_a := hv_adj_succ i
    have h_b : G.Adj (v (i + 1)) (v (i + 2)) :=
      (show i + 1 + 1 = i + 2 by fin_cases i <;> decide) ▸ hv_adj_succ (i + 1)
    exact no_triangle htf h_a hadj h_b
  have hva : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := by
    intro i j
    constructor
    · intro h
      by_contra hnot
      fin_cases i <;> fin_cases j <;> simp at hnot <;>
        first
        | exact h.ne rfl
        | exact hv_no_two 0 h | exact hv_no_two 1 h | exact hv_no_two 2 h
        | exact hv_no_two 3 h | exact hv_no_two 4 h
        | exact hv_no_two 0 h.symm | exact hv_no_two 1 h.symm | exact hv_no_two 2 h.symm
        | exact hv_no_two 3 h.symm | exact hv_no_two 4 h.symm
    · rintro (rfl | rfl)
      · exact hv_adj_succ i
      · exact (hv_adj_succ j).symm
  have humiss : ∀ i : Fin 5, ¬ G.Adj (f u) (v i) := by
    intro i hadj
    fin_cases i
    · have := (hl.adj u hu c0 h0).mpr hadj; rw [hmiss c0 (Or.inl rfl)] at this; simp at this
    · have := (hl.adj u hu c1 h1).mpr hadj; rw [hmiss c1 (Or.inr (Or.inl rfl))] at this; simp at this
    · have := (hl.adj u hu c2 h2).mpr hadj; rw [hmiss c2 (Or.inr (Or.inr (Or.inl rfl)))] at this; simp at this
    · have := (hl.adj u hu c3 h3).mpr hadj; rw [hmiss c3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))] at this; simp at this
    · have := (hl.adj u hu c4 h4).mpr hadj; rw [hmiss c4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))] at this; simp at this
  cases dom
  · simp only [Bool.false_eq_true, ↓reduceIte] at hinv hrest
    set nbs := neighbours r n u
    have hnbs_nd : nbs.Nodup := List.nodup_range.filter _
    have hnbs_lt : ∀ w ∈ nbs, w < n := fun w hw => List.mem_range.mp (List.mem_filter.mp hw).1
    have hnbs_adj : ∀ w ∈ nbs, G.Adj (f u) (f w) := fun w hw =>
      (hl.adj u hu w (hnbs_lt w hw)).mp (List.mem_filter.mp hw).2
    have hmap_obs : ∀ l : List ℕ, (∀ w ∈ l, w < n) →
        l.map (contactOn r c0 c1 c2 c3 c4) =
          (l.map f).map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) := by
      intro l hl'
      rw [List.map_map]
      apply List.map_congr_left
      intro w hw
      exact contactOn_eq_observe hl h0 h1 h2 h3 h4 (hl' w hw)
    by_cases hle6 : nbs.length ≤ 7
    · rw [if_pos hle6] at hrest
      simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', List.any_eq_false] at hrest
      obtain ⟨⟨m0, hm0_mem, hm0_nz_b⟩, hnot_sub⟩ := hrest
      have hm0_nz : m0 ≠ 0 := fun h => by rw [h] at hm0_nz_b; simp at hm0_nz_b
      let S := nbs.toFinset.image f
      have hSsub : S ⊆ G.neighborFinset (f u) := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        exact (G.mem_neighborFinset _ _).mpr (hnbs_adj w (List.mem_toFinset.mp hw))
      have hScard : S.card = nbs.length := by
        dsimp only [S]
        rw [card_image_of_injOn (fun a ha b hb hab =>
          hl.inj a (hnbs_lt a (List.mem_toFinset.mp ha)) b (hnbs_lt b (List.mem_toFinset.mp hb)) hab)]
        exact List.toFinset_card_of_nodup hnbs_nd
      have hextra_card : 7 - nbs.length ≤ (G.neighborFinset (f u) \ S).card := by
        rw [card_sdiff, inter_eq_left.mpr hSsub, hScard]
        have := hdeg (f u); omega
      obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hextra_card
      let W := nbs.map f ++ E.toList
      have hW_nd : W.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnbs_nd.map_on (fun a ha b hb hab => hl.inj a (hnbs_lt a ha) b (hnbs_lt b hb) hab),
          E.nodup_toList, ?_⟩
        intro z hz1 z2 hz2 heq
        subst heq
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz1
        have hmemS : f w ∈ S := mem_image_of_mem _ (List.mem_toFinset.mpr hw)
        have hmemD := hEsub (Finset.mem_toList.mp hz2)
        exact (mem_sdiff.mp hmemD).2 hmemS
      have hW_len : W.length = 7 := by
        simp [W, hEcard]; omega
      have hW_adj : ∀ w ∈ W, G.Adj (f u) w := by
        intro w hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw1
          exact hnbs_adj j hj
        · exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hEsub (Finset.mem_toList.mp hw2))).1
      have hW_near : ∃ w ∈ W, ∃ i, G.Adj w (v i) := by
        obtain ⟨j, hj, hcm⟩ := List.mem_map.mp hm0_mem
        have hobs := contactOn_eq_observe hl h0 h1 h2 h3 h4 (hnbs_lt j hj)
        rw [hcm] at hobs
        have hnz : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (f j) 5 ≠ 0 := by
          rw [← hobs]; exact hm0_nz
        by_contra hnone
        push Not at hnone
        apply hnz
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.zero_testBit, Bool.eq_false_iff]
        intro hb
        obtain ⟨hi, hadj⟩ := (observe_bit _ (f j) 5 i).mp hb
        exact hnone (f j) (List.mem_append_left _ (List.mem_map_of_mem hj)) _ hadj
      let M_nbs := nbs.map (contactOn r c0 c1 c2 c3 c4)
      let M_W := W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
      have hlive := hinv v hvinj hva (f u) humiss W hW_nd hW_len hW_adj hW_near
      set seed := canon6 M_W
      obtain ⟨p, hp, hseed_eq⟩ := canon6_mem M_W
      have hp_lt : p.1 < 5 := by
        simp only [dihActions, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hM_nbs_valid : ∀ m ∈ M_nbs, m ∈ validMasks := by
        intro m hm
        have h1 : M_nbs = (nbs.map f).map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) :=
          hmap_obs nbs hnbs_lt
        rw [h1] at hm
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
        exact valid_c5_mask htf v hva w
      have hM_W_valid : ∀ m ∈ M_W, m ∈ validMasks := by
        intro m hm
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
        exact valid_c5_mask htf v hva w
      have hImg_valid : ∀ m ∈ M_nbs.map (pullMask p.1 p.2), m ∈ validMasks := by
        intro m hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        exact pullMask_valid ⟨p.1, hp_lt⟩ p.2 x (hM_nbs_valid x hx)
      have hSeed_valid : ∀ m ∈ seed, m ∈ validMasks := by
        intro m hm
        dsimp only [seed] at hm
        rw [hseed_eq, mem_sortList, List.mem_map] at hm
        obtain ⟨x, hx, rfl⟩ := hm
        exact pullMask_valid ⟨p.1, hp_lt⟩ p.2 x (hM_W_valid x hx)
      have hSeed_len : seed.length ≤ 7 := by
        dsimp only [seed]
        rw [hseed_eq, length_sortList, List.length_map, List.length_map, hW_len]
      have hCount_le : ∀ mk ∈ validMasks, (M_nbs.map (pullMask p.1 p.2)).count mk ≤ seed.count mk := by
        intro mk _
        dsimp only [seed]
        rw [hseed_eq, count_sortList]
        have h1 : M_nbs = (nbs.map f).map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) :=
          hmap_obs nbs hnbs_lt
        have h2 : M_W = M_nbs ++ E.toList.map (fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5) := by
          dsimp only [M_W, W]; rw [List.map_append, h1]
        rw [h2, List.map_append, List.count_append]
        omega
      have hsk := subKey_of_count_le hImg_valid hSeed_valid hCount_le hSeed_len
      exact hnot_sub (maskKey (M_nbs.map (pullMask p.1 p.2)))
        (List.mem_map.mpr ⟨p, hp, rfl⟩) ⟨maskKey seed, List.mem_map.mpr ⟨seed, hlive, rfl⟩, hsk⟩
    · rw [if_neg hle6] at hrest
      by_cases h7 : nbs.length = 8
      · rw [if_pos (Nat.beq_eq.mpr h7)] at hrest
        simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, Bool.not_eq_true'] at hrest
        obtain ⟨hdr', ⟨m0, hm0_mem, hm0_nz_b⟩, hnot_live⟩ := hrest
        have hdr : dr < 8 := by omega
        have hm0_nz : m0 ≠ 0 := fun h => by rw [h] at hm0_nz_b; simp at hm0_nz_b
        let nbs' := nbs.eraseIdx dr
        have hsub_nbs : ∀ w ∈ nbs', w ∈ nbs := fun w hw => List.mem_of_mem_eraseIdx hw
        let W := nbs'.map f
        have hW_nd : W.Nodup :=
          (hnbs_nd.eraseIdx dr).map_on (fun a ha b hb hab =>
            hl.inj a (hnbs_lt a (hsub_nbs a ha)) b (hnbs_lt b (hsub_nbs b hb)) hab)
        have hW_len : W.length = 7 := by
          rw [List.length_map, List.length_eraseIdx_of_lt (by omega), h7]
        have hW_adj : ∀ w ∈ W, G.Adj (f u) w := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
          exact hnbs_adj j (hsub_nbs j hj)
        have hW_near : ∃ w ∈ W, ∃ i, G.Adj w (v i) := by
          obtain ⟨j, hj, hcm⟩ := List.mem_map.mp hm0_mem
          have hobs := contactOn_eq_observe hl h0 h1 h2 h3 h4 (hnbs_lt j (hsub_nbs j hj))
          rw [hcm] at hobs
          have hnz : observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (f j) 5 ≠ 0 := by
            rw [← hobs]; exact hm0_nz
          by_contra hnone; push Not at hnone
          apply hnz; apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.zero_testBit, Bool.eq_false_iff]
          intro hb
          obtain ⟨hi, hadj⟩ := (observe_bit _ (f j) 5 i).mp hb
          exact hnone (f j) (List.mem_map_of_mem hj) _ hadj
        have hlive := hinv v hvinj hva (f u) humiss W hW_nd hW_len hW_adj hW_near
        rw [← hmap_obs nbs' (fun w hw => hnbs_lt w (hsub_nbs w hw))] at hlive
        have hcont : live.contains (canon6 (nbs'.map (contactOn r c0 c1 c2 c3 c4))) = true :=
          List.contains_iff_mem.mpr hlive
        rw [hcont] at hnot_live; simp at hnot_live
      · simp [nat_beq_false h7] at hrest
  · simp only [↓reduceIte] at hinv
    obtain ⟨i, hi⟩ := hinv v hvinj hva (f u)
    exact humiss i hi

omit [Fintype V] [DecidableEq V] in
private lemma observe_five_nonzero_of_dom (hdom : AllPentagonsDom G)
    {r : Rows} {n : ℕ} {f : ℕ → V} (hn : 5 ≤ n) (hl : Labelled G r n f)
    (hc5 : ∀ i j : Fin 5, edge r i.val j.val = true ↔ j = i + 1 ∨ i = j + 1) (y : V) :
    observe G f y n % 32 ≠ 0 := by
  rw [observe_five f y hn]
  let v : Fin 5 → V := fun i => f i.val
  have hvinj : Function.Injective v := fun i j h =>
    Fin.ext (hl.inj i.val (by omega) j.val (by omega) h)
  have hva : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
    (hl.adj i.val (by omega) j.val (by omega)).symm.trans (hc5 i j)
  obtain ⟨i, hi⟩ := hdom v hvinj hva y
  intro hz
  have hb := (observe_bit f y 5 i.val).mpr ⟨i.isLt, hi⟩
  rw [hz] at hb; simp at hb

private theorem verify_sound (hdeg : ∀ x : V, 7 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 9)
    {ft : FTree} {dom : Bool} {live : List (List ℕ)}
    (hinv : if dom then AllPentagonsDom G else RoundInv G live) :
    ∀ {d : ℕ} {r : Rows} {n : ℕ} {f : ℕ → V},
      5 ≤ n →
      (∀ i j : Fin 5, edge r i.val j.val = true ↔ j = i + 1 ∨ i = j + 1) →
      Labelled G r n f →
      ∀ {c : Cert}, verify ft dom live d r n c = true → False := by
  have hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 8 := deg_le_eight htf ht
  intro d
  induction d with
  | zero => intro r n f _ _ _ c hv; simp [verify, verifyAux] at hv
  | succ d ih =>
    intro r n f hn hc5 hl c hv
    unfold verify at hv
    cases c with
    | M pk =>
      rw [verifyAux] at hv
      exact checkMiss_sound hdeg htf hinv hl hv
    | A u fs cs =>
      simp only [verifyAux, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hv
      obtain ⟨⟨hu', hsmall'⟩, hfvalid, hcov⟩ := hv
      have hu : u < n := by omega
      have hsmall : (neighbours r n u).length < 7 := by omega
      obtain ⟨y, ho, huy⟩ := new_neighbour hdeg hl hu hsmall
      obtain ⟨f', hl', ho', huy', htc⟩ := make_twin_canon hl ho hu huy
      set m := observe G f' y n
      have hdom_nz : dom = true → m % 32 ≠ 0 := by
        intro hd; subst hd
        simp only [↓reduceIte] at hinv
        exact observe_five_nonzero_of_dom hinv hn hl' hc5 y
      have hm_cand : m ∈ validCanonMasks dom r n u := by
        unfold validCanonMasks
        rw [List.mem_map]
        exact ⟨(m, ((List.range n).filter fun i => G.Adj y (f' i)).length),
          masksFast_cover htf hdeg_hi hn hl' ho' hu huy' htc hdom_nz n le_rfl, rfl⟩
      by_cases hkill : ((fs.map fun idx => unpackForest9 (ft.get idx)).map (·.map compMask)).any (fun fm => forestKillsMask fm m) = true
      · rw [List.any_eq_true] at hkill
        obtain ⟨fm, hfm_mem, hfm_kill⟩ := hkill
        obtain ⟨fc, hfc_mem, rfl⟩ := List.mem_map.mp hfm_mem
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hfc_mem
        obtain ⟨hcard, htree⟩ := forestKills_tree hl' ho' (unpackForest9 (ft.get idx)) (hfvalid _ hfc_mem) hfm_kill
        have h := (card_le_largestInducedTreeSize htree).trans ht
        rw [hcard, length_flatten_unpackForest9] at h
        omega
      · have hsurv : m ∈ (validCanonMasks dom r n u).filter
            (fun m => !((fs.map fun idx => unpackForest9 (ft.get idx)).map (·.map compMask)).any fun fm => forestKillsMask fm m) := by
          rw [List.mem_filter]
          exact ⟨hm_cand, by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact hkill⟩
        obtain ⟨c', hc'⟩ := covered_mem hcov hsurv
        have hc5' : ∀ i j : Fin 5, edge (extend r n m) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
          intro i j
          rw [edge_extend_lt r (by omega) (by omega)]
          exact hc5 i j
        exact ih (by omega) hc5' (labelled_more hl' ho') hc'



private def baseRows : Rows
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | _ => 0

private def extendSeq (r : Rows) (n : ℕ) : List ℕ → Rows
  | [] => r
  | m :: xs => extendSeq (extend r n (m + 32)) (n + 1) xs

private def extendSeqDom (r : Rows) (n : ℕ) : List ℕ → Rows
  | [] => r
  | m :: xs => extendSeqDom (extend r n m) (n + 1) xs

private def seedRowsMissed (s : List ℕ) : Rows
  | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 9 | 5 => 0
  | 6 => s.getD 0 0 + 32 | 7 => s.getD 1 0 + 32 | 8 => s.getD 2 0 + 32
  | 9 => s.getD 3 0 + 32 | 10 => s.getD 4 0 + 32 | 11 => s.getD 5 0 + 32
  | 12 => s.getD 6 0 + 32 | _ => 0

private def seedRowsDom8 (s : List ℕ) : Rows
  | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 9
  | 5 => s.getD 0 0 | 6 => s.getD 1 0 | 7 => s.getD 2 0 | 8 => s.getD 3 0
  | 9 => s.getD 4 0 | 10 => s.getD 5 0 | 11 => s.getD 6 0 | 12 => s.getD 7 0 | _ => 0

private def seedRowsDom7 (s : List ℕ) : Rows
  | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 9
  | 5 => s.getD 0 0 | 6 => s.getD 1 0 | 7 => s.getD 2 0 | 8 => s.getD 3 0
  | 9 => s.getD 4 0 | 10 => s.getD 5 0 | 11 => s.getD 6 0 | _ => 0

private lemma seedRowsMissed_c5 (s : List ℕ) :
    ∀ i j : Fin 5, edge (seedRowsMissed s) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [edge, seedRowsMissed] <;> decide

private lemma seedRowsDom8_c5 (s : List ℕ) :
    ∀ i j : Fin 5, edge (seedRowsDom8 s) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [edge, seedRowsDom8] <;> decide

private lemma seedRowsDom7_c5 (s : List ℕ) :
    ∀ i j : Fin 5, edge (seedRowsDom7 s) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [edge, seedRowsDom7] <;> decide

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma labelled_extendSeq_prefix {f : ℕ → V} :
    ∀ (xs : List ℕ) (r : Rows) (n : ℕ),
      Labelled G (extendSeq r n xs) (n + xs.length) f → Labelled G r n f
  | [], r, n, hl => by simpa [extendSeq] using hl
  | m :: xs, r, n, hl => by
    have hl1 : Labelled G (extend r n (m + 32)) (n + 1) f :=
      labelled_extendSeq_prefix xs (extend r n (m + 32)) (n + 1)
        (by simpa [extendSeq, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hl)
    refine ⟨fun i hi j hj => hl1.inj i (by omega) j (by omega), fun i hi j hj => ?_⟩
    rw [← edge_extend_lt r hi hj (m + 32)]
    exact hl1.adj i (by omega) j (by omega)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma labelled_extendSeqDom_prefix {f : ℕ → V} :
    ∀ (xs : List ℕ) (r : Rows) (n : ℕ),
      Labelled G (extendSeqDom r n xs) (n + xs.length) f → Labelled G r n f
  | [], r, n, hl => by simpa [extendSeqDom] using hl
  | m :: xs, r, n, hl => by
    have hl1 : Labelled G (extend r n m) (n + 1) f :=
      labelled_extendSeqDom_prefix xs (extend r n m) (n + 1)
        (by simpa [extendSeqDom, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hl)
    refine ⟨fun i hi j hj => hl1.inj i (by omega) j (by omega), fun i hi j hj => ?_⟩
    rw [← edge_extend_lt r hi hj m]
    exact hl1.adj i (by omega) j (by omega)



private lemma extendSeq_eq_seedRowsMissed {s : List ℕ} (hs : s.length = 7) :
    ∀ i < 13, extendSeq baseRows 6 s i = seedRowsMissed s i := by
  rcases s with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hs
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Fintype V] in
private lemma labelled_ordered_missed (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (L : List V) (hL_nd : L.Nodup) (hL_len : L.length = 7) (hL_adj : ∀ w ∈ L, G.Adj x w) :
    let obs (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    ∃ f : ℕ → V, Labelled G (seedRowsMissed (L.map obs)) 13 f := by
  intro obs
  let s := L.map obs
  let f : ℕ → V := fun i =>
    if h : i < 5 then v ⟨i, h⟩
    else if i = 5 then x
    else L.getD (i - 6) x
  have hf_lt5 (i : ℕ) (hi : i < 5) : f i = v ⟨i, hi⟩ := dif_pos hi
  have hf_5 : f 5 = x := by simp [f]
  have hf_ge6 (i : ℕ) (hi : 6 ≤ i) (hi13 : i < 13) : f i = L[i - 6]'(by omega) := by
    simp [f, show ¬ i < 5 by omega, show i ≠ 5 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 6 < L.length by omega)]
  have hx_ne_v (i : Fin 5) : x ≠ v i := by
    intro h; have had := (ha i (i + 1)).mpr (Or.inl rfl); rw [← h] at had; exact hx _ had
  have hw_ne_v (j : ℕ) (hj : j < 7) (i : Fin 5) : L[j]'(by omega) ≠ v i := by
    intro h; have had := hL_adj (L[j]'(by omega)) (List.getElem_mem _); rw [h] at had; exact hx i had
  have hw_ne_x (j : ℕ) (hj : j < 7) : L[j]'(by omega) ≠ x :=
    (hL_adj (L[j]'(by omega)) (List.getElem_mem _)).ne.symm
  have hs_get (j : ℕ) (hj : j < 7) : s.getD j 0 = obs (L[j]'(by omega)) := by
    dsimp only [s]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < L.length by omega)]
  have hobs_lt32 (j : ℕ) (hj : j < 7) : s.getD j 0 < 32 := by
    rw [hs_get j hj]; exact observe_lt_two_pow _ _ 5
  have hrow_ge6 (i : ℕ) (hi : 6 ≤ i) (hi13 : i < 13) : seedRowsMissed s i = s.getD (i - 6) 0 + 32 := by
    have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hbit_add32 : ∀ m < 32, ∀ k < 13,
      (m + 32).testBit k = if k < 5 then m.testBit k else if k = 5 then true else false := by
    decide +kernel
  refine ⟨f, ⟨?_, ?_⟩⟩
  · intro i hi j hj hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij; exact congrArg Fin.val (hv hij)
    · rw [hf_lt5 i hi5] at hij
      by_cases hj' : j = 5
      · subst hj'; rw [hf_5] at hij; exact (hx_ne_v _ hij.symm).elim
      · rw [hf_ge6 j (by omega) hj] at hij; exact (hw_ne_v (j - 6) (by omega) _ hij.symm).elim
    · rw [hf_lt5 j hj5] at hij
      by_cases hi' : i = 5
      · subst hi'; rw [hf_5] at hij; exact (hx_ne_v _ hij).elim
      · rw [hf_ge6 i (by omega) hi] at hij; exact (hw_ne_v (i - 6) (by omega) _ hij).elim
    · by_cases hi' : i = 5 <;> by_cases hj' : j = 5
      · omega
      · subst hi'; rw [hf_5, hf_ge6 j (by omega) hj] at hij; exact (hw_ne_x (j - 6) (by omega) hij.symm).elim
      · subst hj'; rw [hf_5, hf_ge6 i (by omega) hi] at hij; exact (hw_ne_x (i - 6) (by omega) hij).elim
      · rw [hf_ge6 i (by omega) hi, hf_ge6 j (by omega) hj] at hij
        have heq := (List.Nodup.getElem_inj_iff hL_nd).mp hij; omega
  · intro i hi j hj
    by_cases hij : i = j
    · subst hij; simp [edge_self]
    wlog hlt : i < j generalizing i j
    · rw [edge_symm, adj_comm]; exact this j hj i hi (Ne.symm hij) (by omega)
    by_cases hj5 : j < 5
    · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]; exact seedRowsMissed_c5 s ⟨i, by omega⟩ ⟨j, hj5⟩
    · by_cases hj' : j = 5
      · subst hj'; rw [edge_of_lt _ hlt, hf_lt5 i (by omega), hf_5, adj_comm]; simp [seedRowsMissed, hx]
      · rw [edge_of_lt _ hlt, hf_ge6 j (by omega) hj]
        have hrow := hrow_ge6 j (by omega) hj
        have hbit := hbit_add32 (s.getD (j - 6) 0) (hobs_lt32 (j - 6) (by omega)) i hi
        dsimp only [s] at hrow hbit
        rw [hrow, hbit]
        by_cases hi5 : i < 5
        · rw [if_pos hi5, hf_lt5 i hi5, hs_get (j - 6) (by omega)]
          simp only [obs, observe_bit, hi5, true_and, adj_comm]
          have hm : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i, hi5⟩ := Fin.ext (Nat.mod_eq_of_lt hi5)
          rw [hm]
        · rw [if_neg hi5]
          by_cases hi' : i = 5
          · subst hi'; rw [if_pos rfl, hf_5]; simp [hL_adj (L[j - 6]'(by omega)) (List.getElem_mem _)]
          · rw [if_neg hi', hf_ge6 i (by omega) hi]
            simp only [Bool.false_eq_true, false_iff]
            intro hadj
            exact no_triangle htf (hL_adj _ (List.getElem_mem _)) (hL_adj _ (List.getElem_mem _)) hadj

omit [Fintype V] in
private lemma labelled_ordered_extendSeq (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (L : List V) (hL_nd : L.Nodup) (hL_len : L.length = 7) (hL_adj : ∀ w ∈ L, G.Adj x w) :
    let obs (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    ∃ f : ℕ → V, Labelled G (extendSeq baseRows 6 (L.map obs)) 13 f := by
  intro obs
  obtain ⟨f, hl⟩ := labelled_ordered_missed htf v hv ha x hx L hL_nd hL_len hL_adj
  have heq := extendSeq_eq_seedRowsMissed (s := L.map obs) (by simp [hL_len])
  refine ⟨f, ⟨hl.inj, fun i hi j hj => ?_⟩⟩
  simpa [edge, heq i hi, heq j hj] using hl.adj i hi j hj

omit [Fintype V] in
private lemma labelled_missed_seed (htf : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (x : V) (hx : ∀ i, ¬ G.Adj x (v i))
    (W : List V) (hW_nd : W.Nodup) (hW_len : W.length = 7) (hW_adj : ∀ w ∈ W, G.Adj x w) :
    let s := canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
    ∃ f : ℕ → V, Labelled G (seedRowsMissed s) 13 f := by
  intro s
  obtain ⟨p, hp, hseq⟩ := canon6_mem (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
  have hp_lt : p.1 < 5 := by
    simp only [dihActions, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let a : Fin 5 := ⟨p.1, hp_lt⟩
  let v' : Fin 5 → V := fun i => v (dih a p.2 i)
  have hv'_inj : Function.Injective v' := hv.comp (dih_inj a p.2)
  have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
    (ha _ _).trans (dih_adj a p.2 i j)
  have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a p.2 i)
  let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
  let W' := sortByKey obs W
  have hpermW : W'.Perm W := perm_sortByKey obs W
  have hW'_nd : W'.Nodup := hpermW.nodup_iff.mpr hW_nd
  have hW'_len : W'.length = 7 := by rw [hpermW.length_eq, hW_len]
  have hW'_adj : ∀ w ∈ W', G.Adj x w := fun w hw => hW_adj w (hpermW.subset hw)
  have hW'_map_eq : W'.map obs = s := by
    dsimp only [W', s]
    rw [map_sortByKey, hseq]
    congr 1; rw [List.map_map]
    exact List.map_congr_left fun w _ => observe_dih v a p.2 w (valid_c5_mask htf v ha w)
  rw [← hW'_map_eq]
  exact labelled_ordered_missed htf v' hv'_inj hv'_adj x hx' W' hW'_nd hW'_len hW'_adj

private def checkRound (ft : FTree) (liveFn : ℕ → List (List ℕ)) (r : ℕ) (certs : List (List ℕ × Cert)) : Bool :=
  (liveFn r).all (fun s => (liveFn (r + 1)).contains s || certs.any (fun p => p.1 == s)) &&
  let lKeys := (liveFn r).map maskKey
  certs.all (fun p => verifyAux ft false (liveFn r) lKeys 12 (seedRowsMissed p.1) 13 p.2)

private lemma round_step (hdeg : ∀ x : V, 7 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 9)
    {ft : FTree} {liveFn : ℕ → List (List ℕ)} {r : ℕ} {certs : List (List ℕ × Cert)}
    (hcheck : checkRound ft liveFn r certs = true) (hprev : RoundInv G (liveFn r)) :
    RoundInv G (liveFn (r + 1)) := by
  unfold checkRound at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq] at hcheck
  intro v hv ha x hx W hW_nd hW_len hW_adj hW_near
  have hcur := hprev v hv ha x hx W hW_nd hW_len hW_adj hW_near
  set s := canon6 (W.map fun w => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5)
  rcases hcheck.1 s hcur with hnext | ⟨⟨s', c⟩, hmem, hs'⟩
  · exact hnext
  · subst hs'
    obtain ⟨f, hl⟩ := labelled_missed_seed htf v hv ha x hx W hW_nd hW_len hW_adj
    have hv_ok : verify ft false (liveFn r) 12 (seedRowsMissed s) 13 c = true := hcheck.2 (s, c) hmem
    exact (verify_sound hdeg htf ht (dom := false) (live := liveFn r)
      (by simpa using hprev) (by omega) (seedRowsMissed_c5 s) hl hv_ok).elim

-- Bridges between RoundInv G S and the pure-Mathlib Equiv.Perm (Fin 7) clause in K7.R1.H1.R1!
omit [Fintype V] in
private lemma seedClause_of_roundInv (htf : G.CliqueFree 3) {S : List (List ℕ)}
    (hri : RoundInv G S) :
    ∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ S,
        ∀ (p : Fin 7) (i : Fin 5),
          G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true := by
  intro v x w hv ha hx hw hwadj ⟨a0, i0, ha0i⟩
  let W := (List.finRange 7).map w
  have hW_nd : W.Nodup := (List.nodup_finRange 7).map hw
  have hW_len : W.length = 7 := by simp [W]
  have hW_adj : ∀ u ∈ W, G.Adj x u := fun u hu => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu; exact hwadj a
  have hW_near : ∃ u ∈ W, ∃ i, G.Adj u (v i) := ⟨w a0, List.mem_map_of_mem (List.mem_finRange a0), i0, ha0i⟩
  have hmemS := hri v hv ha x hx W hW_nd hW_len hW_adj hW_near
  set obs0 := fun u : V => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5
  set s := canon6 (W.map obs0)
  obtain ⟨p, hp, hseq⟩ := canon6_mem (W.map obs0)
  have hp_lt : p.1 < 5 := by
    simp only [dihActions, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let a : Fin 5 := ⟨p.1, hp_lt⟩
  let obs' := fun u : V => observe G (fun i => v (dih a p.2 ⟨i % 5, Nat.mod_lt _ (by decide)⟩)) u 5
  let L := sortByKey (fun k : Fin 7 => obs' (w k)) (List.finRange 7)
  have hLp : L.Perm (List.finRange 7) := perm_sortByKey _ _
  have hL_len : L.length = 7 := by rw [hLp.length_eq]; simp
  have hL_nd : L.Nodup := hLp.nodup_iff.mpr (List.nodup_finRange 7)
  let g : Fin 7 → Fin 7 := fun k => L[k.val]'(by omega)
  have hg_inj : Function.Injective g := fun k1 k2 h => Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective g ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
  have hL_map : L.map (fun k => obs' (w k)) = s := by
    dsimp only [L, s]
    rw [map_sortByKey, hseq]
    congr 1; dsimp only [W]; rw [List.map_map, List.map_map]
    exact List.map_congr_left fun k _ => observe_dih v a p.2 (w k) (valid_c5_mask htf v ha (w k))
  refine ⟨a, p.2, σ, s, hmemS, fun q i => ?_⟩
  have hget : obs' (w (σ q)) = s.getD q.val 0 := by
    rw [← hL_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show q.val < L.length by omega)]
    simp only [Option.map_some, Option.getD_some]
    rfl
  have hb := observe_bit (G := G) (fun j => v (dih a p.2 ⟨j % 5, Nat.mod_lt _ (by decide)⟩)) (w (σ q)) 5 i.val
  have hm : (⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hm] at hb
  rw [← hget]
  dsimp only [obs']
  simpa [dih, i.isLt] using hb.symm

omit [Fintype V] in
private lemma roundInv_of_seedClause (htf : G.CliqueFree 3) {S : List (List ℕ)}
    (hS_canon : ∀ s ∈ S, s.length = 7 ∧ canon6 s = s ∧ ∀ m ∈ s, m < 32)
    (hsc : ∀ (v : Fin 5 → V) (x : V) (w : Fin 7 → V),
      Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ i : Fin 5, ¬ G.Adj x (v i)) →
      Function.Injective w → (∀ a : Fin 7, G.Adj x (w a)) → (∃ a i, G.Adj (w a) (v i)) →
      ∃ (a : Fin 5) (fl : Bool) (σ : Equiv.Perm (Fin 7)), ∃ s ∈ S,
        ∀ (p : Fin 7) (i : Fin 5),
          G.Adj (w (σ p)) (v (if fl then a - i else a + i)) ↔ (s.getD p.val 0).testBit i.val = true) :
    RoundInv G S := by
  intro v hv ha x hx W hW_nd hW_len hW_adj ⟨u0, hu0, i0, hu0i⟩
  let w : Fin 7 → V := fun p => W[p.val]'(by omega)
  have hw_inj : Function.Injective w := fun p q h => Fin.ext ((List.Nodup.getElem_inj_iff hW_nd).mp h)
  have hw_adj : ∀ p : Fin 7, G.Adj x (w p) := fun p => hW_adj _ (List.getElem_mem _)
  obtain ⟨idx0, hidx0, rfl⟩ := List.getElem_of_mem hu0
  have hw_near : ∃ p i, G.Adj (w p) (v i) := ⟨⟨idx0, by omega⟩, i0, hu0i⟩
  obtain ⟨a, fl, σ, s, hsS, hspec⟩ := hsc v x w hv ha hx hw_inj hw_adj hw_near
  obtain ⟨hs_len, hs_can, hs_lt32⟩ := hS_canon s hsS
  let obs0 := fun u : V => observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5
  let obs' := fun u : V => observe G (fun i => v (dih a fl ⟨i % 5, Nat.mod_lt _ (by decide)⟩)) u 5
  have hobs_s : ∀ p : Fin 7, obs' (w (σ p)) = s.getD p.val 0 := by
    intro p
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 5
    · rw [Bool.eq_iff_iff, observe_bit]
      have hm : (⟨k % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨k, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      rw [hm]
      simpa [hk, dih] using hspec p ⟨k, hk⟩
    · have h1 : obs' (w (σ p)) < 2 ^ 5 := observe_lt_two_pow _ _ 5
      have h2 : s.getD p.val 0 < 2 ^ 5 := by
        have hmem : s.getD p.val 0 ∈ s := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p.val < s.length by omega)]
        exact hs_lt32 _ hmem
      rw [Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hW_eq : (List.finRange 7).map w = W := by
    apply List.ext_getElem (by simp [hW_len])
    intro i hi1 _; simp [w]
  have hperm_fin : ((List.finRange 7).map σ).Perm (List.finRange 7) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange 7).map σ.injective) (List.nodup_finRange 7)).mpr
      (fun x => by simp [List.mem_finRange]; exact ⟨σ.symm x, by simp⟩)
  have hperm_W : ((List.finRange 7).map (w ∘ σ)).Perm W := by
    rw [← hW_eq, ← List.map_map]; exact hperm_fin.map w
  have hmap_s : ((List.finRange 7).map (w ∘ σ)).map obs' = s := by
    apply List.ext_getElem (by simp [hs_len])
    intro i hi1 _
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
    have h1 := hobs_s ⟨i, by simp at hi1; exact hi1⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < s.length by simp at hi1; omega)] at h1
    exact h1
  have hpull : W.map obs' = (W.map obs0).map (pullMask a.val fl) := by
    rw [List.map_map]
    exact List.map_congr_left fun u _ => observe_dih v a fl u (valid_c5_mask htf v ha u)
  have hcan : canon6 (W.map obs0) = s := by
    rw [← canon6_dih_inv (fun m hm => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm; exact valid_c5_mask htf v ha u) a fl,
        ← hpull, ← canon6_perm (hperm_W.map obs'), hmap_s, hs_can]
  rw [hcan]; exact hsS


omit [DecidableRel G.Adj] in
private lemma verifyInit_sound (ht : largestInducedTreeSize G ≤ 9) {live : List (List ℕ)} :
    ∀ (rem : ℕ) (r : Rows) (n : ℕ) (chosen alpha xs : List ℕ) (cert : InitCert) (f : ℕ → V),
      verifyInit live rem r n chosen alpha cert = true →
      alpha.Pairwise (· ≤ ·) →
      xs.length = rem →
      xs.Pairwise (· ≤ ·) →
      (∀ m ∈ xs, m ∈ alpha) →
      Labelled G (extendSeq r n xs) (n + rem) f →
      canon6 (xs.reverse ++ chosen) ∈ live := by
  intro rem
  induction rem with
  | zero =>
    intro r n chosen alpha xs cert f hv _ hlen _ _ hl
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      cases cert with
      | T w =>
        rw [verifyInit] at hv
        obtain ⟨_, hc, htree⟩ := tree_of_order (by simpa [extendSeq] using hl) _ hv
        have h := (card_le_largestInducedTreeSize htree).trans ht
        rw [hc, length_unpack5] at h; omega
      | S =>
        rw [verifyInit] at hv
        exact List.contains_iff_mem.mp hv
      | B _ => simp [verifyInit] at hv
  | succ d ih =>
    intro r n chosen alpha xs cert f hv ha hlen hxs hsub hl
    cases cert with
    | T w =>
      rw [verifyInit] at hv
      have hl0 : Labelled G r n f := labelled_extendSeq_prefix xs r n (by rwa [hlen])
      obtain ⟨_, hc, htree⟩ := tree_of_order hl0 _ hv
      have h := (card_le_largestInducedTreeSize htree).trans ht
      rw [hc, length_unpack5] at h; omega
    | S => simp [verifyInit] at hv
    | B cs =>
      cases xs with
      | nil => simp at hlen
      | cons a as =>
        rw [verifyInit] at hv
        have hlen_as : as.length = d := by simpa using hlen
        have hxs_cons := List.pairwise_cons.mp hxs
        have aux : ∀ (al : List ℕ) (cs' : List InitCert),
            verifyInitGo (verifyInit live d) r n chosen al cs' = true →
            al.Pairwise (· ≤ ·) →
            (∀ y ∈ a :: as, y ∈ al) →
            canon6 ((a :: as).reverse ++ chosen) ∈ live := by
          intro al
          induction al with
          | nil =>
            intro _ _ _ hmem
            exact (List.not_mem_nil (hmem a List.mem_cons_self)).elim
          | cons m ms ih_al =>
            intro cs' hgo hal hmem
            cases cs' with
            | nil => simp [verifyInitGo] at hgo
            | cons c cs'' =>
              rw [verifyInitGo, Bool.and_eq_true] at hgo
              by_cases ham : a = m
              · subst ham
                have hrev : (a :: as).reverse ++ chosen = as.reverse ++ (a :: chosen) := by
                  simp [List.reverse_cons, List.append_assoc]
                rw [hrev]
                have hl' : Labelled G (extendSeq (extend r n (a + 32)) (n + 1) as) ((n + 1) + d) f := by
                  simpa [extendSeq, Nat.add_assoc, Nat.add_comm 1] using hl
                exact ih (extend r n (a + 32)) (n + 1) (a :: chosen) (a :: ms) as c f
                  hgo.1 hal hlen_as hxs_cons.2 (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hl'
              · have hsub_ms : ∀ y ∈ a :: as, y ∈ ms := by
                  intro y hy
                  rcases List.mem_cons.mp (hmem y hy) with rfl | hms
                  · rcases List.mem_cons.mp hy with rfl | hy'
                    · exact (ham rfl).elim
                    · have hle1 : a ≤ y := hxs_cons.1 y hy'
                      have ha_ms : a ∈ ms := (List.mem_cons.mp (hmem a List.mem_cons_self)).resolve_left ham
                      have hle2 : y ≤ a := (List.pairwise_cons.mp hal).1 a ha_ms
                      exact (ham (le_antisymm hle1 hle2)).elim
                  · exact hms
                exact ih_al cs'' hgo.2 (List.pairwise_cons.mp hal).2 hsub_ms
        exact aux alpha cs hv ha hsub

private lemma validMasks_drop_mem : ∀ (i : Fin 11), ∀ y ∈ validMasks,
    validMasks.getD i.val 0 ≤ y → y ∈ validMasks.drop i.val := by
  decide +kernel

private def fTab_0 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1006088695116c) (.L 0x2495a752d84)) (.N (.L 0x1c0b418043a54c) (.L 0x43224a63a02d))) (.N (.N (.L 0x4531d0952c64) (.L 0x1415c63a464)) (.N (.L 0x1006005024ad83) (.L 0x38a6ad89308e8)))) (.N (.N (.N (.L 0x1f0c5a4c3004e8) (.L 0x90c95096d)) (.N (.L 0x1e0c398600a12b) (.L 0x1c094182b1b48a))) (.N (.N (.L 0x18073002252d83) (.L 0x100601d4312d2c)) (.L 0x180b3002752069)))) (.N (.N (.N (.N (.L 0x90e32994b) (.L 0x90ca11d6c)) (.N (.L 0x1c4d524435b007) (.L 0x1006004e84b563))) (.N (.N (.L 0x230453a54b) (.L 0x108622da750909)) (.L 0x110c8a2b4c7))) (.N (.N (.N (.L 0x90ea1216c) (.L 0x10060044858d8a)) (.N (.L 0x110d095116c) (.L 0x160c5b4c21a12a))) (.N (.N (.L 0x1006011036094b) (.L 0x1006004e953583)) (.L 0x110d09691c6))))) (.N (.N (.N (.N (.N (.L 0xa0a63a96c) (.L 0x18083808648d4b)) (.N (.L 0x1594c742543) (.L 0x1006004871254d))) (.N (.N (.L 0x188c40869580c7) (.L 0x10080048951d6c)) (.L 0x90496b8a6))) (.N (.N (.N (.L 0x1f0c5a8c301d09) (.L 0x112c663b1c9)) (.N (.L 0x2531d0952d83) (.L 0x1c0c59c0648d0a))) (.N (.N (.L 0x100700509688c3) (.L 0x1807304434254c)) (.L 0x110d04694c7)))) (.N (.N (.N (.N (.L 0x11308531d0a) (.L 0x1006088e36912a)) (.N (.L 0x984752d88) (.L 0x90e950dab))) (.N (.N (.L 0x218e352d89) (.L 0x1007019096ad83)) (.L 0x104d298e952c22))) (.N (.N (.N (.L 0x220453254b) (.L 0x230453212d)) (.N (.L 0x180730024425a3) (.L 0x992252cec))) (.N (.N (.L 0x1c0c498013a14b) (.L 0x2610a63a54d)) (.L 0x100610ce82254b)))))) (.N (.N (.N (.N (.N (.N (.L 0x22065118e9) (.L 0x1594c84a984)) (.N (.L 0x224a852c4d) (.L 0x180d100e53296c))) (.N (.N (.L 0x108810d4b600c7) (.L 0x9da54286e)) (.L 0x1e0c5986009d0a))) (.N (.N (.N (.L 0x1f0c5a8c2010e8) (.L 0x218e84a96c)) (.N (.L 0x1e8b51cc460909) (.L 0x1007010c853449))) (.N (.N (.L 0x494c753062) (.L 0x26348531d0a)) (.L 0x90ed1b8a8)))) (.N (.N (.N (.N (.L 0x1e0a4984021d0b) (.L 0x1c0b49c043214c)) (.N (.L 0x1807304484ac8a) (.L 0x100d0a86531d0c))) (.N (.N (.L 0x1e0c5a8e021909) (.L 0x99093ad83)) (.L 0x394c852c43))) (.N (.N (.N (.L 0x9d2a12d88) (.L 0x1406120043a96c)) (.N (.L 0x910952dac) (.L 0x1610a63a12d))) (.N (.N (.L 0x100600487429a3) (.L 0x1006004874a9a8)) (.L 0x163485198e8))))) (.N (.N (.N (.N (.N (.L 0x230a63a54b) (.L 0x1c894186a584ec)) (.N (.L 0x1e0d62d4021d09) (.L 0x148cad3216c))) (.N (.N (.L 0x111d6c1a12a) (.L 0x1006088e34248a)) (.L 0x2494c742c8d))) (.N (.N (.N (.L 0x1006004874a903) (.L 0x3a1a64a982)) (.N (.L 0xa46569d6c) (.L 0x180c5802649c68))) (.N (.N (.L 0x150ca469d09) (.L 0x3614c74254d)) (.L 0x90e953446)))) (.N (.N (.N (.N (.L 0x1c8b49843500e8) (.L 0x1515095b06d)) (.N (.L 0x219091a96c) (.L 0x3a0435396c))) (.N (.N (.L 0x1c073102242d2a) (.L 0x1594c84b08d)) (.L 0xac48635c6))) (.N (.N (.N (.L 0x1006004871212a) (.L 0x98e96b86c)) (.N (.L 0x414c952d82) (.L 0x90c74254d))) (.N (.N (.L 0x160cad218e9) (.L 0x1c8b51848600e9)) (.L 0x18073044b60d2a)))))))
private def fTab_1 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1807300831296c) (.L 0x90c95b50a)) (.N (.L 0x224a642962) (.L 0x1006004e84ad83))) (.N (.N (.L 0x90c712169) (.L 0x218e312988)) (.L 0x180a300274092b))) (.N (.N (.N (.L 0x158ca431d09) (.L 0x1006089633a18e)) (.N (.L 0x90c750968) (.L 0x2194d3a162))) (.N (.N (.L 0x1807304434a88b) (.L 0x1d0b41849010ea)) (.L 0x19083096c01d2a)))) (.N (.N (.N (.N (.L 0x10060048742923) (.L 0x1f0d62ce2010ca)) (.N (.L 0x90c74a14b) (.L 0x1615c63a143))) (.N (.N (.L 0x112c853212a) (.L 0x90c84a967)) (.L 0x1414e95308d))) (.N (.N (.N (.L 0x1d093988c0a14b) (.L 0x10060048752d82)) (.N (.L 0x18073044342544) (.L 0x18093044a59d04))) (.N (.N (.L 0x150ca4698e8) (.L 0x1c0e3982260d09)) (.L 0x158ca431d0d))))) (.N (.N (.N (.N (.N (.L 0x160ca431d09) (.L 0x20dc25b4a7)) (.N (.L 0x1510ad19909) (.L 0x10060892a5b487))) (.N (.N (.L 0x1e0c5a0e02192a) (.L 0x1006088eb60d2a)) (.L 0x1e0c5a0c03a443))) (.N (.N (.N (.L 0x1124a63a96c) (.L 0x1007088684b486)) (.N (.L 0xa86531d6c) (.L 0x100800486489ae))) (.N (.N (.L 0x1c09398012214b) (.L 0x91232990d)) (.L 0x1006010e36094b)))) (.N (.N (.N (.N (.L 0x18073044952d84) (.L 0x90c838d6c)) (.N (.L 0x1c0b398434258a) (.L 0x180c580c74246a))) (.N (.N (.L 0x1807300884a982) (.L 0x21a12c698eb)) (.L 0x1c0a31022431a7))) (.N (.N (.N (.L 0x21d0352d89) (.L 0x90c74a90c)) (.N (.L 0x1807308684914b) (.L 0x100a0190969d6c))) (.N (.N (.L 0x90e91ad8d) (.L 0x1006004e912d0c)) (.L 0x1006004874a96d)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c493984353008) (.L 0x334e852d82)) (.N (.L 0x395aa5b062) (.L 0x100600489129ae))) (.N (.N (.L 0x1d0c5a06a018e9) (.L 0x1c0c41c064a86b)) (.L 0x1006021ac10d2a))) (.N (.N (.N (.L 0x1514c742584) (.L 0x90c74258e)) (.N (.L 0x11286531d09) (.L 0x180b380ca1892c))) (.N (.N (.L 0x1807300244246c) (.L 0xa8656996c)) (.L 0x100d1a8a63a12c)))) (.N (.N (.N (.N (.L 0x1c0941c432296c) (.L 0x90c838d89)) (.N (.L 0x10080048649d4b) (.L 0x110ce8225a6))) (.N (.N (.L 0x1007004864254b) (.L 0x100608983425aa)) (.L 0x2246a5b1a8))) (.N (.N (.N (.L 0x18073044a5b069) (.L 0x394c84a962)) (.N (.L 0x910d194c7) (.L 0x180830d2a69d6c))) (.N (.N (.L 0x10060048742c49) (.L 0x1807308682254b)) (.L 0x148cae218e8))))) (.N (.N (.N (.N (.N (.L 0x10531d0908864) (.L 0x99093a983)) (.N (.L 0x9c4950d6c) (.L 0x100601d021ad89))) (.N (.N (.L 0x90c849d6c) (.L 0x50ca742d8d)) (.L 0x18483086c52c07))) (.N (.N (.N (.L 0x394c85b062) (.L 0x1006010ed1ad02)) (.N (.L 0x910d1ad86) (.L 0x100a010c84b047))) (.N (.N (.L 0x180a3010910d6c) (.L 0x10060048750968)) (.L 0x180d1854531d09)))) (.N (.N (.N (.N (.L 0x3230a63a12a) (.L 0x1c0a498223a184)) (.N (.L 0x3594c74254c) (.L 0x180a400243256c))) (.N (.N (.L 0x2394c84a964) (.L 0x100610ce86254b)) (.L 0x1807304481ad8a))) (.N (.N (.N (.L 0x112d833a12a) (.L 0x180a4802431d62)) (.N (.L 0x4152a58c4d) (.L 0x11306743546))) (.N (.N (.L 0x1c4d49c6452c28) (.L 0x1610ae19909)) (.L 0x1e0941cc158c8a)))))))
private def fTab_2 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x322ca63a12a) (.L 0x984760d0a)) (.N (.L 0x90ea12d88) (.L 0x150cae218e8))) (.N (.N (.L 0x1009004863ad83) (.L 0x110dc4514c7)) (.N (.L 0x2206a5b1a2) (.L 0x100c004c74254b)))) (.N (.N (.N (.L 0x21ca64a962) (.L 0x31d0d52d83)) (.N (.L 0x910968d86) (.L 0x140712004329ab))) (.N (.N (.L 0x802181253a14b) (.L 0x9d4242d2c)) (.L 0x100601d4d1212c)))) (.N (.N (.N (.N (.L 0x90e85b123) (.L 0x1c0d59c0432142)) (.N (.L 0x180b400c74886a) (.L 0x1c0c59807425a3))) (.N (.N (.L 0x1d094188c09d4b) (.L 0x168a3b4c460909)) (.L 0x1c0b418074a84c))) (.N (.N (.N (.L 0x10060048a1216c) (.L 0x3b4464296c)) (.N (.L 0xa12a58da6) (.L 0x10060894c3a08d))) (.N (.N (.L 0x1494c742c83) (.L 0x1006088684914d)) (.L 0x1c0b518043a12c))))) (.N (.N (.N (.N (.N (.L 0x1807300244296c) (.L 0x42415a752c04)) (.N (.L 0x150ca63a12c) (.L 0x230457192a))) (.N (.N (.L 0x158ca43212a) (.L 0x180930c8a5b4e8)) (.L 0x8032050531d2a))) (.N (.N (.N (.L 0x90ea5b103) (.L 0x110d0969146)) (.N (.L 0x11308531d0e) (.L 0x219109534c7))) (.N (.N (.L 0x110d6d214e8) (.L 0x4531d0953464)) (.L 0x9da51b90c)))) (.N (.N (.N (.N (.L 0x10060048742849) (.L 0x2190953447)) (.N (.L 0x1394c84a983) (.L 0x98e953563))) (.N (.N (.L 0x1807300244254c) (.L 0x90c848d8d)) (.L 0x100d0a0a63a54b))) (.N (.N (.N (.L 0x3a0436254b) (.L 0x184a3086b42407)) (.N (.L 0x158cad21d09) (.L 0x90c84b587))) (.N (.N (.L 0x112c85698e8) (.L 0x22ca64284d)) (.L 0x10060052a12d8e)))))) (.N (.N (.N (.N (.N (.N (.L 0x1130a63a14b) (.L 0x10080048648d8a)) (.N (.L 0x1006010e35b04a) (.L 0x48ca26996c))) (.N (.N (.L 0x1124a63a964) (.L 0x1c09398224308d)) (.L 0x21d035892a))) (.N (.N (.N (.L 0x1610a331d09) (.L 0x10060894b19d0c)) (.N (.L 0x8021810531d4b) (.L 0x90c8534e9))) (.N (.N (.L 0x10060106c1296d) (.L 0x21c651190d)) (.L 0x11308531d4b)))) (.N (.N (.N (.N (.L 0x1e0c4984021d0b) (.L 0x1007010c85344b)) (.N (.L 0x1007089095b486) (.L 0x1006004e84b46c))) (.N (.N (.L 0x2394c952d84) (.L 0x100d09ca642543)) (.L 0x494c852d8d))) (.N (.N (.N (.L 0x408a33296c) (.L 0x21a48a5b1a7)) (.N (.L 0x18073002452c4c) (.L 0x2186b60947))) (.N (.N (.L 0x1f0d5a0e40892a) (.L 0x1808300274a963)) (.L 0x1e0d524c021d0c))))) (.N (.N (.N (.N (.N (.L 0x802181054a96c) (.L 0x408ad3a96c)) (.N (.L 0xa4656996c) (.L 0x110d0b634c7))) (.N (.N (.L 0x1394c84ac64) (.L 0x184c5886869c06)) (.L 0x18073044858d2a))) (.N (.N (.N (.L 0x1610a331d2a) (.L 0x1808300871ac4a)) (.N (.L 0x91035b1a6) (.L 0x1c0a41c0432582))) (.N (.N (.L 0x10060048848d6c) (.L 0x806680274a983)) (.L 0x1e0c5986009d09)))) (.N (.N (.N (.N (.L 0x11308531d0b) (.L 0x1007004864254c)) (.N (.L 0x90c91296d) (.L 0x100710c8953986))) (.N (.N (.L 0x1008004874a96c) (.L 0x18093044a3a184)) (.L 0x184730c895b028))) (.N (.N (.N (.L 0x1614c742543) (.L 0x100710d2c7190b)) (.N (.L 0x230456992a) (.L 0x1614c74286d))) (.N (.N (.L 0x90ea5890c) (.L 0x100d0b0a742543)) (.L 0x1595ae3a543)))))))
private def fTab_3 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1494c74296c) (.L 0x1130856994b)) (.N (.L 0x21ca642962) (.L 0x415a652d83))) (.N (.N (.L 0x90c74a06a) (.L 0x180730443425aa)) (.L 0x1808384434a96c))) (.N (.N (.N (.L 0x9d0952d83) (.L 0x112c67431c6)) (.N (.L 0x90c74b468) (.L 0x1c0b49c064284c))) (.N (.N (.L 0x110d2a22da6) (.L 0x180b40984698ea)) (.L 0x1808300243a54b)))) (.N (.N (.N (.N (.L 0x220a64a96c) (.L 0x1e0d624e02190a)) (.N (.L 0x3950952c62) (.L 0x21d0d1ad8e))) (.N (.N (.L 0x1006088e32212a) (.L 0x1007010c852d82)) (.L 0x1008010e953446))) (.N (.N (.N (.L 0x11308531d2a) (.L 0x1c2941c6452d81)) (.N (.L 0x11212a690cb) (.L 0x100c0190d3a963))) (.N (.N (.L 0xa9a532563) (.L 0x110d24298ed)) (.L 0x10060106b6092a))))) (.N (.N (.N (.N (.N (.L 0x1006004881254b) (.L 0x90ca588e8)) (.N (.L 0x1006004874254b) (.L 0x21912a6acc7))) (.N (.N (.L 0x803204e53212a) (.L 0x1008004c952d83)) (.L 0x110d24694c7))) (.N (.N (.N (.L 0x21ca642542) (.L 0x1c0a498043a182)) (.N (.L 0x18473086b62808) (.L 0x1c8a41c4b600c9))) (.N (.N (.L 0x1807300244094b) (.L 0x9123694c8)) (.L 0x488ad3296c)))) (.N (.N (.N (.N (.L 0x1128a63a164) (.L 0x1007010c81a96c)) (.N (.L 0x112c684b1a6) (.L 0x1c083982a1b489))) (.N (.N (.L 0x230a642562) (.L 0x10030aca64258d)) (.L 0xc531d2a59022))) (.N (.N (.N (.L 0x394c84a982) (.L 0x1c0a398224b08d)) (.N (.L 0x18073044b1a12a) (.L 0x180c38026425a3))) (.N (.N (.L 0x1e0c520c021d2b) (.L 0x100610c8953567)) (.L 0x1189334e82054b)))))) (.N (.N (.N (.N (.N (.N (.L 0x20c4c298e9) (.L 0x1006088e34114c)) (.N (.L 0x90e84a9a6) (.L 0x112dae214c9))) (.N (.N (.L 0x1807308644a96c) (.L 0x90ca11d68)) (.L 0x1006010e352c49))) (.N (.N (.N (.L 0x1c0c30c013a12b) (.L 0x18094044a598ec)) (.N (.L 0x10060048950d6c) (.L 0x100900486428ec))) (.N (.N (.L 0x150cad21d09) (.L 0x494ca5b06d)) (.L 0xa5a51990c)))) (.N (.N (.N (.N (.L 0x1006004874284b) (.L 0x1007010c84a962)) (.N (.L 0x1c094182752d84) (.L 0x90c74a86d))) (.N (.N (.L 0x2186a5b049) (.L 0x1c094186452da7)) (.L 0x1120a63a54b))) (.N (.N (.N (.L 0x21d0952d82) (.L 0x22c4569909)) (.N (.L 0x10040b0a63a12b) (.L 0x180830543225a7))) (.N (.N (.L 0x10060050d10d2c) (.L 0x100601da358948)) (.L 0x16348570ce8))))) (.N (.N (.N (.N (.N (.L 0x110d84298e8) (.L 0x90c23a96e)) (.N (.L 0x21d034a96c) (.L 0x100d0ac85198e8))) (.N (.N (.L 0x90ca588ec) (.L 0x1d0c59c6a01909)) (.L 0x10060048748d8a))) (.N (.N (.N (.L 0x184938c8a5b028) (.L 0x18073044858d2c)) (.N (.L 0x91a35b0ce) (.L 0x1c0c59c064246a))) (.N (.N (.L 0x414c95b062) (.L 0x4b4a642d83)) (.L 0x1131a42b8c7)))) (.N (.N (.N (.N (.L 0x1c8c59843480e8) (.L 0x1e4c41cc34a82b)) (.N (.L 0x1c0d418221a54c) (.L 0x1614c84a96d))) (.N (.N (.L 0x180c580c81892a) (.L 0x180b500c8488ec)) (.L 0x1e4a49cc45b028))) (.N (.N (.N (.L 0x21d091b14b) (.L 0x2531d0a5b1a2)) (.N (.L 0x21d0352d82) (.L 0xe8a6a4c4608e8))) (.N (.N (.L 0x1c0b418043a542) (.L 0x1e8d51cc460909)) (.L 0x2494ea5b08d)))))))
private def fTab_4 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1807300244a96c) (.L 0x100710c8a5b586)) (.N (.L 0x90e953566) (.L 0x1590ae31d09))) (.N (.N (.L 0x90c71212a) (.L 0x90c740d2a)) (.N (.L 0x1c0a41c224ad83) (.L 0x1c083982a1912d)))) (.N (.N (.N (.L 0x1006004874094b) (.L 0x3246252dac)) (.N (.L 0x1515a742584) (.L 0x1e4d4a0c322827))) (.N (.N (.L 0x18073008352d82) (.L 0x1e8a49cc46050b)) (.L 0x1d0c59869004e8)))) (.N (.N (.N (.N (.L 0x110d64298e8) (.L 0x111c682254d)) (.N (.L 0x1414c74ac83) (.L 0x1e8d524c4588e8))) (.N (.N (.L 0x220453a54b) (.L 0x188a3116d38909)) (.L 0x158cad218e9))) (.N (.N (.N (.L 0x1006004875096c) (.L 0x3a5a852d83)) (.N (.L 0x1e0c598811212a) (.L 0x2414c952d8d))) (.N (.N (.L 0x20c4b694c9) (.L 0x1610ad31d2a)) (.L 0x100c004e84b866))))) (.N (.N (.N (.N (.N (.L 0x1807300221a96c) (.L 0x14081a801324ec)) (.N (.L 0x1b0a399a408909) (.L 0x220457192a))) (.N (.N (.L 0x1008004863a46c) (.L 0x90c953568)) (.L 0x10060044952dae))) (.N (.N (.N (.L 0x10060048752d83) (.L 0x31daa5b06e)) (.N (.L 0x11254d221c6) (.L 0x2610a64254d))) (.N (.N (.L 0x803205254296c) (.L 0x3230ad3212a)) (.L 0xac653218e)))) (.N (.N (.N (.N (.L 0x1d0b4984c01d0a) (.L 0x111d634312a)) (.N (.L 0x1594c84a983) (.L 0x98e9531a3))) (.N (.N (.L 0x90c74254c) (.L 0x1007011091ad8a)) (.L 0x1e094184021d4b))) (.N (.N (.N (.L 0x1d083988c0a54b) (.L 0x11212d618e4)) (.N (.L 0x10020114531d6c) (.L 0x1006088674312d))) (.N (.N (.L 0x1a0a3092021d0b) (.L 0x112c8531d2d)) (.L 0x1c0d41c2b1912a)))))) (.N (.N (.N (.N (.N (.N (.L 0x9162298ea) (.L 0x90c938d8a)) (.N (.L 0x21912a5b4c7) (.L 0x32296c698e8))) (.N (.N (.L 0x1414c74a964) (.L 0x18073044b1a189)) (.L 0x90e853986))) (.N (.N (.N (.L 0x3a1221b14b) (.L 0x1c0c5a8063a123)) (.N (.L 0x2212352d82) (.L 0x990a3ac69))) (.N (.N (.L 0x1807300244244a) (.L 0x18483086b63407)) (.L 0x110d096b966)))) (.N (.N (.N (.N (.L 0x18893086a600e8) (.L 0x990a69c6c)) (.N (.L 0x395095b04d) (.L 0x3b4a652d83))) (.N (.N (.L 0x18062044a59d09) (.L 0x18873118d58909)) (.L 0x21d2352d8d))) (.N (.N (.N (.L 0x1e0c5a8c021d09) (.L 0x2415a63a96c)) (.N (.L 0x10060048a5b44c) (.L 0x321a752d83))) (.N (.N (.L 0x1c0d398221a54b) (.L 0x1610a74254d)) (.L 0x1e8d62cc3480e8))))) (.N (.N (.N (.N (.N (.L 0x2206952d82) (.L 0x90c849d4b)) (.N (.L 0x1006004e24a96c) (.L 0x150ca642d8d))) (.N (.N (.L 0x1394c84a864) (.L 0x2192a5b048)) (.L 0x90e953466))) (.N (.N (.N (.L 0x190830d6c01d2a) (.L 0x1c0a418043a562)) (.N (.L 0x1007004435b1a6) (.L 0x13b4665b109))) (.N (.N (.L 0x910d12966) (.L 0x1e0c398811212a)) (.L 0x1006011091a96c)))) (.N (.N (.N (.N (.L 0x394c952c62) (.L 0x10060894342d89)) (.N (.L 0x1007011091a98d) (.L 0x2415c74a984))) (.N (.N (.L 0x1e0a49cc142d84) (.L 0x990970cec)) (.L 0xa0a64ad83))) (.N (.N (.N (.L 0x1006088674248a) (.L 0x1414c74a983)) (.N (.L 0x1006010e81ac4a) (.L 0x1006088674348a))) (.N (.N (.L 0x1006004874b46a) (.L 0x9d0953583)) (.L 0x1807304434a88d)))))))
private def fTab_5 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x150ca431d09) (.L 0x110c8a715a6)) (.N (.L 0x1006004874894b) (.L 0x140d10c072996c))) (.N (.N (.L 0x1807304432296c) (.L 0x90c74b46a)) (.L 0x892d194ca))) (.N (.N (.N (.L 0x1e0c5984021d0a) (.L 0x23b8a64a964)) (.N (.L 0x1807304434248d) (.L 0x180930d4b69d0c))) (.N (.N (.L 0x1807300244a86c) (.L 0x1a0940d603b4cc)) (.L 0x90ea58988)))) (.N (.N (.N (.N (.L 0x1f0c5a4c2010e8) (.L 0x160ca46990e)) (.N (.L 0x3950952d82) (.L 0x1614c74286e))) (.N (.N (.L 0x111c6b6212a) (.L 0x1c09418276106a)) (.L 0x1414e950c8d))) (.N (.N (.N (.L 0x90e94296c) (.L 0x110d092296c)) (.N (.L 0x3595a63a12a) (.L 0x18093044a5b0e8))) (.N (.N (.L 0x20531d0110c8d) (.L 0x90ed70ca6)) (.L 0x21c6b6092a))))) (.N (.N (.N (.N (.N (.L 0x1807304434914b) (.L 0x13b4664248a)) (.N (.L 0x90e91296c) (.L 0x20d624a9a6))) (.N (.N (.L 0x992a3ad83) (.L 0x10060896c1a12a)) (.L 0x1f0c5a0c301d2a))) (.N (.N (.N (.L 0x1a083092021d6c) (.L 0x1610ad19d09)) (.N (.L 0x150ca63a16c) (.L 0x219109538c7))) (.N (.N (.L 0x322da53a12a) (.L 0x806680243a543)) (.L 0x395a653062)))) (.N (.N (.N (.N (.L 0x394c953062) (.L 0x984750d6c)) (.N (.L 0x221235b1a7) (.L 0x110da4494c7))) (.N (.N (.L 0x488a331d6c) (.L 0x24258d218ea)) (.L 0x20c49694c8))) (.N (.N (.N (.L 0x1c08398644a96c) (.L 0x31d2d1a16c)) (.N (.L 0x1c0c598044254d) (.L 0x90c84b54c))) (.N (.N (.L 0x18073044a1a56c) (.L 0x1808300871ad8a)) (.L 0xa44a5b1a6)))))) (.N (.N (.N (.N (.N (.N (.L 0x10060048852c4c) (.L 0x1c09418276a983)) (.N (.L 0x1406120043a56c) (.L 0x113868214c7))) (.N (.N (.L 0x180c180263a50b) (.L 0x992a68d0c)) (.L 0x11254b690e8))) (.N (.N (.N (.L 0x1510a331d09) (.L 0x112c663b109)) (.N (.L 0x11288531d09) (.L 0x1395a642984))) (.N (.N (.L 0x414c752c62) (.L 0x100601da240d6c)) (.L 0x1f0d5a8e408909)))) (.N (.N (.N (.N (.L 0x90e85092b) (.L 0x100b010c853447)) (.N (.L 0x1c8c41c6a580c9) (.L 0x90c74a86b))) (.N (.N (.L 0x98e84a983) (.L 0x90c84a9ab)) (.L 0x1130a63a54b))) (.N (.N (.N (.L 0x1e0941cc32296c) (.L 0x1006010e352d09)) (.N (.L 0x1006088684b54b) (.L 0x3212d19d6c))) (.N (.N (.L 0xada32992c) (.L 0x22cad32142)) (.L 0x1c8c59869500e8))))) (.N (.N (.N (.N (.N (.L 0x21d091ac4a) (.L 0x88ea5b1ae)) (.N (.L 0x10060044950d6c) (.L 0x1c0a498074096c))) (.N (.N (.L 0x224453a96c) (.L 0x1008004ca3ad83)) (.L 0x1e0b520c021d22))) (.N (.N (.N (.L 0x184730c8a5b028) (.L 0x9c4858d8a)) (.N (.L 0x910d1ad8e) (.L 0x1007004c84a96c))) (.N (.N (.L 0x10060112352d8d) (.L 0x1808300274a983)) (.L 0x1514c74258e)))) (.N (.N (.N (.N (.L 0x9ca64ad83) (.L 0x2414c952c8d)) (.N (.L 0xb443614c7) (.L 0x110d092296d))) (.N (.N (.L 0x100610ce44254c) (.L 0x990968cec)) (.L 0x10471912a5b028))) (.N (.N (.N (.L 0x1006010e848d8b) (.L 0x180a4802431d68)) (.N (.L 0x10080892a5b486) (.L 0x110ce869146))) (.N (.N (.L 0x26b0a63a14b) (.L 0xa12a6b06e)) (.L 0x180730563229a9)))))))
private def fTab_6 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x91091296c) (.L 0x1c0c41c064ac6a)) (.N (.L 0x224456996c) (.L 0x1e8d62cc3500e8))) (.N (.N (.L 0x1d0c4a06b018ea) (.L 0x1008004863a46a)) (.N (.L 0x802180e56a56c) (.L 0x218e35b12a)))) (.N (.N (.N (.L 0x1c0c498013a163) (.L 0x1809304474308d)) (.N (.L 0x1806180274256c) (.L 0x1006088ec1a12a))) (.N (.N (.L 0x20d4d114e8) (.L 0x1808300ea18969)) (.L 0x184730c8953028)))) (.N (.N (.N (.N (.L 0x158ca431d0a) (.L 0x1394c848c8d)) (.N (.L 0x1008010c748d8a) (.L 0x9d0a6b06e))) (.N (.N (.L 0x1c09310223a968) (.L 0x1614c84a86d)) (.L 0x113085698ea))) (.N (.N (.N (.L 0x224453214b) (.L 0x1a0939181434ca)) (.N (.L 0x8066802442543) (.L 0x1610a331d0d))) (.N (.N (.L 0x10060048740d6c) (.L 0x1006004896b868)) (.L 0x1006010e84b44b))))) (.N (.N (.N (.N (.N (.L 0x9103298e9) (.L 0x100a0048611d6d)) (.N (.L 0x1006010e848d4c) (.L 0x10070892a5b504))) (.N (.N (.L 0x190838d6c0192a) (.L 0x1008004864a96c)) (.L 0x802180e53216c))) (.N (.N (.N (.L 0x10090048752d83) (.L 0x9103298ed)) (.N (.L 0x9123694c7) (.L 0x13b8662212b))) (.N (.N (.L 0x1c0a38c0142d8d) (.L 0x110d0953487)) (.L 0x230a642962)))) (.N (.N (.N (.N (.L 0x414c953062) (.L 0x1006088682254d)) (.N (.L 0x1007010c848d6c) (.L 0x218e84ad82))) (.N (.N (.L 0x2244531d6c) (.L 0x99093a963)) (.L 0x21cad3212c))) (.N (.N (.N (.L 0x1006004e252c6c) (.L 0x1006004e24254b)) (.N (.L 0x806684434248a) (.L 0x11218e234c9))) (.N (.N (.L 0x18083844a1a56c) (.L 0x1514c84b1a4)) (.L 0x234625b8a6)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c483986452c29) (.L 0x18083808648d8b)) (.N (.L 0x10060106b60948) (.L 0x2415a64a984))) (.N (.N (.L 0x90c74a06c) (.L 0x218e81ad8a)) (.L 0x9d024a96c))) (.N (.N (.N (.L 0x2494c742984) (.L 0x1129633a189)) (.N (.L 0x10060044a5b1a3) (.L 0x2190a688e9))) (.N (.N (.L 0x904a694c7) (.L 0x10060890a4b1a4)) (.L 0x180d304434258b)))) (.N (.N (.N (.N (.L 0x108910d4b600e8) (.L 0x1130856992a)) (.N (.L 0x2494c752d84) (.L 0x1006010e81ad8a))) (.N (.N (.L 0x2414c952d84) (.L 0xf8b6a8e620909)) (.L 0x1415a64ac83))) (.N (.N (.N (.L 0x21a4a63a96c) (.L 0x1134e53296c)) (.N (.L 0x23462614c7) (.L 0x1c083982a5b069))) (.N (.N (.L 0x14061ac013a14d) (.L 0x1808300243a54c)) (.L 0x180b300e810d2a))))) (.N (.N (.N (.N (.N (.L 0x414c74a96c) (.L 0x10070106c6894b)) (.N (.L 0x100601da91896c) (.L 0xa86532d8d))) (.N (.N (.L 0x100710d092296c) (.L 0x1c09418275906a)) (.L 0x100710d2a6996c))) (.N (.N (.N (.L 0x1d0c4186b01d2a) (.L 0x1a0c30d4009d2b)) (.N (.L 0x1007021a230d6c) (.L 0x219095b047))) (.N (.N (.L 0x18073002810d6c) (.L 0x180c384484a9ab)) (.L 0x180d300243a123)))) (.N (.N (.N (.N (.L 0x90e32992a) (.L 0x990a68cec)) (.N (.L 0x1807300244254b) (.L 0x1008004864acec))) (.N (.N (.L 0x1006004874a96c) (.L 0x1c093102252ce8)) (.L 0x9c481ad89))) (.N (.N (.N (.L 0x219d092296c) (.L 0x1008010e31254c)) (.N (.L 0x10060892a5b488) (.L 0x9d0a5b06d))) (.N (.N (.L 0x10060048a5890c) (.L 0x1006004e84a9a3)) (.L 0x98e95216c)))))))
private def fTab_7 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x112465218e8) (.L 0x1809304ed1914b)) (.N (.L 0x3a46252d0c) (.L 0x1e4a49cc45b048))) (.N (.N (.L 0x224454296c) (.L 0x90cd1b8a8)) (.L 0x1e0b4986009d0a))) (.N (.N (.N (.L 0x1c0c5980742543) (.L 0x3a1aa5b06e)) (.N (.L 0x218e953048) (.L 0x1809380864296c))) (.N (.N (.L 0x18083802953466) (.L 0x18483086b62807)) (.L 0x1e0a398811212d)))) (.N (.N (.N (.N (.L 0x110c8b298e8) (.L 0x1c0b49c0432142)) (.N (.L 0x1c0a398224256c) (.L 0x1006004874346c))) (.N (.N (.L 0x1c0c59c043212a) (.L 0x90c84a8eb)) (.L 0x1008010e91a96c))) (.N (.N (.N (.L 0x1006004874a848) (.L 0x110c8a5b1a7)) (.N (.L 0x1614c74254b) (.L 0x1a09311823a1aa))) (.N (.N (.L 0x104d298e84a864) (.L 0x1c0c598074a848)) (.L 0x153465218e8))))) (.N (.N (.N (.N (.N (.L 0x1807300831254b) (.L 0x1006088682296d)) (.N (.L 0x160ca4698e8) (.L 0x104610d6c4a807))) (.N (.N (.L 0x90c84a8e3) (.L 0x1006088eb60d09)) (.L 0x4032342829d2a))) (.N (.N (.N (.L 0x1a0a4092021d6c) (.L 0x1c0c598013a143)) (.N (.L 0xa46531d6c) (.L 0x90472b5c8))) (.N (.N (.L 0x1e0b51cc022122) (.L 0x1807304434254d)) (.L 0x9d2a12d0c)))) (.N (.N (.N (.N (.L 0x18893086c500e8) (.L 0x90c81ad8d)) (.N (.L 0x111d4b1a12c) (.L 0x2414e95308e))) (.N (.N (.L 0x1807304485b144) (.L 0x180b5008642447)) (.L 0x20dc24b4a8))) (.N (.N (.N (.L 0x9c484a96c) (.L 0x18073044b1a58a)) (.N (.L 0x1590ad3a12a) (.L 0x1c0a498225b0e8))) (.N (.N (.L 0x224453214c) (.L 0x110c89694c7)) (.L 0x1595a63a543)))))) (.N (.N (.N (.N (.N (.N (.L 0x1807304491914b) (.L 0x322ca63a12d)) (.N (.L 0x188a3918d30909) (.L 0x18073044952da4))) (.N (.N (.L 0x1c08398432254b) (.L 0x1e0b51cc242584)) (.L 0x10060110352c49))) (.N (.N (.N (.L 0x1c8b51843600e8) (.L 0x10040a8ad31d09)) (.N (.L 0x1e0c598600a12a) (.L 0x98471ad88))) (.N (.N (.L 0x112c8569d09) (.L 0x3b44640d6c)) (.L 0x1807304434258b)))) (.N (.N (.N (.N (.L 0x1c09308043a14c) (.L 0x992a11d6c)) (.N (.L 0x1006088ea5b124) (.L 0x3594c74254d))) (.N (.N (.L 0x218e852d82) (.L 0x158cad21909)) (.L 0x1414c750c8d))) (.N (.N (.N (.L 0x2414c74a96c) (.L 0x395a84a982)) (.N (.L 0x910968dc6) (.L 0x100610ce44a96c))) (.N (.N (.L 0x188b30869500e8) (.L 0x494c852c4d)) (.L 0x3a1c64a96c))))) (.N (.N (.N (.N (.N (.L 0x803205253a14c) (.L 0x821a96e600cd)) (.N (.L 0x180a480e810d6c) (.L 0x1c8a4988b608e8))) (.N (.N (.L 0x1006088682254b) (.L 0x98475b06a)) (.L 0x1e0b520c021d2c))) (.N (.N (.N (.L 0x90ea5b048) (.L 0x7486a8e622c49)) (.N (.L 0x14073380120d6c) (.L 0x992252d87))) (.N (.N (.L 0x1f0a41cc40892b) (.L 0x1c0d3982260d09)) (.L 0x110d0d238a7)))) (.N (.N (.N (.N (.L 0x3514c74256c) (.L 0x182830c89534e1)) (.N (.L 0x1e8c59cc350109) (.L 0x1a0b389002194c))) (.N (.N (.L 0x10060112352d82) (.L 0x21ca642562)) (.L 0x140622c2869d2a))) (.N (.N (.N (.L 0x1807304434a96c) (.L 0x98e240d2a)) (.N (.L 0x1c08398224ad83) (.L 0x4614c74254d))) (.N (.N (.L 0x1006004875090b) (.L 0x10060110968d8e)) (.L 0x1807308682296c)))))))
private def fTab_8 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x110d24298e8) (.L 0x11308531d4d)) (.N (.L 0x1594e95308d) (.L 0x100d120a74a964))) (.N (.N (.L 0x180a4802431d6c) (.L 0x1415c63ac64)) (.N (.L 0x802181053256c) (.L 0x90c7425aa)))) (.N (.N (.N (.L 0x1594c742584) (.L 0x218e81b14b)) (.N (.L 0x110d2d214e8) (.L 0x10070112a68968))) (.N (.N (.L 0xa445198e8) (.L 0x1c0a3982242d2c)) (.L 0x1414c74ad83)))) (.N (.N (.N (.N (.L 0x1e0b5186009d0c) (.L 0x1394c850c8d)) (.N (.L 0x1494c742d8d) (.L 0x100d0aca63a123))) (.N (.N (.L 0x314e952d82) (.L 0x100610d245b1a7)) (.L 0x112065690c7))) (.N (.N (.N (.L 0x224453216c) (.L 0x394c852d83)) (.N (.L 0x1006088684a96c) (.L 0x16083b4c32254c))) (.N (.N (.L 0x220ad3254b) (.L 0x1a0b3090021d4d)) (.L 0x100d0a88571d09))))) (.N (.N (.N (.N (.N (.L 0x18493086a5b008) (.L 0x1c094182758c8a)) (.N (.L 0x110d09229a6) (.L 0x10060044952dac))) (.N (.N (.L 0x218e91ad8a) (.L 0x100610d2452da7)) (.L 0x20c496b8a6))) (.N (.N (.N (.L 0x1414c74a96c) (.L 0x1590ad718e9)) (.N (.L 0x1c0b30c014254d) (.L 0x1c0c5982750d09))) (.N (.N (.L 0x18073002442d83) (.L 0x1e0c59c811212a)) (.L 0x9da51990c)))) (.N (.N (.N (.N (.L 0x112c8531d0a) (.L 0x184830c8953027)) (.N (.L 0x334676094b) (.L 0x110d0953566))) (.N (.N (.L 0x100610c884a96c) (.L 0x1006088684b48a)) (.L 0x1006088644a96d))) (.N (.N (.N (.L 0x394c952d82) (.L 0x20d42425ae)) (.N (.L 0x2204531d6c) (.L 0x180c380264254b))) (.N (.N (.L 0x21d0358949) (.L 0x1006004874894d)) (.L 0x90e84a9ab)))))) (.N (.N (.N (.N (.N (.N (.L 0x18073044352d84) (.L 0x1a0c40d4009927)) (.N (.L 0x10060048912968) (.L 0x15b1a63a123))) (.N (.N (.L 0x1807308692296c) (.L 0x100a010c742562)) (.L 0x1c0b30c013a14d))) (.N (.N (.N (.L 0x1006004874246c) (.L 0x180c180263a14b)) (.N (.L 0x31d2d42d83) (.L 0x184830c8953427))) (.N (.N (.L 0x1006011236094b) (.L 0x100d0a865218e9)) (.L 0xada32990e)))) (.N (.N (.N (.N (.L 0x110c8a298e8) (.L 0x1394c85308d)) (.N (.L 0x1e0c51cc142563) (.L 0x100600487425ac))) (.N (.N (.L 0x219091b14b) (.L 0x90c84b4e3)) (.L 0x10070890a1a56c))) (.N (.N (.N (.L 0x1c0c598043a12a) (.L 0x21d2a5b04d)) (.N (.L 0x225a2298ec) (.L 0x2438c9531a4))) (.N (.N (.L 0x91a2494cb) (.L 0x1610a63a54d)) (.L 0x180d3008740d8a))))) (.N (.N (.N (.N (.N (.L 0x4614c74254b) (.L 0xc07698434914b)) (.N (.L 0x1006004e250d6c) (.L 0x1006004881ad8d))) (.N (.N (.L 0x1e0c59cc21a12a) (.L 0x180c580ca1b4e8)) (.L 0x1590ad19d2a))) (.N (.N (.N (.L 0x90e95216c) (.L 0x1c4b4184362807)) (.N (.L 0x414c752d83) (.L 0x1a09419a112984))) (.N (.N (.L 0x1594e84b08d) (.L 0x1006004e9531a3)) (.L 0x2414c752d84)))) (.N (.N (.N (.N (.L 0x18093008740c4a) (.L 0x2206a5b1a7)) (.N (.L 0x1e0b51cc21a12c) (.L 0x100710d2a7196c))) (.N (.N (.L 0x18093002a42d83) (.L 0x100b010c84b44a)) (.L 0x1e0b498811218d))) (.N (.N (.N (.L 0x1c4c598684a807) (.L 0x90e940d8e)) (.N (.L 0x1c08398224a964) (.L 0x218e952d82))) (.N (.N (.L 0x1125a531d4b) (.L 0x112c85698e9)) (.L 0x1008010e950d6c)))))))
private def fTab_9 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1006004891296c) (.L 0x90cb6b84a)) (.N (.L 0x2610a63a54b) (.L 0x1006004e25b1a3))) (.N (.N (.L 0x90c75b048) (.L 0x180730443425a4)) (.L 0x20d6d114c9))) (.N (.N (.N (.L 0x90e84a96c) (.L 0x100608867431cd)) (.N (.L 0x98e953468) (.L 0x180a304475b104))) (.N (.N (.L 0x1c083980122543) (.L 0x142da63a984)) (.L 0x112c8569d2a)))) (.N (.N (.N (.N (.L 0x190930d6c01d0a) (.L 0x1395c642464)) (.N (.L 0x110d2d214c7) (.L 0x100d0ac8570ce8))) (.N (.N (.L 0x1130853212a) (.L 0x1006088e34914b)) (.L 0x2494e852c8d))) (.N (.N (.N (.L 0x1006004871214b) (.L 0x1c293986452d81)) (.N (.L 0x10060050952c6d) (.L 0x219096b0ea))) (.N (.N (.L 0x113085698e8) (.L 0x100e0b08519d09)) (.L 0x408a64a96c))))) (.N (.N (.N (.N (.N (.L 0x1a0c309202214b) (.L 0x239022b4eb)) (.N (.L 0x1006011091a98d) (.L 0x408ad3254b))) (.N (.N (.L 0x1610a33212a) (.L 0x98475b068)) (.L 0x1808300874ad82))) (.N (.N (.N (.L 0x1414c74ac64) (.L 0x10070050950da6)) (.N (.L 0x18073002440d6c) (.L 0x10080048649d6c))) (.N (.N (.L 0x11308569d0b) (.L 0x110d0953486)) (.L 0x10060106c12968)))) (.N (.N (.N (.N (.L 0x1e08398811254b) (.L 0x1394c84ad83)) (.N (.L 0x1595095306d) (.L 0x98e91296c))) (.N (.N (.L 0x1e0c59cc042542) (.L 0x1395ae42483)) (.L 0x9048694c9))) (.N (.N (.N (.L 0x18073044a58d0c) (.L 0x1008010c74a962)) (.N (.L 0x1006004884a9ac) (.L 0x2434a64a964))) (.N (.N (.L 0x110d2b634e8) (.L 0x395a652d82)) (.L 0x48c4a5b4cc)))))) (.N (.N (.N (.N (.N (.N (.L 0x910a5892c) (.L 0x1006088e34914c)) (.N (.L 0x394c85b043) (.L 0x1131c4298e9))) (.N (.N (.L 0x180a400863a562) (.L 0x1c0b41c043254c)) (.L 0x10060106b1254d))) (.N (.N (.N (.L 0x21d091ad8a) (.L 0x2198e44254b)) (.N (.L 0x10060106a5b1a2) (.L 0x1808304ed48c8a))) (.N (.N (.L 0x18073002848963) (.L 0x1006004891ad8d)) (.L 0x1f0b51cc408909)))) (.N (.N (.N (.N (.L 0x1494c742864) (.L 0x1594c85308d)) (.N (.L 0x184c3886852c06) (.L 0x219d044a9a6))) (.N (.N (.L 0x219d044a96c) (.L 0x2494ca5b08d)) (.L 0x1514c74ad8d))) (.N (.N (.N (.L 0x1006010e352d82) (.L 0x1006004484a96c)) (.N (.L 0x1807300284a9a3) (.L 0x1007004c84ad83))) (.N (.N (.L 0x1809300243a14b) (.L 0x1006004e912968)) (.L 0x1610ae198e8))))) (.N (.N (.N (.N (.N (.L 0x112c6531d09) (.L 0x2415ae3a964)) (.N (.L 0x394c952c43) (.L 0x1c883988b6052a))) (.N (.N (.L 0x1007010c31296c) (.L 0x803504eb63509)) (.L 0x1c8c4186a580e9))) (.N (.N (.N (.L 0x1120a63a96c) (.L 0x18073086452da8)) (.N (.L 0x10070048d1ad86) (.L 0x180c580c810cea))) (.N (.N (.L 0x91091ad8d) (.L 0x180b300874a848)) (.L 0x1e0d5986009d09)))) (.N (.N (.N (.N (.L 0x1a0c30d6009d0a) (.L 0x1594c742583)) (.N (.L 0x1006004895346c) (.L 0x1395a64a864))) (.N (.N (.L 0x99024a96c) (.L 0x1e0b524c23a184)) (.L 0x1414c752d83))) (.N (.N (.N (.L 0x1006089633a12a) (.L 0x1434662254b)) (.N (.L 0x9d024ac6c) (.L 0x1c0a4982259d04))) (.N (.N (.L 0x1008010ea5b44c) (.L 0x90e84b46e)) (.L 0x90c74a96d)))))))
private def fTab_10 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1124a63a16c) (.L 0x1a0a389002196c)) (.N (.L 0x21ca642d82) (.L 0x1610ae31d09))) (.N (.N (.L 0x2514c742d84) (.L 0x110dc4594c7)) (.N (.L 0x415a64a96c) (.L 0x180730c884a96c)))) (.N (.N (.N (.L 0x1809300243a06c) (.L 0x18093044a59d0c)) (.N (.L 0x1c0c38c01425a6) (.L 0x180a304475b109))) (.N (.N (.L 0x20d4b63446) (.L 0x1808300ea1892c)) (.L 0x1c0c598013a9a9)))) (.N (.N (.N (.N (.L 0x803205253a16c) (.L 0x90c838d2d)) (.N (.L 0x180a400863a582) (.L 0x1590ae198e8))) (.N (.N (.L 0x10090048611d4b) (.L 0x1590ad19909)) (.L 0x1e0c5a0c03a543))) (.N (.N (.N (.L 0x230453214b) (.L 0x394c852c62)) (.N (.L 0x3230ad3a12a) (.L 0x198c41dab30d2a))) (.N (.N (.L 0x1e8c5a4c3500e8) (.L 0x912e194c8)) (.L 0x150cad218e8))))) (.N (.N (.N (.N (.N (.L 0x1128a63a16c) (.L 0x1e0a4a0c13ad84)) (.N (.L 0x10070894b1a12c) (.L 0x100d011022b92a))) (.N (.N (.L 0x90c951d6c) (.L 0x10080048651d6c)) (.L 0x1590a331d2a))) (.N (.N (.N (.L 0x8032050531d4b) (.L 0x1610ad3a12a)) (.N (.L 0x18073044953488) (.L 0x1130853212d))) (.N (.N (.L 0x110d4b63486) (.L 0x1e0b398811212a)) (.L 0x1e0d59cc11212c)))) (.N (.N (.N (.N (.L 0x394c95b043) (.L 0x1c8c41869504eb)) (.N (.L 0x1006088eb1a12c) (.L 0x98e84ad83))) (.N (.N (.L 0x1e0c59cc02212a) (.L 0x1395a84b083)) (.L 0x20c4c694c8))) (.N (.N (.N (.L 0x414c952d83) (.L 0x1e4c5a8c342407)) (.N (.L 0x21a124531a6) (.L 0x1c0a498474308b))) (.N (.N (.L 0x90e848d6c) (.L 0x160c434c00a54b)) (.L 0x100d089842992a)))))) (.N (.N (.N (.N (.N (.N (.L 0x22ca63a54c) (.L 0x1394c84a984)) (.N (.L 0x9d2252d88) (.L 0x10060106b6094d))) (.N (.N (.L 0x1414c74b083) (.L 0x1807304434312d)) (.L 0x1006011035892a))) (.N (.N (.N (.L 0x1d0c5986a01d09) (.L 0x1006088674112d)) (.N (.L 0x2246a5b1a2) (.L 0x10070194d4ad82))) (.N (.N (.L 0x20c4a694c7) (.L 0x11206d290c7)) (.L 0xada32990c)))) (.N (.N (.N (.N (.L 0x1c08398432296c) (.L 0x1395a642464)) (.N (.L 0x218a742962) (.L 0x1006004874254c))) (.N (.N (.L 0x90c950967) (.L 0xe0c69cc21a12a)) (.L 0x10080112352d8d))) (.N (.N (.N (.L 0x1006004e252d83) (.L 0x21d4b63502)) (.N (.L 0x1c094182c1914b) (.L 0x1007004c852d83))) (.N (.N (.L 0x100d08869298e8) (.L 0x10060048748948)) (.L 0x1c4c598434a807))))) (.N (.N (.N (.N (.N (.L 0xa04952d83) (.L 0x190c38d4b01909)) (.N (.L 0x9c4a68d6c) (.L 0x91035b1ae))) (.N (.N (.L 0x111c684914b) (.L 0x50cad11d6c)) (.L 0x1f0c5a0e610d2a))) (.N (.N (.N (.L 0x2494c742d84) (.L 0x18083008748d6c)) (.N (.L 0x1807300224a96c) (.L 0x180a40089609a7))) (.N (.N (.L 0x1514c74256c) (.L 0x90e950da6)) (.L 0x1006004874256c)))) (.N (.N (.N (.N (.L 0x10060048742c4a) (.L 0x112c674312a)) (.N (.L 0x224a752c4d) (.L 0x218a742982))) (.N (.N (.L 0x1e0c5a0c009d2a) (.L 0x320433b14b)) (.L 0x1c894184b600ea))) (.N (.N (.N (.L 0x1006004e84a983) (.L 0x218e31254c)) (.N (.L 0x414c952c62) (.L 0x218e81ad8d))) (.N (.N (.L 0x1e0c4184021d4b) (.L 0x1e0a3988112d09)) (.L 0x90c74a86e)))))))
private def fTab_11 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x10060048852d83) (.L 0x1006088692296d)) (.N (.L 0x1808300244a96c) (.L 0xe0869cc32296c))) (.N (.N (.L 0x1008010c74ad82) (.L 0x1a0c50900218eb)) (.L 0x1006005021a56c))) (.N (.N (.N (.L 0x1c0c5980742542) (.L 0x1590ad198e8)) (.N (.L 0x1c0a398225b109) (.L 0x1c0c59c0642869))) (.N (.N (.L 0x110d24694e8) (.L 0x150ca63a56c)) (.L 0x912d194c8)))) (.N (.N (.N (.N (.L 0x90e22994b) (.L 0x90c851d6c)) (.N (.L 0x98e242c6c) (.L 0x1006089633a189))) (.N (.N (.L 0x90c84a96c) (.L 0x1006088e34114b)) (.L 0x90e940d6c))) (.N (.N (.N (.L 0x1d0c5984801d2a) (.L 0x90ea5b04d)) (.N (.L 0x3231a53a12a) (.L 0x10060896c19d09))) (.N (.N (.L 0x1c0d398221a544) (.L 0x90e968cc8)) (.L 0x2414c74a964))))) (.N (.N (.N (.N (.N (.L 0x220a63a54b) (.L 0x2192a5b447)) (.N (.L 0x100710d044a96c) (.L 0x3a0435b12a))) (.N (.N (.L 0x1590a33212a) (.L 0x1d094186a09d6c)) (.L 0x1006089034a88d))) (.N (.N (.N (.L 0x180a300243ac49) (.L 0x108610d89500e8)) (.N (.L 0x22c4531d2a) (.L 0x90c22b5c8))) (.N (.N (.L 0x2244531d4b) (.L 0x3615a63a12a)) (.L 0x190b3090c01d2a)))) (.N (.N (.N (.N (.L 0x1494c743083) (.L 0x1c0a3984342d89)) (.N (.L 0x1006089634258a) (.L 0x31d2d1296c))) (.N (.N (.L 0x394c84ad82) (.L 0x180c580c84b543)) (.L 0x1f0b51cc40890c))) (.N (.N (.N (.L 0x1006010e31212a) (.L 0x1008010c748d6c)) (.N (.L 0x408a331d6c) (.L 0x1c0a4982261d04))) (.N (.N (.L 0x1006089034914b) (.L 0x113085698e9)) (.L 0x218e950d6c)))))) (.N (.N (.N (.N (.N (.N (.L 0x10060048a5892c) (.L 0x1c494186453027)) (.N (.L 0x18073044b60d09) (.L 0x1006010e81ad2a))) (.N (.N (.L 0x1807304481912a) (.L 0x180a3044b42584)) (.L 0x9d0252c6c))) (.N (.N (.N (.L 0x394ca5b043) (.L 0x1809404463b08d)) (.N (.L 0x110d2a5b1a8) (.L 0x99223a96c))) (.N (.N (.L 0x11308569d09) (.L 0x91235b1a6)) (.L 0x32358531d09)))) (.N (.N (.N (.N (.L 0x1e0b4984021d0a) (.L 0x112c856992a)) (.N (.L 0x1007010c36094b) (.L 0x8531d0950c8d))) (.N (.N (.L 0x3152a5b062) (.L 0x1615a642543)) (.L 0x110c8a694c7))) (.N (.N (.N (.L 0x1d08398690a96c) (.L 0xc07698432212a)) (.N (.L 0x1e0b518811212d) (.L 0x2414c95308d))) (.N (.N (.L 0x1808384434a88b) (.L 0x90e9129a8)) (.L 0x113468710a7))))) (.N (.N (.N (.N (.N (.L 0x110d44298e8) (.L 0x20da252dc7)) (.N (.L 0x1514c742d8d) (.L 0x1006004874254d))) (.N (.N (.L 0x184830c8952c27) (.L 0x314ea5b062)) (.L 0x18083008748d8b))) (.N (.N (.N (.L 0x2494c74296c) (.L 0x1007125846ad0a)) (.N (.L 0xb4c571d6c) (.L 0x2395a64a984))) (.N (.N (.L 0x1c08398224ad84) (.L 0x1c0d398221a124)) (.L 0x1006089095b48e)))) (.N (.N (.N (.N (.L 0x1d0c5984901d0a) (.L 0x1c28398644a981)) (.N (.L 0x1c0c3980142543) (.L 0x90c95b588))) (.N (.N (.L 0x1c0c598433a12a) (.L 0x228a642562)) (.L 0x2590a63a12a))) (.N (.N (.N (.L 0x90c742d83) (.L 0x1e0c4a040218eb)) (.N (.L 0x802180e54a96c) (.L 0x160c5b4c219d09))) (.N (.N (.L 0x1414c74a984) (.L 0x100d0b08570d09)) (.L 0x18073044b62124)))))))
private def fTab_12 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x9123298e8) (.L 0x1610a64254b)) (.N (.L 0x228a642d82) (.L 0x110d0e214c7))) (.N (.N (.L 0x90c75b103) (.L 0x1415c63a864)) (.N (.L 0x1e0a41cc11256c) (.L 0x2394c95308d)))) (.N (.N (.N (.L 0x1d0b51849010e8) (.L 0x100c004c742563)) (.N (.L 0x1590ad19d09) (.L 0x1d094186a09d8d))) (.N (.N (.L 0x9122298e8) (.L 0x1c093982858c8a)) (.L 0x1434e91916c)))) (.N (.N (.N (.N (.L 0x10060048742d83) (.L 0x100d004864296c)) (.N (.L 0x1c8c5a043500c7) (.L 0x3b4451996c))) (.N (.N (.L 0x90c83a96c) (.L 0x100610d2453587)) (.L 0x1594c74a983))) (.N (.N (.N (.L 0x1006004874a90b) (.L 0x18073092c2350a)) (.N (.L 0x2531d0952d84) (.L 0x18083056468ce9))) (.N (.N (.L 0x9049694ca) (.L 0x110d042b4c7)) (.L 0x1c0b518043a122))))) (.N (.N (.N (.N (.N (.L 0xa4a63a96c) (.L 0x488a752d8d)) (.N (.L 0x190c30d4b01d09) (.L 0x11254b6b887))) (.N (.N (.L 0x1c0c40c0131d2b) (.L 0x180930563229a8)) (.L 0x10060892a690e8))) (.N (.N (.N (.L 0x803205053a96c) (.L 0x1594c74306e)) (.N (.L 0x110d24714e8) (.L 0x230453a14d))) (.N (.N (.L 0x1e0a398600a16c) (.L 0x90e32b4c8)) (.L 0x110d0963966)))) (.N (.N (.N (.N (.L 0x1594c742983) (.L 0xc07698434112a)) (.N (.L 0x90c849c6c) (.L 0x3234c53a12a))) (.N (.N (.L 0x2198e82254b) (.L 0x90c849d4c)) (.L 0x21c65134c8))) (.N (.N (.N (.L 0x1006004871254b) (.L 0x11212a690c7)) (.N (.L 0x1006004884a96c) (.L 0x90c868d87))) (.N (.N (.L 0x188b30869600e8) (.L 0xc08698012254c)) (.L 0x91095356e)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006004885892c) (.L 0x1c0b51c0432448)) (.N (.L 0x494c852d82) (.L 0x408ad3296c))) (.N (.N (.L 0x90c74a06b) (.L 0x1c093982252d0c)) (.L 0x1e0c4986009d0a))) (.N (.N (.N (.L 0x2494c742964) (.L 0x218e81a96c)) (.N (.L 0xa12252d83) (.L 0x1808304eb20d2a))) (.N (.N (.L 0x414c753062) (.L 0x1e8d62cc3500e9)) (.L 0x1e0b398811212d)))) (.N (.N (.N (.N (.L 0x90e85892c) (.L 0x1394c848da4)) (.N (.L 0x3950958c4d) (.L 0x4b4a652d82))) (.N (.N (.L 0x2186c12967) (.L 0x3514c74258d)) (.L 0x1515a63a56c))) (.N (.N (.N (.L 0x1590a331d09) (.L 0x21d2a5b1a2)) (.N (.L 0x100d124a63a96c) (.L 0x100610d095356c))) (.N (.N (.L 0x1f0c59cc40892a) (.L 0x90e9534c8)) (.L 0x113468214c7))))) (.N (.N (.N (.N (.N (.L 0x10060044952d83) (.L 0x18062044752d09)) (.N (.L 0x18073044a1a16c) (.L 0x150ca742d8d))) (.N (.N (.L 0x90c849c6a) (.L 0x98475b06d)) (.L 0x18083008950d6c))) (.N (.N (.N (.L 0x1e0c5a0c021d2a) (.L 0x1e8c5a0c3500e9)) (.N (.L 0x14073340120d6c) (.L 0x1008004864894d))) (.N (.N (.L 0x1e0b51c40221a6) (.L 0x3234e53212a)) (.L 0x10030a8a63a12c)))) (.N (.N (.N (.N (.L 0x1c8b49843600e8) (.L 0x2190952c47)) (.N (.L 0x90c912967) (.L 0x9d2252d8e))) (.N (.N (.L 0x9d2a1216c) (.L 0x990d59d83)) (.L 0x1006004871ad89))) (.N (.N (.N (.L 0x100610ce84914b) (.L 0x1e0b41cc21a58a)) (.N (.L 0x1c08398224ac6c) (.L 0x1610ad198e8))) (.N (.N (.L 0x1808300874a962) (.L 0x100600487425a3)) (.L 0x98e242d83)))))))
private def fTab_13 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1c09418432296c) (.L 0x1c494186452c27)) (.N (.L 0x90e912968) (.L 0x21d035b1aa))) (.N (.N (.L 0x184930c8a5b028) (.L 0x10040b0a74254b)) (.L 0x90e850d6c))) (.N (.N (.N (.L 0x1590a63a12a) (.L 0x1590ad1b8e8)) (.N (.L 0x18073044c1a12a) (.L 0x18093808642962))) (.N (.N (.L 0x1c0c398014a963) (.L 0x100801d4312d2c)) (.L 0x10060048752c48)))) (.N (.N (.N (.N (.L 0x904c2994b) (.L 0x90c85398d)) (.N (.L 0x3150952c62) (.L 0x1006004e85306e))) (.N (.N (.L 0x1c4c598684a827) (.L 0x2254b609a7)) (.L 0x90e953506))) (.N (.N (.N (.L 0x1c073102242969) (.L 0x21d2a5b048)) (.N (.L 0x910950da6) (.L 0x2192d61d42))) (.N (.N (.L 0x914d194c9) (.L 0x100e0b08519909)) (.L 0x394c95b062))))) (.N (.N (.N (.N (.N (.L 0x1006004891a96c) (.L 0x100a004c23ad88)) (.N (.L 0x220453296c) (.L 0x11254b690c7))) (.N (.N (.L 0x1d0c41c6b0192a) (.L 0x1c8a3988b60909)) (.L 0x1590ad31d2a))) (.N (.N (.N (.L 0x1006004875b048) (.L 0x1615a742543)) (.N (.L 0x10020110531d2a) (.L 0x90c71ad88))) (.N (.N (.L 0x1128a63a16d) (.L 0x1004089095356c)) (.L 0x10060106c6894b)))) (.N (.N (.N (.N (.L 0x18083844952d84) (.L 0x1006088ea1a16c)) (.N (.L 0x1394c84b083) (.L 0x18073044343489))) (.N (.N (.L 0x1e0c59cc042543) (.L 0x2425a431d4b)) (.L 0x1f0a49cc40890c))) (.N (.N (.N (.L 0x22c453212a) (.L 0x1807304434914d)) (.N (.L 0x91095356c) (.L 0x1007004864346c))) (.N (.N (.L 0x1808308692296c) (.L 0x494ca5b04d)) (.L 0x100610d044a96c)))))) (.N (.N (.N (.N (.N (.N (.L 0x1124a63a14b) (.L 0x10080048638d8a)) (.N (.L 0x3a12d1996c) (.L 0x1c0c598434a9a7))) (.N (.N (.L 0x90c75090b) (.L 0x1c0a310223ad09)) (.L 0x1006010e35892a))) (.N (.N (.N (.L 0x10030aca63a12c) (.L 0x1590ad31d09)) (.N (.L 0x910950d6c) (.L 0x1595a642983))) (.N (.N (.L 0x1c8b3984350109) (.L 0x1c49398645b028)) (.L 0x1006004ed10d0c)))) (.N (.N (.N (.N (.L 0x21916531d09) (.L 0x90c84a8ec)) (.N (.L 0x2186c12968) (.L 0x98e95306b))) (.N (.N (.L 0x90c74254b) (.L 0x1c094182b1914d)) (.L 0x184730c8952c28))) (.N (.N (.N (.L 0x48ca23296c) (.L 0x21c6a68909)) (.N (.L 0x110d0d214c7) (.L 0x90c84b547))) (.N (.N (.L 0x1c0d398221a54c) (.L 0x1808300ed1ad8a)) (.L 0x14b465710e8))))) (.N (.N (.N (.N (.N (.L 0x190b3086a01d09) (.L 0x10070106d1296e)) (.N (.L 0x10070892a1a16c) (.L 0x9d0a6ad83))) (.N (.N (.L 0x100610d092296c) (.L 0x803500264256c)) (.L 0x90e940d8a))) (.N (.N (.N (.L 0x1414c74a864) (.L 0x1c493986453028)) (.N (.L 0xa46571d6c) (.L 0x1c0c5a80642447))) (.N (.N (.L 0x1807300281286b) (.L 0x100d0b08519d09)) (.L 0x180d300243a12e)))) (.N (.N (.N (.N (.L 0x1610a63a12a) (.L 0x2192a5b047)) (.N (.L 0x1807300286886c) (.L 0x90c968d0a))) (.N (.N (.L 0x2186b6092a) (.L 0x18093044b3a184)) (.L 0x1e0a49cc11216c))) (.N (.N (.N (.L 0x11296c3a124) (.L 0x1e0a4a040218eb)) (.N (.L 0x10080892a5b487) (.L 0x98e84b583))) (.N (.N (.L 0x1594c74a984) (.L 0x1006004e84a9c3)) (.L 0x90c75096d)))))))
private def fTab_14 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x220a63a96c) (.L 0x1395a64ac64)) (.N (.L 0x90e952d8d) (.L 0x408ad1996c))) (.N (.N (.L 0x1009004863a903) (.L 0x180a4002431d2b)) (.L 0x21c65688c9))) (.N (.N (.N (.L 0x2610a63a14b) (.L 0x98e84b46c)) (.N (.L 0x90e84b546) (.L 0x325a742d83))) (.N (.N (.L 0x894b63466) (.L 0x142da74a984)) (.L 0x1e4c59cc34a828)))) (.N (.N (.N (.N (.L 0x90e81256c) (.L 0x1f0d5a4e2010ca)) (.N (.L 0x150cad218e9) (.L 0x1006004e84b46e))) (.N (.N (.L 0x2610a63a12a) (.L 0x80350026424ec)) (.L 0x1006010e953448))) (.N (.N (.N (.L 0x394c852d82) (.L 0x1006010e952d82)) (.N (.L 0x9109531a6) (.L 0x99096b067))) (.N (.N (.L 0x9d0248d6c) (.L 0x4b8a642d83)) (.L 0x110d04298ed))))) (.N (.N (.N (.N (.N (.L 0x18073002442962) (.L 0x198a499a8204eb)) (.N (.L 0x90e848d8d) (.L 0x220456992a))) (.N (.N (.L 0x1008004864a8e3) (.L 0x314e85b043)) (.L 0x488a33216c))) (.N (.N (.N (.L 0x11206952d84) (.L 0x3228a63a12d)) (.N (.L 0x1c0c38c014254d) (.L 0x150c884b586))) (.N (.N (.L 0x18073002442c49) (.L 0x1807304434254b)) (.L 0x21c6c12968)))) (.N (.N (.N (.N (.L 0x21d036094b) (.L 0x1514c84ad83)) (.N (.L 0x111d634258a) (.L 0x1c0c5a8063a122))) (.N (.N (.L 0x1807300284a983) (.L 0x2425a63a964)) (.L 0x10060054b1218d))) (.N (.N (.N (.L 0x394c952d83) (.L 0x1c0c598013a12a)) (.N (.L 0x1007004884b466) (.L 0x321a33ad8a))) (.N (.N (.L 0x180a300e84886b) (.L 0x1006004e258d0c)) (.L 0x21c456994b)))))) (.N (.N (.N (.N (.N (.N (.L 0x1807300281246a) (.L 0x1d0b51c48010cc)) (.N (.L 0x20d6c68946) (.L 0x91226b8a6))) (.N (.N (.L 0x188b4086c500c7) (.L 0x1008004864a8eb)) (.L 0x2206b6892a))) (.N (.N (.N (.L 0x394ca5b062) (.L 0x218e81ad8e)) (.N (.L 0x415a63a96c) (.L 0x329a74ad82))) (.N (.N (.L 0x1807300241296d) (.L 0x1e8d5a0c3500e9)) (.L 0x1e0d5a8c11212c)))) (.N (.N (.N (.N (.L 0x21ca64a96c) (.L 0x1395a642864)) (.N (.L 0x230a742962) (.L 0x1514e84b08d))) (.N (.N (.L 0x1c083982b1912a) (.L 0x1006088ec1a12d)) (.L 0x10060048940d6c))) (.N (.N (.N (.L 0x21d091a96c) (.L 0x1006010e350909)) (.N (.L 0x1e2d4a0c322961) (.L 0x3212d1296c))) (.N (.N (.L 0x1f0d59cc40892a) (.L 0x1c0c418013a54b)) (.L 0x21d035b12a))))) (.N (.N (.N (.N (.N (.L 0x11308531d09) (.L 0x188c3886a580cd)) (.N (.L 0x148ca63a16c) (.L 0x414ca5b1a3))) (.N (.N (.L 0x220453a96c) (.L 0x488ad19d6c)) (.L 0x1a0c30d4009d28))) (.N (.N (.N (.L 0x10060890b62544) (.L 0x21916531d0d)) (.N (.L 0x150cad3a16c) (.L 0x140a11c043256c))) (.N (.N (.L 0x18083044a1a56c) (.L 0x110d0953586)) (.L 0x394ca6086d)))) (.N (.N (.N (.N (.L 0x1c0a4980121d0b) (.L 0x1c0a4982259d0c)) (.N (.L 0x91095346c) (.L 0x1d0c51c48010cb))) (.N (.N (.L 0x190a3116c11d09) (.L 0x1c09310223a1ae)) (.L 0x1808300ea1896c))) (.N (.N (.N (.L 0x1d0b5188c11d09) (.L 0x90c75890c)) (.N (.L 0x4152a5b04d) (.L 0x98e8531a3))) (.N (.N (.L 0x1808388692296c) (.L 0x9d096ad83)) (.L 0x10080192a68d6c)))))))
private def fTab_15 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x803205253a14b) (.L 0x1610ad3254b)) (.N (.L 0x912252da6) (.L 0x1006004e252d8d))) (.N (.N (.L 0x90c71216c) (.L 0x912d1b8a8)) (.L 0x1006004874296c))) (.N (.N (.N (.L 0x90e81296c) (.L 0x1514c742583)) (.N (.L 0x10040aca63a12a) (.L 0x90ca688e9))) (.N (.N (.L 0x221236094b) (.L 0x100d0a8a63a584)) (.L 0x90ed194c8)))) (.N (.N (.N (.N (.L 0x1494c742c64) (.L 0x100900486508eb)) (.N (.L 0x100a004c71212b) (.L 0x90e84b54c))) (.N (.N (.L 0x1c0a3102259d09) (.L 0x1610ad19909)) (.L 0x10060048748d6c))) (.N (.N (.N (.L 0x112c8531d2a) (.L 0x4531d4b63422)) (.N (.L 0x1006088684914b) (.L 0x110ce8711a6))) (.N (.N (.L 0x1f0b41cc40892a) (.L 0x1c0830c013a56c)) (.L 0x2414c74a984))))) (.N (.N (.N (.N (.N (.L 0x414c74b062) (.L 0x1007010c952d82)) (.N (.L 0x180d300243a12c) (.L 0x90e81ad8d))) (.N (.N (.L 0x10070110950d6c) (.L 0x99423ad88)) (.L 0x21a54e3216c))) (.N (.N (.N (.L 0x158ca431d2a) (.L 0x148cad218e8)) (.N (.L 0x1e4a49cc25b008) (.L 0x1008004823a9ae))) (.N (.N (.L 0x1c0c3980142563) (.L 0x90e3694c8)) (.L 0x11308569d2a)))) (.N (.N (.N (.N (.L 0x1006004874092a) (.L 0x91071ad8d)) (.N (.L 0x10060894b1a12c) (.L 0x218e96b84a))) (.N (.N (.L 0x1e0a49cc142d83) (.L 0x1c0b51c043212c)) (.L 0x58ca26990e))) (.N (.N (.N (.L 0x19073116c0a12a) (.L 0x1595c74a983)) (.N (.L 0x1007004884a9a6) (.L 0x98e85306d))) (.N (.N (.L 0x180a300243a56c) (.L 0x1006004874b44a)) (.L 0x90c74a903)))))) (.N (.N (.N (.N (.N (.N (.L 0x91091a96c) (.L 0x1008025a75306b)) (.N (.L 0x1807304434248a) (.L 0x9c4952dac))) (.N (.N (.L 0x98e243069) (.L 0x1594c95308d)) (.L 0x10060106a5892d))) (.N (.N (.N (.L 0x21b0a63a14b) (.L 0x1590ad1b8c7)) (.N (.L 0x18073002442543) (.L 0x1046191095b027))) (.N (.N (.L 0x1053212d08864) (.L 0x2246b634c8)) (.L 0x100d298e84a96c)))) (.N (.N (.N (.N (.L 0x1c8c49843580e8) (.L 0x188830c89504ed)) (.N (.L 0x314e852d82) (.L 0x803580263a54d))) (.N (.N (.L 0x98e852d83) (.L 0x1c0a310223a12d)) (.L 0x1c0d4980121d4b))) (.N (.N (.N (.L 0x230453254b) (.L 0x20d42425a6)) (.N (.L 0x910d1b8a7) (.L 0x180c3802642563))) (.N (.N (.L 0x1809300243a14c) (.L 0x224a64284d)) (.L 0x1006088674112a))))) (.N (.N (.N (.N (.N (.L 0x19093094b010e8) (.L 0x220453a56c)) (.N (.L 0x10070a8835b1a8) (.L 0x180d304433a08a))) (.N (.N (.L 0x111c682254b) (.L 0x8035002849d6c)) (.L 0x1594c74b08d))) (.N (.N (.N (.L 0x10060048a5b048) (.L 0x494c852d83)) (.N (.L 0x1807300284a963) (.L 0x16083b4c150c89))) (.N (.N (.L 0x1c08398224b06a) (.L 0x100d0b08519909)) (.L 0x112909691c6)))) (.N (.N (.N (.N (.L 0x9d021a56c) (.L 0x90c84a96d)) (.N (.L 0x1c0a3980442562) (.L 0x1007010c95344b))) (.N (.N (.L 0x494c74296c) (.L 0x90ea12169)) (.L 0x394c84ad83))) (.N (.N (.N (.L 0x98e810d2a) (.L 0x1134c53a54b)) (.N (.L 0x802180e53256c) (.L 0x1590ad70ce8))) (.N (.N (.L 0x1c0c418074a86b) (.L 0x16348531d09)) (.L 0x180938563229a8)))))))
private def fTab : FTree := (.N (.N (.N (.N fTab_0 fTab_1) (.N fTab_2 fTab_3)) (.N (.N fTab_4 fTab_5) (.N fTab_6 fTab_7))) (.N (.N (.N fTab_8 fTab_9) (.N fTab_10 fTab_11)) (.N (.N fTab_12 fTab_13) (.N fTab_14 fTab_15))))

private def liveSeeds : ℕ → List (List ℕ)
  | 0 => [[0,0,0,1,1,1,1],[0,0,0,1,18,18,18],[0,0,0,5,5,5,5],[0,0,0,5,5,9,9],[0,0,0,5,5,9,20],[0,0,1,1,1,1,1],[0,0,1,1,10,10,10],[0,0,1,1,10,10,18],[0,0,1,1,10,18,20],[0,0,1,1,18,18,18],[0,0,1,2,4,5,5],[0,0,1,2,5,5,5],[0,0,1,2,8,9,10],[0,0,1,2,9,9,10],[0,0,1,2,20,20,20],[0,0,1,4,5,5,5],[0,0,1,4,5,9,9],[0,0,1,4,5,9,20],[0,0,1,4,9,9,10],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,1,5,5,9,20],[0,0,1,5,5,20,20],[0,0,1,5,9,10,10],[0,0,1,5,9,18,18],[0,0,1,5,10,10,20],[0,0,1,5,10,18,20],[0,0,1,5,18,20,20],[0,0,1,5,20,20,20],[0,0,1,10,10,10,18],[0,0,1,10,10,20,20],[0,0,1,18,18,18,18],[0,0,5,5,5,5,5],[0,0,5,5,5,9,9],[0,0,5,5,5,9,20],[0,0,5,5,9,9,10],[0,0,5,5,9,10,10],[0,0,5,5,9,10,18],[0,0,5,5,9,18,18],[0,0,5,9,10,18,20],[0,1,1,1,10,18,20],[0,1,1,2,4,4,5],[0,1,1,2,4,5,5],[0,1,1,2,5,10,10],[0,1,1,2,8,8,10],[0,1,1,2,8,9,10],[0,1,1,2,8,10,10],[0,1,1,2,8,10,18],[0,1,1,2,9,10,18],[0,1,1,2,9,18,20],[0,1,1,2,10,10,18],[0,1,1,2,10,16,20],[0,1,1,2,10,18,20],[0,1,1,2,10,20,20],[0,1,1,2,16,18,18],[0,1,1,4,4,5,5],[0,1,1,4,4,9,20],[0,1,1,4,5,5,5],[0,1,1,4,5,8,9],[0,1,1,4,5,8,20],[0,1,1,4,5,9,9],[0,1,1,4,5,9,20],[0,1,1,4,5,20,20],[0,1,1,4,9,18,18],[0,1,1,4,9,20,20],[0,1,1,4,10,10,20],[0,1,1,4,10,18,20],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,1,5,9,10,10],[0,1,1,5,9,18,18],[0,1,1,5,10,10,10],[0,1,1,5,10,10,20],[0,1,1,5,10,18,18],[0,1,1,5,10,18,20],[0,1,1,5,18,18,20],[0,1,1,5,18,20,20],[0,1,1,10,10,18,20],[0,1,1,10,10,20,20],[0,1,1,10,18,18,20],[0,1,2,4,5,5,5],[0,1,2,4,5,10,18],[0,1,2,4,8,9,9],[0,1,2,4,9,10,20],[0,1,2,5,5,10,10],[0,1,2,5,5,10,18],[0,1,2,5,5,18,18],[0,1,2,5,8,9,9],[0,1,2,5,8,9,10],[0,1,2,5,8,10,20],[0,1,2,5,8,18,20],[0,1,2,5,9,9,9],[0,1,2,5,9,9,10],[0,1,2,5,9,10,10],[0,1,2,5,9,10,20],[0,1,2,5,9,18,20],[0,1,2,5,10,10,20],[0,1,2,5,10,20,20],[0,1,2,5,18,20,20],[0,1,2,8,9,9,10],[0,1,2,8,9,20,20],[0,1,2,9,9,20,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,9],[0,1,4,5,5,9,20],[0,1,4,5,9,9,9],[0,1,4,5,9,9,10],[0,1,4,5,9,9,20],[0,1,4,5,9,10,10],[0,1,4,5,9,10,18],[0,1,4,5,9,18,18],[0,1,4,5,10,10,18],[0,1,4,9,9,18,18],[0,1,4,9,9,18,20],[0,1,4,9,9,20,20],[0,1,4,9,10,10,20],[0,1,4,9,10,18,18],[0,1,4,9,10,18,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,10,10],[0,1,5,5,9,10,18],[0,1,5,5,9,18,18],[0,1,5,5,9,20,20],[0,1,5,5,10,10,10],[0,1,5,5,10,10,18],[0,1,5,5,10,10,20],[0,1,5,5,10,18,18],[0,1,5,5,10,18,20],[0,1,5,5,18,18,18],[0,1,5,5,18,18,20],[0,1,5,5,18,20,20],[0,1,5,9,10,10,10],[0,1,5,9,10,10,20],[0,1,5,9,10,18,18],[0,1,5,9,10,18,20],[0,1,5,9,18,18,18],[0,1,5,10,10,10,20],[0,1,5,10,10,18,18],[0,1,5,10,10,18,20],[0,1,5,10,10,20,20],[0,1,5,10,18,18,20],[0,1,5,10,18,20,20],[0,1,5,18,18,20,20],[0,1,5,18,20,20,20],[0,1,10,10,10,20,20],[0,1,10,10,18,20,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,5,9,10,10],[0,5,5,5,9,10,18],[0,5,5,5,9,18,18],[0,5,5,5,10,10,10],[0,5,5,5,10,10,18],[0,5,5,9,9,10,10],[0,5,5,9,9,10,18],[0,5,5,9,9,18,18],[0,5,5,9,10,10,18],[0,5,5,9,10,18,18],[0,5,5,9,10,18,20],[1,1,1,4,4,5,5],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,2,4,4,5,5],[1,1,2,4,5,10,18],[1,1,2,5,5,18,18],[1,1,2,5,8,9,9],[1,1,2,5,8,9,10],[1,1,2,5,8,10,10],[1,1,2,5,9,16,18],[1,1,2,5,9,18,20],[1,1,2,5,10,16,18],[1,1,2,5,10,18,20],[1,1,2,8,8,9,10],[1,1,2,8,9,10,18],[1,1,2,10,16,18,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,8,9],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,8,9,10],[1,1,4,5,9,9,20],[1,1,4,5,9,10,18],[1,1,4,5,9,20,20],[1,1,4,5,10,18,20],[1,1,5,5,9,10,18],[1,1,5,9,10,18,18],[1,1,5,9,10,18,20],[1,2,4,5,5,10,10],[1,2,4,5,5,10,18],[1,2,4,5,8,9,10],[1,2,4,5,8,9,18],[1,2,4,5,8,10,16],[1,2,4,5,8,10,18],[1,2,4,5,9,9,18],[1,2,4,5,9,10,18],[1,2,4,5,9,10,20],[1,2,4,5,9,18,18],[1,2,4,5,10,10,18],[1,2,5,5,5,18,18],[1,2,5,5,8,9,10],[1,2,5,5,8,10,10],[1,2,5,5,8,18,18],[1,2,5,5,9,9,18],[1,2,5,5,9,10,18],[1,2,5,5,9,18,20],[1,2,5,5,10,10,18],[1,2,5,5,10,18,20],[1,2,5,5,18,18,20],[1,2,5,8,9,9,10],[1,2,5,8,9,10,10],[1,2,5,8,9,10,20],[1,2,5,8,9,18,20],[1,2,5,8,10,10,20],[1,2,5,9,9,18,20],[1,2,5,9,10,18,20],[1,2,5,9,18,20,20],[1,2,8,9,9,20,20],[1,2,8,9,10,20,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,5,9,10,10],[1,4,5,5,9,10,18],[1,4,5,5,9,18,18],[1,4,5,5,10,10,10],[1,4,5,5,10,10,18],[1,4,5,9,9,9,20],[1,4,5,9,9,10,18],[1,4,5,9,9,18,20],[1,4,5,9,9,20,20],[1,4,5,9,10,10,18],[1,4,5,9,10,10,20],[1,4,5,9,10,18,18],[1,4,5,9,10,18,20],[1,5,5,5,9,10,18],[1,5,5,9,9,10,18],[1,5,5,9,9,18,18],[1,5,5,9,10,10,18],[1,5,5,9,10,18,18],[1,5,5,9,10,18,20],[1,5,5,9,18,18,20],[1,5,9,10,10,18,18],[1,5,9,10,10,18,20],[1,5,9,10,18,18,18],[1,5,9,10,18,18,20],[5,5,5,9,10,18,20],[5,5,9,9,10,18,20],[5,5,9,10,10,18,20]]
  | 1 => [[0,0,0,1,1,1,1],[0,0,0,1,18,18,18],[0,0,0,5,5,5,5],[0,0,0,5,5,9,20],[0,0,1,1,1,1,1],[0,0,1,1,10,10,18],[0,0,1,1,10,18,20],[0,0,1,1,18,18,18],[0,0,1,2,4,5,5],[0,0,1,4,5,5,5],[0,0,1,4,5,9,20],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,1,5,5,9,20],[0,0,1,5,5,20,20],[0,0,1,5,9,10,10],[0,0,1,5,9,18,18],[0,0,1,5,10,10,20],[0,0,1,5,10,18,20],[0,0,1,5,18,20,20],[0,0,1,10,10,20,20],[0,0,5,5,5,5,5],[0,0,5,5,5,9,9],[0,0,5,5,5,9,20],[0,0,5,5,9,9,10],[0,0,5,5,9,10,10],[0,0,5,5,9,10,18],[0,0,5,5,9,18,18],[0,0,5,9,10,18,20],[0,1,1,2,8,10,18],[0,1,1,2,10,18,20],[0,1,1,2,10,20,20],[0,1,1,2,16,18,18],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,8,9],[0,1,1,4,5,9,9],[0,1,1,4,5,9,20],[0,1,1,4,5,20,20],[0,1,1,4,10,18,20],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,1,5,18,20,20],[0,1,1,10,10,18,20],[0,1,1,10,10,20,20],[0,1,1,10,18,18,20],[0,1,2,4,5,10,18],[0,1,2,4,9,10,20],[0,1,2,5,5,18,18],[0,1,2,5,8,9,10],[0,1,2,5,8,10,20],[0,1,2,5,8,18,20],[0,1,2,5,9,9,10],[0,1,2,5,9,10,20],[0,1,2,5,9,18,20],[0,1,2,5,10,20,20],[0,1,2,5,18,20,20],[0,1,2,8,9,9,10],[0,1,2,8,9,20,20],[0,1,2,9,9,20,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,9],[0,1,4,5,5,9,20],[0,1,4,5,9,9,9],[0,1,4,5,9,9,10],[0,1,4,5,9,9,20],[0,1,4,5,9,10,10],[0,1,4,5,9,10,18],[0,1,4,5,9,18,18],[0,1,4,5,10,10,18],[0,1,4,9,9,18,20],[0,1,4,9,9,20,20],[0,1,4,9,10,10,20],[0,1,4,9,10,18,18],[0,1,4,9,10,18,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,10,18],[0,1,5,5,9,18,18],[0,1,5,5,9,20,20],[0,1,5,5,10,10,18],[0,1,5,5,10,10,20],[0,1,5,5,10,18,18],[0,1,5,5,18,18,20],[0,1,5,5,18,20,20],[0,1,5,9,10,10,10],[0,1,5,9,10,10,20],[0,1,5,9,10,18,18],[0,1,5,9,10,18,20],[0,1,5,10,10,18,18],[0,1,5,10,10,18,20],[0,1,5,10,10,20,20],[0,1,5,10,18,20,20],[0,1,5,18,18,20,20],[0,1,10,10,18,20,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[0,5,5,9,9,10,18],[0,5,5,9,9,18,18],[0,5,5,9,10,10,18],[0,5,5,9,10,18,18],[0,5,5,9,10,18,20],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,2,5,5,18,18],[1,1,2,5,9,18,20],[1,1,2,5,10,16,18],[1,1,2,8,8,9,10],[1,1,2,10,16,18,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,8,9],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,8,9,10],[1,1,4,5,9,9,20],[1,1,4,5,9,10,18],[1,1,4,5,9,20,20],[1,1,5,5,9,10,18],[1,1,5,9,10,18,18],[1,1,5,9,10,18,20],[1,2,4,5,8,9,10],[1,2,4,5,8,9,18],[1,2,4,5,8,10,16],[1,2,4,5,8,10,18],[1,2,4,5,9,9,18],[1,2,4,5,9,10,18],[1,2,4,5,9,10,20],[1,2,4,5,9,18,18],[1,2,4,5,10,10,18],[1,2,5,5,8,18,18],[1,2,5,5,9,9,18],[1,2,5,5,9,10,18],[1,2,5,5,9,18,20],[1,2,5,5,10,10,18],[1,2,5,5,10,18,20],[1,2,5,5,18,18,20],[1,2,5,8,9,10,10],[1,2,5,8,9,10,20],[1,2,5,8,9,18,20],[1,2,5,9,9,18,20],[1,2,5,9,10,18,20],[1,2,5,9,18,20,20],[1,2,8,9,10,20,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,5,9,18,18],[1,4,5,9,9,9,20],[1,4,5,9,9,18,20],[1,4,5,9,9,20,20],[1,4,5,9,10,10,18],[1,4,5,9,10,10,20],[1,4,5,9,10,18,18],[1,4,5,9,10,18,20],[1,5,5,9,9,10,18],[1,5,5,9,9,18,18],[1,5,5,9,10,10,18],[1,5,5,9,10,18,18],[1,5,5,9,10,18,20],[1,5,5,9,18,18,20],[1,5,9,10,10,18,18],[1,5,9,10,10,18,20],[1,5,9,10,18,18,20],[5,5,9,9,10,18,20],[5,5,9,10,10,18,20]]
  | 2 => [[0,0,0,1,1,1,1],[0,0,0,1,18,18,18],[0,0,0,5,5,5,5],[0,0,0,5,5,9,20],[0,0,1,1,1,1,1],[0,0,1,1,10,10,18],[0,0,1,1,10,18,20],[0,0,1,1,18,18,18],[0,0,1,2,4,5,5],[0,0,1,4,5,5,5],[0,0,1,4,5,9,20],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,1,5,5,9,20],[0,0,1,5,5,20,20],[0,0,1,5,10,10,20],[0,0,1,5,10,18,20],[0,0,1,5,18,20,20],[0,0,1,10,10,20,20],[0,0,5,5,5,5,5],[0,0,5,5,5,9,9],[0,0,5,5,5,9,20],[0,0,5,5,9,9,10],[0,0,5,5,9,10,10],[0,0,5,5,9,10,18],[0,0,5,5,9,18,18],[0,0,5,9,10,18,20],[0,1,1,2,8,10,18],[0,1,1,2,10,18,20],[0,1,1,2,10,20,20],[0,1,1,2,16,18,18],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,8,9],[0,1,1,4,5,9,9],[0,1,1,4,5,9,20],[0,1,1,4,5,20,20],[0,1,1,4,10,18,20],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,1,5,18,20,20],[0,1,1,10,10,18,20],[0,1,1,10,10,20,20],[0,1,1,10,18,18,20],[0,1,2,4,9,10,20],[0,1,2,5,5,18,18],[0,1,2,5,8,9,10],[0,1,2,5,8,10,20],[0,1,2,5,8,18,20],[0,1,2,5,9,9,10],[0,1,2,5,9,10,20],[0,1,2,5,9,18,20],[0,1,2,5,10,20,20],[0,1,2,5,18,20,20],[0,1,2,8,9,9,10],[0,1,2,8,9,20,20],[0,1,2,9,9,20,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,9],[0,1,4,5,5,9,20],[0,1,4,5,9,9,9],[0,1,4,5,9,9,10],[0,1,4,5,9,9,20],[0,1,4,5,9,10,10],[0,1,4,5,9,10,18],[0,1,4,5,9,18,18],[0,1,4,5,10,10,18],[0,1,4,9,9,18,20],[0,1,4,9,10,10,20],[0,1,4,9,10,18,18],[0,1,4,9,10,18,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,10,18],[0,1,5,5,9,18,18],[0,1,5,5,9,20,20],[0,1,5,5,10,10,18],[0,1,5,5,10,10,20],[0,1,5,5,10,18,18],[0,1,5,5,18,18,20],[0,1,5,5,18,20,20],[0,1,5,9,10,10,10],[0,1,5,9,10,10,20],[0,1,5,9,10,18,18],[0,1,5,9,10,18,20],[0,1,5,10,10,18,18],[0,1,5,10,10,18,20],[0,1,5,10,10,20,20],[0,1,5,10,18,20,20],[0,1,5,18,18,20,20],[0,1,10,10,18,20,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[0,5,5,9,9,10,18],[0,5,5,9,9,18,18],[0,5,5,9,10,10,18],[0,5,5,9,10,18,18],[0,5,5,9,10,18,20],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,2,5,5,18,18],[1,1,2,5,9,18,20],[1,1,2,5,10,16,18],[1,1,2,8,8,9,10],[1,1,2,10,16,18,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,8,9],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,8,9,10],[1,1,4,5,9,9,20],[1,1,4,5,9,10,18],[1,1,4,5,9,20,20],[1,1,5,5,9,10,18],[1,1,5,9,10,18,18],[1,1,5,9,10,18,20],[1,2,4,5,8,9,10],[1,2,4,5,8,9,18],[1,2,4,5,8,10,16],[1,2,4,5,8,10,18],[1,2,4,5,9,9,18],[1,2,4,5,9,10,18],[1,2,4,5,9,10,20],[1,2,4,5,9,18,18],[1,2,4,5,10,10,18],[1,2,5,5,8,18,18],[1,2,5,5,9,9,18],[1,2,5,5,9,10,18],[1,2,5,5,9,18,20],[1,2,5,5,10,10,18],[1,2,5,5,10,18,20],[1,2,5,5,18,18,20],[1,2,5,8,9,10,10],[1,2,5,8,9,10,20],[1,2,5,8,9,18,20],[1,2,5,9,9,18,20],[1,2,5,9,10,18,20],[1,2,5,9,18,20,20],[1,2,8,9,10,20,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,18,20],[1,4,5,9,9,20,20],[1,4,5,9,10,10,18],[1,4,5,9,10,10,20],[1,4,5,9,10,18,18],[1,4,5,9,10,18,20],[1,5,5,9,9,10,18],[1,5,5,9,9,18,18],[1,5,5,9,10,10,18],[1,5,5,9,10,18,18],[1,5,5,9,10,18,20],[1,5,5,9,18,18,20],[1,5,9,10,10,18,20],[1,5,9,10,18,18,20],[5,5,9,9,10,18,20],[5,5,9,10,10,18,20]]
  | 3 => [[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,1,18,18,18],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,1,5,5,9,20],[0,0,1,5,5,20,20],[0,0,1,5,10,18,20],[0,0,1,10,10,20,20],[0,0,5,5,5,5,5],[0,0,5,5,5,9,9],[0,0,5,5,5,9,20],[0,0,5,5,9,9,10],[0,0,5,5,9,10,10],[0,0,5,5,9,10,18],[0,0,5,5,9,18,18],[0,0,5,9,10,18,20],[0,1,1,2,10,18,20],[0,1,1,2,16,18,18],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,9,9],[0,1,1,4,5,20,20],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,1,10,10,18,20],[0,1,1,10,10,20,20],[0,1,1,10,18,18,20],[0,1,2,4,9,10,20],[0,1,2,5,5,18,18],[0,1,2,5,8,10,20],[0,1,2,5,8,18,20],[0,1,2,5,9,18,20],[0,1,2,5,10,20,20],[0,1,2,5,18,20,20],[0,1,2,8,9,9,10],[0,1,2,8,9,20,20],[0,1,2,9,9,20,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,9],[0,1,4,5,5,9,20],[0,1,4,5,9,9,9],[0,1,4,5,9,9,10],[0,1,4,5,9,9,20],[0,1,4,5,9,10,18],[0,1,4,5,9,18,18],[0,1,4,5,10,10,18],[0,1,4,9,9,18,20],[0,1,4,9,10,18,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,10,18],[0,1,5,5,9,20,20],[0,1,5,5,10,10,18],[0,1,5,5,10,18,18],[0,1,5,5,18,20,20],[0,1,5,9,10,10,20],[0,1,5,9,10,18,18],[0,1,5,9,10,18,20],[0,1,5,10,10,18,18],[0,1,5,10,10,18,20],[0,1,5,10,10,20,20],[0,1,10,10,18,20,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[0,5,5,9,9,10,18],[0,5,5,9,9,18,18],[0,5,5,9,10,10,18],[0,5,5,9,10,18,18],[0,5,5,9,10,18,20],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,2,5,5,18,18],[1,1,2,5,9,18,20],[1,1,2,8,8,9,10],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,8,9],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,8,9,10],[1,1,4,5,9,9,20],[1,1,4,5,9,10,18],[1,1,4,5,9,20,20],[1,1,5,5,9,10,18],[1,1,5,9,10,18,18],[1,1,5,9,10,18,20],[1,2,4,5,8,9,10],[1,2,4,5,8,9,18],[1,2,4,5,8,10,16],[1,2,4,5,8,10,18],[1,2,4,5,9,9,18],[1,2,4,5,9,10,18],[1,2,4,5,9,10,20],[1,2,4,5,9,18,18],[1,2,5,5,8,18,18],[1,2,5,5,9,9,18],[1,2,5,5,9,10,18],[1,2,5,5,10,10,18],[1,2,5,5,10,18,20],[1,2,5,8,9,10,10],[1,2,5,8,9,10,20],[1,2,5,8,9,18,20],[1,2,5,9,9,18,20],[1,2,5,9,10,18,20],[1,2,5,9,18,20,20],[1,2,8,9,10,20,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,18,20],[1,4,5,9,9,20,20],[1,4,5,9,10,10,20],[1,4,5,9,10,18,18],[1,4,5,9,10,18,20],[1,5,5,9,9,10,18],[1,5,5,9,9,18,18],[1,5,5,9,10,10,18],[1,5,5,9,10,18,18],[1,5,5,9,10,18,20],[1,5,5,9,18,18,20],[1,5,9,10,10,18,20],[1,5,9,10,18,18,20],[5,5,9,9,10,18,20],[5,5,9,10,10,18,20]]
  | 4 => [[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,1,18,18,18],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,1,5,5,20,20],[0,0,1,10,10,20,20],[0,0,5,5,5,5,5],[0,0,5,5,5,9,9],[0,0,5,5,5,9,20],[0,0,5,5,9,9,10],[0,0,5,5,9,10,10],[0,0,5,5,9,10,18],[0,0,5,5,9,18,18],[0,0,5,9,10,18,20],[0,1,1,2,10,18,20],[0,1,1,2,16,18,18],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,9,9],[0,1,1,4,5,20,20],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,1,10,10,18,20],[0,1,1,10,10,20,20],[0,1,1,10,18,18,20],[0,1,2,4,9,10,20],[0,1,2,5,5,18,18],[0,1,2,5,8,10,20],[0,1,2,5,8,18,20],[0,1,2,5,9,18,20],[0,1,2,5,10,20,20],[0,1,2,5,18,20,20],[0,1,2,8,9,9,10],[0,1,2,8,9,20,20],[0,1,2,9,9,20,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,9],[0,1,4,5,5,9,20],[0,1,4,5,9,9,9],[0,1,4,5,9,9,10],[0,1,4,5,9,9,20],[0,1,4,5,9,10,18],[0,1,4,5,9,18,18],[0,1,4,5,10,10,18],[0,1,4,9,9,18,20],[0,1,4,9,10,18,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,10,18],[0,1,5,5,9,20,20],[0,1,5,5,10,10,18],[0,1,5,5,18,20,20],[0,1,5,9,10,10,20],[0,1,5,9,10,18,18],[0,1,5,9,10,18,20],[0,1,5,10,10,18,18],[0,1,5,10,10,18,20],[0,1,5,10,10,20,20],[0,1,10,10,18,20,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[0,5,5,9,9,10,18],[0,5,5,9,9,18,18],[0,5,5,9,10,10,18],[0,5,5,9,10,18,18],[0,5,5,9,10,18,20],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,2,5,5,18,18],[1,1,2,5,9,18,20],[1,1,2,8,8,9,10],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,8,9],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,8,9,10],[1,1,4,5,9,9,20],[1,1,4,5,9,20,20],[1,1,5,5,9,10,18],[1,1,5,9,10,18,18],[1,1,5,9,10,18,20],[1,2,4,5,8,9,10],[1,2,4,5,8,9,18],[1,2,4,5,8,10,16],[1,2,4,5,8,10,18],[1,2,4,5,9,9,18],[1,2,4,5,9,10,18],[1,2,4,5,9,10,20],[1,2,4,5,9,18,18],[1,2,5,5,8,18,18],[1,2,5,5,9,9,18],[1,2,5,5,9,10,18],[1,2,5,5,10,10,18],[1,2,5,5,10,18,20],[1,2,5,8,9,10,10],[1,2,5,8,9,10,20],[1,2,5,8,9,18,20],[1,2,5,9,9,18,20],[1,2,5,9,10,18,20],[1,2,5,9,18,20,20],[1,2,8,9,10,20,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,18,20],[1,4,5,9,9,20,20],[1,4,5,9,10,10,20],[1,4,5,9,10,18,18],[1,4,5,9,10,18,20],[1,5,5,9,9,10,18],[1,5,5,9,9,18,18],[1,5,5,9,10,10,18],[1,5,5,9,10,18,18],[1,5,5,9,10,18,20],[1,5,5,9,18,18,20],[1,5,9,10,10,18,20],[1,5,9,10,18,18,20],[5,5,9,9,10,18,20],[5,5,9,10,10,18,20]]
  | 5 => [[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,5,5,5,5,5],[0,0,5,5,5,9,20],[0,0,5,5,9,10,18],[0,0,5,9,10,18,20],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,9,9],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,1,10,10,20,20],[0,1,2,4,9,10,20],[0,1,2,5,8,18,20],[0,1,2,5,10,20,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,9],[0,1,4,5,5,9,20],[0,1,4,5,9,9,9],[0,1,4,5,9,10,18],[0,1,4,5,9,18,18],[0,1,4,9,10,18,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,10,18],[0,1,5,5,9,20,20],[0,1,5,9,10,18,18],[0,1,5,9,10,18,20],[0,1,5,10,10,18,20],[0,1,5,10,10,20,20],[0,1,10,10,18,20,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[0,5,5,9,9,18,18],[0,5,5,9,10,18,18],[0,5,5,9,10,18,20],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,2,5,9,18,20],[1,1,2,8,8,9,10],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,8,9],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,8,9,10],[1,1,4,5,9,9,20],[1,1,4,5,9,20,20],[1,1,5,9,10,18,18],[1,1,5,9,10,18,20],[1,2,4,5,8,9,10],[1,2,4,5,9,10,18],[1,2,4,5,9,10,20],[1,2,4,5,9,18,18],[1,2,5,5,8,18,18],[1,2,5,5,9,9,18],[1,2,5,5,9,10,18],[1,2,5,5,10,18,20],[1,2,5,8,9,18,20],[1,2,5,9,10,18,20],[1,2,8,9,10,20,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,20,20],[1,4,5,9,10,10,20],[1,4,5,9,10,18,18],[1,4,5,9,10,18,20],[1,5,5,9,9,18,18],[1,5,5,9,10,18,18],[1,5,9,10,10,18,20],[1,5,9,10,18,18,20],[5,5,9,10,10,18,20]]
  | 6 => [[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,5,5,5,5,5],[0,0,5,5,5,9,20],[0,0,5,9,10,18,20],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,9,9],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,2,4,9,10,20],[0,1,2,5,10,20,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,9],[0,1,4,5,5,9,20],[0,1,4,5,9,10,18],[0,1,4,5,9,18,18],[0,1,4,9,10,18,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,10,18],[0,1,5,5,9,20,20],[0,1,5,9,10,18,18],[0,1,5,9,10,18,20],[0,1,5,10,10,18,20],[0,1,5,10,10,20,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[0,5,5,9,9,18,18],[0,5,5,9,10,18,18],[0,5,5,9,10,18,20],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,8,9],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,9,9,20],[1,1,4,5,9,20,20],[1,1,5,9,10,18,18],[1,2,4,5,8,9,10],[1,2,4,5,9,10,18],[1,2,5,8,9,18,20],[1,2,5,9,10,18,20],[1,2,8,9,10,20,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,20,20],[1,4,5,9,10,18,18],[1,4,5,9,10,18,20],[1,5,5,9,9,18,18],[1,5,5,9,10,18,18],[1,5,9,10,10,18,20],[1,5,9,10,18,18,20],[5,5,9,10,10,18,20]]
  | _ => [[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,5,5,5,5,5],[0,0,5,5,5,9,20],[0,0,5,9,10,18,20],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,9,9],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,20,20],[0,1,5,9,10,18,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[0,5,5,9,10,18,18],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,9,9,20],[1,1,4,5,9,20,20],[1,2,5,9,10,18,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,20,20],[1,5,9,10,18,18,20],[5,5,9,10,10,18,20]]

private def initSingCert : InitCert := .B [.B [.B [.B [.T 0x1308a33a12a,.B [.B [.S,.T 0x430ca23a12c,.T 0x1218653a12c,.T 0x1218453a12c,.T 0x1308a33a12c],.T 0x430ca23a12b,.T 0x1218653a12b,.T 0x1218453a12b,.T 0x1308a33a12b],.T 0x430ca23a12a,.T 0x1218653a12a,.T 0x1218453a12a,.T 0x1308a33a12a],.B [.B [.B [.S,.T 0x2260ca431d09,.T 0x221b08531d09,.T 0x221918531d09,.T 0x221918531d09],.T 0x2258ca431d09,.T 0x221ac8531d09,.T 0x221916531d09,.T 0x221916531d09],.T 0x2250ca431d09,.T 0x221a88531d09,.T 0x221914531d09,.T 0x221914531d09],.B [.T 0x430ca23a12a,.B [.T 0x1218653a14b,.T 0x4314e84a962,.T 0x629d0952c43],.B [.T 0x1218453a14b,.T 0x629d0952c62],.B [.T 0x1308a33a14b]],.B [.T 0x1218653a12a,.B [.T 0x1218453a14b,.T 0x1314e84a963],.B [.T 0x1308a33a14b]],.B [.T 0x1218453a12a,.B [.T 0x1308a33a14b]],.B [.T 0x1308a33a12a]],.B [.B [.B [.B [.T 0x13212a5b043,.T 0x2260ca431d09,.T 0x221b08531d09,.T 0x221918531d09,.T 0x221918531d09],.T 0x2258ca431d09,.T 0x221ac8531d09,.T 0x221916531d09,.T 0x221916531d09],.T 0x2250ca431d09,.T 0x221a88531d09,.T 0x221914531d09,.T 0x221914531d09],.B [.B [.T 0x430ca23a54b,.T 0x43590a63a12a,.T 0x4322ca63a12a,.T 0x4322ca63a12a],.B [.B [.T 0x1218653a96c,.T 0x29298e853064,.T 0x29298e853083],.T 0x29298e852c64,.T 0x29298e852c83],.B [.B [.T 0x1218453a96c,.T 0x22494c742984],.T 0x22494c742964],.B [.T 0x2248ca63a14b]],.B [.B [.T 0x1218653a54b,.B [.T 0x1218a74a96c,.T 0x22494c742d84],.B [.T 0x221a4a63a16c]],.B [.B [.T 0x1218453a96c,.T 0x22494c742984],.T 0x22494c742964],.B [.T 0x221a4a63a14b]],.B [.B [.T 0x1218453a54b,.B [.T 0x221a4a63a16c]],.B [.T 0x221a4a63a14b]],.B [.B [.T 0x1308a33a54b]]],.B [.B [.T 0x430ca23a12a,.B [.T 0x430ca74254b,.T 0x4314e84a962,.T 0x629d0952c43],.B [.B [.T 0x1218453a96c,.T 0x629d0953062],.T 0x629d0952c62],.B [.B [.T 0x1308a33a96c]]],.B [.B [.T 0x1218653a54b,.T 0x28298e952c64,.T 0x28298e952c83],.B [.T 0x4314e84a962,.B [.T 0x629d095b043]],.B [.T 0x629d0952c43]],.B [.B [.T 0x1218453a54b,.T 0x22414c74a964],.B [.T 0x629d0952c62]],.B [.B [.T 0x1308a33a54b]]],.B [.B [.T 0x1218653a12a,.B [.T 0x1218a74254b,.T 0x1314e84a963],.B [.B [.T 0x1308a33a96c]]],.B [.B [.T 0x1218453a54b,.T 0x22414c74a964],.B [.T 0x1314e84a963]],.B [.B [.T 0x1308a33a54b]]],.B [.B [.T 0x1218453a12a,.B [.T 0x1308a74254b]],.B [.B [.T 0x1308a33a54b]]],.B [.B [.T 0x1308a33a12a]]],.B [.B [.B [.B [.T 0x131d0952c43,.T 0x2258ca431d09,.T 0x221ac8531d09,.T 0x221916531d09,.T 0x221916531d09],.T 0x2250ca431d09,.T 0x221a88531d09,.T 0x221914531d09,.T 0x221914531d09],.B [.B [.T 0x131d024a963,.T 0x131d024a86b,.T 0x131d024a86b,.T 0x1218e81254b],.B [.T 0x131d0248d4b,.T 0x131d0248d4b,.T 0x1218e81256a],.B [.T 0x131d0248d4b,.T 0x1218e848d6a],.B [.T 0x1218e81254b]],.B [.B [.T 0x131d021a54b,.T 0x131d021a54b,.T 0x1218e812d2a],.B [.T 0x131d021a54b,.T 0x431d0358949],.B [.T 0x1218e812969]],.B [.B [.T 0x131d021a54b,.T 0x1218e81ad2a],.B [.T 0x1218e81a969]],.B [.B [.T 0x1218e81254b]]],.B [.B [.B [.T 0x430ca24254b,.T 0x131c484a86b,.T 0x131c484a86b,.T 0x1218e24254b],.B [.T 0x131c4848d4b,.T 0x131c4848d4b,.T 0x1218e24256a],.B [.T 0x131c4848d4b,.T 0x1218e848d6a],.B [.T 0x1218e24254b]],.B [.B [.T 0x131c481a54b,.T 0x131c481a54b,.T 0x1218e242d2a],.B [.T 0x131c481a54b,.B [.T 0x1218e242d89]],.B [.T 0x1218e242969]],.B [.B [.T 0x131c481a54b,.T 0x1218e81ad2a],.B [.T 0x1218e81a969]],.B [.B [.T 0x1218e24254b]]],.B [.B [.B [.T 0x1218654254b,.T 0x131c434254b,.T 0x1218e25a12a],.B [.T 0x131c434254b,.T 0x431c6b12909],.B [.T 0x1218e252d09]],.B [.B [.T 0x131c434254b,.T 0x431c6b12548],.B [.T 0x431c6a58928]],.B [.B [.T 0x1218e24a968]]],.B [.B [.B [.T 0x1218454254b,.T 0x1218e35a12a],.B [.T 0x1218e352d09]],.B [.B [.T 0x1218e34a968]]],.B [.B [.B [.T 0x1308a34254b]]]],.B [.B [.B [.T 0x430ca23a12a,.B [.T 0x1308e848d4b,.T 0x1308e848d4b,.T 0x1218474256a],.B [.T 0x1308e848d4b,.T 0x1218e848d6a],.B [.T 0x1218474254b]],.B [.B [.T 0x1308e81a54b,.T 0x1308e81a54b,.T 0x12184742d2a],.B [.T 0x1308e81a54b,.B [.T 0x12184742d89]],.B [.T 0x12184742969]],.B [.B [.T 0x1308e81a54b,.T 0x1218e81ad2a],.B [.T 0x1218e81a969]],.B [.B [.T 0x1218474254b]]],.B [.B [.B [.T 0x1218654254b,.T 0x1308e34254b,.T 0x1218475a12a],.B [.T 0x1308e34254b,.B [.T 0x1218475b109]],.B [.T 0x12184752d09]],.B [.B [.T 0x1308e34254b,.B [.T 0x1218e35b12a]],.B [.B [.T 0x12184752d88]]],.B [.B [.T 0x1218474a968]]],.B [.B [.B [.T 0x1218454254b,.T 0x1218e35a12a],.B [.T 0x1218e352d09]],.B [.B [.T 0x1218e34a968]]],.B [.B [.B [.T 0x1308a34254b]]]],.B [.B [.B [.T 0x1218653a12a,.B [.T 0x1308674254b,.T 0x430d6251d09],.B [.T 0x12184a59d09]],.B [.B [.T 0x1308674254b,.T 0x430d624a8e8],.B [.T 0x430d4b124e8]],.B [.B [.T 0x12184952ce8]]],.B [.B [.B [.T 0x1218454254b,.T 0x430d6242547],.B [.T 0x430d4b12127]],.B [.B [.T 0x430d2a58907]]],.B [.B [.B [.T 0x1308a34254b]]]],.B [.B [.B [.T 0x1218453a12a,.B [.T 0x12186a59d09]],.B [.B [.T 0x12186952ce8]]],.B [.B [.B [.T 0x1308a34254b]]]],.B [.B [.B [.T 0x1308a33a12a]]]]
set_option maxHeartbeats 16000000 in
private theorem initSing_ok : verifyInit (liveSeeds 0) 6 (extend baseRows 6 33) 7 [1] singMasks initSingCert = true := by decide +kernel

private def initPairCert0 : InitCert := .B [.B [.B [.T 0x1218653a12a,.T 0x22198853a12a,.B [.T 0x6114674254b,.T 0x1218653a12b,.B [.S,.T 0x1209453a12c,.T 0x2a298e84b064,.T 0x4189853a12a,.T 0x1128653a12c,.T 0x41b0453a12a,.T 0x2a298e84b083],.T 0x1209453a12b,.T 0x2a298e84ac64,.T 0x4189653a12a,.T 0x1128653a12b,.T 0x41ac453a12a,.T 0x2a298e84ac83],.T 0x1218653a12a,.B [.B [.S,.T 0x64614c74254b,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x64614c74254b,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.T 0x1218a74256c,.T 0x1230453a12b,.T 0x2c194863a12a,.T 0x110d653a12c,.T 0x2c214663a12a,.T 0x1314e84ad83],.B [.S,.T 0x2c194863a12a,.T 0x22314e84ad84,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x6114674256c,.T 0x2c214663a12a,.T 0x110d853a12b],.T 0x2b214663a12a,.B [.S]],.B [.T 0x1218a74254b,.T 0x122c453a12a,.T 0x1209653a12a,.T 0x110d453a12b,.B [.T 0x6114674256c,.T 0x1314e84a983],.T 0x1314e84a963],.B [.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.T 0x4308a74256c,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.T 0x6114674256c,.T 0x2b298e84a983],.B [.T 0x150ca74256c]],.B [.T 0x4308a74254b,.B [.T 0x6114674256c,.T 0x1130653a12b,.T 0x110d853a12b],.B [.T 0x6114674256c,.T 0x629d0952d83],.B [.T 0x150ca74256c]],.B [.T 0x6114674254b,.T 0x112c653a12a,.T 0x110d653a12a],.B [.T 0x6114674254b,.B [.S]],.B [.B [.T 0x1314e84a96c]]],.B [.T 0x22198853a12a,.B [.T 0x448ca23a14b,.B [.T 0x1218653a16c,.S,.T 0x2a298e84b064,.T 0x2a298e84b064,.T 0x2c194863a12b,.T 0x2a298e84b083,.T 0x2c214663a12b,.T 0x2a298e84b083],.B [.S,.T 0x2a298e84b064,.T 0x2a298e84b064,.T 0x2c194863a12b,.T 0x2a298e84b083,.T 0x2c214663a12b,.T 0x2a298e84b083],.T 0x2a298e84ac64,.T 0x2a298e84ac64,.B [.T 0x4308a74296c,.T 0x2a298e84b083,.T 0x929d0a5b062,.T 0x2a298e84b083],.T 0x2a298e84ac83,.B [.T 0x6114674296c,.T 0x2a298e84b083],.T 0x2a298e84ac83],.B [.T 0x1218653a14b,.B [.S,.T 0x64614c74254b,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x64614c74254b,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.T 0x1224453a16c,.S,.T 0x2c194863a12a,.T 0x22314e84ad84,.T 0x2c214663a12a,.T 0x1314e852d83],.B [.S,.T 0x2c194863a12a,.T 0x22314e84ad84,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x1488a33a16c,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.S]],.B [.B [.S,.T 0x64614c74254b,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x64614c74254b,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.T 0x1224453a16c,.S,.T 0x2c194863a12a,.T 0x22314e84ad84,.T 0x2c214663a12a,.S],.B [.S,.T 0x2c194863a12a,.T 0x22314e84ad84,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x1488a33a16c,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.S]],.B [.T 0x1224453a14b,.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.T 0x4308a74296c,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.T 0x929d0a5b062,.T 0x2b298e84a983],.B [.T 0x1314e852d83]],.B [.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.T 0x2b298e84a983],.B [.S]],.B [.B [.T 0x4308a74296c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x1488a33a16c,.T 0x929d0a5b062,.T 0x2a194c74256c],.B [.T 0x929d0a5b062,.S],.B [.T 0x2a194c74256c]],.B [.T 0x1488a33a14b,.B [.T 0x6114674296c,.T 0x929d0a5b043],.B [.S]],.B [.B [.T 0x6114674296c,.T 0x929d0a5b043],.B [.S]],.B [.B [.S]]],.B [.B [.T 0x6114674254b,.T 0x4189653a12a,.B [.S,.T 0x4189853a12a,.T 0x29298e85b064,.T 0x4189853a12a,.T 0x41b0453a12a,.T 0x41b0453a12a,.T 0x29298e85b083],.T 0x4189653a12a,.B [.S,.T 0x4189853a12a,.T 0x41b0453a12a,.T 0x41b0453a12a,.S],.T 0x4189653a12a,.T 0x41ac453a12a,.T 0x41ac453a12a,.B [.S]],.B [.T 0x1218653a14b,.B [.S,.T 0x29298e853064,.T 0x29298e853064,.T 0x2c194863a14b,.T 0x29298e853083,.T 0x2c214663a14b,.T 0x29298e853083],.T 0x29298e852c64,.T 0x29298e852c64,.B [.T 0x4308a74256c,.T 0x29298e853083,.T 0x4614e84a962,.T 0x29298e853083],.T 0x29298e852c83,.B [.T 0x6114674256c,.T 0x29298e853083],.T 0x29298e852c83],.B [.B [.S,.T 0x29298e853064,.T 0x29298e853064,.T 0x2c194863a14b,.T 0x29298e853083,.T 0x2c214663a14b,.T 0x29298e853083],.T 0x29298e852c64,.T 0x29298e852c64,.B [.T 0x4308a74256c,.T 0x29298e853083,.S,.T 0x29298e853083],.T 0x29298e852c83,.B [.T 0x6114674256c,.T 0x29298e853083],.T 0x29298e852c83],.B [.T 0x1209253a14b,.B [.S,.T 0x4308a74254c,.T 0x22314e852d84,.T 0x4629d0952d84,.T 0x29298e852d84],.T 0x4308a74254b,.B [.T 0x1124653a16c,.T 0x6114674256c,.T 0x1314e852d83],.B [.T 0x6114674256c,.T 0x629d0952d83],.B [.T 0x1314e852d83]],.B [.B [.S,.S,.T 0x22314e852d84,.T 0x4629d0952d84,.T 0x29298e852d84],.B [.T 0x4308a74256c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x1124653a16c,.T 0x6114674256c,.T 0x29298e852d83],.B [.T 0x6114674256c,.S],.B [.T 0x29298e852d83]],.B [.T 0x4308a74254b,.B [.T 0x1124653a16c,.T 0x6114674256c,.T 0x629d0952d83],.B [.T 0x6114674256c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.T 0x1124653a14b,.T 0x6114674254b,.B [.S]],.B [.T 0x6114674254b,.B [.S]],.B [.B [.S]]],.B [.T 0x1218653a12a,.B [.B [.S,.T 0x64614c74254b,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x64614c74254b,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.T 0x1209253a16c,.S,.T 0x2c194863a12a,.T 0x1314e84ad83,.T 0x2c214663a12a,.T 0x1314e84ad83],.B [.S,.T 0x2c194863a12a,.S,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x110d253a16c,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.S]],.B [.T 0x1209253a14b,.B [.S,.T 0x4594e84a982,.T 0x1314e84a983,.T 0x2c214c74254b,.T 0x1314e84a983],.B [.T 0x4308a74296c,.T 0x1314e84a983,.T 0x4614e84a962,.T 0x1314e84a983],.T 0x1314e84a963,.B [.T 0x629d0952d83,.T 0x1314e84a983],.T 0x1314e84a963],.B [.B [.S,.S,.T 0x22314e852d84,.T 0x2c214c74254b,.S],.B [.T 0x4514e84ad82,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x110d253a16c,.T 0x2c298e84a963,.T 0x150ca74256c],.B [.S,.T 0x2b298e84a983],.B [.T 0x150ca74256c]],.B [.B [.T 0x4308a74296c,.T 0x4614e84a962,.T 0x4614e84a962,.S],.B [.T 0x110d253a16c,.T 0x629d0952d83,.T 0x150ca74256c],.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x150ca74256c]],.B [.T 0x110d253a14b,.B [.T 0x6114674296c,.S],.B [.T 0x1314e84a96c]],.B [.B [.T 0x6114674296c,.S],.B [.S]],.B [.B [.T 0x1314e84a96c]]],.B [.B [.B [.S,.T 0x64614c74254b,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x64614c74254b,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.S,.S,.T 0x2c194863a12a,.S,.T 0x2c214663a12a,.S],.B [.S,.T 0x2c194863a12a,.S,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.S,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.S]],.B [.B [.T 0x1218a74296c,.T 0x1230453a14b,.T 0x1209853a14b,.T 0x1209853a14b,.T 0x2c214c74254b,.S],.B [.S,.S,.T 0x22314e852d84,.T 0x2c214c74254b,.S],.B [.T 0x4308a74296c,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x110d453a16c,.T 0x2c298e84a963,.T 0x1314e852d83],.B [.S,.T 0x2b298e84a983],.B [.T 0x1314e852d83]],.B [.B [.S,.S,.T 0x22314e852d84,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.S,.T 0x2c298e84a963,.S],.B [.S,.T 0x2b298e84a983],.B [.S]],.B [.B [.T 0x4308a74296c,.S,.S,.S],.B [.T 0x2a194c74256c,.S,.T 0x2a194c74256c],.B [.S,.S],.B [.T 0x2a194c74256c]],.B [.B [.T 0x6114674296c,.T 0x1130653a14b,.T 0x110d853a14b],.B [.T 0x6114674296c,.S],.B [.S]],.B [.B [.T 0x6114674296c,.S],.B [.S]],.B [.B [.S]]],.B [.B [.T 0x1218a74254b,.T 0x122c453a12a,.T 0x1209653a12a,.T 0x1209653a12a,.B [.T 0x6114e84a96c,.S],.B [.T 0x1314e84ad83]],.B [.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.T 0x4308a74256c,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.S],.B [.T 0x1314e84ad83]],.B [.T 0x4308a74254b,.B [.T 0x110d253a16c,.T 0x6114e84a96c,.T 0x1314e84ad83],.B [.T 0x6114e84a96c,.S],.B [.T 0x1314e84ad83]],.B [.T 0x110d253a14b,.B [.T 0x6114674296c,.T 0x1314e84a983],.T 0x1314e84a963],.B [.B [.T 0x6114674296c,.T 0x629d0952d83],.B [.T 0x1314e84ad83]],.B [.T 0x1314e84a963]],.B [.B [.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.S],.B [.S]],.B [.B [.T 0x4308a74296c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x6114674296c,.T 0x1130653a14b,.T 0x110d853a14b],.B [.T 0x6114674296c,.T 0x2b298e84a983],.B [.T 0x148ca74296c]],.B [.B [.T 0x6114674296c,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x148ca74296c]]],.B [.B [.T 0x4308a74254b,.B [.T 0x6114e84a96c,.T 0x6114e84a96c,.S],.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x6114674296c,.T 0x1130653a14b,.T 0x110d853a14b],.B [.T 0x6114674296c,.T 0x629d0952d83],.B [.T 0x148ca74296c]],.B [.B [.T 0x6114674296c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x148ca74296c]]],.B [.B [.T 0x6114674254b,.T 0x112c653a12a,.T 0x110d653a12a],.B [.T 0x6114674254b,.B [.S]],.B [.B [.T 0x1314e84a96c]]],.B [.B [.T 0x6114674254b,.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x1314e84a96c]]]],.B [.B [.T 0x22198853a12a,.B [.T 0x43310a74254b,.B [.S,.S,.T 0x2a298e84b064,.T 0x2a298e84b064,.T 0x2c194863a12b,.T 0x2a298e84b083,.T 0x2c214663a12b,.T 0x2a298e84b083],.B [.T 0x1219095b143,.T 0x2a298e84b064,.T 0x2a298e84b064,.T 0x2c194863a12b,.T 0x2a298e84b083,.T 0x2c214663a12b,.T 0x2a298e84b083],.T 0x2a298e84ac64,.T 0x2a298e84ac64,.B [.S,.T 0x2a298e84b083,.T 0x4629d0952d84,.T 0x2a298e84b083],.T 0x2a298e84ac83,.B [.T 0x43314e84a96c,.T 0x2a298e84b083],.T 0x2a298e84ac83],.B [.B [.T 0x1218653a96c,.S,.T 0x64614c74254b,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x64614c74254b,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.S,.T 0x64614c74254b,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x64614c74254b,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.S,.S,.T 0x2c194863a12a,.T 0x22314e84ad84,.T 0x2c214663a12a,.S],.B [.S,.T 0x2c194863a12a,.T 0x22314e84ad84,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x22198a74256c,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.S]],.B [.B [.T 0x12190952d83,.T 0x12190952c6c,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x12190952c6c,.T 0x2c214663a12a,.T 0x12190952c6c],.B [.T 0x12190950d6c,.S,.T 0x2c194863a12a,.T 0x22314e84ad84,.T 0x2c214663a12a,.T 0x12190950d8b],.B [.S,.T 0x2c194863a12a,.T 0x22314e84ad84,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x22198a74256c,.T 0x2c214663a12a,.T 0x12190950d6c],.T 0x2b214663a12a,.B [.T 0x12190950d6c]],.B [.B [.T 0x1220453a96c,.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x1219091b14b],.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.T 0x2b298e84a983],.B [.T 0x1219091ad8a]],.B [.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.T 0x2b298e84a983],.B [.S]],.B [.B [.S,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x22198a74256c,.S,.T 0x2a194c74256c],.B [.S,.S],.B [.T 0x2a194c74256c]],.B [.T 0x22198a74254b,.B [.T 0x43314e84a96c,.S],.B [.T 0x1219091a96c]],.B [.B [.T 0x43314e84a96c,.S],.B [.S]],.B [.B [.T 0x1219091a96c]]],.B [.B [.T 0x440ca23a54b,.B [.T 0x430ca74a96c,.S,.T 0x29298e85b064,.T 0x29298e85b064,.T 0x4414e952d82,.T 0x29298e85b083,.T 0x829d2a5b043,.T 0x29298e85b083],.B [.T 0x12190b62543,.T 0x29298e85b064,.T 0x29298e85b064,.T 0x64614c74254b,.T 0x29298e85b083,.T 0x64614c74254b,.T 0x29298e85b083],.B [.T 0x4308a74a96c,.S,.T 0x4308a74a96c,.T 0x12190950d8b,.T 0x829d2a5b062,.T 0x12190950d8b],.B [.S,.S,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x4308a74a96c,.T 0x829d2a5b062,.T 0x829d2a5b062,.S],.B [.T 0x6114674a96c,.T 0x6114674a96c,.T 0x12190950d6c],.B [.T 0x6114674a96c,.T 0x829d2a5b043],.B [.T 0x12190950d6c]],.B [.B [.T 0x1218653a96c,.S,.T 0x29298e853064,.T 0x29298e853064,.T 0x2c194863a14b,.T 0x29298e853083,.T 0x2c214663a14b,.T 0x29298e853083],.B [.S,.T 0x29298e853064,.T 0x29298e853064,.T 0x2c194863a14b,.T 0x29298e853083,.T 0x2c214663a14b,.T 0x29298e853083],.T 0x29298e852c64,.T 0x29298e852c64,.B [.T 0x4414e952d82,.T 0x29298e853083,.S,.T 0x29298e853083],.T 0x29298e852c83,.B [.T 0x829d2a5b043,.T 0x29298e853083],.T 0x29298e852c83],.B [.B [.T 0x12190a5b123,.T 0x29298e853064,.T 0x29298e853064,.T 0x2c194863a14b,.T 0x29298e853083,.T 0x2c214663a14b,.T 0x29298e853083],.T 0x29298e852c64,.T 0x29298e852c64,.B [.S,.T 0x29298e853083,.S,.T 0x29298e853083],.T 0x29298e852c83,.B [.S,.T 0x29298e853083],.T 0x29298e852c83],.B [.B [.T 0x1220453a96c,.S,.T 0x4308a74a96c,.T 0x22314e852d84,.T 0x4629d0952d84,.T 0x1219091b14b],.B [.S,.S,.T 0x22314e852d84,.T 0x4629d0952d84,.T 0x29298e852d84],.B [.T 0x4308a74a96c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x1219091ad8a,.T 0x829d2a5b062,.T 0x1219091ad8a],.B [.T 0x829d2a5b062,.S],.B [.T 0x1219091ad8a]],.B [.B [.S,.S,.T 0x22314e852d84,.T 0x4629d0952d84,.T 0x29298e852d84],.B [.S,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x29298e852d83,.S,.T 0x29298e852d83],.B [.S,.S],.B [.T 0x29298e852d83]],.B [.B [.T 0x4308a74a96c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x829d2a5b062,.T 0x829d2a5b062,.S],.B [.T 0x829d2a5b062,.S],.B [.S]],.B [.B [.T 0x1408a33a96c,.T 0x6114674a96c,.T 0x1219091a96c],.B [.T 0x6114674a96c,.T 0x829d2a5b043],.B [.T 0x1219091a96c]],.B [.B [.T 0x6114674a96c,.T 0x829d2a5b043],.B [.S]],.B [.B [.T 0x1219091a96c]]],.B [.B [.T 0x1218653a54b,.B [.S,.T 0x64614c74254b,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x64614c74254b,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.T 0x1218a74a96c,.S,.T 0x2c194863a12a,.T 0x1314e952d83,.T 0x2c214663a12a,.T 0x1314e952d83],.B [.S,.T 0x2c194863a12a,.S,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.S,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.S]],.B [.B [.S,.T 0x64614c74254b,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x64614c74254b,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.S,.S,.T 0x2c194863a12a,.S,.T 0x2c214663a12a,.S],.B [.S,.T 0x2c194863a12a,.S,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.S,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.S]],.B [.B [.T 0x1220453a96c,.S,.T 0x4414e952d82,.T 0x22314e852d84,.T 0x2c214c74254b,.S],.B [.S,.S,.T 0x22314e852d84,.T 0x2c214c74254b,.S],.B [.T 0x4414e952d82,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x1314e952d83,.T 0x2c298e84a963,.T 0x1314e952d83],.B [.S,.T 0x2b298e84a983],.B [.T 0x1314e952d83]],.B [.B [.S,.S,.T 0x22314e852d84,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.S,.T 0x2c298e84a963,.S],.B [.S,.T 0x2b298e84a983],.B [.S]],.B [.B [.T 0x4414e952d82,.S,.S,.S],.B [.T 0x2a194c74256c,.S,.T 0x2a194c74256c],.B [.S,.S],.B [.T 0x2a194c74256c]],.B [.B [.T 0x1408a33a96c,.T 0x829d2a5b043,.S],.B [.T 0x829d2a5b043,.S],.B [.S]],.B [.B [.T 0x829d2a5b043,.S],.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x12190952d83,.T 0x12190952c6c,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x12190952c6c,.T 0x2c214663a12a,.T 0x12190952c6c],.B [.T 0x12190950d6c,.S,.T 0x2c194863a12a,.T 0x12190950d8b,.T 0x2c214663a12a,.T 0x12190950d8b],.B [.S,.T 0x2c194863a12a,.S,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x12190950d6c,.T 0x2c214663a12a,.T 0x12190950d6c],.T 0x2b214663a12a,.B [.T 0x12190950d6c]],.B [.B [.T 0x1220453a96c,.S,.S,.T 0x22314e852d84,.T 0x2c214c74254b,.T 0x1219091b14b],.B [.S,.S,.T 0x22314e852d84,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x1219091ad8a,.T 0x2c298e84a963,.T 0x1219091ad8a],.B [.S,.T 0x2b298e84a983],.B [.T 0x1219091ad8a]],.B [.B [.S,.S,.T 0x22314e852d84,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.S,.T 0x2c298e84a963,.S],.B [.S,.T 0x2b298e84a983],.B [.S]],.B [.B [.S,.S,.S,.S],.B [.T 0x2a194c74256c,.S,.T 0x2a194c74256c],.B [.S,.S],.B [.T 0x2a194c74256c]],.B [.B [.T 0x1408a33a96c,.S,.T 0x1219091a96c],.B [.S,.S],.B [.T 0x1219091a96c]],.B [.B [.S,.S],.B [.S]],.B [.B [.T 0x1219091a96c]]],.B [.B [.T 0x1220453a54b,.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.T 0x4308a74a96c,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.S],.B [.T 0x1219035b12a]],.B [.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.S],.B [.S]],.B [.B [.T 0x4308a74a96c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x1408a33a96c,.T 0x829d2a5b062,.T 0x1314e952d83],.B [.T 0x829d2a5b062,.T 0x2b298e84a983],.B [.T 0x1314e952d83]],.B [.B [.T 0x829d2a5b062,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x1314e952d83]]],.B [.B [.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.S],.B [.S]],.B [.B [.S,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x1408a33a96c,.T 0x2c298e84a963,.S],.B [.S,.T 0x2b298e84a983],.B [.S]],.B [.B [.S,.S],.B [.T 0x2a298e84ad83]],.B [.B [.S]]],.B [.B [.B [.T 0x4308a74a96c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x1408a33a96c,.T 0x829d2a5b062,.T 0x29194c74296c],.B [.T 0x829d2a5b062,.S],.B [.T 0x29194c74296c]],.B [.B [.T 0x829d2a5b062,.S],.B [.S]],.B [.B [.T 0x29194c74296c]]],.B [.B [.T 0x1408a33a54b,.B [.T 0x6114674a96c,.T 0x829d2a5b043],.B [.T 0x1219034a96c]],.B [.B [.T 0x6114674a96c,.T 0x829d2a5b043],.B [.S]],.B [.B [.T 0x1219034a96c]]],.B [.B [.B [.T 0x6114674a96c,.T 0x829d2a5b043],.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x1219034a96c]]]],.B [.B [.B [.T 0x6114674254b,.T 0x4189653a12a,.B [.T 0x12196c42543,.T 0x4189853a12a,.T 0x224254332c8c,.T 0x4189853a12a,.T 0x41b0453a12a,.T 0x41b0453a12a,.T 0x1219684a86c],.T 0x4189653a12a,.B [.T 0x22425433116c,.T 0x4189853a12a,.T 0x41b0453a12a,.T 0x41b0453a12a,.S],.T 0x4189653a12a,.T 0x41ac453a12a,.T 0x41ac453a12a,.B [.T 0x12190950d6c]],.B [.T 0x430ca74254b,.B [.T 0x224246652d84,.T 0x28298ea5b064,.T 0x28298ea5b064,.T 0x64614c74254b,.T 0x28298ea5b083,.T 0x64614c74254b,.T 0x28298ea5b083],.B [.T 0x4308a74256c,.T 0x22424665116c,.T 0x4308a74256c,.T 0x22424665116c,.T 0x4614e84a962,.T 0x629d0952d83],.B [.T 0x22424665116c,.T 0x4594e84a982,.T 0x22424665116c,.S,.S],.B [.T 0x4308a74256c,.T 0x4614e84a962,.T 0x4614e84a962,.T 0x629d0952d83],.B [.T 0x6114674256c,.T 0x6114674256c,.S],.B [.T 0x6114674256c,.S],.B [.S]],.B [.B [.T 0x12194b62123,.T 0x28298ea5b064,.T 0x28298ea5b064,.T 0x64614c74254b,.T 0x28298ea5b083,.T 0x64614c74254b,.T 0x28298ea5b083],.B [.T 0x4308a74256c,.T 0x22424665116c,.T 0x4308a74256c,.T 0x12194848d8b,.S,.T 0x12194848d8b],.B [.T 0x22424665116c,.S,.T 0x22424665116c,.S,.S],.B [.T 0x4308a74256c,.S,.S,.S],.B [.T 0x6114674256c,.T 0x6114674256c,.T 0x12194848d6c],.B [.T 0x6114674256c,.S],.B [.T 0x12194848d6c]],.B [.T 0x4308a74254b,.B [.T 0x22424662296c,.T 0x4308a74254c,.T 0x22424662296c,.T 0x4629d0952d84,.S],.T 0x4308a74254b,.B [.T 0x6114674256c,.T 0x6114674256c,.T 0x1219091ad8a],.B [.T 0x6114674256c,.T 0x629d0952d83],.B [.T 0x1219091ad8a]],.B [.B [.T 0x22424662296c,.S,.T 0x22424662296c,.T 0x4629d0952d84,.S],.B [.T 0x4308a74256c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x6114674256c,.T 0x6114674256c,.S],.B [.T 0x6114674256c,.S],.B [.S]],.B [.T 0x4308a74254b,.B [.T 0x6114674256c,.T 0x6114674256c,.T 0x629d0952d83],.B [.T 0x6114674256c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.T 0x6114674254b,.T 0x6114674254b,.B [.T 0x1219091a96c]],.B [.T 0x6114674254b,.B [.S]],.B [.B [.T 0x1219091a96c]]],.B [.B [.T 0x1218653a54b,.B [.T 0x2240cc952d84,.T 0x28298e953064,.T 0x28298e953064,.T 0x2c194863a54b,.T 0x28298e953083,.T 0x2c214663a54b,.T 0x28298e953083],.T 0x28298e952c64,.T 0x28298e952c64,.B [.T 0x4314e84a96c,.T 0x28298e953083,.T 0x629d0952d83,.T 0x28298e953083],.T 0x28298e952c83,.B [.S,.T 0x28298e953083],.T 0x28298e952c83],.B [.B [.T 0x2240cc952d84,.T 0x28298e953064,.T 0x28298e953064,.T 0x2c194863a54b,.T 0x28298e953083,.T 0x2c214663a54b,.T 0x28298e953083],.T 0x28298e952c64,.T 0x28298e952c64,.B [.S,.T 0x28298e953083,.S,.T 0x28298e953083],.T 0x28298e952c83,.B [.S,.T 0x28298e953083],.T 0x28298e952c83],.B [.B [.T 0x1209053a96c,.T 0x2240cc92296c,.T 0x4308a74296c,.T 0x2240cc92296c,.T 0x4614e84a962,.T 0x28298e952d84],.B [.T 0x2240cc92296c,.T 0x4594e84a982,.T 0x2240cc92296c,.S,.T 0x28298e952d84],.B [.T 0x4308a74296c,.T 0x4614e84a962,.T 0x4614e84a962,.S],.B [.T 0x1314e952d83,.T 0x629d0952d83,.T 0x1314e952d83],.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x1314e952d83]],.B [.B [.T 0x2240cc92296c,.S,.T 0x2240cc92296c,.S,.T 0x28298e952d84],.B [.T 0x4514e84ad82,.S,.S,.S],.B [.T 0x2240cc92296c,.S,.T 0x28298e952d83],.B [.S,.S],.B [.T 0x28298e952d83]],.B [.B [.T 0x4308a74296c,.T 0x4614e84a962,.T 0x4614e84a962,.S],.B [.T 0x629d0952d83,.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x1120653a96c,.T 0x6114674296c,.S],.B [.T 0x6114674296c,.S],.B [.S]],.B [.B [.T 0x6114674296c,.S],.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x12192a5b103,.T 0x28298e953064,.T 0x28298e953064,.T 0x2c194863a54b,.T 0x28298e953083,.T 0x2c214663a54b,.T 0x28298e953083],.T 0x28298e952c64,.T 0x28298e952c64,.B [.S,.T 0x28298e953083,.S,.T 0x28298e953083],.T 0x28298e952c83,.B [.S,.T 0x28298e953083],.T 0x28298e952c83],.B [.B [.T 0x1209053a96c,.T 0x2240cc92296c,.T 0x4308a74296c,.T 0x1219281b14b,.S,.T 0x1219281b14b],.B [.T 0x2240cc92296c,.S,.T 0x2240cc92296c,.S,.T 0x28298e952d84],.B [.T 0x4308a74296c,.S,.S,.S],.B [.T 0x1219281ad8a,.S,.T 0x1219281ad8a],.B [.S,.S],.B [.T 0x1219281ad8a]],.B [.B [.T 0x2240cc92296c,.S,.T 0x2240cc92296c,.S,.T 0x28298e952d84],.B [.S,.S,.S,.S],.B [.T 0x2240cc92296c,.S,.T 0x28298e952d83],.B [.S,.S],.B [.T 0x28298e952d83]],.B [.B [.T 0x4308a74296c,.S,.S,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x1120653a96c,.T 0x6114674296c,.T 0x1219281a96c],.B [.T 0x6114674296c,.S],.B [.T 0x1219281a96c]],.B [.B [.T 0x6114674296c,.S],.B [.S]],.B [.B [.T 0x1219281a96c]]],.B [.B [.T 0x1209053a54b,.B [.T 0x2240cc44a96c,.T 0x4308a74254c,.T 0x22314e952d84,.T 0x4629d0952d84,.T 0x28298e952d84],.T 0x4308a74254b,.B [.T 0x1219035b12a,.T 0x6114e84a96c,.T 0x1219035b12a],.B [.T 0x6114e84a96c,.S],.B [.T 0x1219035b12a]],.B [.B [.T 0x2240cc44a96c,.S,.T 0x22314e952d84,.T 0x4629d0952d84,.T 0x28298e952d84],.B [.T 0x4308a74256c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x2240cc44a96c,.S,.S],.B [.S,.S],.B [.S]],.B [.T 0x4308a74254b,.B [.T 0x6114e84a96c,.T 0x6114e84a96c,.S],.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x1120653a96c,.T 0x6114674296c,.T 0x1314e952d83],.B [.T 0x6114674296c,.T 0x629d0952d83],.B [.T 0x1314e952d83]],.B [.B [.T 0x6114674296c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x1314e952d83]]],.B [.B [.B [.T 0x2240cc44a96c,.S,.T 0x22314e952d84,.T 0x4629d0952d84,.T 0x28298e952d84],.B [.S,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x2240cc44a96c,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x4308a74296c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x1120653a96c,.T 0x6114674296c,.T 0x28298e952d83],.B [.T 0x6114674296c,.S],.B [.T 0x28298e952d83]],.B [.B [.T 0x6114674296c,.S],.B [.S]],.B [.B [.T 0x28298e952d83]]],.B [.B [.T 0x4308a74254b,.B [.T 0x6114e84a96c,.T 0x6114e84a96c,.S],.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x1120653a96c,.T 0x6114674296c,.T 0x629d0952d83],.B [.T 0x6114674296c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x6114674296c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x629d0952d83]]],.B [.B [.T 0x1120653a54b,.T 0x6114674254b,.B [.T 0x1219034a96c]],.B [.T 0x6114674254b,.B [.S]],.B [.B [.T 0x1219034a96c]]],.B [.B [.T 0x6114674254b,.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x1219034a96c]]]],.B [.B [.T 0x1218653a12a,.B [.B [.T 0x221990952d84,.T 0x221990952c8c,.T 0x221990952c8c,.T 0x2c194863a12a,.T 0x221990952c8c,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.T 0x1218a74256c,.T 0x22199095116c,.T 0x2c194863a12a,.T 0x1314e84ad83,.T 0x2c214663a12a,.T 0x1314e84ad83],.B [.T 0x22199095116c,.T 0x2c194863a12a,.T 0x22199095116c,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x22199095116c,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.S]],.B [.T 0x1218a74254b,.B [.T 0x22199092296c,.S,.T 0x1314e84a983,.T 0x2c214c74254b,.T 0x1314e84a983],.B [.T 0x4314e84a96c,.T 0x1314e84a983,.S,.T 0x1314e84a983],.T 0x1314e84a963,.B [.T 0x629d0952d83,.T 0x1314e84a983],.T 0x1314e84a963],.B [.B [.T 0x22199092296c,.S,.T 0x22199092296c,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x22199092296c,.T 0x2c298e84a963,.T 0x150ca74256c],.B [.S,.T 0x2b298e84a983],.B [.T 0x150ca74256c]],.B [.B [.T 0x4314e84a96c,.S,.S,.S],.B [.T 0x150ca74256c,.T 0x629d0952d83,.T 0x150ca74256c],.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x150ca74256c]],.B [.B [.T 0x110d053a96c,.S,.T 0x1314e84a96c],.B [.S,.S],.B [.T 0x1314e84a96c]],.B [.B [.S,.S],.B [.S]],.B [.B [.T 0x1314e84a96c]]],.B [.B [.B [.T 0x221990952d84,.T 0x221990952c8c,.T 0x221990952c8c,.T 0x2c194863a12a,.T 0x221990952c8c,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.T 0x22199095116c,.T 0x22199095116c,.T 0x2c194863a12a,.T 0x22199095116c,.T 0x2c214663a12a,.S],.B [.T 0x22199095116c,.T 0x2c194863a12a,.T 0x22199095116c,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x22199095116c,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.S]],.B [.B [.T 0x1209053a96c,.T 0x22199092296c,.S,.T 0x22199092296c,.T 0x2c214c74254b,.S],.B [.T 0x22199092296c,.S,.T 0x22199092296c,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x1314e852d83,.T 0x2c298e84a963,.T 0x1314e852d83],.B [.S,.T 0x2b298e84a983],.B [.T 0x1314e852d83]],.B [.B [.T 0x22199092296c,.S,.T 0x22199092296c,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x22199092296c,.T 0x2c298e84a963,.S],.B [.S,.T 0x2b298e84a983],.B [.S]],.B [.B [.S,.S,.S,.S],.B [.T 0x2a194c74256c,.S,.T 0x2a194c74256c],.B [.S,.S],.B [.T 0x2a194c74256c]],.B [.B [.T 0x110d053a96c,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.S,.S],.B [.S]],.B [.B [.S]]],.B [.B [.T 0x1209053a54b,.B [.T 0x22199044a96c,.T 0x4594e84a982,.T 0x22314e952d84,.T 0x2c214c74254b,.S],.B [.T 0x4308a74a96c,.T 0x4614e84a962,.T 0x4614e84a962,.T 0x2b298e84a984],.B [.T 0x1314e84ad83,.S,.T 0x1314e84ad83],.B [.S,.S],.B [.T 0x1314e84ad83]],.B [.B [.T 0x22199044a96c,.S,.T 0x22314e952d84,.T 0x2c214c74254b,.S],.B [.T 0x4514e84ad82,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x1314e84ad83,.S,.T 0x1314e84ad83],.B [.S,.S],.B [.T 0x1314e84ad83]],.B [.B [.T 0x4308a74a96c,.T 0x4614e84a962,.T 0x4614e84a962,.S],.B [.T 0x1314e84ad83,.S,.T 0x1314e84ad83],.B [.S,.S],.B [.T 0x1314e84ad83]],.B [.T 0x1314e84a963,.B [.T 0x629d0952d83,.T 0x1314e84a983],.T 0x1314e84a963],.B [.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x1314e84ad83]],.B [.T 0x1314e84a963]],.B [.B [.B [.T 0x22199044a96c,.S,.T 0x22314e952d84,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x22199044a96c,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x4494e852d82,.S,.S,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x110d053a96c,.T 0x2c298e84a963,.T 0x148ca74296c],.B [.S,.T 0x2b298e84a983],.B [.T 0x148ca74296c]],.B [.B [.S,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x148ca74296c]]],.B [.B [.B [.T 0x4308a74a96c,.T 0x4614e84a962,.T 0x4614e84a962,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x110d053a96c,.T 0x629d0952d83,.T 0x148ca74296c],.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x148ca74296c]],.B [.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x148ca74296c]]],.B [.B [.T 0x110d053a54b,.B [.T 0x6114674a96c,.S],.B [.T 0x1314e84a96c]],.B [.B [.T 0x6114674a96c,.S],.B [.S]],.B [.B [.T 0x1314e84a96c]]],.B [.B [.B [.T 0x6114674a96c,.S],.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x1314e84a96c]]]],.B [.B [.B [.B [.T 0x12190952d83,.T 0x12190952c6c,.T 0x221990952c8c,.T 0x2c194863a12a,.T 0x12190952c6c,.T 0x2c214663a12a,.T 0x12190952c6c],.B [.T 0x12190950d6c,.T 0x22199095116c,.T 0x2c194863a12a,.T 0x12190950d8b,.T 0x2c214663a12a,.T 0x12190950d8b],.B [.T 0x22199095116c,.T 0x2c194863a12a,.T 0x22199095116c,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x12190950d6c,.T 0x2c214663a12a,.T 0x12190950d6c],.T 0x2b214663a12a,.B [.T 0x12190950d6c]],.B [.B [.T 0x1219091a96c,.T 0x22199092296c,.S,.T 0x1219091b14b,.T 0x2c214c74254b,.T 0x1219091b14b],.B [.T 0x22199092296c,.S,.T 0x22199092296c,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x1219091ad8a,.T 0x2c298e84a963,.T 0x1219091ad8a],.B [.S,.T 0x2b298e84a983],.B [.T 0x1219091ad8a]],.B [.B [.T 0x22199092296c,.S,.T 0x22199092296c,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x22199092296c,.T 0x2c298e84a963,.S],.B [.S,.T 0x2b298e84a983],.B [.S]],.B [.B [.S,.S,.S,.S],.B [.T 0x2a194c74256c,.S,.T 0x2a194c74256c],.B [.S,.S],.B [.T 0x2a194c74256c]],.B [.B [.T 0x1219091a96c,.S,.T 0x1219091a96c],.B [.S,.S],.B [.T 0x1219091a96c]],.B [.B [.S,.S],.B [.S]],.B [.B [.T 0x1219091a96c]]],.B [.B [.B [.T 0x1218a74a96c,.T 0x1230453a54b,.T 0x1209853a54b,.T 0x1209853a54b,.T 0x2c214c74254b,.T 0x1219036254b],.B [.T 0x22199044a96c,.S,.T 0x22314e952d84,.T 0x2c214c74254b,.S],.B [.T 0x4308a74a96c,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x1219035b12a,.S,.T 0x1219035b12a],.B [.S,.S],.B [.T 0x1219035b12a]],.B [.B [.T 0x22199044a96c,.S,.T 0x22314e952d84,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x22199044a96c,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x4308a74a96c,.S,.S,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x110d253a96c,.T 0x2c298e84a963,.T 0x1314e952d83],.B [.S,.T 0x2b298e84a983],.B [.T 0x1314e952d83]],.B [.B [.S,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x1314e952d83]]],.B [.B [.B [.T 0x22199044a96c,.S,.T 0x22314e952d84,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x22199044a96c,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.S,.S,.S,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x22199044a96c,.T 0x2c298e84a963,.S],.B [.S,.T 0x2b298e84a983],.B [.S]],.B [.B [.S,.S],.B [.T 0x2a298e84ad83]],.B [.B [.S]]],.B [.B [.B [.T 0x4308a74a96c,.S,.S,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x29194c74296c,.S,.T 0x29194c74296c],.B [.S,.S],.B [.T 0x29194c74296c]],.B [.B [.S,.S],.B [.S]],.B [.B [.T 0x29194c74296c]]],.B [.B [.B [.T 0x6114674a96c,.T 0x1130653a54b,.T 0x110d853a54b],.B [.T 0x6114674a96c,.S],.B [.T 0x1219034a96c]],.B [.B [.T 0x6114674a96c,.S],.B [.S]],.B [.B [.T 0x1219034a96c]]],.B [.B [.B [.T 0x6114674a96c,.S],.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x1219034a96c]]]],.B [.B [.B [.T 0x1218a74254b,.T 0x122c453a12a,.T 0x1209653a12a,.T 0x1209653a12a,.B [.T 0x6114e84a96c,.S],.B [.T 0x12186b6212a]],.B [.B [.T 0x22198884a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.T 0x4308a74256c,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.S],.B [.S]],.B [.T 0x4308a74254b,.B [.T 0x1128a74256c,.T 0x6114e84a96c,.S],.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x110d053a96c,.T 0x1130a74254b,.T 0x1314e852d83],.B [.T 0x6114e84a96c,.S],.B [.T 0x1314e852d83]],.B [.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x1314e852d83]]],.B [.B [.B [.T 0x22198884a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.S],.B [.S]],.B [.B [.T 0x4308a74296c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x110d053a96c,.S,.T 0x1314e852d83],.B [.S,.S],.B [.T 0x1314e852d83]],.B [.B [.S,.S],.B [.S]],.B [.B [.T 0x1314e852d83]]],.B [.B [.T 0x4308a74254b,.B [.T 0x6114e84a96c,.T 0x6114e84a96c,.S],.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x110d053a96c,.T 0x6114e84a96c,.T 0x1314e852d83],.B [.T 0x6114e84a96c,.S],.B [.T 0x1314e852d83]],.B [.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x1314e852d83]]],.B [.B [.T 0x110d053a54b,.B [.T 0x6114674a96c,.T 0x1314e84a983],.T 0x1314e84a963],.B [.B [.T 0x6114674a96c,.T 0x629d0952d83],.B [.T 0x1314e84ad83]],.B [.T 0x1314e84a963]],.B [.B [.B [.T 0x6114674a96c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x1314e852d83]]],.B [.B [.T 0x1314e84a963]]],.B [.B [.B [.B [.T 0x22198884a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.S],.B [.S]],.B [.B [.S,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x22198884a96c,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.S,.S],.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x4308a74a96c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.S,.S],.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x6114674a96c,.T 0x1130653a54b,.T 0x110d853a54b],.B [.T 0x6114674a96c,.T 0x2b298e84a983],.B [.T 0x140ca74a96c]],.B [.B [.T 0x6114674a96c,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x140ca74a96c]]],.B [.B [.B [.T 0x6114674a96c,.S],.B [.S]],.B [.B [.T 0x29298e852d83]]],.B [.B [.B [.T 0x140ca74a96c]]]],.B [.B [.B [.T 0x4308a74254b,.B [.T 0x6114e84a96c,.T 0x6114e84a96c,.S],.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x6114e84a96c,.T 0x6114e84a96c,.S],.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x6114674a96c,.T 0x1130653a54b,.T 0x110d853a54b],.B [.T 0x6114674a96c,.T 0x629d0952d83],.B [.T 0x140ca74a96c]],.B [.B [.T 0x6114674a96c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x140ca74a96c]]],.B [.B [.B [.T 0x6114674a96c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x629d0952d83]]],.B [.B [.B [.T 0x140ca74a96c]]]],.B [.B [.B [.T 0x6114674254b,.T 0x112c653a12a,.T 0x110d653a12a],.B [.T 0x6114674254b,.B [.S]],.B [.B [.T 0x1218684a96c]]],.B [.B [.T 0x6114674254b,.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x1218684a96c]]]],.B [.B [.B [.T 0x6114674254b,.B [.S]],.B [.B [.S]]],.B [.B [.B [.S]]]],.B [.B [.B [.B [.T 0x1218684a96c]]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair0_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 32) 8 [0, 5] (validMasks.drop 0) initPairCert0 = true := by decide +kernel

private def initPairCert1 : InitCert := .B [.B [.B [.T 0x22198853a12a,.B [.T 0x1218e84a963,.B [.T 0x13a12250d6c,.T 0x1218e84b143,.T 0x1218e84a86c,.T 0x2a298e84b064,.T 0x2c194863a12b,.T 0x1218e84a86c,.T 0x2c214663a12b,.T 0x1218e84a86c],.T 0x1218e84ad43,.T 0x1218e84a86b,.T 0x2a298e84ac64,.B [.T 0x121d091296c,.T 0x1218e84a86c,.T 0x131d0952d83,.T 0x1218e84a86c],.T 0x1218e84a86b,.B [.T 0x13a12252d83,.T 0x1218e84a86c],.T 0x1218e84a86b],.B [.B [.T 0x13a1221a96c,.S,.T 0x13a1221a96c,.T 0x121d096094b,.T 0x2c194863a12a,.T 0x121d091314b,.T 0x2c214663a12a,.T 0x13a1221a96c],.B [.T 0x1218e84ad83,.T 0x1218e84ac6c,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x1218e84ac6c,.T 0x2c214663a12a,.T 0x1218e84ac6c],.B [.T 0x1218e848d6c,.S,.T 0x2c194863a12a,.T 0x1218e848d8b,.T 0x2c214663a12a,.T 0x1218e848d8b],.B [.T 0x121d095b04a,.T 0x2c194863a12a,.T 0x22314e84ad84,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x1218e848d6c,.T 0x2c214663a12a,.T 0x1218e848d6c],.T 0x2b214663a12a,.B [.T 0x1218e848d6c]],.B [.T 0x1218e84a963,.T 0x1218e84a86b,.B [.T 0x1218e84a96c,.T 0x2c194863a12a,.T 0x1218e84a86c,.T 0x2c214663a12a,.T 0x1218e84a86c],.T 0x2b194863a12a,.T 0x1218e84a86b,.T 0x2b214663a12a,.T 0x1218e84a86b],.B [.T 0x1218e848d4b,.B [.T 0x22314e84a96c,.S,.T 0x1218e848d8a,.T 0x22610a74254b,.T 0x1218e848d8a],.B [.T 0x43a1231296c,.T 0x1218e848d8a,.T 0x43a1236094b,.T 0x1218e848d8a],.T 0x1218e848d6a,.B [.T 0x13a1225b06a,.T 0x1218e848d8a],.T 0x1218e848d6a],.B [.B [.T 0x121d0952d82,.T 0x121d0952c4c,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.T 0x121d095096c,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x1218e84a96c],.T 0x22314e84a964,.B [.T 0x131d0952d83,.T 0x2b298e84a983],.B [.T 0x1218e848d6c]],.B [.B [.T 0x121d091296c,.T 0x121d091296c,.T 0x43a1236094b,.T 0x63a1221b14b],.B [.T 0x1218e848d6c,.T 0x43a1235b04a,.T 0x1218e848d6c],.B [.T 0x43a1235b04a,.T 0x431d091ad8a],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b,.B [.T 0x43a12352d82,.T 0x1218e848d4c],.T 0x1218e848d4b],.B [.B [.T 0x13a12252d83,.T 0x13a12252c6c],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b]],.B [.B [.T 0x1218e84a963,.B [.T 0x13a04950d6c,.T 0x1218e862543,.T 0x1218e84a86c,.T 0x29298e85b064,.T 0x121d024a98b,.T 0x1218e84a86c,.T 0x13a0495306b,.T 0x1218e84a86c],.T 0x1218e85a543,.T 0x1218e84a86b,.B [.T 0x121d0b6092a,.T 0x121d0b1254c,.T 0x1218e84a86c,.T 0x131d0b4a983,.T 0x1218e84a86c],.B [.T 0x121d024a96c,.T 0x1218e84a86c,.T 0x131d0952d83,.T 0x1218e84a86c],.T 0x1218e84a86b,.B [.T 0x13a04952d83,.T 0x1218e84a86c],.T 0x1218e84a86b],.B [.B [.T 0x13a0491a96c,.S,.T 0x29298e853064,.T 0x29298e853064,.T 0x2c194863a14b,.T 0x29298e853083,.T 0x2c214663a14b,.T 0x29298e853083],.B [.T 0x1218e85b123,.T 0x29298e853064,.T 0x29298e853064,.T 0x2c194863a14b,.T 0x29298e853083,.T 0x2c214663a14b,.T 0x29298e853083],.T 0x29298e852c64,.T 0x29298e852c64,.B [.T 0x121d024ad8a,.T 0x29298e853083,.S,.T 0x29298e853083],.T 0x29298e852c83,.B [.T 0x13a0495b06a,.T 0x29298e853083],.T 0x29298e852c83],.B [.T 0x1218e852d23,.T 0x1218e85246b,.T 0x29298e852c64,.B [.T 0x1218e85256c,.T 0x1218e85246c,.T 0x131d0a4ad83,.T 0x1218e85246c],.T 0x1218e85246b,.B [.S,.T 0x1218e85246c],.T 0x1218e85246b],.B [.T 0x1218e848d4b,.B [.S,.S,.T 0x1218e848d8a,.T 0x131d0b4b06a,.T 0x1218e848d8a],.B [.S,.T 0x1218e848d8a,.T 0x131d095b06a,.T 0x1218e848d8a],.T 0x1218e848d6a,.B [.T 0x13a0495b06a,.T 0x1218e848d8a],.T 0x1218e848d6a],.B [.B [.T 0x121d0a5b049,.T 0x121d0a5892c,.T 0x22314e852d84,.T 0x4629d0952d84,.T 0x1218e852d2c],.B [.T 0x121d0a1256c,.T 0x121d0a1256c,.T 0x4629d0952d84,.T 0x1218e85256c],.B [.T 0x1218e848d6c,.S,.T 0x1218e848d6c],.B [.T 0x131d0a4ad83,.S],.B [.T 0x1218e848d6c]],.B [.B [.T 0x121d024a96c,.T 0x121d024a96c,.T 0x4629d0952d84,.T 0x1218e84a96c],.B [.T 0x1218e848d6c,.S,.T 0x1218e848d6c],.B [.T 0x131d0952d83,.S],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b,.B [.T 0x43314e84a96c,.T 0x1218e848d4c],.T 0x1218e848d4b],.B [.B [.T 0x13a04952d83,.T 0x13a04952c6c],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b]],.B [.B [.B [.T 0x1218654a96c,.S,.T 0x13a0434a96c,.T 0x121d0c1254b,.T 0x2c194863a12a,.T 0x121d026254b,.T 0x2c214663a12a,.T 0x13a0434a96c],.B [.S,.T 0x64614c74254b,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x64614c74254b,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.T 0x13a0434a96c,.S,.T 0x2c194863a12a,.T 0x43a06c12d2a,.T 0x2c214663a12a,.T 0x13a0434a98b],.B [.T 0x121d0b6092a,.T 0x2c194863a12a,.T 0x121d0b1312a,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x121d025b12a,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.T 0x13a0434a96c]],.B [.B [.T 0x1218e852d83,.T 0x1218e852c6c,.T 0x64614c74254b,.T 0x2c194863a12a,.T 0x1218e852c6c,.T 0x2c214663a12a,.T 0x1218e852c6c],.B [.T 0x1218e850d6c,.S,.T 0x2c194863a12a,.T 0x1218e850d8b,.T 0x2c214663a12a,.T 0x1218e850d8b],.B [.S,.T 0x2c194863a12a,.S,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x1218e850d6c,.T 0x2c214663a12a,.T 0x1218e850d6c],.T 0x2b214663a12a,.B [.T 0x1218e850d6c]],.B [.B [.T 0x1218e81a96c,.S,.T 0x43a06252d89,.T 0x1218e81b14b,.T 0x13a04c1a54b,.T 0x1218e81b14b],.B [.S,.S,.T 0x22314e852d84,.T 0x2c214c74254b,.S],.B [.T 0x43a06252d89,.T 0x43a06c12969,.T 0x43a06c12969,.T 0x63a0434b14b],.B [.T 0x1218e81ad8a,.T 0x43a06b60949,.T 0x1218e81ad8a],.B [.T 0x13a04b60d2a,.T 0x13a04b1a58a],.B [.T 0x1218e81ad8a]],.B [.B [.T 0x121d0a5b049,.T 0x121d0a58989,.T 0x22314e852d84,.T 0x431d0a5b049,.S],.B [.T 0x121d0a12d89,.T 0x121d0a12d89,.S,.T 0x2b298e84a984],.B [.T 0x121d0a12d89,.T 0x431d0a5b049,.S],.B [.T 0x431d0a5b049,.T 0x2b298e84a983],.B [.S]],.B [.B [.T 0x121d0252d89,.T 0x121d0252d89,.T 0x43a06c12969,.T 0x63a0434b14b],.B [.T 0x121d0252d89,.T 0x43a06b60949,.T 0x2a194c74256c],.B [.T 0x43a06b60949,.S],.B [.T 0x63a0434ad8a]],.B [.B [.T 0x1218e81a96c,.T 0x43a06a5b049,.T 0x1218e81a96c],.B [.T 0x43a06a5b049,.S],.B [.T 0x1218e81a96c]],.B [.B [.T 0x13a04a5b069,.T 0x13a04a58d2c],.B [.T 0x13a04a1a56c]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e84a963,.T 0x1218e84a86b,.B [.T 0x1218e84a96c,.T 0x2c194863a12a,.T 0x1218e84a86c,.T 0x2c214663a12a,.T 0x1218e84a86c],.T 0x2b194863a12a,.T 0x1218e84a86b,.T 0x2b214663a12a,.T 0x1218e84a86b],.B [.T 0x1218e848d4b,.B [.S,.S,.T 0x1218e848d8a,.T 0x131d095b06a,.T 0x1218e848d8a],.B [.T 0x431d091a96c,.T 0x1218e848d8a,.T 0x131d095b06a,.T 0x1218e848d8a],.T 0x1218e848d6a,.B [.T 0x431d091ad8a,.T 0x1218e848d8a],.T 0x1218e848d6a],.B [.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.T 0x22314e852d84,.T 0x2c214c74254b,.T 0x1218e84a96c],.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.S,.T 0x1218e84a96c],.B [.T 0x1218e848d6c,.T 0x2c298e84a963,.T 0x1218e848d6c],.B [.T 0x131d0952d83,.T 0x2b298e84a983],.B [.T 0x1218e848d6c]],.B [.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.T 0x431d091b14b,.T 0x1218e84a96c],.B [.T 0x1218e848d6c,.T 0x431d091ad8a,.T 0x1218e848d6c],.B [.T 0x131d0952d83,.T 0x431d091ad8a],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b,.B [.T 0x431d091a96c,.T 0x1218e848d4c],.T 0x1218e848d4b],.B [.B [.T 0x431d091a96c,.T 0x431d091a96c],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b]],.B [.B [.T 0x1218e81a54b,.B [.T 0x22314e84a96c,.S,.T 0x1218e81b12a,.T 0x22610a74254b,.T 0x1218e81b12a],.B [.T 0x43a0624a96c,.T 0x1218e81b12a,.T 0x43a06c1254b,.T 0x1218e81b12a],.T 0x1218e81ad2a,.B [.T 0x13a04b60d2a,.T 0x1218e81b12a],.T 0x1218e81ad2a],.B [.B [.T 0x22314e84a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.T 0x131d0a5b069,.S],.B [.T 0x1218e81ad89]],.B [.B [.T 0x43a0624a96c,.T 0x43a06c1254b,.T 0x43a06c1254b,.T 0x63a0436254b],.B [.T 0x1218e81ad89,.T 0x43a06b6092a,.T 0x1218e81ad89],.B [.T 0x43a06b6092a,.T 0x431d035b12a],.B [.T 0x1218e81ad89]],.B [.T 0x1218e81a969,.B [.T 0x43a06a5b049,.T 0x1218e81a989],.T 0x1218e81a969],.B [.B [.T 0x13a04a5b069,.T 0x13a04a58d89],.B [.T 0x1218e81ad89]],.B [.T 0x1218e81a969]],.B [.B [.B [.T 0x121d0952d82,.T 0x121d0952c4c,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.T 0x121d095096c,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x1218e84a96c],.T 0x22314e84a964,.B [.T 0x431d0952d82,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x121d091296c,.T 0x121d091296c,.T 0x4629d0952d84,.T 0x1218e84a96c],.B [.T 0x121d091296c,.S,.T 0x1218e84a96c],.B [.S,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x1218e81a96c,.T 0x431d0952d82,.T 0x1218e81a96c],.B [.T 0x431d0952d82,.T 0x2b298e84a983],.B [.T 0x1218e81a96c]],.B [.B [.T 0x131d0952d83,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.B [.T 0x121d024a96c,.T 0x121d024a96c,.T 0x43a06c1254b,.T 0x63a0436254b],.B [.T 0x121d024a96c,.T 0x43a06b6092a,.T 0x1218e84a96c],.B [.T 0x43a06b6092a,.T 0x431d035b12a],.B [.T 0x63a0435b12a]],.B [.B [.T 0x1218e81a96c,.T 0x43a06a5b049,.T 0x1218e81a96c],.B [.T 0x43a06a5b049,.T 0x431d0352d89],.B [.T 0x1218e81a96c]],.B [.B [.T 0x43a06a5b049,.T 0x431d0352d89],.B [.T 0x431d0352d89]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e81a54b,.B [.T 0x43a06952d82,.T 0x1218e81a54c],.T 0x1218e81a54b],.B [.B [.T 0x43a06952d82,.T 0x431d034a96c],.B [.T 0x1218e81a56c]],.B [.T 0x1218e81a54b]],.B [.B [.B [.T 0x13a04952d83,.T 0x13a04952c6c],.B [.T 0x13a04950d6c]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e81a54b]]],.B [.B [.B [.T 0x438ca24254b,.B [.T 0x224254332d84,.T 0x1218ec42543,.T 0x1218e84a86c,.T 0x224254332c8c,.T 0x121c484a98b,.T 0x1218e84a86c,.T 0x1389095306b,.T 0x1218e84a86c],.T 0x1218eb42543,.T 0x1218e84a86b,.B [.T 0x22425433116c,.T 0x121d624254c,.T 0x1218e84a86c,.T 0x131d684a983,.T 0x1218e84a86c],.B [.T 0x4308a84a96c,.T 0x1218e84a86c,.T 0x72a12a5b062,.T 0x1218e84a86c],.T 0x1218e84a86b,.B [.T 0x6114684a96c,.T 0x1218e84a86c],.T 0x1218e84a86b],.B [.B [.T 0x224246652d84,.T 0x224246652d84,.T 0x28298ea5b064,.T 0x28298ea5b064,.T 0x121c484b14b,.T 0x28298ea5b083,.T 0x13890960d4b,.T 0x28298ea5b083],.B [.T 0x1218eb62123,.T 0x1218eb4246c,.T 0x28298ea5b064,.T 0x64614c74254b,.T 0x1218eb4246c,.T 0x64614c74254b,.T 0x1218eb4246c],.B [.T 0x1218e848d6c,.T 0x22424665116c,.T 0x43950952d82,.T 0x1218e848d8b,.T 0x13890960d4b,.T 0x1218e848d8b],.B [.T 0x22424665116c,.T 0x121d624258a,.T 0x22424665116c,.S,.S],.B [.T 0x121c484ad8a,.T 0x121c484ad8a,.S,.S],.B [.T 0x1218e848d6c,.T 0x72a12a5b043,.T 0x1218e848d6c],.B [.T 0x1389095b06a,.T 0x13890958d4c],.B [.T 0x1218e848d6c]],.B [.T 0x1218ea5a123,.T 0x1218ea4246b,.B [.T 0x22424665116c,.T 0x1218ea5a12c,.T 0x1218ea4246c,.T 0x131d4b42583,.T 0x1218ea4246c],.B [.T 0x1218ea4256c,.T 0x1218ea4246c,.T 0x131d484ad83,.T 0x1218ea4246c],.T 0x1218ea4246b,.B [.S,.T 0x1218ea4246c],.T 0x1218ea4246b],.B [.T 0x1218e848d4b,.B [.T 0x22424662296c,.S,.T 0x1218e848d8a,.T 0x131d684b06a,.T 0x1218e848d8a],.B [.T 0x4308a84a96c,.T 0x1218e848d8a,.T 0x131d095b06a,.T 0x1218e848d8a],.T 0x1218e848d6a,.B [.T 0x1389095b06a,.T 0x1218e848d8a],.T 0x1218e848d6a],.B [.B [.T 0x22424662296c,.T 0x121d4b1212c,.T 0x22424662296c,.T 0x4629d0952d84,.T 0x1218ea5a12c],.B [.T 0x121d424256c,.T 0x121d424256c,.T 0x4629d0952d84,.T 0x1218ea4256c],.B [.T 0x1218e848d6c,.S,.T 0x1218e848d6c],.B [.T 0x131d484ad83,.S],.B [.T 0x1218e848d6c]],.B [.B [.T 0x4308a84a96c,.T 0x121c484a96c,.T 0x4629d0952d84,.T 0x1218e84a96c],.B [.T 0x1218e848d6c,.T 0x72a12a5b062,.T 0x1218e848d6c],.B [.T 0x72a12a5b062,.S],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b,.B [.T 0x6114684a96c,.T 0x1218e848d4c],.T 0x1218e848d4b],.B [.B [.T 0x6114684a96c,.T 0x13890952c6c],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b]],.B [.B [.B [.T 0x1218654a96c,.T 0x2240cc952d84,.T 0x28298e953064,.T 0x28298e953064,.T 0x2c194863a54b,.T 0x28298e953083,.T 0x2c214663a54b,.T 0x28298e953083],.B [.T 0x2240cc952d84,.T 0x28298e953064,.T 0x28298e953064,.T 0x2c194863a54b,.T 0x28298e953083,.T 0x2c214663a54b,.T 0x28298e953083],.T 0x28298e952c64,.T 0x28298e952c64,.B [.T 0x121c485b12a,.T 0x28298e953083,.S,.T 0x28298e953083],.T 0x28298e952c83,.B [.T 0x13890b60d2a,.T 0x28298e953083],.T 0x28298e952c83],.B [.B [.T 0x1218ea5b103,.T 0x28298e953064,.T 0x28298e953064,.T 0x2c194863a54b,.T 0x28298e953083,.T 0x2c214663a54b,.T 0x28298e953083],.T 0x28298e952c64,.T 0x28298e952c64,.B [.S,.T 0x28298e953083,.S,.T 0x28298e953083],.T 0x28298e952c83,.B [.S,.T 0x28298e953083],.T 0x28298e952c83],.B [.B [.T 0x1218e81a96c,.T 0x2240cc92296c,.T 0x43950952d82,.T 0x1218e81b14b,.T 0x13890c1a54b,.T 0x1218e81b14b],.B [.T 0x2240cc92296c,.S,.T 0x2240cc92296c,.S,.T 0x28298e952d84],.B [.T 0x43950952d82,.S,.S,.S],.B [.T 0x1218e81ad8a,.S,.T 0x1218e81ad8a],.B [.T 0x13890b60d2a,.T 0x13890b1a58a],.B [.T 0x1218e81ad8a]],.B [.B [.T 0x2240cc92296c,.T 0x121d4b12189,.T 0x2240cc92296c,.S,.T 0x28298e952d84],.B [.T 0x121d4242d89,.T 0x121d4242d89,.S,.S],.B [.T 0x2240cc92296c,.S,.T 0x28298e952d83],.B [.S,.S],.B [.T 0x28298e952d83]],.B [.B [.T 0x121c4852d89,.T 0x121c4852d89,.S,.S],.B [.T 0x121c4852d89,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x1218e81a96c,.T 0x72a12a5b043,.T 0x1218e81a96c],.B [.T 0x72a12a5b043,.S],.B [.T 0x1218e81a96c]],.B [.B [.T 0x13890a5b069,.T 0x13890a58d2c],.B [.T 0x13890a1a56c]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e952d03,.T 0x1218e95206b,.T 0x28298e952c64,.B [.T 0x1218e95216c,.T 0x1218e95206c,.T 0x131d2a42d83,.T 0x1218e95206c],.T 0x1218e95206b,.B [.S,.T 0x1218e95206c],.T 0x1218e95206b],.B [.T 0x1218e940d4b,.B [.T 0x2240cc92296c,.S,.T 0x1218e940d8a,.T 0x131d2b4306a,.T 0x1218e940d8a],.B [.S,.T 0x1218e940d8a,.T 0x131d285b06a,.T 0x1218e940d8a],.T 0x1218e940d6a,.B [.S,.T 0x1218e940d8a],.T 0x1218e940d6a],.B [.B [.T 0x2240cc92296c,.T 0x1218e952d0c,.T 0x2240cc92296c,.S,.T 0x1218e952d0c],.B [.T 0x1218e95216c,.T 0x1218e95216c,.S,.T 0x1218e95216c],.B [.T 0x1218e940d6c,.S,.T 0x1218e940d6c],.B [.T 0x131d2a42d83,.S],.B [.T 0x1218e940d6c]],.B [.B [.T 0x1218e94296c,.T 0x1218e94296c,.S,.T 0x1218e94296c],.B [.T 0x1218e940d6c,.S,.T 0x1218e940d6c],.B [.T 0x131d2852d83,.S],.B [.T 0x1218e940d6c]],.B [.T 0x1218e940d4b,.B [.S,.T 0x1218e940d4c],.T 0x1218e940d4b],.B [.B [.S,.S],.B [.T 0x1218e940d6c]],.B [.T 0x1218e940d4b]],.B [.B [.T 0x1218e81a54b,.B [.T 0x2240cc44a96c,.S,.T 0x1218e81b12a,.T 0x131d6860d2a,.T 0x1218e81b12a],.B [.T 0x4308a84a96c,.T 0x1218e81b12a,.T 0x131d0b60d2a,.T 0x1218e81b12a],.T 0x1218e81ad2a,.B [.T 0x13890b60d2a,.T 0x1218e81b12a],.T 0x1218e81ad2a],.B [.B [.T 0x2240cc44a96c,.S,.T 0x22314e952d84,.T 0x4629d0952d84,.T 0x28298e952d84],.B [.S,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x1218e81ad89,.S,.T 0x1218e81ad89],.B [.T 0x131d485b069,.S],.B [.T 0x1218e81ad89]],.B [.B [.T 0x4308a84a96c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x1218e81ad89,.S,.T 0x1218e81ad89],.B [.T 0x131d0a5b069,.S],.B [.T 0x1218e81ad89]],.B [.T 0x1218e81a969,.B [.T 0x72a12a5b062,.T 0x1218e81a989],.T 0x1218e81a969],.B [.B [.T 0x13890a5b069,.T 0x13890a58d89],.B [.T 0x1218e81ad89]],.B [.T 0x1218e81a969]],.B [.B [.B [.T 0x2240cc44a96c,.T 0x121d2a5890c,.T 0x22314e952d84,.T 0x4629d0952d84,.T 0x1218e952d0c],.B [.T 0x121d2a1216c,.T 0x121d2a1216c,.T 0x4629d0952d84,.T 0x1218e95216c],.B [.T 0x2240cc44a96c,.S,.T 0x1218e95216c],.B [.S,.S],.B [.T 0x1218e95216c]],.B [.B [.T 0x121d224296c,.T 0x121d224296c,.T 0x4629d0952d84,.T 0x1218e94296c],.B [.T 0x121d224296c,.S,.T 0x1218e94296c],.B [.S,.S],.B [.T 0x1218e94296c]],.B [.B [.T 0x1218e81a96c,.S,.T 0x1218e81a96c],.B [.S,.S],.B [.T 0x1218e81a96c]],.B [.B [.T 0x131d2852d83,.S],.B [.S]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.B [.T 0x4308a84a96c,.T 0x121c484a96c,.T 0x4629d0952d84,.T 0x1218e84a96c],.B [.T 0x121c484a96c,.S,.T 0x1218e84a96c],.B [.S,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x1218e81a96c,.T 0x72a12a5b062,.T 0x1218e81a96c],.B [.T 0x72a12a5b062,.S],.B [.T 0x1218e81a96c]],.B [.B [.T 0x72a12a5b062,.S],.B [.S]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e81a54b,.B [.T 0x6114684a96c,.T 0x1218e81a54c],.T 0x1218e81a54b],.B [.B [.T 0x6114684a96c,.T 0x72a12a5b043],.B [.T 0x1218e81a56c]],.B [.T 0x1218e81a54b]],.B [.B [.B [.T 0x6114684a96c,.T 0x13890952c6c],.B [.T 0x13890950d6c]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e81a54b]]],.B [.B [.B [.T 0x1218654254b,.B [.T 0x221990952d84,.T 0x221990952c8c,.T 0x221990952c8c,.T 0x2c194863a12a,.T 0x221990952c8c,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.T 0x22199095116c,.T 0x22199095116c,.T 0x2c194863a12a,.T 0x22199095116c,.T 0x2c214663a12a,.T 0x13150952d83],.B [.T 0x22199095116c,.T 0x2c194863a12a,.T 0x22199095116c,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x22199095116c,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.T 0x1388684a96c]],.B [.B [.T 0x221990952d84,.T 0x221990952c8c,.T 0x221990952c8c,.T 0x2c194863a12a,.T 0x221990952c8c,.T 0x2c214663a12a,.T 0x64614c74254b],.B [.T 0x22199095116c,.T 0x22199095116c,.T 0x2c194863a12a,.T 0x22199095116c,.T 0x2c214663a12a,.S],.B [.T 0x22199095116c,.T 0x2c194863a12a,.T 0x22199095116c,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x22199095116c,.T 0x2c214663a12a,.S],.T 0x2b214663a12a,.B [.S]],.B [.B [.T 0x22199092296c,.T 0x22199092296c,.T 0x438c4a5b109,.T 0x22199092296c,.T 0x1389834254b,.T 0x1388684b14b],.B [.T 0x22199092296c,.S,.T 0x22199092296c,.T 0x2c214c74254b,.S],.B [.T 0x438c4a5b109,.T 0x438d8252d09,.T 0x438d8252d09,.T 0x6388684b14b],.B [.T 0x22199092296c,.T 0x438d6c12909,.T 0x13150952d83],.B [.T 0x13896c1a12a,.T 0x1389634258a],.B [.T 0x13150952d83]],.B [.B [.T 0x22199092296c,.T 0x121d4b13109,.T 0x22199092296c,.T 0x431d4b60909,.S],.B [.T 0x121d425b109,.T 0x121d425b109,.S,.T 0x2b298e84a984],.B [.T 0x22199092296c,.T 0x431d4b60909,.S],.B [.T 0x431d4b60909,.T 0x2b298e84a983],.B [.S]],.B [.B [.T 0x121c4a5b109,.T 0x121c4a5b109,.T 0x438d8252d09,.T 0x6388684b14b],.B [.T 0x121c4a5b109,.T 0x438d6c12909,.T 0x2a194c74256c],.B [.T 0x438d6c12909,.S],.B [.T 0x6388684ad8a]],.B [.B [.T 0x22199092296c,.T 0x438d4b60909,.S],.B [.T 0x438d4b60909,.S],.B [.S]],.B [.B [.T 0x13894b60d09,.T 0x13894b1a12c],.B [.T 0x1389434256c]],.B [.B [.T 0x1388684a96c]]],.B [.B [.B [.T 0x1218e952d83,.T 0x1218e952c6c,.T 0x221990952c8c,.T 0x2c194863a12a,.T 0x1218e952c6c,.T 0x2c214663a12a,.T 0x1218e952c6c],.B [.T 0x1218e950d6c,.T 0x22199095116c,.T 0x2c194863a12a,.T 0x1218e950d8b,.T 0x2c214663a12a,.T 0x1218e950d8b],.B [.T 0x22199095116c,.T 0x2c194863a12a,.T 0x22199095116c,.T 0x2c214663a12a,.S],.T 0x2b194863a12a,.B [.T 0x1218e950d6c,.T 0x2c214663a12a,.T 0x1218e950d6c],.T 0x2b214663a12a,.B [.T 0x1218e950d6c]],.B [.B [.T 0x1218e91a96c,.T 0x22199092296c,.S,.T 0x1218e91b14b,.T 0x2c214c74254b,.T 0x1218e91b14b],.B [.T 0x22199092296c,.S,.T 0x22199092296c,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x1218e91ad8a,.T 0x2c298e84a963,.T 0x1218e91ad8a],.B [.S,.T 0x2b298e84a983],.B [.T 0x1218e91ad8a]],.B [.B [.T 0x22199092296c,.S,.T 0x22199092296c,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x22199092296c,.T 0x2c298e84a963,.S],.B [.S,.T 0x2b298e84a983],.B [.S]],.B [.B [.S,.S,.S,.S],.B [.T 0x2a194c74256c,.S,.T 0x2a194c74256c],.B [.S,.S],.B [.T 0x2a194c74256c]],.B [.B [.T 0x1218e91a96c,.S,.T 0x1218e91a96c],.B [.S,.S],.B [.T 0x1218e91a96c]],.B [.B [.S,.S],.B [.S]],.B [.B [.T 0x1218e91a96c]]],.B [.B [.B [.T 0x121c454a96c,.T 0x22199044a96c,.T 0x438c4952d88,.T 0x1218e36254b,.T 0x1389834254b,.T 0x1218e36254b],.B [.T 0x22199044a96c,.S,.T 0x22314e952d84,.T 0x2c214c74254b,.S],.B [.T 0x438c4952d88,.T 0x438d824a968,.T 0x438d824a968,.T 0x6388686254b],.B [.T 0x1218e35b12a,.T 0x438d6c12548,.T 0x1218e35b12a],.B [.T 0x13896c1a12a,.T 0x1389634312a],.B [.T 0x1218e35b12a]],.B [.B [.T 0x22199044a96c,.S,.T 0x22314e952d84,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x22199044a96c,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x438c4952d88,.T 0x438d824a968,.T 0x438d824a968,.T 0x6388686254b],.B [.T 0x438d6c12548,.T 0x438d6c12548,.S],.B [.T 0x438d6c12548,.S],.B [.T 0x6388685b12a]],.B [.B [.T 0x1218e352d89,.T 0x438d4b60928,.T 0x1218e352d89],.B [.T 0x438d4b60928,.T 0x2b298e84a983],.B [.T 0x1218e352d89]],.B [.B [.T 0x13894b60d09,.T 0x13894b1a189],.B [.T 0x13894342d89]],.B [.B [.T 0x1218e352d89]]],.B [.B [.B [.T 0x22199044a96c,.T 0x121d2a58988,.T 0x22314e952d84,.T 0x431d2a5b048,.S],.B [.T 0x121d2a12d88,.T 0x121d2a12d88,.S,.T 0x2b298e84a984],.B [.T 0x22199044a96c,.T 0x431d2a5b048,.S],.B [.T 0x431d2a5b048,.S],.B [.S]],.B [.B [.T 0x121d2252d88,.T 0x121d2252d88,.S,.S],.B [.T 0x121d2252d88,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x22199044a96c,.T 0x431d2a5b048,.S],.B [.T 0x431d2a5b048,.T 0x2b298e84a983],.B [.S]],.B [.B [.T 0x431d2a5b048,.S],.B [.T 0x2a298e84ad83]],.B [.B [.S]]],.B [.B [.B [.T 0x121c4952d88,.T 0x121c4952d88,.T 0x438d824a968,.T 0x6388686254b],.B [.T 0x121c4952d88,.T 0x438d6c12548,.S],.B [.T 0x438d6c12548,.S],.B [.T 0x6388685b12a]],.B [.B [.T 0x121c4952d88,.T 0x438d4b60928,.T 0x29194c74296c],.B [.T 0x438d4b60928,.S],.B [.T 0x29194c74296c]],.B [.B [.T 0x438d4b60928,.S],.B [.S]],.B [.B [.T 0x63886852d89]]],.B [.B [.B [.T 0x1388a34a96c,.T 0x438d2a5b048,.T 0x1218e34a96c],.B [.T 0x438d2a5b048,.S],.B [.T 0x1218e34a96c]],.B [.B [.T 0x438d2a5b048,.S],.B [.S]],.B [.B [.T 0x1218e34a96c]]],.B [.B [.B [.T 0x13892a5b068,.T 0x13892a58d0c],.B [.T 0x13892a1a16c]],.B [.B [.T 0x1389234296c]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.T 0x1218e84a963,.T 0x1218e84a86b,.B [.T 0x22199095116c,.T 0x2c194863a12a,.T 0x1218e84a86c,.T 0x2c214663a12a,.T 0x1218e84a86c],.T 0x2b194863a12a,.T 0x1218e84a86b,.T 0x2b214663a12a,.T 0x1218e84a86b],.B [.T 0x1218e848d4b,.B [.T 0x22199092296c,.S,.T 0x1218e848d8a,.T 0x131d095b06a,.T 0x1218e848d8a],.B [.T 0x431d091a96c,.T 0x1218e848d8a,.T 0x131d095b06a,.T 0x1218e848d8a],.T 0x1218e848d6a,.B [.T 0x431d091ad8a,.T 0x1218e848d8a],.T 0x1218e848d6a],.B [.B [.T 0x22199092296c,.T 0x1218e84a96c,.T 0x22199092296c,.T 0x2c214c74254b,.T 0x1218e84a96c],.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.S,.T 0x1218e84a96c],.B [.T 0x1218e848d6c,.T 0x2c298e84a963,.T 0x1218e848d6c],.B [.T 0x131d0952d83,.T 0x2b298e84a983],.B [.T 0x1218e848d6c]],.B [.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.T 0x431d091b14b,.T 0x1218e84a96c],.B [.T 0x1218e848d6c,.T 0x431d091ad8a,.T 0x1218e848d6c],.B [.T 0x131d0952d83,.T 0x431d091ad8a],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b,.B [.T 0x431d091a96c,.T 0x1218e848d4c],.T 0x1218e848d4b],.B [.B [.T 0x431d091a96c,.T 0x431d091a96c],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b]],.B [.B [.T 0x1218e81a54b,.B [.T 0x22199044a96c,.S,.T 0x1218e81b12a,.T 0x131d0b60d2a,.T 0x1218e81b12a],.B [.T 0x431d034a96c,.T 0x1218e81b12a,.T 0x131d0b60d2a,.T 0x1218e81b12a],.T 0x1218e81ad2a,.B [.T 0x431d035b12a,.T 0x1218e81b12a],.T 0x1218e81ad2a],.B [.B [.T 0x22199044a96c,.S,.T 0x22314e952d84,.T 0x2c214c74254b,.S],.B [.S,.T 0x2b298e84a984,.S,.T 0x2b298e84a984],.B [.T 0x1218e81ad89,.S,.T 0x1218e81ad89],.B [.T 0x131d0a5b069,.S],.B [.T 0x1218e81ad89]],.B [.B [.T 0x431d034a96c,.T 0x431d036254b,.T 0x431d036254b,.T 0x431d036254b],.B [.T 0x1218e81ad89,.T 0x431d035b12a,.T 0x1218e81ad89],.B [.T 0x131d0a5b069,.T 0x431d035b12a],.B [.T 0x1218e81ad89]],.B [.T 0x1218e81a969,.B [.T 0x431d0352d89,.T 0x1218e81a989],.T 0x1218e81a969],.B [.B [.T 0x431d0352d89,.T 0x431d0352d89],.B [.T 0x1218e81ad89]],.B [.T 0x1218e81a969]],.B [.B [.B [.T 0x22199044a96c,.T 0x1218e84a96c,.T 0x22314e952d84,.T 0x2c214c74254b,.T 0x1218e84a96c],.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.S,.T 0x1218e84a96c],.B [.T 0x22199044a96c,.S,.T 0x1218e84a96c],.B [.S,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.S,.T 0x1218e84a96c],.B [.T 0x1218e84a96c,.S,.T 0x1218e84a96c],.B [.S,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x1218e81a96c,.T 0x2c298e84a963,.T 0x1218e81a96c],.B [.S,.T 0x2b298e84a983],.B [.T 0x1218e81a96c]],.B [.B [.T 0x131d0952d83,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.T 0x431d036254b,.T 0x1218e84a96c],.B [.T 0x1218e84a96c,.T 0x431d035b12a,.T 0x1218e84a96c],.B [.T 0x431d035b12a,.T 0x431d035b12a],.B [.T 0x1218e84a96c]],.B [.B [.T 0x1218e81a96c,.T 0x431d0352d89,.T 0x1218e81a96c],.B [.T 0x431d0352d89,.T 0x431d0352d89],.B [.T 0x1218e81a96c]],.B [.B [.T 0x131d0952d83,.T 0x431d0352d89],.B [.T 0x431d0352d89]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e81a54b,.B [.T 0x431d034a96c,.T 0x1218e81a54c],.T 0x1218e81a54b],.B [.B [.T 0x431d034a96c,.T 0x431d034a96c],.B [.T 0x1218e81a56c]],.B [.T 0x1218e81a54b]],.B [.B [.B [.T 0x431d034a96c,.T 0x431d034a96c],.B [.T 0x431d034a96c]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e81a54b]]],.B [.B [.B [.T 0x121c454254b,.B [.T 0x22198884a96c,.S,.T 0x1218e36212a,.T 0x22610a74254b,.T 0x1218e36212a],.B [.T 0x4308a84a96c,.T 0x1218e36212a,.T 0x438d824254b,.T 0x1218e36212a],.T 0x1218e35a12a,.B [.T 0x13896c1a12a,.T 0x1218e36212a],.T 0x1218e35a12a],.B [.B [.T 0x22198884a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.T 0x131d4b60d09,.S],.B [.T 0x1218e35b109]],.B [.B [.T 0x4308a84a96c,.T 0x438d824254b,.T 0x438d824254b,.T 0x63886c4254b],.B [.T 0x1218e35b109,.T 0x438d6c1212a,.T 0x1218e35b109],.B [.T 0x438d6c1212a,.T 0x431c6b6212a],.B [.T 0x1218e35b109]],.B [.T 0x1218e352d09,.B [.T 0x438d4b60909,.T 0x1218e353109],.T 0x1218e352d09],.B [.B [.T 0x13894b60d09,.T 0x13894b1b109],.B [.T 0x1218e35b109]],.B [.T 0x1218e352d09]],.B [.B [.B [.T 0x22198884a96c,.S,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.S,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x2b298e84a984],.T 0x22314e84a964,.B [.S,.S],.B [.S]],.B [.B [.S,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.S,.S,.S],.B [.S,.S],.B [.S]],.B [.B [.T 0x1218e352d88,.S,.T 0x1218e352d88],.B [.S,.S],.B [.T 0x1218e352d88]],.B [.B [.T 0x131d2a5b068,.S],.B [.S]],.B [.B [.T 0x1218e352d88]]],.B [.B [.B [.T 0x4308a84a96c,.T 0x438d824254b,.T 0x438d824254b,.T 0x63886c4254b],.B [.T 0x438d6c1212a,.T 0x438d6c1212a,.T 0x431c6b6212a],.B [.T 0x438d6c1212a,.T 0x431c6b6212a],.B [.T 0x63886b6212a]],.B [.B [.T 0x1218e352d88,.T 0x438d4b60909,.T 0x1218e352d88],.B [.T 0x438d4b60909,.T 0x431c6a5b109],.B [.T 0x1218e352d88]],.B [.B [.T 0x438d4b60909,.T 0x431c6a5b109],.B [.T 0x431c6a5b109]],.B [.B [.T 0x1218e352d88]]],.B [.B [.T 0x1218e34a968,.B [.T 0x438d2a5b048,.T 0x1218e34a988],.T 0x1218e34a968],.B [.B [.T 0x438d2a5b048,.T 0x431c6952d88],.B [.T 0x1218e34ad88]],.B [.T 0x1218e34a968]],.B [.B [.B [.T 0x13892a5b068,.T 0x13892a58d88],.B [.T 0x13892a1ad88]],.B [.B [.T 0x1218e352d88]]],.B [.B [.T 0x1218e34a968]]],.B [.B [.B [.B [.T 0x22198884a96c,.T 0x121d0952c4c,.T 0x22314e84a984,.T 0x22610a74254b,.T 0x22610a74254b],.B [.T 0x121d095096c,.T 0x22314e84a984,.T 0x4629d0952d84,.T 0x1218e84a96c],.T 0x22314e84a964,.B [.T 0x431d0952d82,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x121d091296c,.T 0x121d091296c,.T 0x4629d0952d84,.T 0x1218e84a96c],.B [.T 0x121d091296c,.S,.T 0x1218e84a96c],.B [.S,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x22198884a96c,.T 0x431d0952d82,.T 0x1218e84a96c],.B [.T 0x431d0952d82,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x431d0952d82,.S],.B [.S]],.B [.B [.T 0x1218e84a96c]]],.B [.B [.B [.T 0x121d024a96c,.T 0x121d024a96c,.T 0x4629d0952d84,.T 0x1218e84a96c],.B [.T 0x121d024a96c,.S,.T 0x1218e84a96c],.B [.S,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x121d024a96c,.S,.T 0x1218e84a96c],.B [.S,.S],.B [.T 0x1218e84a96c]],.B [.B [.S,.S],.B [.S]],.B [.B [.T 0x1218e84a96c]]],.B [.B [.B [.T 0x1388a34a96c,.T 0x431d0952d82,.T 0x1218e34a96c],.B [.T 0x431d0952d82,.T 0x2b298e84a983],.B [.T 0x1218e34a96c]],.B [.B [.T 0x431d0952d82,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x1218e34a96c]]],.B [.B [.B [.T 0x131d0952d83,.S],.B [.S]],.B [.B [.T 0x29298e852d83]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.B [.T 0x4308a84a96c,.T 0x121c484a96c,.T 0x438d824254b,.T 0x63886c4254b],.B [.T 0x121c484a96c,.T 0x438d6c1212a,.T 0x1218e84a96c],.B [.T 0x438d6c1212a,.T 0x431c6b6212a],.B [.T 0x63886b6212a]],.B [.B [.T 0x121c484a96c,.T 0x438d4b60909,.T 0x1218e84a96c],.B [.T 0x438d4b60909,.T 0x431c6a5b109],.B [.T 0x1218e84a96c]],.B [.B [.T 0x438d4b60909,.T 0x431c6a5b109],.B [.T 0x431c6a5b109]],.B [.B [.T 0x63886a5b109]]],.B [.B [.B [.T 0x1388a34a96c,.T 0x438d2a5b048,.T 0x1218e34a96c],.B [.T 0x438d2a5b048,.T 0x431c6952d88],.B [.T 0x1218e34a96c]],.B [.B [.T 0x438d2a5b048,.T 0x431c6952d88],.B [.T 0x431c6952d88]],.B [.B [.T 0x1218e34a96c]]],.B [.B [.B [.T 0x438d2a5b048,.T 0x431c6952d88],.B [.T 0x431c6952d88]],.B [.B [.T 0x431c6952d88]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.T 0x1388a34254b,.B [.T 0x6114684a96c,.T 0x1218e34254c],.T 0x1218e34254b],.B [.B [.T 0x6114684a96c,.T 0x72a12a5b043],.B [.T 0x1218e34256c]],.B [.T 0x1218e34254b]],.B [.B [.B [.T 0x6114684a96c,.T 0x72a12a5b043],.B [.T 0x431c684a96c]],.B [.B [.T 0x1218e34296c]]],.B [.B [.T 0x1218e34254b]]],.B [.B [.B [.B [.T 0x6114684a96c,.T 0x13890952c6c],.B [.T 0x13890950d6c]],.B [.B [.T 0x1389091a96c]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.T 0x1218e34254b]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair1_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 33) 8 [1, 5] (validMasks.drop 1) initPairCert1 = true := by decide +kernel

private def initPairCert2 : InitCert := .B [.B [.B [.B [.T 0x1218e84a963,.T 0x4189653a12a,.T 0x12196742543,.T 0x4189653a12a,.T 0x223a12a1988b,.T 0x4189653a12a,.T 0x41ac453a12a,.T 0x41ac453a12a,.T 0x1218e84a86b],.B [.T 0x223a12332964,.T 0x223a12332964,.T 0x223a1233288b,.T 0x223a1233288b,.B [.T 0x4308a74256c,.T 0x223a1233288c,.T 0x4614e84a962,.T 0x223a12b32984],.T 0x223a1233288b,.B [.T 0x6114674256c,.T 0x111d0958d4c],.B [.T 0x1218e848d6c]],.B [.T 0x12194b3a123,.T 0x1219474246b,.T 0x223a1233288b,.B [.T 0x4308a74256c,.T 0x1219474246c,.T 0x1328e84ad83,.T 0x1219474246c],.T 0x1219474246b,.B [.T 0x6114674256c,.T 0x1219474246c],.T 0x1219474246b],.B [.T 0x1218e848d4b,.T 0x223a1233114b,.T 0x4308a74254b,.T 0x1218e848d6a,.B [.T 0x6114674256c,.T 0x1218e848d8a],.T 0x1218e848d6a],.B [.T 0x223a1233114b,.B [.T 0x4308a74256c,.T 0x223a1233114c,.T 0x4629d0952d84,.T 0x1219474256c],.T 0x223a1233114b,.B [.T 0x6114674256c,.T 0x223a12b1998a],.B [.T 0x1218e848d6c]],.B [.T 0x4308a74254b,.B [.T 0x1218e848d6c,.T 0x6114674256c,.T 0x1218e848d6c],.B [.T 0x6114674256c,.T 0x629d0952d83],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b,.T 0x6114674254b,.T 0x1218e848d4b],.B [.T 0x6114674254b,.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b]],.B [.B [.T 0x223a0664a964,.T 0x223a0664a964,.T 0x223a0664a88b,.T 0x223a0664a88b,.B [.T 0x1208e85b12a,.T 0x223a0664a88c,.T 0x223a16c32544,.T 0x223a1664a984],.T 0x223a0664a88b,.B [.T 0x111d0b60d2a,.T 0x111d0b1a54c],.B [.T 0x111d034a96c]],.B [.T 0x223a0664a964,.T 0x223a0664a88b,.T 0x223a0664a88b,.B [.S,.T 0x223a0664a88c,.T 0x223a16c32544,.T 0x223a1664a984],.T 0x223a0664a88b,.B [.T 0x223a16c1992a,.T 0x223a1633254c],.B [.T 0x12194740d6c]],.B [.T 0x223a0664914b,.T 0x223a0664914b,.B [.T 0x4308a74296c,.T 0x223a0664914c,.T 0x4614e84a962,.S],.T 0x223a0664914b,.B [.T 0x111d0b60d2a,.T 0x111d0b1a58a],.B [.T 0x1218e81ad8a]],.B [.T 0x223a0664914b,.B [.T 0x12284742d89,.T 0x223a0664914c,.S,.S],.T 0x223a0664914b,.B [.T 0x223a16c1992a,.T 0x223a1633258a],.B [.T 0x223a0664ad8a]],.B [.B [.T 0x4308a74296c,.T 0x1208e852d89,.T 0x4614e84a962,.T 0x223a14b32584],.B [.T 0x223a0664916c,.T 0x223a14c3248b,.T 0x223a1464b08b],.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.T 0x223a0664914b,.B [.T 0x6114674296c,.S],.B [.T 0x1218e81a96c]],.B [.B [.T 0x6114674296c,.T 0x111d0a58d2c],.B [.T 0x111d0a1a56c]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x12192a59d03,.T 0x12192a3a06b,.T 0x223a0664a88b,.B [.T 0x12192a3a16c,.T 0x12192a3a06c,.T 0x13254742d83,.T 0x12192a3a06c],.T 0x12192a3a06b,.B [.T 0x223a16c1992a,.T 0x12192a3a06c],.T 0x12192a3a06b],.B [.T 0x12192740d4b,.T 0x223a0664914b,.B [.T 0x4308a74296c,.T 0x12192740d8a,.T 0x1324e85b06a,.T 0x12192740d8a],.T 0x12192740d6a,.B [.T 0x223a16c1992a,.T 0x12192740d8a],.T 0x12192740d6a],.B [.T 0x223a0664914b,.B [.T 0x12192a3a16c,.T 0x223a0664914c,.S,.T 0x12192a3a16c],.T 0x223a0664914b,.B [.T 0x13254742d83,.T 0x223a1633258a],.B [.T 0x12192740d6c]],.B [.B [.T 0x4308a74296c,.T 0x1219274296c,.T 0x223a14b61924,.T 0x1219274296c],.B [.T 0x12192740d6c,.T 0x223a14c3248b,.T 0x12192740d6c],.B [.T 0x1324e852d83,.S],.B [.T 0x12192740d6c]],.B [.T 0x12192740d4b,.B [.T 0x6114674296c,.T 0x12192740d4c],.T 0x12192740d4b],.B [.B [.T 0x6114674296c,.T 0x223a14b1992c],.B [.T 0x12192740d6c]],.B [.T 0x12192740d4b]],.B [.B [.T 0x1218e81a54b,.T 0x223a0662254b,.T 0x4308a74254b,.T 0x1218e81ad2a,.B [.T 0x111d0b60d2a,.T 0x1218e81b12a],.T 0x1218e81ad2a],.B [.T 0x223a0662254b,.B [.T 0x4308a74256c,.T 0x223a0662254c,.T 0x4629d0952d84,.S],.T 0x223a0662254b,.B [.T 0x1328e85b069,.T 0x223a1633312a],.B [.T 0x1218e81ad89]],.B [.T 0x4308a74254b,.B [.T 0x1218e81ad89,.T 0x6114e84a96c,.T 0x1218e81ad89],.B [.T 0x131d0a5b069,.S],.B [.T 0x1218e81ad89]],.B [.T 0x1218e81a969,.B [.T 0x6114674296c,.T 0x1218e81a989],.T 0x1218e81a969],.B [.B [.T 0x6114674296c,.T 0x111d0a58d89],.B [.T 0x1218e81ad89]],.B [.T 0x1218e81a969]],.B [.B [.T 0x223a0662254b,.B [.T 0x1225423a16c,.T 0x223a0662254c,.T 0x4629d0952d84,.T 0x12192a3a16c],.T 0x223a0662254b,.B [.T 0x223a16c1992a,.T 0x223a1633312a],.B [.T 0x223a0665b12a]],.B [.B [.T 0x4308a74296c,.T 0x1224474296c,.T 0x4629d0952d84,.T 0x1219274296c],.B [.T 0x223a0662256c,.S,.T 0x1219274296c],.B [.S,.S],.B [.T 0x1219274296c]],.B [.T 0x223a0662254b,.B [.T 0x6114674296c,.S],.B [.T 0x1218e81a96c]],.B [.B [.T 0x6114674296c,.T 0x223a14b19989],.B [.T 0x223a14332d89]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x4308a74254b,.B [.T 0x1208e84a96c,.T 0x223a12a6188b,.T 0x1218e84a96c],.B [.T 0x6114e84a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x1218e81a96c,.T 0x6114674296c,.T 0x1218e81a96c],.B [.T 0x6114674296c,.T 0x629d0952d83],.B [.T 0x1218e81a96c]],.B [.B [.T 0x6114674296c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e81a54b,.T 0x6114674254b,.T 0x1218e81a54b],.B [.T 0x6114674254b,.B [.T 0x1218e81a56c]],.B [.T 0x1218e81a54b]],.B [.B [.T 0x6114674254b,.B [.T 0x111d0950d6c]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e81a54b]]],.B [.B [.B [.T 0x1218654254b,.T 0x2238cc84a964,.T 0x2238cc84a88b,.T 0x2238cc84a88b,.B [.T 0x1208eb6212a,.T 0x2238cc84a88c,.T 0x223ad8642544,.T 0x272990953083],.T 0x2238cc84a88b,.B [.T 0x111d6c1a12a,.T 0x272990953083],.T 0x272990952c83],.B [.T 0x2238cc84a964,.T 0x2238cc84a88b,.T 0x2238cc84a88b,.B [.S,.T 0x2238cc84a88c,.T 0x223ad8642544,.T 0x272990953083],.T 0x2238cc84a88b,.B [.T 0x223ad833212a,.T 0x272990953083],.T 0x272990952c83],.B [.T 0x2238cc84914b,.T 0x2238cc84914b,.B [.T 0x4314e84a96c,.T 0x2238cc84914c,.S,.S],.T 0x2238cc84914b,.B [.T 0x111d6c1a12a,.T 0x111d634258a],.B [.T 0x13150952d83]],.B [.T 0x2238cc84914b,.B [.T 0x1228475b109,.T 0x2238cc84914c,.S,.S],.T 0x2238cc84914b,.B [.T 0x223ad833212a,.T 0x223ac664258a],.B [.T 0x2238cc84ad8a]],.B [.B [.T 0x1208ea5b109,.T 0x1208ea5b109,.T 0x223a96c32124,.T 0x223a96642584],.B [.T 0x2238cc84916c,.T 0x223a9864248b,.T 0x223a8c84b08b],.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.T 0x2238cc84914b,.B [.S,.S],.B [.S]],.B [.B [.T 0x111d4b60d09,.T 0x111d4b1a12c],.B [.T 0x111d434256c]],.B [.B [.T 0x111c684a96c]]],.B [.B [.T 0x2238cc84a964,.T 0x2238cc84a88b,.T 0x2238cc84a88b,.B [.S,.T 0x2238cc84a88c,.T 0x223ad8642544,.T 0x272990953083],.T 0x2238cc84a88b,.B [.T 0x223ad833212a,.T 0x272990953083],.T 0x272990952c83],.B [.T 0x2238cc84914b,.T 0x2238cc84914b,.B [.S,.T 0x2238cc84914c,.S,.S],.T 0x2238cc84914b,.B [.T 0x223ad833212a,.T 0x223ac664258a],.B [.T 0x1219271ad8a]],.B [.T 0x2238cc84914b,.B [.S,.T 0x2238cc84914c,.S,.S],.T 0x2238cc84914b,.B [.T 0x223ad833212a,.T 0x223ac664258a],.B [.T 0x2238cc84ad8a]],.B [.B [.S,.S,.T 0x223a96c32124,.T 0x223a96642584],.B [.T 0x2238cc84916c,.T 0x223a9864248b,.T 0x223a8c84b08b],.B [.S,.S],.B [.S]],.B [.T 0x2238cc84914b,.B [.S,.S],.B [.T 0x1219271a96c]],.B [.B [.T 0x223a96c19909,.T 0x223a9633212c],.B [.T 0x223a8664256c]],.B [.B [.T 0x1219271a96c]]],.B [.B [.T 0x2238cc82254b,.T 0x2238cc82254b,.B [.T 0x4308a74a96c,.T 0x2238cc82254c,.T 0x4614e84a962,.S],.T 0x2238cc82254b,.B [.T 0x111d6c1a12a,.T 0x111d634312a],.B [.T 0x1218e35b12a]],.B [.T 0x2238cc82254b,.B [.T 0x4514e84ad82,.T 0x2238cc82254c,.S,.S],.T 0x2238cc82254b,.B [.T 0x223ad833212a,.T 0x223ac664312a],.B [.T 0x2238cc85b12a]],.B [.B [.T 0x4308a74a96c,.T 0x4614e84a962,.T 0x4614e84a962,.S],.B [.T 0x2238cc82256c,.S,.S],.B [.S,.S],.B [.S]],.B [.T 0x2238cc82254b,.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x1218e352d89]],.B [.B [.T 0x111d4b60d09,.T 0x111d4b1a189],.B [.T 0x111d4342d89]],.B [.B [.T 0x1218e352d89]]],.B [.B [.T 0x2238cc82254b,.B [.T 0x1225423ad88,.T 0x2238cc82254c,.S,.S],.T 0x2238cc82254b,.B [.T 0x223ad833212a,.T 0x223ac664312a],.B [.T 0x2238cc85b12a]],.B [.B [.T 0x12244752d88,.T 0x12244752d88,.S,.S],.B [.T 0x2238cc82256c,.S,.S],.B [.S,.S],.B [.S]],.B [.T 0x2238cc82254b,.B [.S,.S],.B [.T 0x272990952d83]],.B [.B [.T 0x223a96c19909,.T 0x223a96332189],.B [.T 0x223a86642d89]],.B [.B [.T 0x2238cc852d89]]],.B [.B [.B [.T 0x4308a74a96c,.T 0x1208e952d88,.T 0x4614e84a962,.T 0x223a54b32184],.B [.T 0x1208e952d88,.T 0x223a54c3208b,.T 0x223a5464308b],.B [.S,.S],.B [.S]],.B [.B [.T 0x2238cc82296c,.T 0x223a5864114b,.T 0x223a4c86114b],.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x629d0952d83,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x629d0952d83]]],.B [.B [.T 0x2238cc82254b,.B [.T 0x6114674a96c,.S],.B [.T 0x1218e34a96c]],.B [.B [.T 0x6114674a96c,.S],.B [.S]],.B [.B [.T 0x1218e34a96c]]],.B [.B [.B [.T 0x6114674a96c,.T 0x111d2a58d0c],.B [.T 0x111d2a1a16c]],.B [.B [.T 0x111d234296c]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.T 0x12190952ce3,.T 0x12190951c6b,.T 0x2238cc84a88b,.B [.T 0x12190951d6c,.T 0x12190951c6c,.T 0x13212a3ad83,.T 0x12190951c6c],.T 0x12190951c6b,.B [.T 0x223ad833212a,.T 0x12190951c6c],.T 0x12190951c6b],.B [.T 0x12190938d4b,.T 0x2238cc84914b,.B [.S,.T 0x12190938d8a,.T 0x1321275b06a,.T 0x12190938d8a],.T 0x12190938d6a,.B [.T 0x223ad833212a,.T 0x12190938d8a],.T 0x12190938d6a],.B [.T 0x2238cc84914b,.B [.T 0x12190951d6c,.T 0x2238cc84914c,.S,.T 0x12190951d6c],.T 0x2238cc84914b,.B [.T 0x13212a3ad83,.T 0x223ac664258a],.B [.T 0x12190938d6c]],.B [.B [.T 0x1219093a96c,.T 0x1219093a96c,.T 0x223a96c32124,.T 0x1219093a96c],.B [.T 0x12190938d6c,.T 0x223a9864248b,.T 0x12190938d6c],.B [.T 0x13212752d83,.S],.B [.T 0x12190938d6c]],.B [.T 0x12190938d4b,.B [.S,.T 0x12190938d4c],.T 0x12190938d4b],.B [.B [.T 0x223a96c19909,.T 0x223a9633212c],.B [.T 0x12190938d6c]],.B [.T 0x12190938d4b]],.B [.B [.T 0x1219071a54b,.T 0x2238cc82254b,.B [.T 0x4308a74a96c,.T 0x1219071b12a,.T 0x1320eb60d2a,.T 0x1219071b12a],.T 0x1219071ad2a,.B [.T 0x223ad833212a,.T 0x1219071b12a],.T 0x1219071ad2a],.B [.T 0x2238cc82254b,.B [.S,.T 0x2238cc82254c,.S,.S],.T 0x2238cc82254b,.B [.T 0x1321475b069,.T 0x223ac664312a],.B [.T 0x1219071ad89]],.B [.B [.T 0x4308a74a96c,.S,.S,.S],.B [.T 0x1219071ad89,.S,.T 0x1219071ad89],.B [.T 0x1320ea5b069,.S],.B [.T 0x1219071ad89]],.B [.T 0x1219071a969,.B [.S,.T 0x1219071a989],.T 0x1219071a969],.B [.B [.T 0x223a96c19909,.T 0x223a96332189],.B [.T 0x1219071ad89]],.B [.T 0x1219071a969]],.B [.B [.T 0x2238cc82254b,.B [.T 0x12190951d6c,.T 0x2238cc82254c,.S,.T 0x12190951d6c],.T 0x2238cc82254b,.B [.T 0x223ad833212a,.T 0x223ac664312a],.B [.T 0x2238cc85b12a]],.B [.B [.T 0x1219093a96c,.T 0x1219093a96c,.S,.T 0x1219093a96c],.B [.T 0x2238cc82256c,.S,.T 0x1219093a96c],.B [.S,.S],.B [.T 0x1219093a96c]],.B [.T 0x2238cc82254b,.B [.S,.S],.B [.T 0x1219071a96c]],.B [.B [.T 0x13212752d83,.T 0x223a96332189],.B [.T 0x223a86642d89]],.B [.B [.T 0x1219071a96c]]],.B [.B [.B [.T 0x4308a74a96c,.T 0x1219074a96c,.T 0x223a54b61904,.T 0x1219074a96c],.B [.T 0x1219074a96c,.T 0x223a54c3208b,.T 0x1219074a96c],.B [.S,.S],.B [.T 0x1219074a96c]],.B [.B [.T 0x1219071a96c,.T 0x223a5864114b,.T 0x1219071a96c],.B [.S,.S],.B [.T 0x1219071a96c]],.B [.B [.T 0x1320e952d83,.S],.B [.S]],.B [.B [.T 0x1219071a96c]]],.B [.B [.T 0x1219071a54b,.B [.T 0x6114674a96c,.T 0x1219071a54c],.T 0x1219071a54b],.B [.B [.T 0x6114674a96c,.S],.B [.T 0x1219071a56c]],.B [.T 0x1219071a54b]],.B [.B [.B [.T 0x6114674a96c,.T 0x223a54b1990c],.B [.T 0x223a5433216c]],.B [.B [.T 0x1219071a96c]]],.B [.B [.T 0x1219071a54b]]],.B [.B [.B [.T 0x1208e54254b,.T 0x2238cc44254b,.T 0x4308a74254b,.T 0x1218e35a12a,.B [.T 0x111d6c1a12a,.T 0x1218e36212a],.T 0x1218e35a12a],.B [.T 0x2238cc44254b,.B [.T 0x4308a74256c,.T 0x2238cc44254c,.T 0x4629d0952d84,.S],.T 0x2238cc44254b,.B [.T 0x1328eb60d09,.T 0x223ac666212a],.B [.T 0x1218e35b109]],.B [.T 0x4308a74254b,.B [.T 0x1218e35b109,.T 0x6114e84a96c,.T 0x1218e35b109],.B [.T 0x131d4b60d09,.S],.B [.T 0x1218e35b109]],.B [.T 0x1218e352d09,.B [.T 0x6114e84a96c,.T 0x1218e353109],.T 0x1218e352d09],.B [.B [.T 0x111d4b60d09,.T 0x111d4b1b109],.B [.T 0x1218e35b109]],.B [.T 0x1218e352d09]],.B [.B [.T 0x2238cc44254b,.B [.S,.T 0x2238cc44254c,.T 0x4629d0952d84,.S],.T 0x2238cc44254b,.B [.T 0x223ad833212a,.T 0x223ac666212a],.B [.T 0x2238ccb6212a]],.B [.B [.T 0x4308a74296c,.T 0x4629d0952d84,.T 0x4629d0952d84,.S],.B [.T 0x2238cc44256c,.S,.S],.B [.S,.S],.B [.S]],.B [.T 0x2238cc44254b,.B [.S,.S],.B [.T 0x1218e352d88]],.B [.B [.T 0x1324ea5b068,.T 0x223a96333109],.B [.T 0x223a8665b109]],.B [.B [.T 0x1218e352d88]]],.B [.B [.T 0x4308a74254b,.B [.T 0x6114e84a96c,.T 0x6114e84a96c,.S],.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x1218e352d88,.T 0x6114e84a96c,.T 0x1218e352d88],.B [.T 0x6114e84a96c,.S],.B [.T 0x1218e352d88]],.B [.B [.T 0x131d2a5b068,.S],.B [.S]],.B [.B [.T 0x1218e352d88]]],.B [.B [.T 0x1218e34a968,.B [.T 0x6114674a96c,.T 0x1218e34a988],.T 0x1218e34a968],.B [.B [.T 0x6114674a96c,.T 0x629d0952d83],.B [.T 0x1218e34ad88]],.B [.T 0x1218e34a968]],.B [.B [.B [.T 0x6114674a96c,.T 0x111d2a58d88],.B [.T 0x111d2a1ad88]],.B [.B [.T 0x1218e352d88]]],.B [.B [.T 0x1218e34a968]]],.B [.B [.B [.T 0x2238cc44254b,.B [.T 0x12212a11d6c,.T 0x2238cc44254c,.T 0x4629d0952d84,.T 0x12190951d6c],.T 0x2238cc44254b,.B [.T 0x223ad833212a,.T 0x223ac666212a],.B [.T 0x2238ccb6212a]],.B [.B [.T 0x1221223a96c,.T 0x1221223a96c,.T 0x4629d0952d84,.T 0x1219093a96c],.B [.T 0x2238cc44256c,.S,.T 0x1219093a96c],.B [.S,.S],.B [.T 0x1219093a96c]],.B [.T 0x2238cc44254b,.B [.S,.S],.B [.T 0x1219093a96c]],.B [.B [.T 0x223a96c19909,.T 0x223a96333109],.B [.T 0x223a8665b109]],.B [.B [.T 0x2238cca5b109]]],.B [.B [.B [.T 0x4308a74a96c,.T 0x1220474a96c,.T 0x4629d0952d84,.T 0x1219074a96c],.B [.T 0x1220474a96c,.S,.T 0x1219074a96c],.B [.S,.S],.B [.T 0x1219074a96c]],.B [.B [.T 0x2238cc44296c,.S,.T 0x1219074a96c],.B [.S,.S],.B [.T 0x1219074a96c]],.B [.B [.S,.S],.B [.S]],.B [.B [.T 0x1219074a96c]]],.B [.B [.T 0x2238cc44254b,.B [.T 0x6114674a96c,.S],.B [.T 0x1218e34a96c]],.B [.B [.T 0x6114674a96c,.S],.B [.S]],.B [.B [.T 0x1218e34a96c]]],.B [.B [.B [.T 0x6114674a96c,.T 0x223a54b19988],.B [.T 0x223a54332d88]],.B [.B [.T 0x223a46652d88]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.T 0x4308a74254b,.B [.T 0x1208e84a96c,.T 0x223a12a6188b,.T 0x1218e84a96c],.B [.T 0x6114e84a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x1208e84a96c,.T 0x223a12c3114b,.T 0x1218e84a96c],.B [.T 0x6114e84a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x6114e84a96c,.S],.B [.S]],.B [.B [.T 0x1218e84a96c]]],.B [.B [.B [.T 0x111c654a96c,.T 0x6114674a96c,.T 0x1218e34a96c],.B [.T 0x6114674a96c,.T 0x629d0952d83],.B [.T 0x1218e34a96c]],.B [.B [.T 0x6114674a96c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x1218e34a96c]]],.B [.B [.B [.T 0x6114674a96c,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x629d0952d83]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.T 0x111c654254b,.T 0x6114674254b,.T 0x1218e34254b],.B [.T 0x6114674254b,.B [.T 0x1218e34256c]],.B [.T 0x1218e34254b]],.B [.B [.T 0x6114674254b,.B [.S]],.B [.B [.T 0x1218e34296c]]],.B [.B [.T 0x1218e34254b]]],.B [.B [.B [.T 0x6114674254b,.B [.T 0x111d0950d6c]],.B [.B [.T 0x111d091a96c]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.T 0x1218e34254b]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair2_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 34) 8 [2, 5] (validMasks.drop 2) initPairCert2 = true := by decide +kernel

private def initPairCert3 : InitCert := .B [.B [.B [.T 0x1218653a12a,.B [.T 0x22198e84a964,.T 0x22198e84a88b,.T 0x22198e84a88b,.T 0x2b194863a12a,.T 0x22198e84a88b,.T 0x2b214663a12a,.B [.T 0x22198e84a96c]],.B [.T 0x22198e84914b,.T 0x22198e84914b,.B [.T 0x41894b61d09,.T 0x22198e84914c,.T 0x41b04a59d09,.T 0x1314e84a983],.T 0x22198e84914b,.B [.T 0x112d833a12a,.T 0x1314e84a983],.T 0x1314e84a963],.B [.T 0x22198e84914b,.B [.T 0x12284b61d09,.T 0x22198e84914c,.T 0x4331d092296c,.T 0x2b298e84a984],.T 0x22198e84914b,.B [.T 0x225b0663a12a,.T 0x2258cc74258a],.B [.T 0x150ca74256c]],.B [.B [.T 0x12094b61d09,.T 0x12094b61d09,.T 0x41b04a59d09,.T 0x610ce84b14b],.B [.T 0x22198e84916c,.T 0x41ad8251d09,.T 0x150ca74256c],.B [.T 0x41ad8251d09,.T 0x629d0952d83],.B [.T 0x150ca74256c]],.B [.T 0x22198e84914b,.B [.T 0x41a96c11d09,.S],.B [.T 0x1314e84a96c]],.B [.B [.T 0x11296c19d09,.T 0x1129633a12c],.B [.T 0x1128674256c]],.B [.B [.T 0x110ce84a96c]]],.B [.B [.T 0x22198e84a964,.T 0x22198e84a88b,.T 0x22198e84a88b,.T 0x2b194863a12a,.T 0x22198e84a88b,.T 0x2b214663a12a,.B [.T 0x22198e84a96c]],.B [.T 0x22198e84914b,.T 0x22198e84914b,.B [.T 0x4331d092296c,.T 0x22198e84914c,.T 0x4331d092296c,.T 0x2b298e84a984],.T 0x22198e84914b,.B [.T 0x225b0663a12a,.T 0x2258cc74258a],.B [.T 0x1314e852d83]],.B [.T 0x22198e84914b,.B [.T 0x4331d092296c,.T 0x22198e84914c,.T 0x4331d092296c,.T 0x2b298e84a984],.T 0x22198e84914b,.B [.T 0x225b0663a12a,.T 0x2258cc74258a],.B [.T 0x22198e84ad8a]],.B [.B [.T 0x4331d092296c,.T 0x4331d092296c,.T 0x2252d863a124,.T 0x2252cc742584],.B [.T 0x22198e84916c,.T 0x22530c74248b,.T 0x22518e84b08b],.B [.T 0x4331d092296c,.S],.B [.T 0x2a194c74256c]],.B [.T 0x22198e84914b,.B [.T 0x4331d092296c,.S],.B [.S]],.B [.B [.T 0x2252d8331d09,.T 0x2252c663a12c],.B [.T 0x2250cc74256c]],.B [.B [.T 0x22198e84a96c]]],.B [.B [.T 0x22198e82254b,.T 0x22198e82254b,.B [.T 0x41892a5b0e8,.T 0x22198e82254c,.T 0x41b04952ce8,.T 0x610ce86254b],.T 0x22198e82254b,.B [.T 0x112d833a12a,.T 0x112c674312a],.B [.T 0x1314e84ad83]],.B [.T 0x22198e82254b,.B [.T 0x4331d044a96c,.T 0x22198e82254c,.T 0x4331d044a96c,.T 0x2b298e84a984],.T 0x22198e82254b,.B [.T 0x225b0663a12a,.T 0x2258cc74312a],.B [.T 0x1314e84ad83]],.B [.B [.T 0x41892a5b0e8,.T 0x41b04952ce8,.T 0x41b04952ce8,.T 0x610ce86254b],.B [.T 0x22198e82256c,.T 0x41ad824a8e8,.T 0x1314e84ad83],.B [.T 0x41ad824a8e8,.S],.B [.T 0x1314e84ad83]],.B [.T 0x22198e82254b,.B [.T 0x41a96c124e8,.T 0x1314e84a983],.T 0x1314e84a963],.B [.B [.T 0x11296c19d09,.T 0x1129633a189],.B [.T 0x1314e84ad83]],.B [.T 0x1314e84a963]],.B [.B [.T 0x22198e82254b,.B [.T 0x1225425b0e8,.T 0x22198e82254c,.T 0x4331d044a96c,.T 0x2b298e84a984],.T 0x22198e82254b,.B [.T 0x225b0663a12a,.T 0x2258cc74312a],.B [.T 0x22198e85b12a]],.B [.B [.T 0x12244a5b0e8,.T 0x12244a5b0e8,.T 0x4331d044a96c,.S],.B [.T 0x22198e82256c,.T 0x4331d044a96c,.S],.B [.T 0x4331d044a96c,.S],.B [.S]],.B [.T 0x22198e82254b,.B [.T 0x43254b608e8,.T 0x2b298e84a983],.B [.T 0x148ca74296c]],.B [.B [.T 0x2252d8331d09,.T 0x2252c663a189],.B [.T 0x2250cc742d89]],.B [.B [.T 0x148ca74296c]]],.B [.B [.B [.T 0x12092a5b0e8,.T 0x12092a5b0e8,.T 0x41b04952ce8,.T 0x610ce86254b],.B [.T 0x12092a5b0e8,.T 0x41ad824a8e8,.T 0x224a8c74308b],.B [.T 0x41ad824a8e8,.S],.B [.T 0x610ce85b12a]],.B [.B [.T 0x22198e82296c,.T 0x41a96c124e8,.T 0x148ca74296c],.B [.T 0x41a96c124e8,.T 0x629d0952d83],.B [.T 0x148ca74296c]],.B [.B [.T 0x41a96c124e8,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x148ca74296c]]],.B [.B [.T 0x22198e82254b,.B [.T 0x41a54b608e8,.S],.B [.T 0x1314e84a96c]],.B [.B [.T 0x41a54b608e8,.S],.B [.S]],.B [.B [.T 0x1314e84a96c]]],.B [.B [.B [.T 0x11254b60ce8,.T 0x11254b19d0c],.B [.T 0x1125433a16c]],.B [.B [.T 0x1124674296c]]],.B [.B [.B [.T 0x110ce84a96c]]]],.B [.B [.B [.T 0x22198e84a964,.T 0x22198e84a88b,.T 0x22198e84a88b,.T 0x2b194863a12a,.T 0x22198e84a88b,.T 0x2b214663a12a,.B [.T 0x12190950d6c]],.B [.T 0x22198e84914b,.T 0x22198e84914b,.B [.T 0x4331d092296c,.T 0x22198e84914c,.T 0x4331d092296c,.T 0x2b298e84a984],.T 0x22198e84914b,.B [.T 0x225b0663a12a,.T 0x2258cc74258a],.B [.T 0x1219091ad8a]],.B [.T 0x22198e84914b,.B [.T 0x4331d092296c,.T 0x22198e84914c,.T 0x4331d092296c,.T 0x2b298e84a984],.T 0x22198e84914b,.B [.T 0x225b0663a12a,.T 0x2258cc74258a],.B [.T 0x22198e84ad8a]],.B [.B [.T 0x4331d092296c,.T 0x4331d092296c,.T 0x2252d863a124,.T 0x2252cc742584],.B [.T 0x22198e84916c,.T 0x22530c74248b,.T 0x22518e84b08b],.B [.T 0x4331d092296c,.S],.B [.T 0x2a194c74256c]],.B [.T 0x22198e84914b,.B [.T 0x4331d092296c,.S],.B [.T 0x1219091a96c]],.B [.B [.T 0x2252d8331d09,.T 0x2252c663a12c],.B [.T 0x2250cc74256c]],.B [.B [.T 0x1219091a96c]]],.B [.B [.T 0x22198e82254b,.T 0x22198e82254b,.B [.T 0x4331d044a96c,.T 0x22198e82254c,.T 0x4331d044a96c,.T 0x2b298e84a984],.T 0x22198e82254b,.B [.T 0x225b0663a12a,.T 0x2258cc74312a],.B [.T 0x1219035b12a]],.B [.T 0x22198e82254b,.B [.T 0x4331d044a96c,.T 0x22198e82254c,.T 0x4331d044a96c,.T 0x2b298e84a984],.T 0x22198e82254b,.B [.T 0x225b0663a12a,.T 0x2258cc74312a],.B [.T 0x22198e85b12a]],.B [.B [.T 0x4331d044a96c,.T 0x4331d044a96c,.T 0x4331d044a96c,.S],.B [.T 0x22198e82256c,.T 0x4331d044a96c,.S],.B [.T 0x4331d044a96c,.S],.B [.S]],.B [.T 0x22198e82254b,.B [.T 0x4331d044a96c,.T 0x2b298e84a983],.B [.T 0x1314e952d83]],.B [.B [.T 0x2252d8331d09,.T 0x2252c663a189],.B [.T 0x2250cc742d89]],.B [.B [.T 0x1314e952d83]]],.B [.B [.T 0x22198e82254b,.B [.T 0x4331d044a96c,.T 0x22198e82254c,.T 0x4331d044a96c,.T 0x2b298e84a984],.T 0x22198e82254b,.B [.T 0x225b0663a12a,.T 0x2258cc74312a],.B [.T 0x22198e85b12a]],.B [.B [.T 0x4331d044a96c,.T 0x4331d044a96c,.T 0x4331d044a96c,.S],.B [.T 0x22198e82256c,.T 0x4331d044a96c,.S],.B [.T 0x4331d044a96c,.S],.B [.S]],.B [.T 0x22198e82254b,.B [.T 0x4331d044a96c,.T 0x2b298e84a983],.B [.S]],.B [.B [.T 0x2252d8331d09,.T 0x2252c663a189],.B [.T 0x2250cc742d89]],.B [.B [.T 0x22198e852d89]]],.B [.B [.B [.T 0x4331d044a96c,.T 0x4331d044a96c,.T 0x224a96c31d04,.T 0x224a9663a184],.B [.T 0x4331d044a96c,.T 0x224a9863a08b,.T 0x224a8c74308b],.B [.T 0x4331d044a96c,.S],.B [.S]],.B [.B [.T 0x22198e82296c,.T 0x224b0c74114b,.T 0x22498e86114b],.B [.T 0x4331d044a96c,.S],.B [.T 0x29194c74296c]],.B [.B [.T 0x4331d044a96c,.S],.B [.S]],.B [.B [.T 0x29194c74296c]]],.B [.B [.T 0x22198e82254b,.B [.T 0x4331d044a96c,.S],.B [.T 0x1219034a96c]],.B [.B [.T 0x4331d044a96c,.S],.B [.S]],.B [.B [.T 0x1219034a96c]]],.B [.B [.B [.T 0x224a96c198e8,.T 0x224a96331d0c],.B [.T 0x224a8663a16c]],.B [.B [.T 0x2248cc74296c]]],.B [.B [.B [.T 0x1219034a96c]]]],.B [.B [.B [.T 0x1208e54254b,.T 0x22198e44254b,.B [.T 0x4308a84a96c,.T 0x22198e44254c,.T 0x41b0484a967,.T 0x610cec4254b],.T 0x22198e44254b,.B [.T 0x112d833a12a,.T 0x112c676212a],.B [.T 0x12186b6212a]],.B [.T 0x22198e44254b,.B [.T 0x4514e84ad82,.T 0x22198e44254c,.T 0x4331c884a96c,.T 0x2b298e84a984],.T 0x22198e44254b,.B [.T 0x225b0663a12a,.T 0x2258cc76212a],.B [.T 0x22198eb6212a]],.B [.B [.T 0x4308a84a96c,.T 0x41b0484a967,.T 0x41b0484a967,.T 0x610cec4254b],.B [.T 0x22198e44256c,.T 0x41ad8242547,.S],.B [.T 0x41ad8242547,.S],.B [.T 0x610ceb6212a]],.B [.T 0x22198e44254b,.B [.T 0x41a96c12127,.S],.B [.T 0x1314e852d83]],.B [.B [.T 0x11296c19d09,.T 0x1129633b109],.B [.T 0x1128675b109]],.B [.B [.T 0x1314e852d83]]],.B [.B [.T 0x22198e44254b,.B [.T 0x4331c884a96c,.T 0x22198e44254c,.T 0x4331c884a96c,.T 0x2b298e84a984],.T 0x22198e44254b,.B [.T 0x225b0663a12a,.T 0x2258cc76212a],.B [.T 0x22198eb6212a]],.B [.B [.T 0x4494e852d82,.T 0x4331c884a96c,.T 0x4331c884a96c,.S],.B [.T 0x22198e44256c,.T 0x4331c884a96c,.S],.B [.T 0x4331c884a96c,.S],.B [.S]],.B [.T 0x22198e44254b,.B [.T 0x4331c884a96c,.S],.B [.T 0x1314e852d83]],.B [.B [.T 0x2252d8331d09,.T 0x2252c663b109],.B [.T 0x2250cc75b109]],.B [.B [.T 0x1314e852d83]]],.B [.B [.B [.T 0x4308a84a96c,.T 0x41b0484a967,.T 0x41b0484a967,.T 0x610cec4254b],.B [.T 0x41ad8242547,.T 0x41ad8242547,.S],.B [.T 0x41ad8242547,.S],.B [.T 0x610ceb6212a]],.B [.B [.T 0x22198e44296c,.T 0x41a96c12127,.T 0x1314e852d83],.B [.T 0x41a96c12127,.S],.B [.T 0x1314e852d83]],.B [.B [.T 0x41a96c12127,.S],.B [.S]],.B [.B [.T 0x1314e852d83]]],.B [.B [.T 0x22198e44254b,.B [.T 0x41a54b60907,.T 0x1314e84a983],.T 0x1314e84a963],.B [.B [.T 0x41a54b60907,.T 0x629d0952d83],.B [.T 0x1314e84ad83]],.B [.T 0x1314e84a963]],.B [.B [.B [.T 0x11254b60ce8,.T 0x11254b19d88],.B [.T 0x1125433ad88]],.B [.B [.T 0x1314e852d83]]],.B [.B [.T 0x1314e84a963]]],.B [.B [.B [.T 0x22198e44254b,.B [.T 0x12212a12d87,.T 0x22198e44254c,.T 0x4331c884a96c,.T 0x2b298e84a984],.T 0x22198e44254b,.B [.T 0x225b0663a12a,.T 0x2258cc76212a],.B [.T 0x22198eb6212a]],.B [.B [.T 0x12212252d87,.T 0x12212252d87,.T 0x4331c884a96c,.S],.B [.T 0x22198e44256c,.T 0x4331c884a96c,.S],.B [.T 0x4331c884a96c,.S],.B [.S]],.B [.T 0x22198e44254b,.B [.T 0x43212a5b047,.S],.B [.S]],.B [.B [.T 0x2252d8331d09,.T 0x2252c663b109],.B [.T 0x2250cc75b109]],.B [.B [.T 0x22198ea5b109]]],.B [.B [.B [.T 0x12204952d87,.T 0x12204952d87,.T 0x4331c884a96c,.S],.B [.T 0x12204952d87,.T 0x4331c884a96c,.S],.B [.T 0x4331c884a96c,.S],.B [.S]],.B [.B [.T 0x22198e44296c,.T 0x4331c884a96c,.S],.B [.T 0x4331c884a96c,.S],.B [.S]],.B [.B [.T 0x4331c884a96c,.S],.B [.S]],.B [.B [.S]]],.B [.B [.T 0x22198e44254b,.B [.T 0x43212a5b047,.T 0x2b298e84a983],.B [.T 0x140ca74a96c]],.B [.B [.T 0x43212a5b047,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x140ca74a96c]]],.B [.B [.B [.T 0x224a96c198e8,.T 0x224a96331d88],.B [.T 0x224a8663ad88]],.B [.B [.T 0x2248cc752d88]]],.B [.B [.B [.T 0x140ca74a96c]]]],.B [.B [.B [.B [.T 0x4308a84a96c,.T 0x12090952d87,.T 0x41b0484a967,.T 0x610cec4254b],.B [.T 0x12090952d87,.T 0x41ad8242547,.T 0x22425463b08b],.B [.T 0x41ad8242547,.S],.B [.T 0x610ceb6212a]],.B [.B [.T 0x12090952d87,.T 0x41a96c12127,.T 0x22424c76114b],.B [.T 0x41a96c12127,.S],.B [.S]],.B [.B [.T 0x41a96c12127,.S],.B [.S]],.B [.B [.T 0x610cea5b109]]],.B [.B [.B [.T 0x110ce54a96c,.T 0x41a54b60907,.T 0x140ca74a96c],.B [.T 0x41a54b60907,.T 0x629d0952d83],.B [.T 0x140ca74a96c]],.B [.B [.T 0x41a54b60907,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x140ca74a96c]]],.B [.B [.B [.T 0x41a54b60907,.T 0x629d0952d83],.B [.T 0x629d0952d83]],.B [.B [.T 0x629d0952d83]]],.B [.B [.B [.T 0x140ca74a96c]]]],.B [.B [.B [.T 0x110ce54254b,.B [.T 0x6114684a96c,.S],.B [.T 0x1218684a96c]],.B [.B [.T 0x6114684a96c,.S],.B [.S]],.B [.B [.T 0x1218684a96c]]],.B [.B [.B [.T 0x6114684a96c,.S],.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x1218684a96c]]]],.B [.B [.B [.B [.T 0x6114684a96c,.T 0x11212a58cec],.B [.T 0x11212a19d6c]],.B [.B [.T 0x1121233a96c]]],.B [.B [.B [.T 0x1120674a96c]]]],.B [.B [.B [.B [.T 0x1218684a96c]]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair3_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 36) 8 [4, 5] (validMasks.drop 3) initPairCert3 = true := by decide +kernel

private def initPairCert4 : InitCert := .B [.B [.B [.B [.T 0x1218e84a963,.T 0x1218e84a86b,.T 0x22198e84a88b,.T 0x2b194863a12a,.T 0x1218e84a86b,.T 0x2b214663a12a,.T 0x1218e84a86b],.B [.T 0x1218e848d4b,.T 0x22198e84914b,.B [.T 0x431d091a96c,.T 0x1218e848d8a,.T 0x131d095b06a,.T 0x1218e848d8a],.T 0x1218e848d6a,.B [.T 0x225b0663a12a,.T 0x1218e848d8a],.T 0x1218e848d6a],.B [.T 0x22198e84914b,.B [.T 0x1218e84a96c,.T 0x22198e84914c,.T 0x4331d092296c,.T 0x1218e84a96c],.T 0x22198e84914b,.B [.T 0x131d0952d83,.T 0x2258cc74258a],.B [.T 0x1218e848d6c]],.B [.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.T 0x2252d863a124,.T 0x1218e84a96c],.B [.T 0x1218e848d6c,.T 0x22530c74248b,.T 0x1218e848d6c],.B [.T 0x131d0952d83,.T 0x431d091ad8a],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b,.B [.T 0x431d091a96c,.T 0x1218e848d4c],.T 0x1218e848d4b],.B [.B [.T 0x2252d8331d09,.T 0x2252c663a12c],.B [.T 0x1218e848d6c]],.B [.T 0x1218e848d4b]],.B [.B [.T 0x1218e81a54b,.T 0x22198e82254b,.B [.T 0x431d034a96c,.T 0x1218e81b12a,.T 0x131d0b60d2a,.T 0x1218e81b12a],.T 0x1218e81ad2a,.B [.T 0x225b0663a12a,.T 0x1218e81b12a],.T 0x1218e81ad2a],.B [.T 0x22198e82254b,.B [.T 0x4331d044a96c,.T 0x22198e82254c,.T 0x4331d044a96c,.T 0x2b298e84a984],.T 0x22198e82254b,.B [.T 0x131d0a5b069,.T 0x2258cc74312a],.B [.T 0x1218e81ad89]],.B [.B [.T 0x431d034a96c,.T 0x431d036254b,.T 0x431d036254b,.T 0x431d036254b],.B [.T 0x1218e81ad89,.T 0x431d035b12a,.T 0x1218e81ad89],.B [.T 0x131d0a5b069,.T 0x431d035b12a],.B [.T 0x1218e81ad89]],.B [.T 0x1218e81a969,.B [.T 0x431d0352d89,.T 0x1218e81a989],.T 0x1218e81a969],.B [.B [.T 0x2252d8331d09,.T 0x2252c663a189],.B [.T 0x1218e81ad89]],.B [.T 0x1218e81a969]],.B [.B [.T 0x22198e82254b,.B [.T 0x1218e84a96c,.T 0x22198e82254c,.T 0x4331d044a96c,.T 0x1218e84a96c],.T 0x22198e82254b,.B [.T 0x225b0663a12a,.T 0x2258cc74312a],.B [.T 0x22198e85b12a]],.B [.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.T 0x4331d044a96c,.T 0x1218e84a96c],.B [.T 0x22198e82256c,.T 0x4331d044a96c,.T 0x1218e84a96c],.B [.T 0x4331d044a96c,.S],.B [.T 0x1218e84a96c]],.B [.T 0x22198e82254b,.B [.T 0x4331d044a96c,.T 0x2b298e84a983],.B [.T 0x1218e81a96c]],.B [.B [.T 0x131d0952d83,.T 0x2252c663a189],.B [.T 0x2250cc742d89]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.T 0x224a96c31d04,.T 0x1218e84a96c],.B [.T 0x1218e84a96c,.T 0x224a9863a08b,.T 0x1218e84a96c],.B [.T 0x431d035b12a,.T 0x431d035b12a],.B [.T 0x1218e84a96c]],.B [.B [.T 0x1218e81a96c,.T 0x224b0c74114b,.T 0x1218e81a96c],.B [.T 0x431d0352d89,.T 0x431d0352d89],.B [.T 0x1218e81a96c]],.B [.B [.T 0x131d0952d83,.T 0x431d0352d89],.B [.T 0x431d0352d89]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e81a54b,.B [.T 0x431d034a96c,.T 0x1218e81a54c],.T 0x1218e81a54b],.B [.B [.T 0x431d034a96c,.T 0x431d034a96c],.B [.T 0x1218e81a56c]],.B [.T 0x1218e81a54b]],.B [.B [.B [.T 0x224a96c198e8,.T 0x224a96331d0c],.B [.T 0x224a8663a16c]],.B [.B [.T 0x1218e81a96c]]],.B [.B [.T 0x1218e81a54b]]],.B [.B [.B [.T 0x1218e34254b,.T 0x22198e44254b,.B [.T 0x4308a84a96c,.T 0x1218e36212a,.T 0x131d6c1a12a,.T 0x1218e36212a],.T 0x1218e35a12a,.B [.T 0x225b0663a12a,.T 0x1218e36212a],.T 0x1218e35a12a],.B [.T 0x22198e44254b,.B [.T 0x4331c884a96c,.T 0x22198e44254c,.T 0x4331c884a96c,.T 0x2b298e84a984],.T 0x22198e44254b,.B [.T 0x131d4b60d09,.T 0x2258cc76212a],.B [.T 0x1218e35b109]],.B [.B [.T 0x4308a84a96c,.T 0x431c6c4254b,.T 0x431c6c4254b,.T 0x431c6c4254b],.B [.T 0x1218e35b109,.T 0x431c6b6212a,.T 0x1218e35b109],.B [.T 0x131d4b60d09,.T 0x431c6b6212a],.B [.T 0x1218e35b109]],.B [.T 0x1218e352d09,.B [.T 0x431c6a5b109,.T 0x1218e353109],.T 0x1218e352d09],.B [.B [.T 0x2252d8331d09,.T 0x2252c663b109],.B [.T 0x1218e35b109]],.B [.T 0x1218e352d09]],.B [.B [.T 0x22198e44254b,.B [.T 0x4331c884a96c,.T 0x22198e44254c,.T 0x4331c884a96c,.T 0x2b298e84a984],.T 0x22198e44254b,.B [.T 0x225b0663a12a,.T 0x2258cc76212a],.B [.T 0x22198eb6212a]],.B [.B [.T 0x4331c884a96c,.T 0x4331c884a96c,.T 0x4331c884a96c,.S],.B [.T 0x22198e44256c,.T 0x4331c884a96c,.S],.B [.T 0x4331c884a96c,.S],.B [.S]],.B [.T 0x22198e44254b,.B [.T 0x4331c884a96c,.S],.B [.T 0x1218e352d88]],.B [.B [.T 0x131d2a5b068,.T 0x2252c663b109],.B [.T 0x2250cc75b109]],.B [.B [.T 0x1218e352d88]]],.B [.B [.B [.T 0x4308a84a96c,.T 0x431c6c4254b,.T 0x431c6c4254b,.T 0x431c6c4254b],.B [.T 0x431c6b6212a,.T 0x431c6b6212a,.T 0x431c6b6212a],.B [.T 0x431c6b6212a,.T 0x431c6b6212a],.B [.T 0x431c6b6212a]],.B [.B [.T 0x1218e352d88,.T 0x431c6a5b109,.T 0x1218e352d88],.B [.T 0x431c6a5b109,.T 0x431c6a5b109],.B [.T 0x1218e352d88]],.B [.B [.T 0x131d2a5b068,.T 0x431c6a5b109],.B [.T 0x431c6a5b109]],.B [.B [.T 0x1218e352d88]]],.B [.B [.T 0x1218e34a968,.B [.T 0x431c6952d88,.T 0x1218e34a988],.T 0x1218e34a968],.B [.B [.T 0x431c6952d88,.T 0x431c6952d88],.B [.T 0x1218e34ad88]],.B [.T 0x1218e34a968]],.B [.B [.B [.T 0x224a96c198e8,.T 0x224a96331d88],.B [.T 0x224a8663ad88]],.B [.B [.T 0x1218e352d88]]],.B [.B [.T 0x1218e34a968]]],.B [.B [.B [.T 0x22198e44254b,.B [.T 0x1218e84a96c,.T 0x22198e44254c,.T 0x4331c884a96c,.T 0x1218e84a96c],.T 0x22198e44254b,.B [.T 0x225b0663a12a,.T 0x2258cc76212a],.B [.T 0x22198eb6212a]],.B [.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.T 0x4331c884a96c,.T 0x1218e84a96c],.B [.T 0x22198e44256c,.T 0x4331c884a96c,.T 0x1218e84a96c],.B [.T 0x4331c884a96c,.S],.B [.T 0x1218e84a96c]],.B [.T 0x22198e44254b,.B [.T 0x4331c884a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x2252d8331d09,.T 0x2252c663b109],.B [.T 0x2250cc75b109]],.B [.B [.T 0x22198ea5b109]]],.B [.B [.B [.T 0x1218e84a96c,.T 0x1218e84a96c,.T 0x4331c884a96c,.T 0x1218e84a96c],.B [.T 0x1218e84a96c,.T 0x4331c884a96c,.T 0x1218e84a96c],.B [.T 0x4331c884a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x22198e44296c,.T 0x4331c884a96c,.T 0x1218e84a96c],.B [.T 0x4331c884a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x4331c884a96c,.S],.B [.S]],.B [.B [.T 0x1218e84a96c]]],.B [.B [.T 0x22198e44254b,.B [.T 0x4331c884a96c,.T 0x2b298e84a983],.B [.T 0x1218e34a96c]],.B [.B [.T 0x4331c884a96c,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x1218e34a96c]]],.B [.B [.B [.T 0x131d0952d83,.T 0x224a96331d88],.B [.T 0x224a8663ad88]],.B [.B [.T 0x2248cc752d88]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.B [.T 0x4308a84a96c,.T 0x1218e84a96c,.T 0x224254b618e4,.T 0x1218e84a96c],.B [.T 0x1218e84a96c,.T 0x224254c31c8b,.T 0x1218e84a96c],.B [.T 0x431c6b6212a,.T 0x431c6b6212a],.B [.T 0x1218e84a96c]],.B [.B [.T 0x1218e84a96c,.T 0x22425863914b,.T 0x1218e84a96c],.B [.T 0x431c6a5b109,.T 0x431c6a5b109],.B [.T 0x1218e84a96c]],.B [.B [.T 0x431c6a5b109,.T 0x431c6a5b109],.B [.T 0x431c6a5b109]],.B [.B [.T 0x1218e84a96c]]],.B [.B [.B [.T 0x1218e34a96c,.T 0x22430c72254b,.T 0x1218e34a96c],.B [.T 0x431c6952d88,.T 0x431c6952d88],.B [.T 0x1218e34a96c]],.B [.B [.T 0x431c6952d88,.T 0x431c6952d88],.B [.T 0x431c6952d88]],.B [.B [.T 0x1218e34a96c]]],.B [.B [.B [.T 0x131d0952d83,.T 0x431c6952d88],.B [.T 0x431c6952d88]],.B [.B [.T 0x431c6952d88]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.T 0x1218e34254b,.B [.T 0x6114684a96c,.T 0x1218e34254c],.T 0x1218e34254b],.B [.B [.T 0x6114684a96c,.T 0x431c684a96c],.B [.T 0x1218e34256c]],.B [.T 0x1218e34254b]],.B [.B [.B [.T 0x6114684a96c,.T 0x431c684a96c],.B [.T 0x431c684a96c]],.B [.B [.T 0x1218e34296c]]],.B [.B [.T 0x1218e34254b]]],.B [.B [.B [.B [.T 0x6114684a96c,.T 0x224254b198ec],.B [.T 0x224254331d6c]],.B [.B [.T 0x22424663a96c]]],.B [.B [.B [.T 0x1218e34a96c]]]],.B [.B [.B [.T 0x1218e34254b]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair4_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 37) 8 [5, 5] (validMasks.drop 4) initPairCert4 = true := by decide +kernel

private def initPairCert5 : InitCert := .B [.B [.B [.B [.T 0x1218674254b,.T 0x122c453a12a,.T 0x1209653a12a,.T 0x1209653a12a,.B [.T 0x112d833a12a,.T 0x12186c3a12a],.T 0x12186b3a12a],.B [.T 0x22198874254b,.B [.T 0x4308a74256c,.T 0x22198874254c,.T 0x43310e84a96c,.T 0x2b298e84a984],.T 0x22198874254b,.B [.T 0x13296c19d09,.T 0x2258ccc3a12a],.B [.T 0x12186b61d09]],.B [.T 0x4308a74254b,.B [.T 0x12186b61d09,.T 0x41ad823a12a,.T 0x12186b61d09],.B [.T 0x41ad823a12a,.T 0x430d6c3a12a],.B [.T 0x12186b61d09]],.B [.T 0x12186a59d09,.B [.T 0x41a96c11d09,.T 0x12186a61d09],.T 0x12186a59d09],.B [.B [.T 0x11296c19d09,.T 0x11296361d09],.B [.T 0x12186b61d09]],.B [.T 0x12186a59d09]],.B [.B [.T 0x22198874254b,.B [.T 0x43310e84a96c,.T 0x22198874254c,.T 0x43310e84a96c,.T 0x2b298e84a984],.T 0x22198874254b,.B [.T 0x225b0663a12a,.T 0x2258ccc3a12a],.B [.T 0x221996c3a12a]],.B [.B [.T 0x4308a74296c,.T 0x43310e84a96c,.T 0x43310e84a96c,.S],.B [.T 0x22198874256c,.T 0x43310e84a96c,.S],.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.T 0x22198874254b,.B [.T 0x43310e84a96c,.S],.B [.T 0x12186a5b0e8]],.B [.B [.T 0x13254b60ce8,.T 0x2252c6661d09],.B [.T 0x2250ccb61d09]],.B [.B [.T 0x12186a5b0e8]]],.B [.B [.T 0x4308a74254b,.B [.T 0x41ad823a12a,.T 0x41ad823a12a,.T 0x430d6c3a12a],.B [.T 0x41ad823a12a,.T 0x430d6c3a12a],.B [.T 0x610d6c3a12a]],.B [.B [.T 0x12186a5b0e8,.T 0x41a96c11d09,.T 0x12186a5b0e8],.B [.T 0x41a96c11d09,.T 0x430d4b61d09],.B [.T 0x12186a5b0e8]],.B [.B [.T 0x41a96c11d09,.T 0x430d4b61d09],.B [.T 0x430d4b61d09]],.B [.B [.T 0x12186a5b0e8]]],.B [.B [.T 0x12186952ce8,.B [.T 0x41a54b608e8,.T 0x121869530e8],.T 0x12186952ce8],.B [.B [.T 0x41a54b608e8,.T 0x430d2a5b0e8],.B [.T 0x1218695b0e8]],.B [.T 0x12186952ce8]],.B [.B [.B [.T 0x11254b60ce8,.T 0x11254b1b0e8],.B [.T 0x1125435b0e8]],.B [.B [.T 0x12186a5b0e8]]],.B [.B [.T 0x12186952ce8]]],.B [.B [.B [.T 0x22198874254b,.B [.T 0x43310e84a96c,.T 0x22198874254c,.T 0x43310e84a96c,.T 0x2b298e84a984],.T 0x22198874254b,.B [.T 0x225b0663a12a,.T 0x2258ccc3a12a],.B [.T 0x221996c3a12a]],.B [.B [.T 0x43310e84a96c,.T 0x43310e84a96c,.T 0x43310e84a96c,.S],.B [.T 0x22198874256c,.T 0x43310e84a96c,.S],.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.T 0x22198874254b,.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.B [.T 0x2252d8331d09,.T 0x2252c6661d09],.B [.T 0x2250ccb61d09]],.B [.B [.T 0x221994b61d09]]],.B [.B [.B [.T 0x4308a74a96c,.T 0x43310e84a96c,.T 0x43310e84a96c,.S],.B [.T 0x43310e84a96c,.T 0x43310e84a96c,.S],.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.B [.T 0x22198874296c,.T 0x43310e84a96c,.S],.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.B [.S]]],.B [.B [.T 0x22198874254b,.B [.T 0x43310e84a96c,.S],.B [.T 0x12186952d87]],.B [.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.B [.T 0x12186952d87]]],.B [.B [.B [.T 0x13212a5b067,.T 0x224a963330e8],.B [.T 0x224a8665b0e8]],.B [.B [.T 0x2248cca5b0e8]]],.B [.B [.B [.T 0x12186952d87]]]],.B [.B [.B [.T 0x4308a74254b,.B [.T 0x41ad823a12a,.T 0x41ad823a12a,.T 0x430d6c3a12a],.B [.T 0x41ad823a12a,.T 0x430d6c3a12a],.B [.T 0x610d6c3a12a]],.B [.B [.T 0x41a96c11d09,.T 0x41a96c11d09,.T 0x430d4b61d09],.B [.T 0x41a96c11d09,.T 0x430d4b61d09],.B [.T 0x430d4b61d09]],.B [.B [.T 0x41a96c11d09,.T 0x430d4b61d09],.B [.T 0x430d4b61d09]],.B [.B [.T 0x610d4b61d09]]],.B [.B [.B [.T 0x110ce54a96c,.T 0x41a54b608e8,.T 0x12186952d87],.B [.T 0x41a54b608e8,.T 0x430d2a5b0e8],.B [.T 0x12186952d87]],.B [.B [.T 0x41a54b608e8,.T 0x430d2a5b0e8],.B [.T 0x430d2a5b0e8]],.B [.B [.T 0x12186952d87]]],.B [.B [.B [.T 0x41a54b608e8,.T 0x430d2a5b0e8],.B [.T 0x430d2a5b0e8]],.B [.B [.T 0x430d2a5b0e8]]],.B [.B [.B [.T 0x12186952d87]]]],.B [.B [.B [.T 0x110ce54254b,.B [.T 0x6114684a96c,.T 0x1218684a987],.T 0x1218684a967],.B [.B [.T 0x6114684a96c,.T 0x430d0952d87],.B [.T 0x1218684ad87]],.B [.T 0x1218684a967]],.B [.B [.B [.T 0x6114684a96c,.T 0x430d0952d87],.B [.T 0x430d0952d87]],.B [.B [.T 0x12186852d87]]],.B [.B [.T 0x1218684a967]]],.B [.B [.B [.B [.T 0x6114684a96c,.T 0x11212a58d87],.B [.T 0x11212a1ad87]],.B [.B [.T 0x11212352d87]]],.B [.B [.B [.T 0x12186952d87]]]],.B [.B [.B [.T 0x1218684a967]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair5_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 40) 8 [8, 5] (validMasks.drop 5) initPairCert5 = true := by decide +kernel

private def initPairCert6 : InitCert := .B [.B [.B [.B [.T 0x22198874254b,.B [.T 0x121d095096c,.T 0x22198874254c,.T 0x43310e84a96c,.T 0x1218e84a96c],.T 0x22198874254b,.B [.T 0x225b0663a12a,.T 0x2258ccc3a12a],.B [.T 0x221996c3a12a]],.B [.B [.T 0x121d091296c,.T 0x121d091296c,.T 0x43310e84a96c,.T 0x1218e84a96c],.B [.T 0x22198874256c,.T 0x43310e84a96c,.T 0x1218e84a96c],.B [.T 0x43310e84a96c,.S],.B [.T 0x1218e84a96c]],.B [.T 0x22198874254b,.B [.T 0x431d0952d82,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x2252d8331d09,.T 0x2252c6661d09],.B [.T 0x2250ccb61d09]],.B [.B [.T 0x221994b61d09]]],.B [.B [.B [.T 0x121d024a96c,.T 0x121d024a96c,.T 0x43310e84a96c,.T 0x1218e84a96c],.B [.T 0x121d024a96c,.T 0x43310e84a96c,.T 0x1218e84a96c],.B [.T 0x43310e84a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x22198874296c,.T 0x43310e84a96c,.T 0x1218e84a96c],.B [.T 0x43310e84a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.B [.T 0x1218e84a96c]]],.B [.B [.T 0x22198874254b,.B [.T 0x431d0952d82,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x431d0952d82,.S],.B [.S]],.B [.B [.T 0x1218e84a96c]]],.B [.B [.B [.T 0x224a96c198e8,.T 0x224a963330e8],.B [.T 0x224a8665b0e8]],.B [.B [.T 0x2248cca5b0e8]]],.B [.B [.B [.T 0x221992a5b0e8]]]],.B [.B [.B [.B [.T 0x4308a84a96c,.T 0x121c484a96c,.T 0x43310e84a96c,.T 0x1218e84a96c],.B [.T 0x121c484a96c,.T 0x43310e84a96c,.T 0x1218e84a96c],.B [.T 0x43310e84a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x121c484a96c,.T 0x43310e84a96c,.T 0x1218e84a96c],.B [.T 0x43310e84a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.B [.T 0x1218e84a96c]]],.B [.B [.B [.T 0x22198874a96c,.T 0x43310e84a96c,.T 0x1218e84a96c],.B [.T 0x43310e84a96c,.S],.B [.T 0x1218e84a96c]],.B [.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.B [.T 0x1218e84a96c]]],.B [.B [.B [.T 0x43310e84a96c,.S],.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x1218e84a96c]]]],.B [.B [.B [.T 0x22198874254b,.B [.T 0x6114684a96c,.T 0x2b298e84a983],.B [.T 0x1218684a96c]],.B [.B [.T 0x6114684a96c,.S],.B [.T 0x2a298e84ad83]],.B [.B [.T 0x1218684a96c]]],.B [.B [.B [.T 0x6114684a96c,.S],.B [.S]],.B [.B [.T 0x29298e852d83]]],.B [.B [.B [.T 0x1218684a96c]]]],.B [.B [.B [.B [.T 0x6114684a96c,.T 0x224254b19987],.B [.T 0x224254332d87]],.B [.B [.T 0x224246652d87]]],.B [.B [.B [.T 0x2240cc952d87]]]],.B [.B [.B [.B [.T 0x1218684a96c]]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair6_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 41) 8 [9, 5] (validMasks.drop 6) initPairCert6 = true := by decide +kernel

private def initPairCert7 : InitCert := .B [.B [.B [.B [.T 0x4308a74254b,.B [.T 0x1208e84a96c,.T 0x41ad823a12a,.T 0x1218e84a96c],.B [.T 0x41ad823a12a,.T 0x430d6c3a12a],.B [.T 0x610d6c3a12a]],.B [.B [.T 0x1208e84a96c,.T 0x41a96c11d09,.T 0x1218e84a96c],.B [.T 0x41a96c11d09,.T 0x430d4b61d09],.B [.T 0x1218e84a96c]],.B [.B [.T 0x41a96c11d09,.T 0x430d4b61d09],.B [.T 0x430d4b61d09]],.B [.B [.T 0x610d4b61d09]]],.B [.B [.B [.T 0x1208e84a96c,.T 0x41a54b608e8,.T 0x1218e84a96c],.B [.T 0x41a54b608e8,.T 0x430d2a5b0e8],.B [.T 0x1218e84a96c]],.B [.B [.T 0x41a54b608e8,.T 0x430d2a5b0e8],.B [.T 0x430d2a5b0e8]],.B [.B [.T 0x1218e84a96c]]],.B [.B [.B [.T 0x41a54b608e8,.T 0x430d2a5b0e8],.B [.T 0x430d2a5b0e8]],.B [.B [.T 0x430d2a5b0e8]]],.B [.B [.B [.T 0x610d2a5b0e8]]]],.B [.B [.B [.B [.T 0x1218684a96c,.T 0x1130654254b,.T 0x110d854254b],.B [.T 0x6114684a96c,.T 0x430d0952d87],.B [.T 0x1218684a96c]],.B [.B [.T 0x6114684a96c,.T 0x430d0952d87],.B [.T 0x430d0952d87]],.B [.B [.T 0x1218684a96c]]],.B [.B [.B [.T 0x6114684a96c,.T 0x430d0952d87],.B [.T 0x430d0952d87]],.B [.B [.T 0x430d0952d87]]],.B [.B [.B [.T 0x1218684a96c]]]],.B [.B [.B [.B [.T 0x6114684a96c,.T 0x430d0952d87],.B [.T 0x430d0952d87]],.B [.B [.T 0x430d0952d87]]],.B [.B [.B [.T 0x430d0952d87]]]],.B [.B [.B [.B [.T 0x1218684a96c]]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair7_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 42) 8 [10, 5] (validMasks.drop 7) initPairCert7 = true := by decide +kernel

private def initPairCert8 : InitCert := .B [.B [.B [.B [.T 0x1218674254b,.T 0x112c653a12a,.T 0x110d653a12a],.B [.T 0x6114674254b,.B [.T 0x1218674256c]],.B [.T 0x1218674254b]],.B [.B [.T 0x6114674254b,.B [.T 0x430ce84a96c]],.B [.B [.T 0x1218674296c]]],.B [.B [.T 0x1218674254b]]],.B [.B [.B [.T 0x6114674254b,.B [.T 0x430ce84a96c]],.B [.B [.T 0x430ce84a96c]]],.B [.B [.B [.T 0x1218674a96c]]]],.B [.B [.B [.T 0x1218674254b]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair8_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 48) 8 [16, 5] (validMasks.drop 8) initPairCert8 = true := by decide +kernel

private def initPairCert9 : InitCert := .B [.B [.B [.B [.T 0x6114674254b,.B [.T 0x111d0950d6c]],.B [.B [.T 0x111d091a96c]]],.B [.B [.B [.T 0x111d034a96c]]]],.B [.B [.B [.B [.T 0x1218684a96c]]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair9_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 50) 8 [18, 5] (validMasks.drop 9) initPairCert9 = true := by decide +kernel

private def initPairCert10 : InitCert := .B [.B [.B [.B [.T 0x1218674254b]]]]
set_option maxHeartbeats 16000000 in
private theorem initPair10_ok : verifyInit (liveSeeds 0) 5 (extend (extend baseRows 6 37) 7 52) 8 [20, 5] (validMasks.drop 10) initPairCert10 = true := by decide +kernel

private abbrev Vr0 := verify fTab false (liveSeeds 0)
private def r0c0 : Cert := .A 0 [0,1,2,3,4,5] []
private theorem r0t0 : Vr0 12 (seedRowsMissed [0,0,0,5,5,9,9]) 13 r0c0 = true := by decide +kernel
private def r0c1 : Cert := .A 3 [6,7,8,9,10,11] []
private theorem r0t1 : Vr0 12 (seedRowsMissed [0,0,1,1,10,10,10]) 13 r0c1 = true := by decide +kernel
private def r0c2 : Cert := .A 0 [12,13,14,15,16,17] []
private theorem r0t2 : Vr0 12 (seedRowsMissed [0,0,1,2,5,5,5]) 13 r0c2 = true := by decide +kernel
private def r0c3 : Cert := .A 3 [18,19,20,21,22,16,23,24] []
private theorem r0t3 : Vr0 12 (seedRowsMissed [0,0,1,2,8,9,10]) 13 r0c3 = true := by decide +kernel
private def r0c4 : Cert := .A 3 [25,26,27,28,29,30,20] []
private theorem r0t4 : Vr0 12 (seedRowsMissed [0,0,1,2,9,9,10]) 13 r0c4 = true := by decide +kernel
private def r0c5 : Cert := .A 2 [31,32,33,34,35,16] []
private theorem r0t5 : Vr0 12 (seedRowsMissed [0,0,1,2,20,20,20]) 13 r0c5 = true := by decide +kernel
private def r0c6 : Cert := .A 0 [5,36,4,37,38] []
private theorem r0t6 : Vr0 12 (seedRowsMissed [0,0,1,4,5,9,9]) 13 r0c6 = true := by decide +kernel
private def r0c7 : Cert := .A 0 [27,39,40,41,26,38,42] []
private theorem r0t7 : Vr0 12 (seedRowsMissed [0,0,1,4,9,9,10]) 13 r0c7 = true := by decide +kernel
private def r0c8 : Cert := .A 2 [31,32,34,1,43] []
private theorem r0t8 : Vr0 12 (seedRowsMissed [0,0,1,5,20,20,20]) 13 r0c8 = true := by decide +kernel
private def r0c9 : Cert := .A 3 [44,45,46,47,48,49] []
private theorem r0t9 : Vr0 12 (seedRowsMissed [0,0,1,10,10,10,18]) 13 r0c9 = true := by decide +kernel
private def r0c10 : Cert := .A 1 [50,51,52,53,54] []
private theorem r0t10 : Vr0 12 (seedRowsMissed [0,0,1,18,18,18,18]) 13 r0c10 = true := by decide +kernel
private def r0c11 : Cert := .A 0 [10,55,56,57,58,59] []
private theorem r0t11 : Vr0 12 (seedRowsMissed [0,1,1,1,10,18,20]) 13 r0c11 = true := by decide +kernel
private def r0c12 : Cert := .A 0 [60,12,61,62,63,64,65] []
private theorem r0t12 : Vr0 12 (seedRowsMissed [0,1,1,2,4,4,5]) 13 r0c12 = true := by decide +kernel
private def r0c13 : Cert := .A 0 [66,12,15,14,67,68,69] []
private theorem r0t13 : Vr0 12 (seedRowsMissed [0,1,1,2,4,5,5]) 13 r0c13 = true := by decide +kernel
private def r0c14 : Cert := .A 0 [70,61,71,72,73,14,74] []
private theorem r0t14 : Vr0 12 (seedRowsMissed [0,1,1,2,5,10,10]) 13 r0c14 = true := by decide +kernel
private def r0c15 : Cert := .A 3 [75,76,20,14,77,22] []
private theorem r0t15 : Vr0 12 (seedRowsMissed [0,1,1,2,8,8,10]) 13 r0c15 = true := by decide +kernel
private def r0c16 : Cert := .A 0 [78,79,20,80,81,82,83,84] []
private theorem r0t16 : Vr0 12 (seedRowsMissed [0,1,1,2,8,9,10]) 13 r0c16 = true := by decide +kernel
private def r0c17 : Cert := .A 3 [76,71,85,86,14,87,88] []
private theorem r0t17 : Vr0 12 (seedRowsMissed [0,1,1,2,8,10,10]) 13 r0c17 = true := by decide +kernel
private def r0c18 : Cert := .A 0 [81,89,90,91,92,93,94,95] []
private theorem r0t18 : Vr0 12 (seedRowsMissed [0,1,1,2,9,10,18]) 13 r0c18 = true := by decide +kernel
private def r0c19 : Cert := .A 0 [96,89,97,98,99,100,101] []
private theorem r0t19 : Vr0 12 (seedRowsMissed [0,1,1,2,9,18,20]) 13 r0c19 = true := by decide +kernel
private def r0c20 : Cert := .A 1 [102,103,104,14,105,106,107] []
private theorem r0t20 : Vr0 12 (seedRowsMissed [0,1,1,2,10,10,18]) 13 r0c20 = true := by decide +kernel
private def r0c21 : Cert := .A 0 [14,108,109,110,78,111,112,113,114,80,115] []
private theorem r0t21 : Vr0 12 (seedRowsMissed [0,1,1,2,10,16,20]) 13 r0c21 = true := by decide +kernel
private def r0c22 : Cert := .A 0 [116,78,4,117,1,118,119] []
private theorem r0t22 : Vr0 12 (seedRowsMissed [0,1,1,4,4,9,20]) 13 r0c22 = true := by decide +kernel
private def r0c23 : Cert := .A 0 [61,120,116,121,1,122] []
private theorem r0t23 : Vr0 12 (seedRowsMissed [0,1,1,4,5,8,20]) 13 r0c23 = true := by decide +kernel
private def r0c24 : Cert := .A 0 [81,123,97,124,96,101,125] []
private theorem r0t24 : Vr0 12 (seedRowsMissed [0,1,1,4,9,18,18]) 13 r0c24 = true := by decide +kernel
private def r0c25 : Cert := .A 0 [97,81,126,100,96,127,128] []
private theorem r0t25 : Vr0 12 (seedRowsMissed [0,1,1,4,9,20,20]) 13 r0c25 = true := by decide +kernel
private def r0c26 : Cert := .A 0 [1,129,130,131,10,132,133,134,135] []
private theorem r0t26 : Vr0 12 (seedRowsMissed [0,1,1,4,10,10,20]) 13 r0c26 = true := by decide +kernel
private def r0c27 : Cert := .A 0 [136,137,1,40,138] []
private theorem r0t27 : Vr0 12 (seedRowsMissed [0,1,1,5,9,10,10]) 13 r0c27 = true := by decide +kernel
private def r0c28 : Cert := .A 0 [139,1,123,140,141,142] []
private theorem r0t28 : Vr0 12 (seedRowsMissed [0,1,1,5,9,18,18]) 13 r0c28 = true := by decide +kernel
private def r0c29 : Cert := .A 0 [10,1,143,40,144] []
private theorem r0t29 : Vr0 12 (seedRowsMissed [0,1,1,5,10,10,10]) 13 r0c29 = true := by decide +kernel
private def r0c30 : Cert := .A 0 [10,1,129,130,145,146] []
private theorem r0t30 : Vr0 12 (seedRowsMissed [0,1,1,5,10,10,20]) 13 r0c30 = true := by decide +kernel
private def r0c31 : Cert := .A 0 [10,1,147,148,149,150,151] []
private theorem r0t31 : Vr0 12 (seedRowsMissed [0,1,1,5,10,18,18]) 13 r0c31 = true := by decide +kernel
private def r0c32 : Cert := .A 0 [10,1,147,145,152,153,149] []
private theorem r0t32 : Vr0 12 (seedRowsMissed [0,1,1,5,10,18,20]) 13 r0c32 = true := by decide +kernel
private def r0c33 : Cert := .A 0 [1,154,155,145,156,157,158,159,160] []
private theorem r0t33 : Vr0 12 (seedRowsMissed [0,1,1,5,18,18,20]) 13 r0c33 = true := by decide +kernel
private def r0c34 : Cert := .A 0 [161,162,163,164,165,166,167] []
private theorem r0t34 : Vr0 12 (seedRowsMissed [0,1,2,4,5,5,5]) 13 r0c34 = true := by decide +kernel
private def r0c35 : Cert := .A 0 [168,169,170,171,161,172,173,174] []
private theorem r0t35 : Vr0 12 (seedRowsMissed [0,1,2,4,8,9,9]) 13 r0c35 = true := by decide +kernel
private def r0c36 : Cert := .A 0 [175,176,177,178,4,179] []
private theorem r0t36 : Vr0 12 (seedRowsMissed [0,1,2,5,5,10,10]) 13 r0c36 = true := by decide +kernel
private def r0c37 : Cert := .A 0 [175,180,181,182,176,183,4,184] []
private theorem r0t37 : Vr0 12 (seedRowsMissed [0,1,2,5,5,10,18]) 13 r0c37 = true := by decide +kernel
private def r0c38 : Cert := .A 3 [185,171,186,168,187,188,189] []
private theorem r0t38 : Vr0 12 (seedRowsMissed [0,1,2,5,8,9,9]) 13 r0c38 = true := by decide +kernel
private def r0c39 : Cert := .A 3 [190,168,191,185,188,187,189] []
private theorem r0t39 : Vr0 12 (seedRowsMissed [0,1,2,5,9,9,9]) 13 r0c39 = true := by decide +kernel
private def r0c40 : Cert := .A 3 [192,193,194,189,187,195,196] [.M 0x7c672a020]
private theorem r0t40 : Vr0 12 (seedRowsMissed [0,1,2,5,9,10,10]) 13 r0c40 = true := by decide +kernel
private def r0c41 : Cert := .A 1 [197,198,199,200,201,202,203] []
private theorem r0t41 : Vr0 12 (seedRowsMissed [0,1,2,5,10,10,20]) 13 r0c41 = true := by decide +kernel
private def r0c42 : Cert := .A 0 [204,123,205,206,207,208] []
private theorem r0t42 : Vr0 12 (seedRowsMissed [0,1,4,9,9,18,18]) 13 r0c42 = true := by decide +kernel
private def r0c43 : Cert := .A 0 [136,137,40,209] []
private theorem r0t43 : Vr0 12 (seedRowsMissed [0,1,5,5,9,10,10]) 13 r0c43 = true := by decide +kernel
private def r0c44 : Cert := .A 0 [10,40,137,210] []
private theorem r0t44 : Vr0 12 (seedRowsMissed [0,1,5,5,10,10,10]) 13 r0c44 = true := by decide +kernel
private def r0c45 : Cert := .A 0 [10,211,152,145,153,149,156] []
private theorem r0t45 : Vr0 12 (seedRowsMissed [0,1,5,5,10,18,20]) 13 r0c45 = true := by decide +kernel
private def r0c46 : Cert := .A 4 [212,213,214,215,216,217,218] []
private theorem r0t46 : Vr0 12 (seedRowsMissed [0,1,5,5,18,18,18]) 13 r0c46 = true := by decide +kernel
private def r0c47 : Cert := .A 1 [219,212,217,220,221,222,213,140] []
private theorem r0t47 : Vr0 12 (seedRowsMissed [0,1,5,9,18,18,18]) 13 r0c47 = true := by decide +kernel
private def r0c48 : Cert := .A 1 [223,224,225,226,227,228,137] []
private theorem r0t48 : Vr0 12 (seedRowsMissed [0,1,5,10,10,10,20]) 13 r0c48 = true := by decide +kernel
private def r0c49 : Cert := .A 4 [229,157,230,231,232,233,234] []
private theorem r0t49 : Vr0 12 (seedRowsMissed [0,1,5,10,18,18,20]) 13 r0c49 = true := by decide +kernel
private def r0c50 : Cert := .M 0x7c472a480
private theorem r0t50 : Vr0 12 (seedRowsMissed [0,1,5,18,20,20,20]) 13 r0c50 = true := by decide +kernel
private def r0c51 : Cert := .A 1 [235,236,237,238,239,240,241] []
private theorem r0t51 : Vr0 12 (seedRowsMissed [0,1,10,10,10,20,20]) 13 r0c51 = true := by decide +kernel
private def r0c52 : Cert := .A 0 [136,137,242,243] []
private theorem r0t52 : Vr0 12 (seedRowsMissed [0,5,5,5,9,10,10]) 13 r0c52 = true := by decide +kernel
private def r0c53 : Cert := .A 2 [148,136,244,245,246,242,247] []
private theorem r0t53 : Vr0 12 (seedRowsMissed [0,5,5,5,9,10,18]) 13 r0c53 = true := by decide +kernel
private def r0c54 : Cert := .A 0 [139,242,248,249,140] []
private theorem r0t54 : Vr0 12 (seedRowsMissed [0,5,5,5,9,18,18]) 13 r0c54 = true := by decide +kernel
private def r0c55 : Cert := .A 0 [10,40,137,210] []
private theorem r0t55 : Vr0 12 (seedRowsMissed [0,5,5,5,10,10,10]) 13 r0c55 = true := by decide +kernel
private def r0c56 : Cert := .A 2 [148,10,250,247,251,136,252] []
private theorem r0t56 : Vr0 12 (seedRowsMissed [0,5,5,5,10,10,18]) 13 r0c56 = true := by decide +kernel
private def r0c57 : Cert := .A 2 [253,254,255,256] []
private theorem r0t57 : Vr0 12 (seedRowsMissed [1,1,1,4,4,5,5]) 13 r0c57 = true := by decide +kernel
private def r0c58 : Cert := .A 0 [161,257,258,165,259,260] []
private theorem r0t58 : Vr0 12 (seedRowsMissed [1,1,2,4,4,5,5]) 13 r0c58 = true := by decide +kernel
private def r0c59 : Cert := .A 0 [175,261,180,262,49,263,264] []
private theorem r0t59 : Vr0 12 (seedRowsMissed [1,1,2,4,5,10,18]) 13 r0c59 = true := by decide +kernel
private def r0c60 : Cert := .A 3 [265,266,189,267,268,269,186] []
private theorem r0t60 : Vr0 12 (seedRowsMissed [1,1,2,5,8,9,9]) 13 r0c60 = true := by decide +kernel
private def r0c61 : Cert := .A 0 [187,268,169,189] []
private theorem r0t61 : Vr0 12 (seedRowsMissed [1,1,2,5,8,9,10]) 13 r0c61 = true := by decide +kernel
private def r0c62 : Cert := .A 3 [270,271,272,273,268,85,189] []
private theorem r0t62 : Vr0 12 (seedRowsMissed [1,1,2,5,8,10,10]) 13 r0c62 = true := by decide +kernel
private def r0c63 : Cert := .A 0 [274,187,275,276] []
private theorem r0t63 : Vr0 12 (seedRowsMissed [1,1,2,5,9,16,18]) 13 r0c63 = true := by decide +kernel
private def r0c64 : Cert := .A 0 [277,147,278,279,280,281,282] []
private theorem r0t64 : Vr0 12 (seedRowsMissed [1,1,2,5,10,18,20]) 13 r0c64 = true := by decide +kernel
private def r0c65 : Cert := .A 3 [283,204,284,49,285,286,287,288] []
private theorem r0t65 : Vr0 12 (seedRowsMissed [1,1,2,8,9,10,18]) 13 r0c65 = true := by decide +kernel
private def r0c66 : Cert := .A 0 [10,211,152,289,280,290,291] []
private theorem r0t66 : Vr0 12 (seedRowsMissed [1,1,4,5,10,18,20]) 13 r0c66 = true := by decide +kernel
private def r0c67 : Cert := .A 0 [292,293,120,294,295,296] []
private theorem r0t67 : Vr0 12 (seedRowsMissed [1,2,4,5,5,10,10]) 13 r0c67 = true := by decide +kernel
private def r0c68 : Cert := .A 0 [292,297,49,298,299,295,300] [.M 0x7c082ac62]
private theorem r0t68 : Vr0 12 (seedRowsMissed [1,2,4,5,5,10,18]) 13 r0c68 = true := by decide +kernel
private def r0c69 : Cert := .A 2 [301,302,303,304,305] []
private theorem r0t69 : Vr0 12 (seedRowsMissed [1,2,5,5,5,18,18]) 13 r0c69 = true := by decide +kernel
private def r0c70 : Cert := .A 0 [306,307,308,309,310] []
private theorem r0t70 : Vr0 12 (seedRowsMissed [1,2,5,5,8,9,10]) 13 r0c70 = true := by decide +kernel
private def r0c71 : Cert := .A 3 [311,312,313,307,314,315,310,218] []
private theorem r0t71 : Vr0 12 (seedRowsMissed [1,2,5,5,8,10,10]) 13 r0c71 = true := by decide +kernel
private def r0c72 : Cert := .A 3 [316,222,317,318,319] []
private theorem r0t72 : Vr0 12 (seedRowsMissed [1,2,5,8,9,9,10]) 13 r0c72 = true := by decide +kernel
private def r0c73 : Cert := .A 1 [320,321,322,323,324,325,326] []
private theorem r0t73 : Vr0 12 (seedRowsMissed [1,2,5,8,10,10,20]) 13 r0c73 = true := by decide +kernel
private def r0c74 : Cert := .A 3 [327,328,329,330,331,332] []
private theorem r0t74 : Vr0 12 (seedRowsMissed [1,2,8,9,9,20,20]) 13 r0c74 = true := by decide +kernel
private def r0c75 : Cert := .A 0 [136,333,40,334] []
private theorem r0t75 : Vr0 12 (seedRowsMissed [1,4,5,5,9,10,10]) 13 r0c75 = true := by decide +kernel
private def r0c76 : Cert := .A 2 [148,136,244,246,247,242,335] []
private theorem r0t76 : Vr0 12 (seedRowsMissed [1,4,5,5,9,10,18]) 13 r0c76 = true := by decide +kernel
private def r0c77 : Cert := .A 0 [10,333,40,336] []
private theorem r0t77 : Vr0 12 (seedRowsMissed [1,4,5,5,10,10,10]) 13 r0c77 = true := by decide +kernel
private def r0c78 : Cert := .A 2 [148,10,337,247,136,338,339] [.M 0x7c462b080]
private theorem r0t78 : Vr0 12 (seedRowsMissed [1,4,5,5,10,10,18]) 13 r0c78 = true := by decide +kernel
private def r0c79 : Cert := .A 3 [340,341,342,343,344,345,234] []
private theorem r0t79 : Vr0 12 (seedRowsMissed [1,4,5,9,9,10,18]) 13 r0c79 = true := by decide +kernel
private def r0c80 : Cert := .A 2 [148,346,136,247,242,347,335,246] []
private theorem r0t80 : Vr0 12 (seedRowsMissed [1,5,5,5,9,10,18]) 13 r0c80 = true := by decide +kernel
private def r0c81 : Cert := .A 1 [348,349,350,351,352,353] []
private theorem r0t81 : Vr0 12 (seedRowsMissed [1,5,9,10,18,18,18]) 13 r0c81 = true := by decide +kernel
private def r0c82 : Cert := .A 0 [152,354,355] [.M 0x7c4d59520]
private theorem r0t82 : Vr0 12 (seedRowsMissed [5,5,5,9,10,18,20]) 13 r0c82 = true := by decide +kernel
private def roundCerts0 : List (List ℕ × Cert) := [
  ([0,0,0,5,5,9,9], r0c0),
  ([0,0,1,1,10,10,10], r0c1),
  ([0,0,1,2,5,5,5], r0c2),
  ([0,0,1,2,8,9,10], r0c3),
  ([0,0,1,2,9,9,10], r0c4),
  ([0,0,1,2,20,20,20], r0c5),
  ([0,0,1,4,5,9,9], r0c6),
  ([0,0,1,4,9,9,10], r0c7),
  ([0,0,1,5,20,20,20], r0c8),
  ([0,0,1,10,10,10,18], r0c9),
  ([0,0,1,18,18,18,18], r0c10),
  ([0,1,1,1,10,18,20], r0c11),
  ([0,1,1,2,4,4,5], r0c12),
  ([0,1,1,2,4,5,5], r0c13),
  ([0,1,1,2,5,10,10], r0c14),
  ([0,1,1,2,8,8,10], r0c15),
  ([0,1,1,2,8,9,10], r0c16),
  ([0,1,1,2,8,10,10], r0c17),
  ([0,1,1,2,9,10,18], r0c18),
  ([0,1,1,2,9,18,20], r0c19),
  ([0,1,1,2,10,10,18], r0c20),
  ([0,1,1,2,10,16,20], r0c21),
  ([0,1,1,4,4,9,20], r0c22),
  ([0,1,1,4,5,8,20], r0c23),
  ([0,1,1,4,9,18,18], r0c24),
  ([0,1,1,4,9,20,20], r0c25),
  ([0,1,1,4,10,10,20], r0c26),
  ([0,1,1,5,9,10,10], r0c27),
  ([0,1,1,5,9,18,18], r0c28),
  ([0,1,1,5,10,10,10], r0c29),
  ([0,1,1,5,10,10,20], r0c30),
  ([0,1,1,5,10,18,18], r0c31),
  ([0,1,1,5,10,18,20], r0c32),
  ([0,1,1,5,18,18,20], r0c33),
  ([0,1,2,4,5,5,5], r0c34),
  ([0,1,2,4,8,9,9], r0c35),
  ([0,1,2,5,5,10,10], r0c36),
  ([0,1,2,5,5,10,18], r0c37),
  ([0,1,2,5,8,9,9], r0c38),
  ([0,1,2,5,9,9,9], r0c39),
  ([0,1,2,5,9,10,10], r0c40),
  ([0,1,2,5,10,10,20], r0c41),
  ([0,1,4,9,9,18,18], r0c42),
  ([0,1,5,5,9,10,10], r0c43),
  ([0,1,5,5,10,10,10], r0c44),
  ([0,1,5,5,10,18,20], r0c45),
  ([0,1,5,5,18,18,18], r0c46),
  ([0,1,5,9,18,18,18], r0c47),
  ([0,1,5,10,10,10,20], r0c48),
  ([0,1,5,10,18,18,20], r0c49),
  ([0,1,5,18,20,20,20], r0c50),
  ([0,1,10,10,10,20,20], r0c51),
  ([0,5,5,5,9,10,10], r0c52),
  ([0,5,5,5,9,10,18], r0c53),
  ([0,5,5,5,9,18,18], r0c54),
  ([0,5,5,5,10,10,10], r0c55),
  ([0,5,5,5,10,10,18], r0c56),
  ([1,1,1,4,4,5,5], r0c57),
  ([1,1,2,4,4,5,5], r0c58),
  ([1,1,2,4,5,10,18], r0c59),
  ([1,1,2,5,8,9,9], r0c60),
  ([1,1,2,5,8,9,10], r0c61),
  ([1,1,2,5,8,10,10], r0c62),
  ([1,1,2,5,9,16,18], r0c63),
  ([1,1,2,5,10,18,20], r0c64),
  ([1,1,2,8,9,10,18], r0c65),
  ([1,1,4,5,10,18,20], r0c66),
  ([1,2,4,5,5,10,10], r0c67),
  ([1,2,4,5,5,10,18], r0c68),
  ([1,2,5,5,5,18,18], r0c69),
  ([1,2,5,5,8,9,10], r0c70),
  ([1,2,5,5,8,10,10], r0c71),
  ([1,2,5,8,9,9,10], r0c72),
  ([1,2,5,8,10,10,20], r0c73),
  ([1,2,8,9,9,20,20], r0c74),
  ([1,4,5,5,9,10,10], r0c75),
  ([1,4,5,5,9,10,18], r0c76),
  ([1,4,5,5,10,10,10], r0c77),
  ([1,4,5,5,10,10,18], r0c78),
  ([1,4,5,9,9,10,18], r0c79),
  ([1,5,5,5,9,10,18], r0c80),
  ([1,5,9,10,18,18,18], r0c81),
  ([5,5,5,9,10,18,20], r0c82)
]
private theorem round0_ok : checkRound fTab liveSeeds 0 roundCerts0 = true := by
  unfold checkRound; rw [Bool.and_eq_true]; refine ⟨by decide +kernel, ?_⟩
  simp only [roundCerts0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨r0t0, r0t1, r0t2, r0t3, r0t4, r0t5, r0t6, r0t7, r0t8, r0t9, r0t10, r0t11, r0t12, r0t13, r0t14, r0t15, r0t16, r0t17, r0t18, r0t19, r0t20, r0t21, r0t22, r0t23, r0t24, r0t25, r0t26, r0t27, r0t28, r0t29, r0t30, r0t31, r0t32, r0t33, r0t34, r0t35, r0t36, r0t37, r0t38, r0t39, r0t40, r0t41, r0t42, r0t43, r0t44, r0t45, r0t46, r0t47, r0t48, r0t49, r0t50, r0t51, r0t52, r0t53, r0t54, r0t55, r0t56, r0t57, r0t58, r0t59, r0t60, r0t61, r0t62, r0t63, r0t64, r0t65, r0t66, r0t67, r0t68, r0t69, r0t70, r0t71, r0t72, r0t73, r0t74, r0t75, r0t76, r0t77, r0t78, r0t79, r0t80, r0t81, r0t82⟩

private def roundCerts1 : List (List ℕ × Cert) := [
  ([0,0,1,5,9,10,10], .A 0 [136,356,1,357,189,40,358] [.M 0x7cad10c80]),
  ([0,0,1,5,9,18,18], .A 0 [139,1,359,360,123,361,362,363] [.M 0x7cad18820,.M 0x7cad10c80]),
  ([0,1,2,4,5,10,18], .A 1 [184,364,365,366,261,367,175,368,369,370] [.M 0x7cad20c41,.M 0x7ca41b420]),
  ([0,1,4,9,9,20,20], .A 0 [207,206,204,371,372,373,374] [.M 0x4a418820]),
  ([1,4,5,5,9,18,18], .A 2 [211,244,248,375,242] [.M 0x7c462ac80]),
  ([1,5,9,10,10,18,18], .A 3 [376,377,378,379,380,353,381] [.M 0x7c662b020,.M 0x7c2d31503])
]
set_option maxHeartbeats 16000000 in
private theorem round1_ok : checkRound fTab liveSeeds 1 roundCerts1 = true := by decide +kernel

private def roundCerts2 : List (List ℕ × Cert) := [
  ([0,0,0,1,18,18,18], .A 1 [382,383,384,385,386,387,388] [.A 1 [389,386,390,391] []]),
  ([0,0,0,5,5,9,20], .A 0 [49,392,1,393,3,394,395] [.A 0 [396,392,397,3,398] []]),
  ([0,0,1,1,10,10,18], .A 1 [399,400,401,11,402,10,403] [.A 1 [404,405,399,406,407] []]),
  ([0,0,1,1,10,18,20], .A 0 [10,55,402,408,56,57,409,410,411] [.A 0 [412,413,414,56,415,10,410,411,416] []]),
  ([0,0,1,2,4,5,5], .A 0 [66,417,12,69,418,16,14,419] [.A 0 [420,421,17,422,14,16,66] []]),
  ([0,0,1,4,5,9,20], .A 0 [116,392,4,61,423,424,38] [.A 0 [425,426,427,392,38,61,424] [],.M 0x7cad18820]),
  ([0,0,1,5,10,10,20], .A 0 [10,408,1,129,428,429,430,431] [.A 0 [432,397,433,434,1,428,408,435] [],.M 0x7cad10c80]),
  ([0,0,1,5,18,20,20], .A 2 [436,437,1,438,439,154,440] [.A 2 [441,437,442,1,443] []]),
  ([0,1,1,2,8,10,18], .A 1 [444,103,102,445,14,446,106,447,448] [.A 1 [444,449,450,85,451,446] []]),
  ([0,1,1,2,10,20,20], .A 0 [14,452,110,327,113,453,111,454,455] [.A 0 [456,457,458,14,452,455,453] []]),
  ([0,1,1,4,5,8,9], .A 0 [61,120,37] [.A 2 [459,460,120,461,462,463,464,465,466,467,468,469,470,471] []]),
  ([0,1,1,4,5,9,20], .A 0 [116,4,61,472,473] [.A 2 [474,120,475,459,462,476,1,477,463,468] []]),
  ([0,1,1,4,10,18,20], .A 0 [1,152,147,133,211,478,479,480,453,481,482,483] [.A 0 [456,457,458,1,484,481,453] []]),
  ([0,1,1,5,18,20,20], .A 2 [485,486,437,436,1,487] [.A 2 [488,489,490,486,437] []]),
  ([0,1,2,5,8,9,10], .A 0 [169,189,491,187,492,493,494,495] [.A 0 [496,497,169,492,187,494,498] [],.M 0x7cad10c80]),
  ([0,1,2,5,9,9,10], .A 0 [187,189,499,500,501,374] [.A 3 [500,189,502,374,187,503,504,505,506] []]),
  ([0,1,2,5,9,10,20], .A 0 [507,187,508,509,177,510,511,512] [.A 0 [513,187,374,514,508,277] []]),
  ([0,1,4,5,9,10,10], .A 3 [515,516,194,517,136,273,372,218] [.A 3 [518,519,515,194,136,517,218] []]),
  ([0,1,4,9,10,10,20], .A 3 [520,521,522,523,524,152,525,526] [.A 3 [527,528,524,522,529,530] []]),
  ([0,1,4,9,10,18,18], .A 1 [151,531,532,199,284,533,534] [.A 1 [535,536,537,538,531,532,533] []]),
  ([0,1,5,5,9,18,18], .A 0 [139,148,140,142,123] [.A 2 [148,539,540,541,142,542,543,544,545,546] [.M 0x7dae39502]]),
  ([0,1,5,5,10,10,20], .A 0 [10,129,145,137,547] [.A 0 [412,137,10,548] []]),
  ([0,1,5,5,18,18,20], .A 2 [211,145,215,549,154,550,157] [.A 2 [551,552,553,157] []]),
  ([0,1,5,9,10,10,10], .A 3 [554,555,556,9,557] [.A 0 [558,137,210,456,559,560] []]),
  ([0,1,5,10,18,20,20], .A 4 [229,231,561,232,562,563,234] [.A 4 [564,565,566,567,563,232] []]),
  ([0,1,5,18,18,20,20], .A 4 [568,569,570,571,572] [.A 2 [572,573,454,568,574,575,576,577] []]),
  ([1,1,2,5,10,16,18], .A 0 [578,147,275,579,580,581,582,150,280] [.A 0 [583,578,584,580,585] []]),
  ([1,1,2,10,16,18,20], .A 1 [586,587,588,589,590,591,592,593] [.A 1 [594,595,587,589,588,592,596] [.M 0x7ca41b820],.M 0x7ca41b420]),
  ([1,2,4,5,10,10,18], .A 3 [597,598,599,600,601,602,603,604,605,606] [.A 1 [607,608,599,609] []]),
  ([1,2,5,5,9,18,20], .A 2 [610,611,612,613,614,615,616] [.M 0x7c0d39582,.A 2 [617,618,619,620,621] [.M 0x7c0e39582]]),
  ([1,2,5,5,18,18,20], .A 2 [611,614,622,619,623,624,625] [.A 2 [552,611,626,622] []]),
  ([1,4,5,9,10,10,18], .A 3 [340,627,342,234,344,339] [.A 3 [628,340,629,339] []])
]
set_option maxHeartbeats 16000000 in
private theorem round2_ok : checkRound fTab liveSeeds 2 roundCerts2 = true := by decide +kernel

private def roundCerts3 : List (List ℕ × Cert) := [
  ([0,0,1,5,5,9,20], .A 0 [49,630,1] [.A 2 [631,632,633,394,120,462,634,635,636] [],.M 0x7cad18820]),
  ([0,0,1,5,10,18,20], .A 0 [10,408,1,147,410,637,356,638,211,639,152,640] [.M 0x7cad18820,.A 0 [412,641,642,643,147,644,408,640,638,645] []]),
  ([0,1,5,5,10,18,18], .A 0 [10,211,149,148,140,646] [.A 0 [432,647,10] [],.M 0x10a418820]),
  ([1,1,4,5,9,10,18], .A 0 [123,136,598,648] [.A 2 [148,649,650,651,652,653,654,655,656,657] [.M 0x7c472b080,.M 0x7ca470820]])
]
set_option maxHeartbeats 16000000 in
private theorem round3_ok : checkRound fTab liveSeeds 3 roundCerts3 = true := by decide +kernel

private abbrev Vr4 := verify fTab false (liveSeeds 4)
private def r4c0 : Cert := .A 1 [658,382,659,11,660] [.A 1 [661,662,663,11,664] [],.M 0x7cad20c41,.A 1 [662,663,665,664,666] []]
private theorem r4t0 : Vr4 12 (seedRowsMissed [0,0,1,1,18,18,18]) 13 r4c0 = true := by decide +kernel
private def r4c1 : Cert := .A 2 [667,4,668,1,438] [.A 0 [1,669,356,670,4,671,672,667,673] [.A 0 [674,675,676,677,1,678,679] []]]
private theorem r4t1 : Vr4 12 (seedRowsMissed [0,0,1,5,5,20,20]) 13 r4c1 = true := by decide +kernel
private def r4c2 : Cert := .A 2 [680,681,682,438,683,684,685,686,687] [.M 0x7da82ac80,.A 4 [688,689,690,680,691,692,693,694] [],.M 0x7ca468820,.M 0x7ca468820,.A 2 [695,696,697,682,681,686,684,685,687,694] [.A 2 [698,699,700,701,702,685] [],.M 0x7ca470820]]
private theorem r4t2 : Vr4 12 (seedRowsMissed [0,0,1,10,10,20,20]) 13 r4c2 = true := by decide +kernel
private def r4c3 : Cert := .A 2 [120,703,704,705,4,706,707] [.A 2 [708,709,710,711,712,704] [],.A 2 [713,714,704,671,4] [],.A 2 [715,708,704,671,716,706,717] []]
private theorem r4t3 : Vr4 12 (seedRowsMissed [0,0,5,5,5,9,9]) 13 r4c3 = true := by decide +kernel
private def r4c4 : Cert := .A 0 [718,630,719,40,315] [.A 3 [720,721,722,723,724,725,726,543,727] [],.A 2 [728,729,730,731,732,733,40] [.A 2 [734,735,736,731] []]]
private theorem r4t4 : Vr4 12 (seedRowsMissed [0,0,5,5,9,9,10]) 13 r4c4 = true := by decide +kernel
private def r4c5 : Cert := .A 0 [136,356,40,357,737,738,739] [.A 0 [740,741,742,743,744,737] [],.A 0 [745,136,746,747] [],.M 0x7cad10c80]
private theorem r4t5 : Vr4 12 (seedRowsMissed [0,0,5,5,9,10,10]) 13 r4c5 = true := by decide +kernel
private def r4c6 : Cert := .A 0 [139,543,148,748,703,123,749] [.M 0x7da82a862,.A 0 [750,545,543,123,749,751] [],.M 0x7cad10c80,.M 0x7cad10c80]
private theorem r4t6 : Vr4 12 (seedRowsMissed [0,0,5,5,9,18,18]) 13 r4c6 = true := by decide +kernel
private def r4c7 : Cert := .A 1 [752,114,753,754,327,14,755] [.A 1 [756,757,753,225,758,14,755] [],.A 1 [759,114,760,757,761,753,762,763] []]
private theorem r4t7 : Vr4 12 (seedRowsMissed [0,1,1,2,10,18,20]) 13 r4c7 = true := by decide +kernel
private def r4c8 : Cert := .A 1 [764,765,91,766,767,768,14,769,770,771] [.A 1 [772,773,774,766,775,14,776] [],.M 0x7cad20c41,.A 1 [777,773,52,778,766,770,771] []]
private theorem r4t8 : Vr4 12 (seedRowsMissed [0,1,1,2,16,18,18]) 13 r4c8 = true := by decide +kernel
private def r4c9 : Cert := .A 2 [779,780,127,781] [.A 0 [61,4,1,782,783,127,784,672,785] [.A 0 [676,675,786,1,787] []]]
private theorem r4t9 : Vr4 12 (seedRowsMissed [0,1,1,4,5,20,20]) 13 r4c9 = true := by decide +kernel
private def r4c10 : Cert := .A 1 [752,788,753,225,111,789,286,790] [.A 1 [791,756,792,225,753,790] [],.A 1 [756,788,793,225,794,795] []]
private theorem r4t10 : Vr4 12 (seedRowsMissed [0,1,1,10,10,18,20]) 13 r4c10 = true := by decide +kernel
private def r4c11 : Cert := .A 1 [752,114,796,286,797,798,757] [.A 1 [752,114,799,796,797,757] [.A 3 [800,801,802,803,790] []]]
private theorem r4t11 : Vr4 12 (seedRowsMissed [0,1,1,10,18,18,20]) 13 r4c11 = true := by decide +kernel
private def r4c12 : Cert := .A 0 [180,804,805,176,4,806,807,808,809,810] [.A 0 [811,812,813,814,4,180,807] [.A 14 [807,815,806,816] []],.M 0x7cad18820,.A 2 [817,818,176,819,806,820,807,821,822] []]
private theorem r4t12 : Vr4 12 (seedRowsMissed [0,1,2,5,5,18,18]) 13 r4c12 = true := by decide +kernel
private def r4c13 : Cert := .A 0 [277,507,187,823,824,825,826,827,828,509,829,830] [.A 0 [831,832,277,833,826,825,198,828,823,830] [],.A 0 [834,277,507,832,826,823,198,828,825,830] []]
private theorem r4t13 : Vr4 12 (seedRowsMissed [0,1,2,5,8,10,20]) 13 r4c13 = true := by decide +kernel
private def r4c14 : Cert := .A 0 [509,147,499,187,835,836,537,837] [.A 0 [811,812,509,838,537,839] [.M 0x7c672ac20,.M 0x7cae10c80],.A 0 [840,841,187,842,843,844] [.M 0x7c672ac20],.A 0 [509,147,499,187,835,836,537,837] [.M 0x7c672ac20,.M 0x7c672ac20,.M 0x7c672ac20,.M 0x7cae10c80],.M 0x7cad10c80]
private theorem r4t14 : Vr4 12 (seedRowsMissed [0,1,2,5,9,18,20]) 13 r4c14 = true := by decide +kernel
private def r4c15 : Cert := .A 2 [845,846,578,847,490,848,849] [.A 2 [850,851,847,852,853,848] [],.A 2 [488,854,855,848,490,856] [.M 0x7c8d41522],.A 2 [857,845,442,846,848,847] [.M 0x7c8e41522]]
private theorem r4t15 : Vr4 12 (seedRowsMissed [0,1,2,5,18,20,20]) 13 r4c15 = true := by decide +kernel
private def r4c16 : Cert := .A 3 [500,858,859,860] [.A 0 [861,862,858,863,864,865,866,867,868] [],.A 1 [869,870,871,872,873,874,875,876,877] [.A 1 [878,879,880,874,881] []]]
private theorem r4t16 : Vr4 12 (seedRowsMissed [0,1,2,8,9,9,10]) 13 r4c16 = true := by decide +kernel
private def r4c17 : Cert := .A 2 [122,882,454,883,274,884,885,886,887,888,889,890,891,892] [.A 13 [893,894,895,896,897,327,898,899] [],.A 3 [327,204,898,900,207,897,901,902,903] [.M 0x7dc46a020,.M 0x7dc468820,.M 0x7ca41b820],.M 0x7ca468820]
private theorem r4t17 : Vr4 12 (seedRowsMissed [0,1,2,8,9,20,20]) 13 r4c17 = true := by decide +kernel
private def r4c18 : Cert := .A 0 [207,509,904,206,371] [.A 0 [905,274,207,371] [],.A 0 [905,274,207,371] []]
private theorem r4t18 : Vr4 12 (seedRowsMissed [0,1,2,9,9,20,20]) 13 r4c18 = true := by decide +kernel
private def r4c19 : Cert := .A 0 [718,719,906,907,908] [.M 0x7c082b062,.A 2 [909,40,730,910,911,731,732,733] [.A 2 [912,913,914,911,915] []]]
private theorem r4t19 : Vr4 12 (seedRowsMissed [0,1,4,5,9,9,10]) 13 r4c19 = true := by decide +kernel
private def r4c20 : Cert := .A 0 [916,49,907,908] [.A 2 [917,909,918,49,919,920,921,916,911,922,923] [],.A 2 [924,925,926,919,927,928,929,374] [.A 2 [930,931,932,929,933] []]]
private theorem r4t20 : Vr4 12 (seedRowsMissed [0,1,4,5,9,9,20]) 13 r4c20 = true := by decide +kernel
private def r4c21 : Cert := .A 1 [934,935,936,199,273,218,10,937,598] [.A 1 [934,938,939,199,936,10,598] [],.A 1 [940,934,938,939,199,10,936] []]
private theorem r4t21 : Vr4 12 (seedRowsMissed [0,1,4,5,10,10,18]) 13 r4c21 = true := by decide +kernel
private def r4c22 : Cert := .A 0 [204,207,139,941,942] [.A 0 [943,207,204,944,139] [],.A 0 [943,207,204,944,139] []]
private theorem r4t22 : Vr4 12 (seedRowsMissed [0,1,4,9,9,18,20]) 13 r4c22 = true := by decide +kernel
private def r4c23 : Cert := .A 0 [10,148,945,547,252] [.A 0 [412,49,10,252] [],.A 0 [412,49,10,252] []]
private theorem r4t23 : Vr4 12 (seedRowsMissed [0,1,5,5,10,10,18]) 13 r4c23 = true := by decide +kernel
private def r4c24 : Cert := .A 2 [485,437,946] [.A 0 [154,947,731,948,949,950,951,952,953] [.A 0 [954,731,955,956,957,951,952] [],.A 0 [958,959,952,960,961,437,485,962] []]]
private theorem r4t24 : Vr4 12 (seedRowsMissed [0,1,5,5,18,20,20]) 13 r4c24 = true := by decide +kernel
private def r4c25 : Cert := .A 0 [129,137,522,963,152,964] [.A 0 [129,965,963,137,966,964] [],.A 0 [433,967,152,968,137] []]
private theorem r4t25 : Vr4 12 (seedRowsMissed [0,1,5,9,10,10,20]) 13 r4c25 = true := by decide +kernel
private def r4c26 : Cert := .A 1 [969,970,971,972,973] [.A 0 [974,975,976,977,978,979,980,973,981,969,982,983] [.A 0 [984,985,975,986,979,978,973,971] [.M 0x7c472ac80],.A 0 [987,988,975,989,978,990,973,974] [.M 0x7c472ac80]]]
private theorem r4t26 : Vr4 12 (seedRowsMissed [0,1,5,10,10,18,18]) 13 r4c26 = true := by decide +kernel
private def r4c27 : Cert := .A 0 [123,345,991,992,49] [.A 3 [342,993,343,340,345,234,991,556,994] [.A 3 [342,995,996,997,998] []]]
private theorem r4t27 : Vr4 12 (seedRowsMissed [0,5,5,9,9,10,18]) 13 r4c27 = true := by decide +kernel
private def r4c28 : Cert := .A 3 [342,345,556,340,234,992] [.A 3 [342,999,1000,345,234] [],.A 1 [1001,1002,1003,234,1004,340] [.M 0x7cae20c41,.M 0x7dae49541]]
private theorem r4t28 : Vr4 12 (seedRowsMissed [0,5,5,9,10,10,18]) 13 r4c28 = true := by decide +kernel
private def r4c29 : Cert := .A 0 [805,1005,804,180] [.A 2 [1006,1007,1008,1009,1010,804,1011] [.A 2 [1012,1013,1010,1014,1008,1015,1011] []]]
private theorem r4t29 : Vr4 12 (seedRowsMissed [1,1,2,5,5,18,18]) 13 r4c29 = true := by decide +kernel
private def r4c30 : Cert := .A 3 [598,347,273,1016,543,136,945,218] [.A 3 [598,1017,273,1016,861,1018,218,838] [.M 0x7dc72ac20,.M 0x7ca41b820],.A 3 [1019,1020,945,1016,1021,136,1022,598,218,1017,1023] [.M 0x7dc92ac20,.M 0x7ca41b820],.A 3 [1024,1019,1016,945,543,136,598,218,1025,1026] [.M 0x7dc92ac20],.M 0x7da72ac20,.M 0x7da92ac20,.M 0x7ca41b420]
private theorem r4t30 : Vr4 12 (seedRowsMissed [1,1,5,5,9,10,18]) 13 r4c30 = true := by decide +kernel
private def r4c31 : Cert := .A 0 [1027,308,598,306,1028,1029,1030] [.A 0 [1031,598,306,1032,308] [.A 3 [1033,1034,945,598,1035,1027] []],.A 3 [1036,945,598,1037,306,1035,1038,1039] [.M 0x7c662b020]]
private theorem r4t31 : Vr4 12 (seedRowsMissed [1,2,4,5,8,9,18]) 13 r4c31 = true := by decide +kernel
private def r4c32 : Cert := .A 0 [306,1040,619,1041,602,1042,601,1043,1044,1045,1046,1047] [.A 13 [607,1048,612] [],.A 13 [607,599,1042,1049,598,1050,1051,1052,1053,1045,1054,1055] [],.M 0x7cad10c80]
private theorem r4t32 : Vr4 12 (seedRowsMissed [1,2,4,5,8,10,16]) 13 r4c32 = true := by decide +kernel
private def r4c33 : Cert := .A 3 [597,598,599,601,602,603,1056,1057,1058,605,273,218] [.A 1 [607,1059,599,1028,1060,603,1061,1062,1063] [.A 1 [1064,599,607,1065,1028] []],.A 13 [306,1028,607,1066,1067] [.M 0x7c462b080]]
private theorem r4t33 : Vr4 12 (seedRowsMissed [1,2,4,5,8,10,18]) 13 r4c33 = true := by decide +kernel
private def r4c34 : Cert := .A 0 [1027,598,306,1068] [.A 3 [1036,945,1069,1070,1035,1071,306,1068,1072,1073] [],.A 3 [1036,1069,945,1035,1071,1037,1038,306] [.M 0x7c662b020]]
private theorem r4t34 : Vr4 12 (seedRowsMissed [1,2,4,5,9,9,18]) 13 r4c34 = true := by decide +kernel
private def r4c35 : Cert := .A 1 [598,337,604,1074,1075,945] [.M 0x7cad20c41,.M 0x7cad20c41,.A 3 [598,1076,1077,1074,1078,1079,1080,606,604] [.A 3 [1081,1082,945,1083,1080,1077] [],.A 3 [1084,1085,1079,1086,945,1077] []]]
private theorem r4t35 : Vr4 12 (seedRowsMissed [1,2,5,5,10,10,18]) 13 r4c35 = true := by decide +kernel
private def r4c36 : Cert := .A 3 [1087,1088,222,284] [.A 0 [1089,1090,1091,1092,1093,1094,1095,557,1096] [.A 0 [1097,1098,1099,1094,1100] []]]
private theorem r4t36 : Vr4 12 (seedRowsMissed [1,2,5,8,9,10,10]) 13 r4c36 = true := by decide +kernel
private def r4c37 : Cert := .A 0 [1045,1040,1101,1102,1103,1104] [.A 0 [1105,1106,1107,1108,1102] [],.A 0 [1109,1110,1111,1112,1045] [],.A 0 [1113,1111,1045,1112,1114] []]
private theorem r4t37 : Vr4 12 (seedRowsMissed [1,2,5,8,9,10,20]) 13 r4c37 = true := by decide +kernel
private def r4c38 : Cert := .A 0 [1045,1115,1116] [.A 3 [1117,973,1110,1118,1119,1120,1121,1122,1123] [],.A 3 [1117,1124,1110,1116,1125,973,1121,1122,1126] [.M 0x7c662ac20]]
private theorem r4t38 : Vr4 12 (seedRowsMissed [1,2,5,9,9,18,20]) 13 r4c38 = true := by decide +kernel
private def r4c39 : Cert := .A 2 [1127,1128,1129,1130,1131,1132,1133] [.A 2 [1134,1127,1135,312,1130] [.M 0x7c8d39502],.A 2 [1136,1137,1129,1128,1130,1138] [.M 0x7c8e39502]]
private theorem r4t39 : Vr4 12 (seedRowsMissed [1,2,5,9,18,20,20]) 13 r4c39 = true := by decide +kernel
private def r4c40 : Cert := .A 0 [139,1139,1140,1141] [.A 2 [99,1142,1143,139,1139,1144,1145] [],.A 3 [1117,1110,1146,1147,1148,1126,139,1149,1145,1150] [.M 0x7c662ac20]]
private theorem r4t40 : Vr4 12 (seedRowsMissed [1,4,5,9,9,18,20]) 13 r4c40 = true := by decide +kernel
private def r4c41 : Cert := .A 3 [342,347,343,340,345,234] [.A 3 [342,1151,343,347,345,234] [],.A 3 [1152,340,342,345,234,1151] []]
private theorem r4t41 : Vr4 12 (seedRowsMissed [1,5,5,9,9,10,18]) 13 r4c41 = true := by decide +kernel
private def r4c42 : Cert := .A 3 [342,347,234,1153,340] [.A 3 [342,1151,234,1154] [.M 0x7dc92a820],.A 3 [628,340,342,1153,234,1151] [],.M 0x7da92a820]
private theorem r4t42 : Vr4 12 (seedRowsMissed [1,5,5,9,10,10,18]) 13 r4c42 = true := by decide +kernel
private def r4c43 : Cert := .A 0 [152,354,1155] [.A 2 [1145,965,1156,1157,1158,1159] [.A 2 [1145,965,1156,1160,1161,1162] [],.A 2 [1163,1164,1165,1166] []]]
private theorem r4t43 : Vr4 12 (seedRowsMissed [1,5,5,9,10,18,20]) 13 r4c43 = true := by decide +kernel
private def r4c44 : Cert := .A 0 [1167,1168,1145,1169,1170] [.M 0x7cad18820,.M 0x7cad18820,.A 2 [1167,1171,1172,1173,1158,1174] [.A 2 [1175,1167,1172,1176,1174,1158] []]]
private theorem r4t44 : Vr4 12 (seedRowsMissed [1,5,5,9,18,18,20]) 13 r4c44 = true := by decide +kernel
private def r4c45 : Cert := .A 0 [152,354,1177] [.A 2 [1178,1179,1180,1181,354,1182] [.M 0x7c4d59520,.M 0x7ca470820,.A 2 [1183,1184,1185,1186] [],.A 2 [1187,1178,1183] []]]
private theorem r4t45 : Vr4 12 (seedRowsMissed [5,5,9,9,10,18,20]) 13 r4c45 = true := by decide +kernel
private def roundCerts4 : List (List ℕ × Cert) := [
  ([0,0,1,1,18,18,18], r4c0),
  ([0,0,1,5,5,20,20], r4c1),
  ([0,0,1,10,10,20,20], r4c2),
  ([0,0,5,5,5,9,9], r4c3),
  ([0,0,5,5,9,9,10], r4c4),
  ([0,0,5,5,9,10,10], r4c5),
  ([0,0,5,5,9,18,18], r4c6),
  ([0,1,1,2,10,18,20], r4c7),
  ([0,1,1,2,16,18,18], r4c8),
  ([0,1,1,4,5,20,20], r4c9),
  ([0,1,1,10,10,18,20], r4c10),
  ([0,1,1,10,18,18,20], r4c11),
  ([0,1,2,5,5,18,18], r4c12),
  ([0,1,2,5,8,10,20], r4c13),
  ([0,1,2,5,9,18,20], r4c14),
  ([0,1,2,5,18,20,20], r4c15),
  ([0,1,2,8,9,9,10], r4c16),
  ([0,1,2,8,9,20,20], r4c17),
  ([0,1,2,9,9,20,20], r4c18),
  ([0,1,4,5,9,9,10], r4c19),
  ([0,1,4,5,9,9,20], r4c20),
  ([0,1,4,5,10,10,18], r4c21),
  ([0,1,4,9,9,18,20], r4c22),
  ([0,1,5,5,10,10,18], r4c23),
  ([0,1,5,5,18,20,20], r4c24),
  ([0,1,5,9,10,10,20], r4c25),
  ([0,1,5,10,10,18,18], r4c26),
  ([0,5,5,9,9,10,18], r4c27),
  ([0,5,5,9,10,10,18], r4c28),
  ([1,1,2,5,5,18,18], r4c29),
  ([1,1,5,5,9,10,18], r4c30),
  ([1,2,4,5,8,9,18], r4c31),
  ([1,2,4,5,8,10,16], r4c32),
  ([1,2,4,5,8,10,18], r4c33),
  ([1,2,4,5,9,9,18], r4c34),
  ([1,2,5,5,10,10,18], r4c35),
  ([1,2,5,8,9,10,10], r4c36),
  ([1,2,5,8,9,10,20], r4c37),
  ([1,2,5,9,9,18,20], r4c38),
  ([1,2,5,9,18,20,20], r4c39),
  ([1,4,5,9,9,18,20], r4c40),
  ([1,5,5,9,9,10,18], r4c41),
  ([1,5,5,9,10,10,18], r4c42),
  ([1,5,5,9,10,18,20], r4c43),
  ([1,5,5,9,18,18,20], r4c44),
  ([5,5,9,9,10,18,20], r4c45)
]
private theorem round4_ok : checkRound fTab liveSeeds 4 roundCerts4 = true := by
  unfold checkRound; rw [Bool.and_eq_true]; refine ⟨by decide +kernel, ?_⟩
  simp only [roundCerts4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨r4t0, r4t1, r4t2, r4t3, r4t4, r4t5, r4t6, r4t7, r4t8, r4t9, r4t10, r4t11, r4t12, r4t13, r4t14, r4t15, r4t16, r4t17, r4t18, r4t19, r4t20, r4t21, r4t22, r4t23, r4t24, r4t25, r4t26, r4t27, r4t28, r4t29, r4t30, r4t31, r4t32, r4t33, r4t34, r4t35, r4t36, r4t37, r4t38, r4t39, r4t40, r4t41, r4t42, r4t43, r4t44, r4t45⟩

private def roundCerts5 : List (List ℕ × Cert) := [
  ([0,0,5,5,9,10,18], .A 2 [148,543,136,359,244,630,945,651,656] [.A 0 [1188,1189,123,543,136,1190,1191] [],.A 0 [740,123,543,1192,136,1190,1193] [],.M 0x7ca468820,.M 0x7ca468820,.A 2 [1194,740,743,1195,1188,136,359,543,1192] []]),
  ([0,1,1,10,10,20,20], .A 0 [327,682,111,1196,893,1197,454,567,1198,790] [.M 0x7c0b2a862,.M 0x7c0c2a462,.A 0 [1199,457,454,986,893,790] [.M 0x7c0b2a462],.A 0 [327,682,111,1196,1200,1197,454,567,1198] [.M 0x7c0b2a462,.M 0x7c0b2a462,.M 0x7c0b2a462,.M 0x7c0b2a462]]),
  ([0,1,2,5,8,18,20], .A 0 [187,277,147,828,823,1201,1202,827,509,1203,1204,1205,1206] [.A 1 [199,1207,1208,1209,537,1210,1211,1212,1213,1214] [.M 0x7ca41b820],.A 13 [199,1215,1210,1216,1217,1218,1211,1219] [],.M 0x7cad18820,.M 0x7cad18820,.A 13 [199,1220,1221,147,1222] [.M 0x7ca41b820]]),
  ([0,1,4,5,9,9,9], .A 3 [190,1223,168,1224,1225,185,1226,1227,1228] [.A 3 [1229,1230,1231,191,1232] [],.A 3 [1229,1233,1234,191,1228,1226] [],.M 0x7ca41b420,.A 3 [1235,1236,1237,1232,1228,1238] []]),
  ([0,1,10,10,18,20,20], .A 1 [236,1239,238,1240,1241,1242] [.A 1 [1243,1244,1245,1242,1240,238] [],.M 0x7ca41b420,.A 1 [1246,1247,1240,1248,238] [.A 3 [1249,1250,1248,1251,1252,1253,1254,238,1255] [],.M 0x7ca41b820],.M 0x7ca41b420]),
  ([1,1,2,5,9,18,20], .A 0 [509,1256,187,1257] [.A 2 [835,278,1212,1258,1259,1260,1261,147,1262] [.A 2 [1263,1264,1265,1266,1212,1260,147,1267,1268] [.M 0x7ca478820],.M 0x7c0e41582,.M 0x7ca470820,.M 0x7ca470820,.M 0x7ca470820]]),
  ([1,1,2,8,8,9,10], .A 3 [860,284,1269,1270,1271] [.A 0 [860,1272,1273,1274,1275,858,1276,1277,1278,1279] [.M 0x7cae68c80,.M 0x7cae10c80,.A 0 [1280,1281,1282,860] [],.A 0 [1283,1284,1285,860,1278] []]]),
  ([1,1,4,5,8,9,10], .A 0 [40,718,1286,1287,1288] [.A 2 [40,1289,1290,1291,910,718,1292,1293,733,1288] [.M 0x7c0e51502,.A 2 [1294,1295,731,718] [],.M 0x7ca470820,.A 2 [912,1296,1295,40,1288,1290] []]]),
  ([1,1,5,9,10,18,20], .A 0 [152,354,1297] [.A 2 [1145,965,1298,1156,1299,1300,1301,973,1302,1165,1159] [.M 0x7c0e51582,.M 0x7ca470820,.M 0x7ca470820,.M 0x7ca470820]]),
  ([1,2,4,5,9,10,20], .A 0 [1040,306,1045,293,1303,1304,1305] [.A 2 [1306,619,612,1307,1308,293,1309,1310] [.M 0x7ca470820,.M 0x7ca470820,.M 0x7ca470820],.A 3 [1308,1311,1312,1313,1314,1053,1315,1316,306,1303,1057,1317,1318] [.M 0x7c0e61563,.M 0x7c0e61563,.M 0x7dca2ac20,.M 0x7c6629c20,.M 0x7ca41b820]]),
  ([1,2,4,5,9,18,18], .A 4 [1319,298,1320,1321,1322,1323,1324,1325,306,1326,1327,218] [.A 13 [306,304,1327,1328,126,1329,1330,1331,1332] [.M 0x7cae69062],.M 0x7c872a041,.M 0x7c462ac80,.A 1 [1333,1319,1327,1320,1334] [.M 0x7ccb20c41],.A 4 [1335,1336,1319,1337,1330,1338,1325,1323,218] [.M 0x7c872a041,.M 0x7ccb20c41]]),
  ([1,2,5,5,8,18,18], .A 0 [306,307,1339,1340] [.A 1 [1341,1342,1343,1325,1344,1345] [],.A 1 [1341,1342,1343,1325,1346,1347,1348] [],.A 2 [1349,1350,306,1339,304,1351,1340,305,1323] [.M 0x7c462ac80,.M 0x7ce810c80]]),
  ([1,2,5,5,9,9,18], .A 3 [598,1352,1071,1035,306,1353,719,1354,945,1027,1072] [.M 0x7c6629c20,.M 0x7c6629c20,.A 3 [1069,945,1355,1356,1035,1027,306,1357,719,1072] [.M 0x7c6629c20,.M 0x7c6629c20,.M 0x7c6629c20]]),
  ([1,2,5,5,9,10,18], .A 0 [306,49,1358] [.A 2 [1359,1360,1361,1362,1363,656,1364,1365,945,1366,1367,1368] [],.A 3 [1369,1370,1371,945,306,1313,1372] [.M 0x7c6629c20,.M 0x7c0e39563,.M 0x7c0e39563],.A 2 [1359,1361,1373,1374,656,1375,1376,945,1377] []]),
  ([1,2,5,5,10,18,20], .A 2 [611,614,126,619,1378,1379,613] [.M 0x7c462ac80,.A 2 [1380,1381,1382,1379,1378,1383] [.A 0 [1383,1380,1384,1385,1386,619,1340] []],.A 0 [619,611,1387,1388,1340,620,1389] [.M 0x7c0c2a862]]),
  ([1,4,5,9,10,10,20], .A 0 [152,333,344,129,1390,1391] [.A 0 [1392,152,333,968,1393] [.A 2 [1394,1395,152,1396,1397,1398,129,1399,1400,1401] [.M 0x7ca478820]],.A 2 [1402,152,1157,1397,1403,129,1404,1400,1401] [.M 0x7ca470820,.M 0x7ca470820]])
]
set_option maxHeartbeats 16000000 in
private theorem round5_ok : checkRound fTab liveSeeds 5 roundCerts5 = true := by decide +kernel

private abbrev Vr6 := verify fTab false (liveSeeds 6)
private def r6c0 : Cert := .A 1 [1405,895,1406,510,1211,1407,1408,1409,1410,1411,133,134] [.M 0x7dab2b083,.A 13 [1266,507,1412,1413,1414,509,1415,1416] [],.A 13 [1266,507,509,1417,1418,1419,1420] [],.M 0x7cad20c41,.M 0x7cad20c41,.M 0x7cad20c41,.M 0x7ca41b420]
private theorem r6t0 : Vr6 12 (seedRowsMissed [0,1,2,4,9,10,20]) 13 r6c0 = true := by decide +kernel
private def r6c1 : Cert := .A 2 [1421,845,847,1215,578,855,1422] [.A 0 [585,277,1423,1424,1425,1426,1427,1428,1429,1430,1203,1431] [],.M 0x7c8d41522,.A 4 [1432,1217,1433,1215,1434,578,454,1435,1436] [],.A 2 [1437,1421,847,1215,855,1422,1438,1439] [.M 0x7d4912c80]]
private theorem r6t1 : Vr6 12 (seedRowsMissed [0,1,2,5,10,20,20]) 13 r6c1 = true := by decide +kernel
private def r6c2 : Cert := .A 2 [120,1440,707,704,706,712,4,1441] [.A 2 [1442,1443,1444,1445,1446,712,1447] [],.A 2 [1448,1449,1450,1445,1451] [],.A 2 [1452,1453,1454,4,704,706,1455] [],.A 2 [1452,1456,1457,4,1458,704,1459] [],.A 2 [1456,1460,1461,1462,1441,1463,712] []]
private theorem r6t2 : Vr6 12 (seedRowsMissed [0,1,4,5,5,9,9]) 13 r6c2 = true := by decide +kernel
private def r6c3 : Cert := .A 0 [123,136,908,598,1464,1465,1466] [.A 2 [909,244,1467,1468,136,1469,1470,911,1471,1472,945,656,1473] [],.A 0 [1474,834,1475,1476,908] [.A 2 [1477,244,1478,1479,1480,148,1481,1482,945,1483] []],.A 0 [1484,123,136,908,1464,1485,545] [.M 0x7c472b080],.M 0x7c472b080]
private theorem r6t3 : Vr6 12 (seedRowsMissed [0,1,4,5,9,10,18]) 13 r6c3 = true := by decide +kernel
private def r6c4 : Cert := .A 0 [123,211,1466,1486,139,537,1487,837] [.A 0 [811,1476,1475,139,537,838] [.M 0x7cae18820],.A 0 [811,812,1488,211,537,838] [.M 0x7c672ac20],.A 0 [1489,1490,1491,1492,837] [.M 0x7c672ac20,.M 0x7c672ac20],.M 0x7cad18820,.M 0x7cad10c80,.M 0x7c472ac80]
private theorem r6t4 : Vr6 12 (seedRowsMissed [0,1,4,5,9,18,18]) 13 r6c4 = true := by decide +kernel
private def r6c5 : Cert := .A 3 [973,1493,152,1494,1495,1496,1145,1497,234] [.M 0x7da72a820,.A 1 [1498,1217,1499,1500,973,234,1501,1502,1495] [.M 0x7c6e31561,.M 0x7cae20c41,.M 0x7d2b6b041,.M 0x7ca41b820],.A 3 [1503,1504,1505,1506,973,1507,1145,1508,1509] [],.M 0x7da92ac20,.A 3 [1503,1504,1505,1510,1507,973,1145] [.M 0x7d041a820],.A 13 [1145,1217,973,152,1511,1512,1503] [.M 0x7cae20c41],.M 0x7da92a820,.M 0x7ca41b420,.A 1 [1508,1513,852,1514,234,152,1217,1495,1299,1503] [.M 0x7d041a820,.M 0x7cae20c41,.M 0x7d041a820],.A 1 [1515,1508,1217,1514,1516,1502,973,152,1299] [.M 0x7d041a820,.M 0x7cae20c41,.M 0x7d041a820],.M 0x7ca41b420,.A 0 [1517,1518,152,1519,1145,1217,1520,1521] [],.M 0x7cad18820]
set_option maxHeartbeats 16000000 in
private theorem r6t5 : Vr6 12 (seedRowsMissed [0,1,4,9,10,18,20]) 13 r6c5 = true := by decide +kernel
private def r6c6 : Cert := .A 0 [123,136,556,945] [.A 2 [148,1522,1523,1471,1524,136,1469,1525,656,655,945,1526,1527] [.A 2 [1528,1529,1530,1531,1532,136,148,945] [],.A 2 [1528,1529,1533,1534,244,136,148,945] [],.M 0x7ca470820],.M 0x7c4d31540,.M 0x7c472b080]
private theorem r6t6 : Vr6 12 (seedRowsMissed [0,1,5,5,9,10,18]) 13 r6c6 = true := by decide +kernel
private def r6c7 : Cert := .A 1 [151,222,284,532,973,1022] [.A 0 [1535,1536,979,975,974,973,151,1505,1537] [.A 0 [1538,1539,1540,1541,151,1542,1505] [.M 0x7c472ac80],.M 0x7cae10c80],.A 4 [1543,151,1544,1545,1546,1547,1548,1549,1550,1551,1552] [],.M 0x7cad20c41,.A 1 [535,536,532,973,284,1553,1554] [],.A 1 [1555,1556,151,1557,973,532] [.A 3 [1558,1559,1560,1561,1562,1563,1564] []]]
private theorem r6t7 : Vr6 12 (seedRowsMissed [0,1,5,9,10,18,18]) 13 r6c7 = true := by decide +kernel
private def r6c8 : Cert := .A 1 [225,973,795,1496,234,1565,983] [.A 1 [225,1566,973,1567,1568,1569] [.M 0x7c6e39561,.A 3 [1570,1571,1572,973,1573,800,983,1566,1574] []],.M 0x7c6d39561,.M 0x7cad20c41,.A 3 [1575,756,973,1576,983,793,1577] [.M 0x7c682ac20],.A 1 [1578,225,1496,973,234,795,1579,1580] [.M 0x7c682ac20]]
private theorem r6t8 : Vr6 12 (seedRowsMissed [0,1,5,10,10,18,20]) 13 r6c8 = true := by decide +kernel
private def r6c9 : Cert := .A 2 [682,454,567,1581,949,1582,137] [.A 2 [1583,564,949,567,1581,1432] [.M 0x7c8d49502],.A 2 [1584,454,137,1585,949,567,1581] [],.A 2 [1586,692,1587,1588] [.A 4 [1589,1590,1591,1592,1593,1594] [.M 0x7cc458820],.M 0x7d2812c80],.A 2 [692,682,454,1588,1582] [.M 0x7c8e49502,.M 0x7d2812c80,.M 0x7d2812c80]]
private theorem r6t9 : Vr6 12 (seedRowsMissed [0,1,5,10,10,20,20]) 13 r6c9 = true := by decide +kernel
private def r6c10 : Cert := .A 0 [139,991,248,249] [.A 2 [1595,123,1596,1597,1598,248,1599,1600,139,1601,1602,1603,1604] [.A 2 [1605,1606,1607,1608,1609,1603,1597] [],.A 2 [1605,1610,1611,1612,1603,1604,1601,1602] [],.A 2 [1605,1607,1595,1609,248,991,139,1601] []]]
private theorem r6t10 : Vr6 12 (seedRowsMissed [0,5,5,9,9,18,18]) 13 r6c10 = true := by decide +kernel
private def r6c11 : Cert := .A 0 [152,1145,992,1613] [.A 2 [1145,152,1614,1615,1616,1617,1602,1618,1619] [.M 0x7c0e51582],.A 2 [1145,965,1620,1621,152,1622,1182] [.M 0x7c4d59520,.M 0x7c492ac80],.M 0x7c4d31520,.M 0x7cad18820,.A 0 [1623,1624,1621,1145,647,1625] [],.M 0x7c492ac80,.M 0x7c492ac80]
private theorem r6t11 : Vr6 12 (seedRowsMissed [0,5,5,9,10,18,20]) 13 r6c11 = true := by decide +kernel
private def r6c12 : Cert := .A 2 [1626,712,120,1447,1445,4,1627,704,706] [.A 2 [1628,1444,1449,712,1447,1445] [],.A 2 [1628,1454,714,1629,120,704] [],.A 2 [1630,1631,1632,1440,1458,1633,712] [],.A 2 [1634,1635,712,1636,1447,1445,1463,706,1441] []]
private theorem r6t12 : Vr6 12 (seedRowsMissed [1,1,4,5,5,8,9]) 13 r6c12 = true := by decide +kernel
private def r6c13 : Cert := .A 0 [973,1637,975,1638,1639,1640] [.M 0x7cad10c80,.A 3 [973,284,1641,1642,1643,1644,975,1645] [.A 3 [1646,1647,284,1642,1644,1648,305,1649] [],.A 3 [1647,1650,1651,1644,284,1642,1643,1652] [],.M 0x7dc72a820,.M 0x7dc72ac80]]
private theorem r6t13 : Vr6 12 (seedRowsMissed [1,1,5,9,10,18,18]) 13 r6c13 = true := by decide +kernel
private def r6c14 : Cert := .A 0 [308,309,306,310,1653,1654,1655,1656] [.M 0x7c082a862,.A 0 [1657,1658,1031,1659] [.M 0x7c6d39520],.A 0 [308,1660,1661,306,1655,1656] [.M 0x7c6e39520]]
private theorem r6t14 : Vr6 12 (seedRowsMissed [1,2,4,5,8,9,10]) 13 r6c14 = true := by decide +kernel
private def r6c15 : Cert := .A 0 [306,598,49,1308,1662,1304] [.A 3 [598,1308,1663,945,1664,1665,306,1666,1667,1362,1303,1668] [],.A 13 [1327,945,1669,1670,1671,1672,1673,1674] [.M 0x7c872a041,.M 0x7c872a041],.M 0x7c082ac62,.A 3 [1369,1308,945,1303,1057,1315,306,744,598,218] [.M 0x7dc62ac20,.M 0x7dc92ac20,.M 0x7c0e41563,.M 0x7ca41b820],.M 0x7c462b080]
private theorem r6t15 : Vr6 12 (seedRowsMissed [1,2,4,5,9,10,18]) 13 r6c15 = true := by decide +kernel
private def r6c16 : Cert := .A 0 [1045,973,1675,1112,1122,1676,1677,1678] [.A 3 [1679,973,1680,1681,1045,1121,1682,1683,1496,1684,1685] [],.A 3 [973,1686,1687,1126,1121,1125,1683,1045,1682,1688,1689] [.M 0x7c6d59500,.M 0x7dcd494c0,.M 0x7dcd49540,.M 0x7c662ac20],.M 0x7c662ac20,.A 0 [1690,1691,973,1111,1682,1692] [.M 0x7c662ac20]]
private theorem r6t16 : Vr6 12 (seedRowsMissed [1,2,5,8,9,18,20]) 13 r6c16 = true := by decide +kernel
private def r6c17 : Cert := .A 3 [327,893,1693,1694,1695,1696,1697] [.A 3 [1698,1699,1700,327] [.A 0 [1701,1702,1703,1704,1705,1706,1707,327,1708] [],.A 11 [1709,1710,1704,1699,1711,1700,893,1712,1713] [.M 0x7d8669c20]],.A 0 [1714,327,1700,1705,1715,1716,1707,1318,1708,1717] [.M 0x7dcd39523,.M 0x7d466b080,.M 0x7dae51520,.M 0x7dae41520,.M 0x7c6629c20],.M 0x7c282ac83,.M 0x7c0b2a062]
private theorem r6t17 : Vr6 12 (seedRowsMissed [1,2,8,9,10,20,20]) 13 r6c17 = true := by decide +kernel
private def r6c18 : Cert := .A 0 [345,1718,1719,1720,1721,1722,1723,1724] [.A 3 [1725,1146,1726,1727,345,1728,1729,1730,1731,1732,1733] [.M 0x7dc62a820],.A 2 [1734,1735,1173,1736,1737,992,1738,1598,1739,1740,1741,1742] [.A 0 [1743,1744,1745,1735] [],.M 0x7ca470820],.A 4 [1746,1726,1741,1747,1748,1738,1749,1598,1750,1751,1752,1753,1754] [.M 0x7c8a29c41,.M 0x7c8a69c41,.M 0x7c8a69c41,.M 0x7c8a69c41,.M 0x7c8a29c41,.M 0x7c8a69c41],.M 0x7c072a862,.M 0x7c072a862,.A 3 [1146,1725,1755,234,1756,1748,1732,1730] [.M 0x7dc62a820,.M 0x7dc82a820,.M 0x7dc92ac20,.M 0x7dc92b020,.M 0x7c0e39543],.A 3 [1146,1755,1756,1722,234,1757,1748,1758] [.M 0x7dc62a820,.M 0x7dc82a820,.M 0x7dc92b020,.M 0x7c0e39543],.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80]
private theorem r6t18 : Vr6 12 (seedRowsMissed [1,4,5,9,10,18,18]) 13 r6c18 = true := by decide +kernel
private def r6c19 : Cert := .A 0 [152,1145,1759,1760,1761,1724] [.A 2 [1145,965,1157,1165,1760,1762,1158] [.M 0x7c4d594c0,.M 0x7c4d59520],.A 2 [1145,1763,152,1157,1760,1764] [.M 0x7c4d594c0],.A 2 [1145,1402,1157,152,1396,1760,1765,1746] [.A 0 [1766,152,1743,1761,1402] [],.M 0x7dcd39500],.M 0x7cad18820,.A 2 [1145,1767,152,1396,1765,1760,1157,1768] [.M 0x7d8972820,.M 0x7d8672820,.M 0x7d8672820,.M 0x7c4d594c0,.M 0x7dc82ac20],.A 0 [152,1769,1770,1761,1771,1772] [.M 0x7c4e59520]]
private theorem r6t19 : Vr6 12 (seedRowsMissed [1,4,5,9,10,18,20]) 13 r6c19 = true := by decide +kernel
private def r6c20 : Cert := .A 2 [351,139,991,1773,248,1637,1774] [.A 2 [1165,1775,1776,1598,1637,1777,1778,1779] [.M 0x7c462ac80,.M 0x7c462ac80],.A 2 [1165,1780,1637,1598,991,1777,1781] [.M 0x7c462ac80,.M 0x7c462ac80],.A 2 [1165,1637,1779,248,991,351,1774] [.M 0x7c462ac80,.M 0x7c462ac80],.A 2 [1734,1782,1783,1784,991,1785] [.M 0x7c492b080,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80],.A 2 [1637,123,351,1786,1773,991,248,1774] [.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80],.A 2 [351,139,991,1773,248,1637,1774] [.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80]]
private theorem r6t20 : Vr6 12 (seedRowsMissed [1,5,5,9,9,18,18]) 13 r6c20 = true := by decide +kernel
private def r6c21 : Cert := .A 0 [1637,345,1640] [.A 2 [1165,1787,351,965,1788,1302,1789,345,1598,1790] [],.A 2 [1165,1637,1302,965,351,345,1598,1779] [.M 0x7c4d59520,.A 2 [1791,1302,1637,345,1792] []],.M 0x7cad18820,.A 3 [1146,1793,1794,1795,1637,234,1732] [.M 0x7dc62a820,.M 0x7dc82a820],.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7c462ac80]
private theorem r6t21 : Vr6 12 (seedRowsMissed [1,5,5,9,10,18,18]) 13 r6c21 = true := by decide +kernel
private def r6c22 : Cert := .A 3 [376,354,1796,1797,1798] [.M 0x7c662ac20,.M 0x7c662ac20,.M 0x7c662ac20,.M 0x7c662ac20,.M 0x7c662ac20,.M 0x7c662ac20]
private theorem r6t22 : Vr6 12 (seedRowsMissed [1,5,9,10,10,18,20]) 13 r6c22 = true := by decide +kernel
private def roundCerts6 : List (List ℕ × Cert) := [
  ([0,1,2,4,9,10,20], r6c0),
  ([0,1,2,5,10,20,20], r6c1),
  ([0,1,4,5,5,9,9], r6c2),
  ([0,1,4,5,9,10,18], r6c3),
  ([0,1,4,5,9,18,18], r6c4),
  ([0,1,4,9,10,18,20], r6c5),
  ([0,1,5,5,9,10,18], r6c6),
  ([0,1,5,9,10,18,18], r6c7),
  ([0,1,5,10,10,18,20], r6c8),
  ([0,1,5,10,10,20,20], r6c9),
  ([0,5,5,9,9,18,18], r6c10),
  ([0,5,5,9,10,18,20], r6c11),
  ([1,1,4,5,5,8,9], r6c12),
  ([1,1,5,9,10,18,18], r6c13),
  ([1,2,4,5,8,9,10], r6c14),
  ([1,2,4,5,9,10,18], r6c15),
  ([1,2,5,8,9,18,20], r6c16),
  ([1,2,8,9,10,20,20], r6c17),
  ([1,4,5,9,10,18,18], r6c18),
  ([1,4,5,9,10,18,20], r6c19),
  ([1,5,5,9,9,18,18], r6c20),
  ([1,5,5,9,10,18,18], r6c21),
  ([1,5,9,10,10,18,20], r6c22)
]
private theorem round6_ok : checkRound fTab liveSeeds 6 roundCerts6 = true := by
  unfold checkRound; rw [Bool.and_eq_true]; refine ⟨by decide +kernel, ?_⟩
  simp only [roundCerts6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨r6t0, r6t1, r6t2, r6t3, r6t4, r6t5, r6t6, r6t7, r6t8, r6t9, r6t10, r6t11, r6t12, r6t13, r6t14, r6t15, r6t16, r6t17, r6t18, r6t19, r6t20, r6t21, r6t22⟩

private lemma round0_inv (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 9) :
    RoundInv G (liveSeeds 0) := by
  intro v hv ha x hx W hW_nd hW_len hW_adj hW_near
  let obs0 (w : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
  have hvalid0 : ∀ w ∈ W, obs0 w ∈ validMasks := fun w _ => valid_c5_mask htf v ha w
  by_cases hpair : ∃ w ∈ W, obs0 w ∉ singMasks
  · obtain ⟨w0, hw0, hw0_pair⟩ := hpair
    obtain ⟨a, ha5⟩ := pullMask_pair_to_five (obs0 w0) (hvalid0 w0 hw0) hw0_pair
    let v' : Fin 5 → V := fun i => v (dih a false i)
    have hv'_inj : Function.Injective v' := hv.comp (dih_inj a false)
    have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj a false i j)
    have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a false i)
    let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    have hobs_eq : ∀ w : V, obs w = pullMask a.val false (obs0 w) := fun w =>
      observe_dih v a false w (valid_c5_mask htf v ha w)
    have hw0_5 : obs w0 = 5 := by rw [hobs_eq, ha5]
    let W_rest := W.erase w0
    have hperm0 : (w0 :: W_rest).Perm W := (List.perm_cons_erase hw0).symm
    have hW_rest_len : W_rest.length = 6 := by
      have h := hperm0.length_eq; simp [hW_len] at h; exact h
    let W_rest' := sortByKey obs W_rest
    have hperm_rest : W_rest'.Perm W_rest := perm_sortByKey obs W_rest
    have hW_rest'_len : W_rest'.length = 6 := by rw [hperm_rest.length_eq, hW_rest_len]
    have hW_rest'_sorted : (W_rest'.map obs).Pairwise (· ≤ ·) := by
      dsimp only [W_rest']; rw [map_sortByKey]; exact sorted_sortList _
    cases hW_eq : W_rest' with
    | nil => simp [hW_eq] at hW_rest'_len
    | cons w1 W5 =>
      have hW5_len : W5.length = 5 := by simp [hW_eq] at hW_rest'_len; exact hW_rest'_len
      let L := w0 :: w1 :: W5
      have hpermL : L.Perm W := ((hW_eq ▸ hperm_rest).cons w0).trans hperm0
      have hL_nd : L.Nodup := hpermL.nodup_iff.mpr hW_nd
      have hL_len : L.length = 7 := by rw [hpermL.length_eq, hW_len]
      have hL_adj : ∀ w ∈ L, G.Adj x w := fun w hw => hW_adj w (hpermL.subset hw)
      obtain ⟨f, hl⟩ := labelled_ordered_extendSeq htf v' hv'_inj hv'_adj x hx' L hL_nd hL_len hL_adj
      set m2 := obs w1
      set xs5 := W5.map obs
      have hxs5_len : xs5.length = 5 := by simp [xs5, hW5_len]
      have hpair_cons : (m2 :: xs5).Pairwise (· ≤ ·) := by simpa [hW_eq, m2, xs5] using hW_rest'_sorted
      have hxs5_sorted : xs5.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair_cons).2
      have hxs5_ge : ∀ y ∈ xs5, m2 ≤ y := (List.pairwise_cons.mp hpair_cons).1
      have hxs5_valid : ∀ y ∈ xs5, y ∈ validMasks := by
        intro y hy; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy; exact valid_c5_mask htf v' hv'_adj w
      have hm2_valid : m2 ∈ validMasks := valid_c5_mask htf v' hv'_adj w1
      have hhl_rw : Labelled G (extendSeq (extend (extend baseRows 6 37) 7 (m2 + 32)) 8 xs5) (8 + 5) f := by
        change Labelled G (extendSeq (extend (extend baseRows 6 (obs w0 + 32)) 7 (m2 + 32)) 8 xs5) (8 + 5) f at hl
        rwa [hw0_5] at hl
      have hcanon_eq : canon6 (xs5.reverse ++ [m2, 5]) = canon6 (W.map obs0) := by
        have hp1 : (xs5.reverse ++ [m2, 5]).Perm (5 :: m2 :: xs5) :=
          List.perm_append_comm.trans ((List.Perm.swap 5 m2 []).append (List.reverse_perm xs5))
        have hp2 : (5 :: m2 :: xs5).Perm (W.map obs) := by
          have : 5 :: m2 :: xs5 = L.map obs := by simp [L, hw0_5, m2, xs5]
          rw [this]; exact hpermL.map obs
        have hmap_pull : W.map obs = (W.map obs0).map (pullMask a.val false) := by
          rw [List.map_map]; exact List.map_congr_left fun w _ => hobs_eq w
        rw [canon6_perm (hp1.trans hp2), hmap_pull]
        exact canon6_dih_inv (fun m hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact hvalid0 w hw) a false
      rw [← hcanon_eq]
      have hvm_drop_sorted : ∀ k : ℕ, (validMasks.drop k).Pairwise (· ≤ ·) := fun _ =>
        (by decide +kernel : validMasks.Pairwise (· ≤ ·)).drop
      have hm2_cases : m2 = 0 ∨ m2 = 1 ∨ m2 = 2 ∨ m2 = 4 ∨ m2 = 5 ∨ m2 = 8 ∨
          m2 = 9 ∨ m2 = 10 ∨ m2 = 16 ∨ m2 = 18 ∨ m2 = 20 := by simpa [validMasks] using hm2_valid
      rcases hm2_cases with h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [0, 5] (validMasks.drop 0) xs5 initPairCert0 f
          initPair0_ok (hvm_drop_sorted 0) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 0 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [1, 5] (validMasks.drop 1) xs5 initPairCert1 f
          initPair1_ok (hvm_drop_sorted 1) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 1 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [2, 5] (validMasks.drop 2) xs5 initPairCert2 f
          initPair2_ok (hvm_drop_sorted 2) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 2 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [4, 5] (validMasks.drop 3) xs5 initPairCert3 f
          initPair3_ok (hvm_drop_sorted 3) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 3 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [5, 5] (validMasks.drop 4) xs5 initPairCert4 f
          initPair4_ok (hvm_drop_sorted 4) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 4 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [8, 5] (validMasks.drop 5) xs5 initPairCert5 f
          initPair5_ok (hvm_drop_sorted 5) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 5 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [9, 5] (validMasks.drop 6) xs5 initPairCert6 f
          initPair6_ok (hvm_drop_sorted 6) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 6 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [10, 5] (validMasks.drop 7) xs5 initPairCert7 f
          initPair7_ok (hvm_drop_sorted 7) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 7 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [16, 5] (validMasks.drop 8) xs5 initPairCert8 f
          initPair8_ok (hvm_drop_sorted 8) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 8 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [18, 5] (validMasks.drop 9) xs5 initPairCert9 f
          initPair9_ok (hvm_drop_sorted 9) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 9 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
      · rw [h] at hhl_rw hxs5_ge ⊢
        exact verifyInit_sound ht 5 _ 8 [20, 5] (validMasks.drop 10) xs5 initPairCert10 f
          initPair10_ok (hvm_drop_sorted 10) hxs5_len hxs5_sorted
          (fun y hy => validMasks_drop_mem 10 y (hxs5_valid y hy) (hxs5_ge y hy)) hhl_rw
  · push Not at hpair
    obtain ⟨w0, hw0, i0, hw0_i⟩ := hW_near
    have hw0_nz : obs0 w0 ≠ 0 := by
      intro hz
      have hb := (observe_bit (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) w0 5 i0.val).mpr
        ⟨i0.isLt, by simpa [Fin.ext_iff, Nat.mod_eq_of_lt i0.isLt] using hw0_i⟩
      dsimp only [obs0] at hz; rw [hz] at hb; simp at hb
    obtain ⟨a, ha1⟩ := pullMask_sing_to_one (obs0 w0) (hpair w0 hw0) hw0_nz
    let v' : Fin 5 → V := fun i => v (dih a false i)
    have hv'_inj : Function.Injective v' := hv.comp (dih_inj a false)
    have hv'_adj : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj a false i j)
    have hx' : ∀ i : Fin 5, ¬ G.Adj x (v' i) := fun i => hx (dih a false i)
    let obs (w : V) : ℕ := observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) w 5
    have hobs_eq : ∀ w : V, obs w = pullMask a.val false (obs0 w) := fun w =>
      observe_dih v a false w (valid_c5_mask htf v ha w)
    have hw0_1 : obs w0 = 1 := by rw [hobs_eq, ha1]
    let W_rest := W.erase w0
    have hperm0 : (w0 :: W_rest).Perm W := (List.perm_cons_erase hw0).symm
    have hW_rest_len : W_rest.length = 6 := by
      have h := hperm0.length_eq; simp [hW_len] at h; exact h
    let W_rest' := sortByKey obs W_rest
    have hperm_rest : W_rest'.Perm W_rest := perm_sortByKey obs W_rest
    have hW_rest'_len : W_rest'.length = 6 := by rw [hperm_rest.length_eq, hW_rest_len]
    let L := w0 :: W_rest'
    have hpermL : L.Perm W := (hperm_rest.cons w0).trans hperm0
    have hL_nd : L.Nodup := hpermL.nodup_iff.mpr hW_nd
    have hL_len : L.length = 7 := by rw [hpermL.length_eq, hW_len]
    have hL_adj : ∀ w ∈ L, G.Adj x w := fun w hw => hW_adj w (hpermL.subset hw)
    obtain ⟨f, hl⟩ := labelled_ordered_extendSeq htf v' hv'_inj hv'_adj x hx' L hL_nd hL_len hL_adj
    set xs6 := W_rest'.map obs
    have hxs6_len : xs6.length = 6 := by simp [xs6, hW_rest'_len]
    have hxs6_sorted : xs6.Pairwise (· ≤ ·) := by
      dsimp only [xs6, W_rest']; rw [map_sortByKey]; exact sorted_sortList _
    have hxs6_sing : ∀ y ∈ xs6, y ∈ singMasks := by
      intro y hy; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      have hwW : w ∈ W := hperm0.subset (List.mem_cons_of_mem _ (hperm_rest.subset hw))
      rw [hobs_eq]; exact pullMask_sing a (obs0 w) (hpair w hwW)
    have hhl_rw : Labelled G (extendSeq (extend baseRows 6 33) 7 xs6) (7 + 6) f := by
      change Labelled G (extendSeq (extend baseRows 6 (obs w0 + 32)) 7 xs6) (7 + 6) f at hl
      rwa [hw0_1] at hl
    have hcanon_eq : canon6 (xs6.reverse ++ [1]) = canon6 (W.map obs0) := by
      have hp1 : (xs6.reverse ++ [1]).Perm (1 :: xs6) :=
        List.perm_append_comm.trans ((List.reverse_perm xs6).cons 1)
      have hp2 : (1 :: xs6).Perm (W.map obs) := by
        have : 1 :: xs6 = L.map obs := by simp [L, hw0_1, xs6]
        rw [this]; exact hpermL.map obs
      have hmap_pull : W.map obs = (W.map obs0).map (pullMask a.val false) := by
        rw [List.map_map]; exact List.map_congr_left fun w _ => hobs_eq w
      rw [canon6_perm (hp1.trans hp2), hmap_pull]
      exact canon6_dih_inv (fun m hm => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm; exact hvalid0 w hw) a false
    rw [← hcanon_eq]
    have hsm_sorted : singMasks.Pairwise (· ≤ ·) := by decide +kernel
    exact verifyInit_sound ht 6 _ 7 [1] singMasks xs6 initSingCert f
      initSing_ok hsm_sorted hxs6_len hxs6_sorted hxs6_sing hhl_rw

private theorem solve_target : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro V _ _ G _ hdeg ht htf
  have r0 := round0_inv htf ht
  have r1 := round_step hdeg htf ht round0_ok r0
  have r2 := round_step hdeg htf ht round1_ok r1
  have r3 := round_step hdeg htf ht round2_ok r2
  have r4 := round_step hdeg htf ht round3_ok r3
  have r5 := round_step hdeg htf ht round4_ok r4
  have r6 := round_step hdeg htf ht round5_ok r5
  have r7 := round_step hdeg htf ht round6_ok r6
  exact seedClause_of_roundInv htf r7

end

end OMA

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact OMA.solve_target
