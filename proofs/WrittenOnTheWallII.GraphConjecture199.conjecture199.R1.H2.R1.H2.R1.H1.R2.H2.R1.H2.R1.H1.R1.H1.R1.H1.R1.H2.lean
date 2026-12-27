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


private def fTab_0 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1514c742584) (.L 0x110d44794c7)) (.L 0x1c0b52448611c6)) (.N (.N (.L 0x20de2718a7) (.L 0x1c083980122963)) (.L 0x1f0b51cc408909))) (.N (.N (.N (.L 0x89e35b1c6) (.L 0x180a38c8b71909)) (.L 0x10080048373cc7)) (.N (.L 0x23234e532121) (.L 0x2634857196f)))) (.N (.N (.N (.N (.L 0x1c0c59c064246a) (.L 0x1006010e848d8d)) (.L 0x912d13e05)) (.N (.N (.L 0x26916e2990c) (.L 0x1c08398045b1a3)) (.L 0xc531d4b81022))) (.N (.N (.N (.L 0x1e0c5a060098e9) (.L 0x1fad5250730c81)) (.L 0x126d43d8772c61)) (.N (.L 0x180838443531a6) (.L 0x172da32994c))))) (.N (.N (.N (.N (.N (.L 0x1590ad198e8) (.L 0xc6a6a4ee430c1)) (.L 0x2190953602)) (.N (.N (.L 0x1808385e432dac) (.L 0x609e3438c7)) (.L 0x188c40ded70027))) (.N (.N (.N (.L 0x7ca6ad273102c) (.L 0x180d505c33258b)) (.L 0x1a08388604a96c)) (.N (.L 0x1e0b51881131ae) (.L 0x102d1aca642981)))) (.N (.N (.N (.N (.L 0x1c08398221a54c) (.L 0x218ea58909)) (.L 0x1003034ae3a1f0)) (.N (.L 0x508af1b5c6) (.L 0x1c0d398434258b))) (.N (.N (.N (.L 0x1131a4298eb) (.L 0x20c4e798a8)) (.L 0x8087802d80cee)) (.N (.L 0x218e95b048) (.L 0x2429ae218eb)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006004874890a) (.L 0x180c300274a96d)) (.L 0x1e0b52504634c7)) (.N (.N (.L 0x110d4d214c7) (.L 0x100802d8d70cc7)) (.L 0x1007088684b1a6))) (.N (.N (.N (.L 0x110ce84914b) (.L 0x102a191e63a5a1)) (.L 0x10080886e7ad8d)) (.N (.L 0x10040890531d4b) (.L 0x1004089cd394cb)))) (.N (.N (.N (.N (.L 0x218e35b12a) (.L 0x3595a64258f)) (.L 0x10080044373cc7)) (.N (.L 0x10060048b609cf) (.L 0x1f8d5250730c8b))) (.N (.N (.N (.L 0x3bd021ad8d) (.L 0x182d40dc63ad81)) (.L 0x180c8e79cad)) (.N (.L 0x21916f814c7) (.L 0x180d3002438d8f))))) (.N (.N (.N (.N (.N (.L 0x1c08398221a544) (.L 0x1c293986452d81)) (.L 0x4219d6c73c06)) (.N (.N (.L 0x10040892531d6c) (.L 0x1e0b41c617a98d)) (.L 0xc53254b79030))) (.N (.N (.N (.L 0x3a12b1b1ae) (.L 0x912a5b1a3)) (.L 0x1c0d62022710eb)) (.N (.L 0x912a12d8e) (.L 0x180a485c33348b)))) (.N (.N (.N (.N (.L 0x1e2941cc322d81) (.L 0x90cd19509)) (.L 0x1008035e238dc6)) (.N (.L 0x1c2a4986b69dc1) (.L 0x10080048952dac))) (.N (.N (.N (.L 0x910d194c7) (.L 0x2304e798e8)) (.L 0x1f8d62d2730864)) (.N (.L 0x2415e63ad90) (.L 0x182a48dc8634e1))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x100710d044a9a6) (.L 0xc0c798013a963)) (.L 0x24614c742541)) (.N (.N (.L 0x10070048852dac) (.L 0x1e08398600a54d)) (.L 0x1d0941ccd1916c))) (.N (.N (.N (.L 0x1c294188e3a9a1) (.L 0x1c0b39849531a4)) (.L 0x1c083980122d82)) (.N (.L 0x1807304434916c) (.L 0x180a30c8b71d0d)))) (.N (.N (.N (.N (.L 0x1c0b518433b109) (.L 0x388ae78da6)) (.L 0x91a3298e8)) (.N (.L 0x10040892531d0b) (.L 0x1f0d524e61916c))) (.N (.N (.N (.L 0x9c4f1ad8d) (.L 0x1fad5a92830c81)) (.L 0xb605199cf)) (.N (.L 0x1c2a49c64638c1) (.L 0x102d1918532541))))) (.N (.N (.N (.N (.N (.L 0x1c0d41c644a96c) (.L 0x23515a742581)) (.L 0x1c28398645b1c1)) (.N (.N (.L 0x90e950dae) (.L 0x10081b8ea5bd8d)) (.L 0x180c4002752dae))) (.N (.N (.N (.L 0x1c083982c6914b) (.L 0x180b2044953cc7)) (.L 0x180d4044373d87)) (.N (.L 0x1c083982b1912a) (.L 0x21d4b7a1c6)))) (.N (.N (.N (.N (.L 0x1006004884a86c) (.L 0x180a38c8b7a12d)) (.L 0x1fad6292830c81)) (.N (.L 0x22532123235c1) (.L 0x1a0e68c8179caa))) (.N (.N (.N (.L 0x180b304484a984) (.L 0x80540083139f0)) (.L 0x100d1388752de8)) (.N (.L 0x218eb63d02) (.L 0x1c0c30c013a12d)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c0b518074244c) (.L 0x110d092296e)) (.L 0x24615a742541)) (.N (.N (.L 0x180730868531ab) (.L 0x1c0d6202e19d4b)) (.L 0x1003004c56b90c))) (.N (.N (.N (.L 0x100610d092296c) (.L 0xb5cf1b0a9)) (.L 0x1c0c5a0221bced)) (.N (.L 0x100e00482634a6) (.L 0x182a311e742561)))) (.N (.N (.N (.N (.L 0x3595a63a12a) (.L 0x1807304434b48b)) (.L 0x1f8c5a92830443)) (.N (.L 0x2322dc532541) (.L 0x40533c016886e))) (.N (.N (.N (.L 0x1f0c5a5071a9a6) (.L 0x182730c8f431a1)) (.L 0x1f8d5a92730864)) (.N (.L 0x1e0c598811212a) (.L 0x180c18029538cd))))) (.N (.N (.N (.N (.N (.L 0x98e810d2d) (.L 0x912a5b9e6)) (.L 0x18283116c72541)) (.N (.N (.L 0x10060048950dae) (.L 0x1c08398221ada4)) (.L 0x90e91b1ae))) (.N (.N (.N (.L 0x23235cf41521) (.L 0x1808380245b1a3)) (.L 0x1fac5a92730c81)) (.N (.L 0x1f8c5a926208ee) (.L 0x395cf33043)))) (.N (.N (.N (.N (.L 0x36aca63a12c) (.L 0x1731a429d2b)) (.L 0x1c08398015b043)) (.N (.L 0x10060048b609f0) (.L 0x21b48b714c7))) (.N (.N (.N (.L 0x1f2d520e619181) (.L 0x10080116273cc7)) (.L 0x1c08398044a862)) (.N (.L 0x1e0a4a0e322dc6) (.L 0x906c695e6))))))))
private def fTab_1 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1807308682254d) (.L 0x90e952d8f)) (.L 0x1c2b5248c698e1)) (.N (.N (.L 0x18093118f3a96d) (.L 0x1c0d41c2e1996c)) (.L 0x23514c742581))) (.N (.N (.N (.L 0x488a3719f0) (.L 0x1807304434248b)) (.L 0x805400221b9f0)) (.N (.L 0x90eb609f0) (.L 0x180a305c33a08b)))) (.N (.N (.N (.N (.L 0x1007010c84b44a) (.L 0x1124a652dc4)) (.L 0xa2033ad8e)) (.N (.N (.L 0x10040b92531d4c) (.L 0x1c0d6206471d2b)) (.L 0x108610d0c700ed))) (.N (.N (.N (.L 0x3a44342d8d) (.L 0xa53a96c68c81)) (.L 0x23465118e8)) (.N (.L 0x91036b8a9) (.L 0x90e22bda6))))) (.N (.N (.N (.N (.N (.L 0x434453296c) (.L 0x3231a531d09)) (.L 0x21909535e2)) (.N (.N (.L 0x1007088685348b) (.L 0x1e0b41c618194c)) (.L 0x1037b5d001ca8))) (.N (.N (.N (.L 0x1006004e84b06d) (.L 0x9d4f1a12c)) (.L 0x1008031ae10de7)) (.N (.L 0x2212a6896c) (.L 0x21d6c13906)))) (.N (.N (.N (.N (.L 0x9143694c9) (.L 0x1809400863b46c)) (.L 0x1c0d62022790ea)) (.N (.L 0x203235c179909) (.L 0x21da32bc4e))) (.N (.N (.N (.L 0x1807304435348b) (.L 0x20531d000904e)) (.L 0x1c0d52043240ec)) (.N (.L 0x1e0a4a0e3231a6) (.L 0x1e2c525035b4e1)))))) (.N (.N (.N (.N (.N (.N (.L 0x230453214d) (.L 0x23515a63a581)) (.L 0x1c0c59c013212a)) (.N (.N (.L 0x1006004884adac) (.L 0x1c0d6202e198eb)) (.L 0x1d2941cce19141))) (.N (.N (.N (.L 0x100608867425a4) (.L 0x1809400243b46c)) (.L 0x1c0c5a04f218ea)) (.N (.L 0x180c3008742962) (.L 0x1808300243b46c)))) (.N (.N (.N (.N (.L 0x1808304434a88c) (.L 0x23595a74b1e1)) (.L 0x8531d0a58864)) (.N (.L 0x110d0953487) (.L 0x1f2e5250619181))) (.N (.N (.N (.L 0x1c293986a72d81) (.L 0x180730c8f4a96c)) (.L 0x108710e064014d)) (.N (.L 0x1c08398221a48b) (.L 0x180d300243a14b))))) (.N (.N (.N (.N (.N (.L 0xc531d0b61022) (.L 0x910952d8f)) (.L 0x110ce82254d)) (.N (.N (.L 0x6531d095b081) (.L 0x608af80d0e)) (.L 0x2610af31d4b))) (.N (.N (.N (.L 0x2253a123235c1) (.L 0x180838c8e3254b)) (.L 0x180c4044e218eb)) (.N (.L 0x1c0a498476b96c) (.L 0x110d0d2b8c7)))) (.N (.N (.N (.N (.L 0x182930c8c69d01) (.L 0x31d4e1a12c)) (.L 0x8531d4b60864)) (.N (.L 0xa9e51b5c6) (.L 0x182a30dc742581))) (.N (.N (.N (.L 0x180730869531ab) (.L 0x18083844352d84)) (.L 0x696077086f)) (.N (.L 0x218ea5b1e2) (.L 0x110d44714c7))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x180a380884b446) (.L 0x170cc84b1a7)) (.L 0x21a08952da6)) (.N (.N (.L 0x52c4f61dc6) (.L 0x1c0c5a06479d2a)) (.L 0x1007088684914b))) (.N (.N (.N (.L 0x17b08569d2a) (.L 0x1809400243296c)) (.L 0x853a14b60443)) (.N (.L 0x1c0941c2c1914b) (.L 0x102d191e729901)))) (.N (.N (.N (.N (.L 0x180a480863a16c) (.L 0x389cf1b1a6)) (.L 0x20531d000886e)) (.N (.L 0x1c294188d3ad81) (.L 0x1c0e418045346c))) (.N (.N (.N (.L 0x89e342d8d) (.L 0x1c083980452d83)) (.L 0x1f0d5a4e608864)) (.N (.L 0x218e85b049) (.L 0x17112d194ca))))) (.N (.N (.N (.N (.N (.L 0x3494c742d8d) (.L 0x111da5790cb)) (.L 0x906b639e7)) (.N (.N (.L 0x1f0c41cc40892a) (.L 0x18083802452da3)) (.L 0x229c513e11))) (.N (.N (.N (.L 0x100e004874246d) (.L 0x110da4298e8)) (.L 0x100802dae118e3)) (.N (.L 0x1c09310225b0e8) (.L 0x91a3614c8)))) (.N (.N (.N (.N (.L 0x10060048950d8d) (.L 0x23230a642541)) (.L 0x1c0d41c221b96c)) (.N (.L 0x203235c17a0aa) (.L 0x1f0d59cc41214e))) (.N (.N (.N (.L 0x914d194c7) (.L 0x1c0730c0152d8d)) (.L 0x100d089ee430eb)) (.N (.L 0x231a513e11) (.L 0x23231a532141)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006004e84b563) (.L 0x12531d09191a1)) (.L 0x1c083988b6b92a)) (.N (.N (.L 0x102d1aca742981) (.L 0x508af19d10)) (.L 0x1c2c4a0cd72961))) (.N (.N (.N (.L 0x10ad298e848c81) (.L 0x329ae1a12c)) (.L 0x18081802c6b9e7)) (.N (.L 0x1e0c5a8c2425a7) (.L 0x102d1916532541)))) (.N (.N (.N (.N (.L 0xa12a58da6) (.L 0x90eb6b909)) (.L 0x1c2d6208f31d61)) (.N (.L 0x91436b8a6) (.L 0x1c0e418012296d))) (.N (.N (.N (.L 0x1e0941cc35396c) (.L 0x1c0d3982f22183)) (.L 0x10070048a68a06)) (.N (.L 0x1807304434254d) (.L 0x1006088684a98b))))) (.N (.N (.N (.N (.N (.L 0x98e810d2b) (.L 0x1c294188e3a961)) (.L 0x1e0d52481140cf)) (.N (.N (.L 0x1c08398221916c) (.L 0x10080048952da3)) (.L 0x1e0c4a0e352dc6))) (.N (.N (.N (.L 0x2352dae7a121) (.L 0x886e3150f)) (.L 0x20531d0009050)) (.N (.L 0x9d021a58d) (.L 0x180a305c43a56d)))) (.N (.N (.N (.N (.L 0x91091ad8e) (.L 0x10090048752dac)) (.L 0x1c2c4188f3ada1)) (.N (.L 0xbe036b8c5) (.L 0x102d191e729941))) (.N (.N (.N (.L 0x1f2d5250719181) (.L 0x20c4e7c105)) (.L 0x178d2429d6d)) (.N (.L 0x90c952c4d) (.L 0x1006010eb609cf))))))))
private def fTab_2 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1807300244254c) (.L 0x180c300274a963)) (.L 0x1e0b524c23a184)) (.N (.N (.L 0x1731a429d4b) (.L 0x1c0d41c2e1a96c)) (.L 0x90c74ad8d))) (.N (.N (.N (.L 0x409e35b1c6) (.L 0x170d2d214ea)) (.L 0x1c0d418221bcec)) (.N (.L 0x24aa0431d6c) (.L 0x1c0f4180121d2b)))) (.N (.N (.N (.N (.L 0x2414c74ac8d) (.L 0x192c49dc81a9a1)) (.L 0x10070bcce2254d)) (.N (.N (.L 0x8531d0b6044e) (.L 0x1c0b52064798ed)) (.L 0x1808300243a54b))) (.N (.N (.N (.L 0x9c4342d8d) (.L 0x182d30c8f42d81)) (.L 0x1c0839801229a2)) (.N (.L 0x1808384434b1a6) (.L 0x100d1918531d0a))))) (.N (.N (.N (.N (.N (.L 0x219d044a96c) (.L 0x90e81b1af)) (.L 0x2212a689e7)) (.N (.N (.L 0x180a4918e31d0d) (.L 0xc0879c0d14066)) (.L 0x1c2c41c6b719a1))) (.N (.N (.N (.L 0x100d004874246e) (.L 0x180d505c33a58b)) (.L 0x1c0d41c221b8ca)) (.N (.L 0x20de2635c6) (.L 0x21d6d13906)))) (.N (.N (.N (.N (.L 0x91032b4c9) (.L 0x21b48b73e05)) (.L 0x1c08398437298d)) (.N (.L 0x1e0a4a0c3638ed) (.L 0x1c0d398434254c))) (.N (.N (.N (.L 0x102d230a74a961) (.L 0x20c4e79ca8)) (.L 0x1c0d52043240c7)) (.N (.L 0x1c2a49ccd72d81) (.L 0x1c2a4a08c69d61)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006004e91214b) (.L 0x1006088674b1ab)) (.L 0x1e0b5248113506)) (.N (.N (.L 0x1e2d520c322d81) (.L 0x18073002452da3)) (.L 0x10070892d7114b))) (.N (.N (.N (.L 0x90c84a96c) (.L 0x3053ade4089cd)) (.L 0x1c0c5a0227914d)) (.N (.L 0x160c8a5b4e8) (.L 0x102d1aca63a981)))) (.N (.N (.N (.N (.L 0x112c663b10e) (.L 0x1e2b524c463d01)) (.L 0x1f0c5250608864)) (.N (.L 0x2515c63a16c) (.L 0x1808300244a9a3))) (.N (.N (.N (.L 0x100801d2e1ad8d) (.L 0x110d2a5b1a4)) (.L 0x8077002d80d0f)) (.N (.L 0x2024be00218eb) (.L 0x394cc7086d))))) (.N (.N (.N (.N (.N (.L 0x1f0b41cc40892a) (.L 0x2296c139e6)) (.L 0x99095356c)) (.N (.N (.L 0x1128a63a16c) (.L 0x14083c00a13c66)) (.L 0x1e0b51881140ef))) (.N (.N (.N (.L 0x1c0941c2c1b566) (.L 0x453212a5b064)) (.L 0xa531d0c68c81)) (.N (.L 0x21d095356c) (.L 0x1f0d525061916c)))) (.N (.N (.N (.N (.L 0x1006004874a86c) (.L 0x1c0c4a00652da3)) (.L 0x100813c874a96d)) (.N (.L 0x58caf8444e) (.L 0x1808300874a86c))) (.N (.N (.N (.L 0x1807300244a96d) (.L 0x904e315e8)) (.L 0x1fad62d4938c81)) (.N (.L 0x802400863ad8f) (.L 0x322dc531d2a))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x10070050968ccc) (.L 0x3287a54619161)) (.L 0x23496063a181)) (.N (.N (.L 0x180a385c33348b) (.L 0x1fad62d2830c81)) (.L 0x11212c690ca))) (.N (.N (.N (.L 0x90ed13ca6) (.L 0x17308579d6d)) (.L 0x853a96c68443)) (.N (.L 0x246aca642581) (.L 0x1808300243a56d)))) (.N (.N (.N (.N (.L 0x3952a5b06d) (.L 0x408ae78da6)) (.L 0x8531d0c68443)) (.N (.L 0x1134875b1c8) (.L 0x180e300243a9a3))) (.N (.N (.N (.L 0x70d6d7c0ac) (.L 0xa531d0960c81)) (.L 0x1c0d518301a56c)) (.N (.L 0x1009004863a96c) (.L 0x180a30c8c71d2d))))) (.N (.N (.N (.N (.N (.L 0x102d1912531d01) (.L 0x1e2941cc3231a1)) (.L 0x182830d2e6ad81)) (.N (.N (.L 0x4531d2a6b864) (.L 0xa531d2a68c81)) (.L 0x11348a7c0ab))) (.N (.N (.N (.L 0x100e004881b4a6) (.L 0x10060886952d84)) (.L 0x8531d0c68864)) (.N (.L 0x388ae7996c) (.L 0x10040b8ed2a14b)))) (.N (.N (.N (.N (.L 0x1c0b41c224a984) (.L 0x180a38d6f4258d)) (.L 0x18083802468dc6)) (.N (.L 0x408af80dae) (.L 0x1c0e418012346c))) (.N (.N (.N (.L 0x9162714c7) (.L 0x1fad62d4730c81)) (.L 0x120d43d82710eb)) (.N (.L 0x1c2a41c645b8c1) (.L 0x11aa4392c30d61)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c0d3982258d0c) (.L 0x90e36bca6)) (.L 0x18283918d72541)) (.N (.N (.L 0x180a48d6e31d0c) (.L 0x180c405c33a964)) (.L 0x1c0c40c0131dae))) (.N (.N (.N (.L 0x1006088684914b) (.L 0x102d1aca742581)) (.L 0x1c6c5a0cf3b461)) (.N (.L 0x1004124a63ad8d) (.L 0xb5cf1b0a6)))) (.N (.N (.N (.N (.L 0x3614c74254d) (.L 0xada32a12c)) (.L 0x886e79ca8)) (.N (.L 0x1006004874a96c) (.L 0x1c0d398434298b))) (.N (.N (.N (.L 0x9c457c46d) (.L 0x10080344f1b8c7)) (.L 0x1e0d51c81140cc)) (.N (.L 0x3230ad3a12a) (.L 0x1710cb6bd2a))))) (.N (.N (.N (.N (.N (.L 0x90e850dab) (.L 0x1006088674b14b)) (.L 0x10060890e2254d)) (.N (.N (.L 0x1006010e852d82) (.L 0x1c0d62064718eb)) (.L 0x10070892c6b94b))) (.N (.N (.N (.L 0x10291a9ae79d01) (.L 0x20479d01135c6)) (.L 0x1008011ae808c7)) (.N (.L 0x1807304434a98b) (.L 0x180d300243a06c)))) (.N (.N (.N (.N (.L 0xb46b714cc) (.L 0x1809400243adac)) (.L 0xc531d0e78c01)) (.N (.L 0x508b01b5c6) (.L 0x23230a63a121))) (.N (.N (.N (.L 0x1e0b398811212d) (.L 0x1807304434a964)) (.L 0x1a083886052e06)) (.N (.L 0x1007004884a96c) (.L 0x100610d09531a7))))))))
private def fTab_3 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1807300284b46c) (.L 0x132a43d2619161)) (.L 0x3212a588ec)) (.N (.N (.L 0x180a38c8b7192d) (.L 0x100708869531a4)) (.L 0x180b38448634ca))) (.N (.N (.N (.L 0x113085698ea) (.L 0x21d6d63909)) (.L 0x9142298e8)) (.N (.L 0x21d2b609e6) (.L 0x1731a42994b)))) (.N (.N (.N (.N (.L 0x180b500c710d89) (.L 0x4615e63a14b)) (.L 0x10060052a5b043)) (.N (.L 0xa0451b5e6) (.L 0x1c0e418043a96d))) (.N (.N (.N (.L 0x1007088684ad8d) (.L 0xa53296c68c81)) (.L 0x1c6d59ccf43061)) (.N (.L 0x110d2a634c7) (.L 0x102d1916531d21))))) (.N (.N (.N (.N (.N (.L 0x100610d044a96c) (.L 0x110d092296f)) (.L 0xa86571d6c)) (.N (.N (.L 0x180a48c8b71d0d) (.L 0x1c0d6202e19964)) (.L 0x90c752c4f))) (.N (.N (.N (.L 0x112e298e9191a1) (.L 0x180d505c33a12c)) (.L 0x186d41deb73061)) (.N (.L 0x1c09310477356c) (.L 0x1808300244a96d)))) (.N (.N (.N (.N (.L 0x9103694c9) (.L 0x1e0b398824254d)) (.L 0x1003005a571d0f)) (.N (.L 0x91036b8a6) (.L 0x1c0e418014ada3))) (.N (.N (.N (.L 0x1f2d4a0e619161) (.L 0x1fac5250730c81)) (.L 0xa53a12a58c81)) (.N (.L 0x246aca74a981) (.L 0x110d09531a7)))))) (.N (.N (.N (.N (.N (.N (.L 0x10060a1a33912c) (.L 0x1004088e57194b)) (.L 0x10060886742d8a)) (.N (.N (.L 0x18094118f31d6d) (.L 0x1807311e952d8d)) (.L 0x90c74a98e))) (.N (.N (.N (.L 0x219d092296c) (.L 0x100608868531ab)) (.L 0x18081802c719e7)) (.N (.L 0x2494c752d8d) (.L 0x170ce84a88b)))) (.N (.N (.N (.N (.L 0x91032b4c7) (.L 0x90c758909)) (.L 0x130833ce3005ae)) (.N (.L 0x1e0c398811212a) (.L 0x1006004875b44e))) (.N (.N (.N (.L 0x1e2c5a0e3534c1) (.L 0x453a12a5b464)) (.L 0x1c0d51c432410b)) (.N (.L 0x218e852de2) (.L 0x180a485c43adac))))) (.N (.N (.N (.N (.N (.L 0x4531d0953464) (.L 0x182930c8a5bd01)) (.L 0x1c083988b7352a)) (.N (.N (.L 0x1006004e95306d) (.L 0x588a3321f0)) (.L 0x180c4002952dae))) (.N (.N (.N (.L 0x21d095b8cc) (.L 0xa531d2a58c81)) (.L 0x1c6d620ce3ac61)) (.N (.L 0x50ca2719f0) (.L 0x9143715a6)))) (.N (.N (.N (.N (.L 0x180c5802742543) (.L 0x102d1916f3a121)) (.L 0x1608338600b5e7)) (.N (.L 0x1006010ea5b04f) (.L 0x91a3720a6))) (.N (.N (.N (.L 0x1807308684a98b) (.L 0x91ae29d0f)) (.L 0x821b9e7401b0)) (.N (.L 0x246aca84a981) (.L 0x3231af29909))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x10070886869126) (.L 0x1006004884a96c)) (.L 0x2352dc63a181)) (.N (.N (.L 0x10ad2990950c81) (.L 0x23445321d0)) (.L 0x98e21a18d))) (.N (.N (.N (.L 0x90ed13e05) (.L 0x102a1916f31d21)) (.L 0xa4ae7c0e8)) (.N (.L 0x18073086452d8d) (.L 0x18eb49de851881)))) (.N (.N (.N (.N (.L 0x2198e44254d) (.L 0x23595af32181)) (.L 0x10531d0908864)) (.N (.L 0x11390531d6c) (.L 0x120e29900091a3))) (.N (.N (.N (.L 0x70d6d7950c) (.L 0xa53a16c68c81)) (.L 0x1c0d5183019d09)) (.N (.L 0x113085798eb) (.L 0x10060284e78d8d))))) (.N (.N (.N (.N (.N (.L 0x1610ad31d09) (.L 0xa4a663c6d)) (.L 0x48cae7c16c)) (.N (.N (.L 0x110d4d73ca6) (.L 0x10080b9e33ad8d)) (.L 0x1e105a8c2611f1))) (.N (.N (.N (.L 0x9d0960da6) (.L 0x1c0839801231a3)) (.L 0x1008138863a54b)) (.N (.L 0x2415cf52d84) (.L 0x2254b6b8c8)))) (.N (.N (.N (.N (.L 0x100608869531ae) (.L 0x3ada37a12c)) (.L 0x1f8d5a92838443)) (.N (.L 0x40a036b8d1) (.L 0x18083008752dac))) (.N (.N (.N (.L 0x2216273cc7) (.L 0x1c0d41c647196c)) (.L 0x100d138865bd0c)) (.N (.L 0x46aca74254c) (.L 0x10060048850d8d)))))) (.N (.N (.N (.N (.N (.N (.L 0x100600487425ac) (.L 0x1c0b518223a184)) (.L 0x72b6b0e61a541)) (.N (.N (.L 0x102d1aca63a181) (.L 0x1808300244a963)) (.L 0x90e36b8a8))) (.N (.N (.N (.L 0x10060048a5898f) (.L 0x180d505c33248b)) (.L 0x1c6d41cce53061)) (.N (.L 0x1c0e68804514cc) (.L 0x1026231e852da1)))) (.N (.N (.N (.N (.L 0x1808384434a88c) (.L 0x1131a42b9eb)) (.L 0x886e7c0e5)) (.N (.L 0x2469ca642981) (.L 0x1c0d398435388b))) (.N (.N (.N (.L 0x1006088684a88b) (.L 0x20531d0020c4e)) (.L 0x180c8e7a0ad)) (.N (.L 0x1008004863a96c) (.L 0x1006004874246c))))) (.N (.N (.N (.N (.N (.L 0x100c004c849d4b) (.L 0x110ce84b1ae)) (.L 0x219095344f)) (.N (.N (.L 0x11348b714cc) (.L 0x1fac5a90730c81)) (.L 0x17b88b8152a))) (.N (.N (.N (.L 0x1006088684ad8a) (.L 0x453212a5b464)) (.L 0x18673ce81802d)) (.N (.L 0x3a1c21a58d) (.L 0x180d300243a96c)))) (.N (.N (.N (.N (.L 0x182940c8b638e1) (.L 0x180a385c34b48b)) (.L 0x1c0830c01635e7)) (.N (.L 0x20e22798b0) (.L 0x9162715e6))) (.N (.N (.N (.L 0x170cc84b1ab) (.L 0x8077808d140ce)) (.L 0x6960743843)) (.N (.L 0x2254b609ae) (.L 0x110d442bcc7))))))))
private def fTab_4 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x2414c74a964) (.L 0x171909690eb)) (.L 0x1e0b52482434ce)) (.N (.N (.L 0x1e2d520e322d81) (.L 0x22c4573ce8)) (.L 0x3515a63a12c))) (.N (.N (.N (.L 0x17a8657256c) (.L 0x102d1916542541)) (.L 0x18073002452d83)) (.N (.L 0x113e0431d6c) (.L 0x21da5708cf)))) (.N (.N (.N (.N (.L 0x1515a642584) (.L 0x192c49dc81a961)) (.L 0x1f2a4a0e622da1)) (.N (.N (.L 0x1c083984322d8e) (.L 0x1fcd62d4839864)) (.L 0x1e0b5188113cf0))) (.N (.N (.N (.L 0x1c0c58c0131d2d) (.L 0x182838c8e32d81)) (.L 0x102d239e75a181)) (.N (.L 0x23595ae42981) (.L 0x1710ed194ca))))) (.N (.N (.N (.N (.N (.L 0x1c093982252d0c) (.L 0x1ceb524ee41881)) (.L 0x182830c8952d81)) (.N (.N (.L 0x180a485c34348b) (.L 0x20df013905)) (.L 0x182838c8a638c1))) (.N (.N (.N (.L 0x180d300274306e) (.L 0x100d1916531d2a)) (.L 0x1c0d41c221b8c9)) (.N (.L 0x1e0a49881634e8) (.L 0x1807308684a88b)))) (.N (.N (.N (.N (.L 0x1006004874286d) (.L 0x234482b9f0)) (.L 0x1d08398430298d)) (.N (.L 0x2206d715e6) (.L 0x10060048b6890e))) (.N (.N (.N (.L 0x1807308695348b) (.L 0x182d40c8f3ad81)) (.L 0x120d3c1627910a)) (.N (.L 0x1c2a4a0cd72d81) (.L 0x11212a690eb)))))) (.N (.N (.N (.N (.N (.N (.L 0x184730c895b028) (.L 0x1f0c4a0e61a96d)) (.L 0x1004089a82b94b)) (.N (.N (.L 0x10070110952dac) (.L 0x180d605c331d4b)) (.L 0x1829391a653961))) (.N (.N (.N (.L 0x1006088674248b) (.L 0x102a1916f3a5a1)) (.L 0x100800489531a2)) (.N (.L 0x1b0b51da408989) (.L 0x180d305c33a18b)))) (.N (.N (.N (.N (.L 0x1494c74308d) (.L 0x23595a84b1e1)) (.L 0x1808304437296d)) (.N (.L 0x11254d21d0b) (.L 0x1f0d59cc40890e))) (.N (.N (.N (.L 0x18073044342d8a) (.L 0x23238c74a961)) (.L 0x2791453adb0)) (.N (.L 0x22542543235c1) (.L 0x180d385c43212b))))) (.N (.N (.N (.N (.N (.L 0x1807304434a96c) (.L 0x1e2c49cc352da1)) (.L 0x2206b639e7)) (.N (.N (.L 0x1f8c5a0e620449) (.L 0x140733c0b14068)) (.L 0x1004120af8194b))) (.N (.N (.N (.L 0x1e0b5188113109) (.L 0x1006191c952d8d)) (.L 0x8531d4b68864)) (.N (.L 0x1c0a490477356c) (.L 0x10040894d298eb)))) (.N (.N (.N (.N (.L 0x89e3635c6) (.L 0x1807308684b1ab)) (.L 0x1c0d41c221b94b)) (.N (.L 0x1c2a4986c71da1) (.L 0x90e95346c))) (.N (.N (.N (.L 0x10ad298e950c81) (.L 0x110d64298e8)) (.L 0x231ae788e8)) (.N (.L 0x90cb609e8) (.L 0x4615c63a54b))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x2414e952da4) (.L 0x8067008752c4f)) (.L 0x1798e84b070)) (.N (.N (.L 0x1f2d520e619161) (.L 0x1fad62d0730c81)) (.L 0x180c400263a543))) (.N (.N (.N (.L 0x2590ad798ea) (.L 0x1026191e7425a1)) (.L 0x4053a00110dcf)) (.N (.L 0x1e2a41cc322d81) (.L 0x10030052d2990c)))) (.N (.N (.N (.N (.L 0x1594c74306d) (.L 0x20d8d73ca6)) (.L 0xb445198e8)) (.N (.L 0x1c2a4a08d3ad81) (.L 0x1f0e525061916c))) (.N (.N (.N (.L 0x1c283986452d81) (.L 0x180c40dc63a54b)) (.L 0xb6033b8cf)) (.N (.L 0x11308531d0b) (.L 0x1807308684a9a4))))) (.N (.N (.N (.N (.N (.L 0x1006004e852d83) (.L 0x182930c8f63501)) (.L 0x98433ad8e)) (.N (.N (.L 0x10060052a58dae) (.L 0x1c0d6206e31d2a)) (.L 0x1807304434114b))) (.N (.N (.N (.L 0x3228ae31d09) (.L 0x170c8b795aa)) (.L 0x1f8d6292838443)) (.N (.L 0x158cad218e8) (.L 0x1807308684a98d)))) (.N (.N (.N (.N (.L 0x1808384434a98b) (.L 0x180a38c8b7992d)) (.L 0x906e314e8)) (.N (.L 0x1c2a418645b8e1) (.L 0x1c0d398221a5c4))) (.N (.N (.N (.L 0x1807305c342544) (.L 0x22c4571910)) (.L 0x100d0bc68538eb)) (.N (.L 0x1c2a41c64634c1) (.L 0x23595a642581)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006004874346c) (.L 0x100610d092296e)) (.L 0x992a11d6c)) (.N (.N (.L 0x91a3614c7) (.L 0xa54254b68c81)) (.L 0x10070890c6b94b))) (.N (.N (.N (.L 0x112d298e9191c1) (.L 0x10291918f3a9a1)) (.L 0x66b731077b461)) (.N (.L 0x1b0b51dc408988) (.L 0x102623ce84ada1)))) (.N (.N (.N (.N (.L 0x9103694c7) (.L 0x31d421a12c)) (.L 0x1fad62d4940c81)) (.N (.L 0x246b98532541) (.L 0x120d299e110dc4))) (.N (.N (.N (.L 0x20d8d7c0b1) (.L 0x20531d0020de2)) (.L 0x1c0d620437194b)) (.N (.L 0x90c75b048) (.L 0x180a4918e31d0b))))) (.N (.N (.N (.N (.N (.L 0x3594c74254d) (.L 0x10261914b7a121)) (.L 0x21a089535e6)) (.N (.N (.L 0x110d2a6b8e8) (.L 0x1008089ea590c7)) (.L 0x17b0853254b))) (.N (.N (.N (.L 0x10090b06d73ce8) (.L 0x237192a5b1a1)) (.L 0x1fad62d4930c81)) (.N (.L 0x90c74286c) (.L 0x1807304434298b)))) (.N (.N (.N (.N (.L 0x110d04694c7) (.L 0x180938c8b7190d)) (.L 0x1c6d41cce5b061)) (.N (.L 0x231a5809e6) (.L 0x21caf3204e))) (.N (.N (.N (.L 0x23594c742581) (.L 0x1c08398221a964)) (.L 0x1d08398430258d)) (.N (.L 0x1130853254b) (.L 0x132a43d2619181))))))))
private def fTab_5 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1807300884b44a) (.L 0x1006004874296f)) (.L 0x100411cad7254b)) (.N (.N (.L 0x102d230a642961) (.L 0x1e08398600a98d)) (.L 0x23228a63a121))) (.N (.N (.N (.L 0x4067c00910d6e) (.L 0x180d385c33248b)) (.L 0x10080048952d82)) (.N (.L 0x231a513e06) (.L 0x10af298e950c81)))) (.N (.N (.N (.N (.L 0x1009010c74296c) (.L 0x90e84a96f)) (.L 0x1e0d5248113d10)) (.N (.L 0x91236bca6) (.L 0x1c0d398221a88b))) (.N (.N (.N (.L 0xb86b6950c) (.L 0x1c083984352d8d)) (.L 0xa53212a68c81)) (.N (.L 0x89e34b1ae) (.L 0x10261916f3a541))))) (.N (.N (.N (.N (.N (.L 0x4b4651196c) (.L 0x26914e794cb)) (.L 0x1c28398644a981)) (.N (.N (.L 0x180a48c8b718ed) (.L 0x180d405c332964)) (.L 0x906c6b8a8))) (.N (.N (.N (.L 0x1c0941c2c6914b) (.L 0x102a1ade74b1a1)) (.L 0x1c08398015b443)) (.N (.L 0x1004120ae3296c) (.L 0x21d4b121c6)))) (.N (.N (.N (.N (.L 0x90e3694c9) (.L 0x102d191c63a541)) (.L 0x1c08398045b062)) (.N (.L 0x90eb609e6) (.L 0x1006010e95890e))) (.N (.N (.N (.L 0x1f2a4a0e619161) (.L 0xa53212a58c81)) (.L 0x1e0d52081140cb)) (.N (.L 0x90c75b04f) (.L 0x23231a542541)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006004891214d) (.L 0x100601d0970d8d)) (.L 0x990a68d6c)) (.N (.N (.L 0x1809411e63a96d) (.L 0x18083002452da3)) (.L 0x1c0941c8d329cb))) (.N (.N (.N (.L 0x110ce84b486) (.L 0x91a361509)) (.L 0x1c0d41c4e2196c)) (.N (.L 0x90ea5898d) (.L 0x10060b8674258b)))) (.N (.N (.N (.N (.L 0x1f0c5a0c40892a) (.L 0x8067012278d8d)) (.L 0x10080058d10de7)) (.N (.L 0x9d0952c6d) (.L 0x100e0048768ca8))) (.N (.N (.N (.L 0x100708909690ce) (.L 0x904f414ee)) (.L 0x1c083980453062)) (.N (.L 0x21916f298e8) (.L 0x11392a218eb))))) (.N (.N (.N (.N (.N (.L 0x90c74286d) (.L 0x1006088692296f)) (.L 0x18283116e6a541)) (.N (.N (.L 0x2495c63a16c) (.L 0x1c083980122543)) (.L 0x1007089096b94b))) (.N (.N (.N (.L 0x90e36b8af) (.L 0x10070886952d84)) (.L 0x1f0c5a92608864)) (.N (.L 0x235e25b8a6) (.L 0x9c4570da6)))) (.N (.N (.N (.N (.L 0x180b3002742543) (.L 0x98e21a12c)) (.L 0x1c2d41c8e52d81)) (.N (.L 0x1006004875b04f) (.L 0x1006004874b46c))) (.N (.N (.N (.L 0x1007088684a98d) (.L 0x100800482719e7)) (.L 0x23a023950f)) (.N (.L 0x1c2a41ccd72d81) (.L 0x110d09531af))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1515a742584) (.L 0x180b5044742584)) (.L 0x1130857254b)) (.N (.N (.L 0x24614c742561) (.L 0x2284571d10)) (.L 0x1c0b390224b4ca))) (.N (.N (.N (.L 0x21914d7c0a7) (.L 0x21d70489cf)) (.L 0xb0451bce8)) (.N (.L 0x90e952d8d) (.L 0x9d2d78d0c)))) (.N (.N (.N (.N (.L 0x100b10cc76212a) (.L 0x172c656bd2c)) (.L 0x110dcd298e8)) (.N (.L 0x2534875b1c8) (.L 0xb443638a6))) (.N (.N (.N (.L 0x335e21a16c) (.L 0x10080058d70cc7)) (.L 0x1c0d59c221bd2a)) (.N (.L 0x1c2c5246b718e1) (.L 0x395c66086d))))) (.N (.N (.N (.N (.N (.L 0x150ca4698e8) (.L 0x100d00525331e3)) (.L 0x984f1ad8e)) (.N (.N (.L 0x805300221b5cf) (.L 0x1c0b41c2f219a3)) (.L 0x101001165409f1))) (.N (.N (.N (.L 0x90e848da6) (.L 0x1fcc5a92839864)) (.L 0x10080058d10dc7)) (.N (.L 0x48de25b1c6) (.L 0x1e0b52081718ed)))) (.N (.N (.N (.N (.L 0x886c6b8a6) (.L 0x102d1916532121)) (.L 0x18073002a5b043)) (.N (.L 0x508b088dae) (.L 0x24614c742961))) (.N (.N (.N (.L 0x110d095348b) (.L 0xa531d0b60c81)) (.L 0x108710de64016d)) (.N (.L 0x1e0c5988243e11) (.L 0xa8a66386d)))))) (.N (.N (.N (.N (.N (.N (.L 0x3b4a652d83) (.L 0x1006004874256d)) (.L 0x112c856bd2a)) (.N (.N (.L 0x1e0b5248171d0d) (.L 0x588af19910)) (.L 0x2037b5c03950c))) (.N (.N (.N (.L 0x1c083982c7114b) (.L 0x9da5425e3)) (.L 0x1c0c5a04f21d4d)) (.N (.L 0x180b5044c425c7) (.L 0x1e2d5250322d81)))) (.N (.N (.N (.N (.L 0x1808304434a88b) (.L 0x110da45b9e5)) (.L 0x8531d0b68864)) (.N (.L 0x186941dae5b0c1) (.L 0x100601d221a18e))) (.N (.N (.N (.L 0x4614c74254b) (.L 0x22445718e8)) (.L 0x6950f10dd0)) (.N (.L 0x110d0953586) (.L 0x1807304434b1ab))))) (.N (.N (.N (.N (.N (.L 0x90c849d4c) (.L 0x100e00443634a6)) (.L 0x1e0d524811410f)) (.N (.N (.L 0x1c2a4a064634e1) (.L 0xa53a54b68c81)) (.L 0x11348a814eb))) (.N (.N (.N (.L 0x1807304434256c) (.L 0x1c083984352d84)) (.L 0x1003005a53a1cf)) (.N (.L 0xa0434b1ae) (.L 0x180d300243a56c)))) (.N (.N (.N (.N (.L 0x1006088684ad8e) (.L 0x182930de742981)) (.L 0x18081802c6b9e6)) (.N (.L 0x91501b5c5) (.L 0x2322de742541))) (.N (.N (.N (.L 0x910952dac) (.L 0x8077808c138d0)) (.L 0x1c4a41cd063443)) (.N (.L 0x912a588ed) (.L 0x110d042bcc7))))))))
private def fTab_6 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x414c752d83) (.L 0x1e2c520c35b4e1)) (.L 0x1c0b524223a184)) (.N (.N (.L 0x1807300884adac) (.L 0x1c0c41c6f3296d)) (.L 0x11308531d4b))) (.N (.N (.N (.L 0x68d6e7c0ac) (.L 0x180730449531a4)) (.L 0x6960810dcf)) (.N (.L 0x1006010e95b04f) (.L 0x91ae43ca6)))) (.N (.N (.N (.N (.L 0x1394c84b08d) (.L 0x19ac49dc830d61)) (.L 0x180a488eb235e6)) (.N (.N (.L 0x170d24298ea) (.L 0x1c0d6202e19d24)) (.L 0x104d298e84a864))) (.N (.N (.N (.L 0x31da21a16c) (.L 0x89e33b8a8)) (.L 0x1c0d59c22790c8)) (.N (.L 0x8869635cf) (.L 0x180930de74298d))))) (.N (.N (.N (.N (.N (.L 0x1c0c598433a12a) (.L 0x182930dc7431a1)) (.L 0x24594c742541)) (.N (.N (.L 0x1808385e43296d) (.L 0x20de2414c7)) (.L 0x1faf5a90731181))) (.N (.N (.N (.L 0x1c083982c1914d) (.L 0x100d1aca63a54c)) (.L 0x108810de63818d)) (.N (.L 0x100610ce82254b) (.L 0x180838c8b7194d)))) (.N (.N (.N (.N (.L 0x11254d3a16c) (.L 0x1809400875346c)) (.L 0x100300585740ef)) (.N (.L 0x8053002278dae) (.L 0x1f0e4a0e61916c))) (.N (.N (.N (.L 0x1006088695348b) (.L 0x1e08398600a96d)) (.L 0x106d3b94b7a061)) (.N (.L 0x1c2941c64634c1) (.L 0x180c3002742963)))))) (.N (.N (.N (.N (.N (.N (.L 0x394c852d83) (.L 0x1c294186e3b1a1)) (.L 0x34a96e31d0c)) (.N (.N (.L 0x1809385e43216d) (.L 0x1c0d6206471d4b)) (.L 0x182838c8a5b8c1))) (.N (.N (.N (.L 0x322cad31d09) (.L 0x180730909531a4)) (.L 0x1a08308604a98d)) (.N (.L 0x1ccb524ed4102c) (.L 0x1f0d525071916c)))) (.N (.N (.N (.N (.L 0x18073002442543) (.L 0xa8656bccc)) (.L 0x1c08398045b462)) (.N (.L 0x110d095116c) (.L 0x1f0d59cc40892a))) (.N (.N (.N (.L 0x10080052e1ad8d) (.L 0x1008191e952d8d)) (.L 0x180d3860332dea)) (.N (.L 0x1c08398221a88b) (.L 0x180d385c43286c))))) (.N (.N (.N (.N (.N (.L 0x1c08398221a54b) (.L 0x17348a7952b)) (.L 0x1007004864254d)) (.N (.N (.L 0x110c8b298e8) (.L 0x140833c0b14067)) (.L 0x10070886863566))) (.N (.N (.N (.L 0x1e0941cc160c8a) (.L 0x182c38dc64a961)) (.L 0x9162298e8)) (.N (.L 0x1c09310476b96c) (.L 0x100d004874254b)))) (.N (.N (.N (.N (.L 0x1c2a49864635c1) (.L 0x1004089ed395cb)) (.L 0x1f0d5250708864)) (.N (.L 0x408a36b8d1) (.L 0x110da471ca6))) (.N (.N (.N (.L 0xada3298ec) (.L 0x1008011a2798ee)) (.L 0x100d089ee610eb)) (.N (.L 0x1807308695116c) (.L 0x12531d2a191c1))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x2414e952c8d) (.L 0x2322de53a541)) (.L 0x2190952c4d)) (.N (.N (.L 0x18073008952dac) (.L 0x1fcd62d2839864)) (.L 0x1cab4a0cd51181))) (.N (.N (.N (.L 0x90ea689e6) (.L 0x10271916f325a1)) (.L 0x886e314e8)) (.N (.L 0x1807308692296c) (.L 0x18083002452dac)))) (.N (.N (.N (.N (.L 0x2198e44254b) (.L 0x10090b88640d8d)) (.L 0x1f8b5250730443)) (.N (.L 0x21d095b04e) (.L 0x182e68c8c29d41))) (.N (.N (.N (.L 0x395f05886d) (.L 0x453a14b63464)) (.L 0x1c0d518301a564)) (.N (.L 0x10080892e218eb) (.L 0x102d1aca642581))))) (.N (.N (.N (.N (.N (.L 0xe8a6a4c4608e8) (.L 0x19aa49de831181)) (.L 0x1c08398697356c)) (.N (.N (.L 0x3238e56992a) (.L 0x1c08398221a98d)) (.L 0x90ca5890f))) (.N (.N (.N (.L 0x7ca72d273102c) (.L 0x453214b63464)) (.L 0x1c0d41c22710cb)) (.N (.L 0x20de25b8a6) (.L 0x180b2090a6b8c7)))) (.N (.N (.N (.N (.L 0x3595a64254c) (.L 0x1809400865346c)) (.L 0x8531d0b60443)) (.N (.L 0x2246d740af) (.L 0x1f2e5250619161))) (.N (.N (.N (.L 0x22845718ef) (.L 0x904e314e8)) (.L 0x100d0bc68531c7)) (.N (.L 0x2186513e11) (.L 0x35b4ee4254c)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006004874254c) (.L 0x190b49dc8231aa)) (.L 0x90c953447)) (.N (.N (.L 0x1006004885346c) (.L 0x805400837c04e)) (.L 0x253a54b635c1))) (.N (.N (.N (.L 0x1c0941c2c7114d) (.L 0x1807304484b1a4)) (.L 0x1f8d62d2838443)) (.N (.L 0x100610d24531a7) (.L 0x1139af22ca6)))) (.N (.N (.N (.N (.L 0x910950da6) (.L 0x914b6b909)) (.L 0x1008089c452d8d)) (.N (.L 0x1c294186c71da1) (.L 0x1c0e418043a86c))) (.N (.N (.N (.L 0x12531d09191c1) (.L 0x808781a21b8c7)) (.L 0x1fad5a92838c81)) (.N (.L 0x110d0953486) (.L 0x180a4918e3a16d))))) (.N (.N (.N (.N (.N (.L 0x3234c53a12a) (.L 0x1006088e96914b)) (.L 0xa1e33ad8e)) (.N (.N (.L 0x1c08398435116c) (.L 0x1c0b5202f21da3)) (.L 0x1e0c4a0e352da6))) (.N (.N (.N (.L 0x10291ade6435c1) (.L 0x918d1bce8)) (.L 0x10080c06b635c7)) (.N (.L 0x90e850d8d) (.L 0x89c3634a6)))) (.N (.N (.N (.N (.L 0x1006088695b1c7) (.L 0x1809400243296d)) (.L 0x1008138864a96c)) (.N (.L 0x1c2a4a06b635c1) (.L 0x23594e84a981))) (.N (.N (.N (.L 0x1f2d4a0e619181) (.L 0x22c4e798e8)) (.L 0x5b5c238de8)) (.N (.L 0x110ce82254b) (.L 0x182a30c8d7a121))))))))
private def fTab_7 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x110d04298ed) (.L 0x17308579d4b)) (.L 0x1e0b5248113906)) (.N (.N (.L 0x10060bc8742dac) (.L 0x1808304434a964)) (.L 0x1a28399a322d81))) (.N (.N (.N (.L 0x24615a63a541) (.L 0x99a5425e3)) (.L 0x1c2c5a06482541)) (.N (.L 0x8067808752d82) (.L 0x1807308684b48b)))) (.N (.N (.N (.N (.L 0x1c0b524063a04c) (.L 0x23595a742581)) (.L 0x9123298e8)) (.N (.L 0x170d0953587) (.L 0x1c0e418012286c))) (.N (.N (.N (.L 0x88685b1af) (.L 0x1c08398221ad8d)) (.L 0xc0878c015b5c7)) (.N (.L 0x180838443531c6) (.L 0x102d1918532121))))) (.N (.N (.N (.N (.N (.L 0x9d096ad83) (.L 0xb86c6bca6)) (.L 0x23515c642d81)) (.N (.N (.L 0x1006004e84a983) (.L 0x89e3314e8)) (.L 0x218ea5bd02))) (.N (.N (.N (.L 0x7ca72d283902c) (.L 0x914d19509)) (.L 0x11388c29d0d)) (.N (.L 0x1c0a490487356c) (.L 0x3a54e1990c)))) (.N (.N (.N (.N (.L 0x3234e53212a) (.L 0x1809400863a86c)) (.L 0x1c083980153043)) (.N (.L 0x508a36b8cf) (.L 0x1c0e6a8645bd09))) (.N (.N (.N (.L 0x102d230a63a161) (.L 0x1fcd6292839864)) (.L 0x10080048a68a06)) (.N (.L 0x2192b609f0) (.L 0x130a439271916c)))))) (.N (.N (.N (.N (.N (.N (.L 0x1514c74b1a4) (.L 0x182940d6e3b1a1)) (.L 0x1130856992a)) (.N (.N (.L 0x1007088695348b) (.L 0x20de2718a8)) (.L 0x246a8a742561))) (.N (.N (.N (.L 0x1c083982c1914b) (.L 0x180b2044e4b4c7)) (.L 0x1c0d41c221b92a)) (.N (.L 0x21a48a5b1a7) (.L 0x10060b8674248b)))) (.N (.N (.N (.N (.L 0x322ca63a12a) (.L 0x10080048752dac)) (.L 0x1d08398430296d)) (.N (.L 0x22532543235c1) (.L 0x1006005a21a18e))) (.N (.N (.N (.L 0x100708909690ca) (.L 0x182d40c8e3ad81)) (.L 0x180d589e43214c)) (.N (.L 0x218e85bd22) (.L 0x10090b88642dac))))) (.N (.N (.N (.N (.N (.L 0x1808384434a9a6) (.L 0xc0c798014a96d)) (.L 0x1130856bd2a)) (.N (.N (.L 0x8531d2a70c8d) (.L 0x10080118d1b8c7)) (.L 0x26914f814eb))) (.N (.N (.N (.L 0x104923cc742c2c) (.L 0x18073008a5b1a3)) (.L 0x1f0c524e608864)) (.N (.L 0x20df0131c5) (.L 0x906c715a6)))) (.N (.N (.N (.N (.L 0x90e848d6c) (.L 0x1809385c33214c)) (.L 0xb045198e8)) (.N (.L 0x2515f031d6c) (.L 0x1006088684a98d))) (.N (.N (.N (.L 0x1e2d4a0e322d81) (.L 0x234457990e)) (.L 0x1c083980122982)) (.N (.L 0x113d458196c) (.L 0x3231a53212a))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x10070048868d86) (.L 0x46a8a63a12b)) (.L 0x232296e31d01)) (.N (.N (.L 0x1807300244256d) (.L 0x18073044352d84)) (.L 0x110d0963566))) (.N (.N (.N (.L 0x160ca431d09) (.L 0x102a1bcc74b1a1)) (.L 0x8531d0950443)) (.N (.L 0x1004120a63a96c) (.L 0xada32990c)))) (.N (.N (.N (.N (.L 0x98e86ac6c) (.L 0x1006004881b1af)) (.L 0x1f0a4a0e608864)) (.N (.L 0x90eb609cf) (.L 0x1c0e4180121da3))) (.N (.N (.N (.L 0x488685b1af) (.L 0x180d40dc63a96c)) (.L 0x694ee10df0)) (.N (.L 0x90c75892f) (.L 0x100d02c6573ccc))))) (.N (.N (.N (.N (.N (.L 0x2394c952c8d) (.L 0x170cc74114b)) (.L 0xa46571d6c)) (.N (.N (.L 0x122d29943239e1) (.L 0xc0881c0d13c66)) (.L 0x1c2c49c6b719a1))) (.N (.N (.N (.L 0x110ce84b5cb) (.L 0x4531d0b63464)) (.L 0x1c0d620221b8c7)) (.N (.L 0x1c0a310225b0e8) (.L 0x10060048752dac)))) (.N (.N (.N (.N (.L 0x1c2941864634e1) (.L 0x3053adc4089ed)) (.L 0x10080048a5b1a2)) (.N (.L 0x489e36b8d0) (.L 0x1808300243a96d))) (.N (.N (.N (.L 0x40679c044ac4e) (.L 0x904e3150f)) (.L 0xa531d0a58c81)) (.N (.L 0x246aca742581) (.L 0x110c8b714c7)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006004e84b46c) (.L 0x23515a63a181)) (.L 0x245bcc772541)) (.N (.N (.L 0x47a54b6b8e8) (.L 0x180d405c33a964)) (.L 0x11081bdae004e9))) (.N (.N (.N (.L 0x1006125c452d8f) (.L 0x1809400243a86c)) (.L 0x1c6d41cce4a861)) (.N (.L 0x904c6b8a6) (.L 0x10261918f3a1a1)))) (.N (.N (.N (.N (.L 0x90e32b4c9) (.L 0x90eb141cf)) (.L 0x10061388952d8d)) (.N (.L 0x408af1b5c6) (.L 0x1006004875890e))) (.N (.N (.N (.L 0x1807304434254c) (.L 0x918d1bcc7)) (.L 0x271145431b0)) (.N (.L 0x1008004864a96c) (.L 0x180d300243a46c))))) (.N (.N (.N (.N (.N (.L 0x1007010c81ad8a) (.L 0x3231ae29909)) (.L 0x10862392a685e7)) (.N (.N (.L 0x1128ae31d6c) (.L 0x1c08398044b1a3)) (.L 0x113886844aa))) (.N (.N (.N (.L 0x180b400263a543) (.L 0x3238c952d8d)) (.L 0x1308338e30058d)) (.N (.L 0x428434b1ae) (.L 0x180d300244254b)))) (.N (.N (.N (.N (.L 0x89e35b8a6) (.L 0x18094002452dac)) (.L 0x906e798a8)) (.N (.L 0x23a22798b0) (.L 0x22ca6409cf))) (.N (.N (.N (.L 0x89e3614c7) (.L 0x1c08398221a96c)) (.L 0x90c752c48)) (.N (.L 0x182a4918d31d01) (.L 0x110d24794c7))))))))
private def fTab_8 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1807308682254b) (.L 0xa8a663c6d)) (.L 0x232296d31d01)) (.N (.N (.L 0x1807304434a98d) (.L 0x4053a004189cf)) (.L 0x1006088684b14b))) (.N (.N (.N (.L 0x3b9e230d6c) (.L 0x180a38d6e3258d)) (.L 0xb4451bcc8)) (.N (.L 0x23235d142541) (.L 0x180f300243ac48)))) (.N (.N (.N (.N (.L 0x180a380864256c) (.L 0x1006088674114b)) (.L 0x180a488eb23606)) (.N (.N (.L 0x21d0a5b04e) (.L 0x1fad62d4830c81)) (.L 0xc53254b8102f))) (.N (.N (.N (.L 0x180c580263a543) (.L 0x1fcd5a92839864)) (.L 0x1c0d62022710c7)) (.N (.L 0x91436b8a9) (.L 0xb9af1b0a6))))) (.N (.N (.N (.N (.N (.L 0x1c493988b6a848) (.L 0x100608867431ab)) (.L 0x112c856992a)) (.N (.N (.L 0x24614c84a961) (.L 0x20df0138e5)) (.L 0x1c2c41c6a699c1))) (.N (.N (.N (.L 0x10040898f2994b) (.L 0x1809400243286c)) (.L 0x1d08398430254d)) (.N (.L 0x1e0a3988113109) (.L 0x1808300874a9a3)))) (.N (.N (.N (.N (.L 0x1808304434a9a7) (.L 0x916d2a1cf)) (.L 0x1c083980452c62)) (.N (.L 0x1e0a4a0c35b4ee) (.L 0x1c0e418043a56c))) (.N (.N (.N (.L 0x24614c74a961) (.L 0x120833ce02344e)) (.L 0x180d40603611ca)) (.N (.L 0x10070892a6b96c) (.L 0x9c4578da6)))))) (.N (.N (.N (.N (.N (.N (.L 0x2590a63a12a) (.L 0x1e2c4a0e352da1)) (.L 0xc53254b71022)) (.N (.N (.L 0x1809391e64296d) (.L 0x1c08398221a96d)) (.L 0x1c0a3982242584))) (.N (.N (.N (.L 0x1e0b5188111d09) (.L 0x102a1916f325a1)) (.L 0x1c0c5a043798ea)) (.N (.L 0x180930c8b634e8) (.L 0x1c0b3102e3a12a)))) (.N (.N (.N (.N (.L 0x6896a904588c7) (.L 0x1006088684b1af)) (.L 0x10080048952da2)) (.N (.L 0x1c2a4986469d01) (.L 0x1c0e4180121d6d))) (.N (.N (.N (.L 0x1007088685b1a6) (.L 0x1fcd62d4941864)) (.L 0x180d389e432a0b)) (.N (.L 0x2610af818eb) (.L 0x1007088684b48b))))) (.N (.N (.N (.N (.N (.L 0x3230a63a12a) (.L 0x180c300274296d)) (.L 0x408675b1cf)) (.N (.N (.L 0x1c6a4a0ed5b0c4) (.L 0x1e0b41c617994c)) (.L 0x1c2941c64635c1))) (.N (.N (.N (.L 0x1ca941ccd70d61) (.L 0x10060886952d8d)) (.L 0x1c083980152c43)) (.N (.L 0x1e0a4988112d8e) (.L 0x2254b7a1c6)))) (.N (.N (.N (.N (.L 0x89e3635c5) (.L 0x102d1918542541)) (.L 0x18083002452d83)) (.N (.L 0x1c2a498645b8e1) (.L 0x18083008952dac))) (.N (.N (.N (.L 0x1807300884a96c) (.L 0x5077a0ce011a2)) (.L 0x108810dc63818d)) (.N (.L 0x1807308685116c) (.L 0x90e84a96e))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1594e84b06d) (.L 0x170c8b29d4f)) (.L 0x180b2090f3254e)) (.N (.N (.L 0x10ad298e850c81) (.L 0x1fad5a50730c81)) (.L 0x1008004863a46c))) (.N (.N (.N (.L 0x1c0c598013a543) (.L 0x180d38c8e3212a)) (.L 0x1003034a63a1cf)) (.N (.L 0x1807308684916c) (.L 0x1808300874adac)))) (.N (.N (.N (.N (.L 0x1c09418476114b) (.L 0x100601c4e78d8d)) (.L 0x1f0b524e608864)) (.N (.L 0x2531d0952d81) (.L 0x100601d6d1890e))) (.N (.N (.N (.L 0x182838c8b634c1) (.L 0x1c0d4186479d6c)) (.L 0xb6033a1cf)) (.N (.L 0x90c742c49) (.L 0x10261916f3a9a1))))) (.N (.N (.N (.N (.N (.L 0x2414c9531a4) (.L 0x1006088674258d)) (.L 0x90c81ad8e)) (.N (.N (.L 0x3230ad7192a) (.L 0x1c0d6202e198ea)) (.L 0x254254b635c1))) (.N (.N (.N (.L 0x10ae298e848c81) (.L 0x11394d83c8b)) (.L 0x186d419cf61c61)) (.N (.L 0x1f8a4a0e62056c) (.L 0x10040892d298eb)))) (.N (.N (.N (.N (.L 0x3594c74254c) (.L 0x21d4b6bd09)) (.L 0x853216c68443)) (.N (.L 0x1c2a4186b69dc1) (.L 0x21da3288ce))) (.N (.N (.N (.L 0xb5c3614c7) (.L 0x234457190f)) (.L 0x120d3b96178d0c)) (.N (.L 0x20243e002196c) (.L 0x1006088684b1a7)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c0c598074246a) (.L 0x910952d8e)) (.L 0x18273116d72541)) (.N (.N (.L 0x23594c742981) (.L 0x100c0b8663a54b)) (.L 0x1e0c4a0e66b94b))) (.N (.N (.N (.L 0x7ca6ad073102c) (.L 0x180d485c33a98b)) (.L 0x10080886e7b0ed)) (.N (.L 0x1c0a3102263527) (.L 0x1006088684b48b)))) (.N (.N (.N (.N (.L 0x1006005095306d) (.L 0x1809400863adac)) (.L 0x1f8d6292830443)) (.N (.L 0x1c2a4a06c71da1) (.L 0x916d115ee))) (.N (.N (.N (.L 0x315af84443) (.L 0x89e371ca8)) (.L 0x1f8d62d4940864)) (.N (.L 0x18073044342544) (.L 0x180c18109538cd))))) (.N (.N (.N (.N (.N (.L 0x8531d0950c8d) (.L 0x246a8a64ade1)) (.L 0x99096b96c)) (.N (.N (.L 0x3235c72992a) (.L 0x1c0b5206479d2d)) (.L 0x218e952de2))) (.N (.N (.N (.L 0xa563799ae) (.L 0x1fcd62d4941c64)) (.L 0x1fad6292730c81)) (.N (.L 0x1c0c598044244e) (.L 0x102d1918531d21)))) (.N (.N (.N (.N (.L 0x1006004874254b) (.L 0x18094008652dac)) (.L 0x1c0d41c221b8cb)) (.N (.L 0x1141a4394cc) (.L 0x182830de74a981))) (.N (.N (.N (.L 0x180730443531ab) (.L 0x14083bc04609c6)) (.L 0x1f8d5a50730443)) (.N (.L 0x90c952c47) (.L 0x23595a84a981))))))))
private def fTab_9 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x150cad218e8) (.L 0x24614e952de1)) (.L 0x1004089c82b54b)) (.N (.N (.L 0x2322ca63a541) (.L 0x170d8429d0d)) (.L 0x1a29399a322d81))) (.N (.N (.N (.L 0x2246b639e6) (.L 0x18094002432dac)) (.L 0x65431ae7c061)) (.N (.L 0x21c6513e06) (.L 0x1c0d518645b909)))) (.N (.N (.N (.N (.L 0x218e352d89) (.L 0x1829311c742961)) (.L 0x1e0d5248113cd0)) (.N (.L 0x1e0c59c8113948) (.L 0x100601d4d10d0c))) (.N (.N (.N (.L 0x1c2941c645b1a1) (.L 0x20de2394c8)) (.L 0x1f8b5250730864)) (.N (.L 0x415ec10dae) (.L 0x91622b4cf))))) (.N (.N (.N (.N (.N (.L 0x421a8a65b00d) (.L 0x2610ae7994b)) (.L 0x17b0856a12a)) (.N (.N (.L 0x180a485c33b48b) (.L 0x14073400b13c68)) (.L 0x84540ded74001))) (.N (.N (.N (.L 0x100e004891b4a6) (.L 0x1004089ca695eb)) (.L 0x1188339e71802d)) (.N (.L 0x220457196c) (.L 0x1808385c33348b)))) (.N (.N (.N (.N (.L 0x3615a63a12a) (.L 0x102d191853a121)) (.L 0x1f8c5250730443)) (.N (.L 0x91e36b8c5) (.L 0x1a0e68c817a0aa))) (.N (.N (.N (.L 0xa531d0950c81) (.L 0x120833ce02304e)) (.L 0x1c0d620221b8ca)) (.N (.L 0x1008004e95b1ae) (.L 0x1f0c525061ada7)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006004874894d) (.L 0x10060048748d8d)) (.L 0x110ce85b12a)) (.N (.N (.L 0x2425af218eb) (.L 0x1807300244a963)) (.L 0x1829411a653961))) (.N (.N (.N (.L 0x160cad21d09) (.L 0x180d485c331d4c)) (.L 0x1008005821bcc7)) (.N (.L 0x1b8b51da620449) (.L 0x1f8d5250730c8c)))) (.N (.N (.N (.N (.L 0x1808304434a96c) (.L 0x488af1b4ce)) (.L 0x1c083980163443)) (.N (.L 0x1e0b398811212a) (.L 0x1f8e5250730c8c))) (.N (.N (.N (.L 0x1c283986a72d81) (.L 0x886e3950f)) (.L 0x231ae808e8)) (.N (.L 0x2610af31d0b) (.L 0x180a485c43216d))))) (.N (.N (.N (.N (.N (.L 0x1f0c59cc40892a) (.L 0x246150952de1)) (.L 0x18273116e6a541)) (.N (.N (.L 0x110d2a690e8) (.L 0x180c405c332964)) (.L 0x218e952c4f))) (.N (.N (.N (.L 0x91236b8af) (.L 0x23718a7431a1)) (.L 0x853a16c68864)) (.N (.L 0x10060114d12d8e) (.L 0x182a311c742561)))) (.N (.N (.N (.N (.L 0x90e84a96c) (.L 0x182938de642981)) (.L 0x10080058d73cc7)) (.N (.L 0x10060048848dae) (.L 0x110d0d214c7))) (.N (.N (.N (.L 0x100a0b8664258d) (.L 0x1c0d41c647194b)) (.L 0xbe03414ee)) (.N (.L 0x90ca5b1e8) (.L 0x19eb521c939881))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x10070048968946) (.L 0x110ce84b14b)) (.L 0x2192a5b4e2)) (.N (.N (.L 0x180a3118f3a12b) (.L 0x904e818a8)) (.L 0x1d2941ccd19161))) (.N (.N (.N (.L 0x112c85698ea) (.L 0x90ea5bd09)) (.L 0x18083844373d8d)) (.N (.L 0x100710d092296c) (.L 0x23230a63a141)))) (.N (.N (.N (.N (.L 0x100c004c74254b) (.L 0xac656bccc)) (.L 0x4053200110dcf)) (.N (.L 0x21d0a5b1c2) (.L 0x120d298e110dc4))) (.N (.N (.N (.L 0x50cad7a16c) (.L 0x9183298e8)) (.L 0x100d0c06742dea)) (.N (.L 0x10080894e218eb) (.L 0x10eb3bd0a69881))))) (.N (.N (.N (.N (.N (.L 0x2414c95308d) (.L 0x1121a5790cb)) (.L 0xa86573d6c)) (.N (.N (.L 0x508a36b9e6) (.L 0xa53214c68c81)) (.L 0x11388b7c0aa))) (.N (.N (.N (.L 0x1c083982c1914e) (.L 0xa53a12c68c81)) (.L 0x18083002a5b443)) (.N (.L 0x20de25b1c6) (.L 0x1006088684b1ab)))) (.N (.N (.N (.N (.L 0x100808869531a7) (.L 0x1809400863a96c)) (.L 0x1f0b5250708864)) (.N (.L 0x1c2a4986b635c1) (.L 0x1f2e520e619181))) (.N (.N (.N (.L 0x10070048b139e6) (.L 0x1808385c332d84)) (.L 0x1c0d59c4323d2a)) (.N (.L 0x22dc513e11) (.L 0x1c2a4986e431a1)))))) (.N (.N (.N (.N (.N (.N (.L 0x1e0d49cc112184) (.L 0x13293b906231a1)) (.L 0x90c95344f)) (.N (.N (.L 0x1e0b398811254d) (.L 0x89f0198a8)) (.L 0x1eac4a0e668d61))) (.N (.N (.N (.L 0x3228ad31d09) (.L 0x1c0d49c6f3214c)) (.L 0x886e79cb0)) (.N (.L 0x90e852d8e) (.L 0x10261918f4a9a1)))) (.N (.N (.N (.N (.L 0x10070048950da6) (.L 0x18094002431d6c)) (.L 0x1d08398430296c)) (.N (.L 0x1c2a4a06b69dc1) (.L 0x1c0e418044a86c))) (.N (.N (.N (.L 0x9c458446d) (.L 0x1c0d398647a16c)) (.L 0x10070048a68a08)) (.N (.L 0x1007088684a9a6) (.L 0x180d505c63a563))))) (.N (.N (.N (.N (.N (.L 0x98e853563) (.L 0x1c0e68c01494cc)) (.L 0x10070050d1ad8e)) (.N (.N (.L 0x1134872990c) (.L 0x1c0839801225a3)) (.L 0x21a48a5be07))) (.N (.N (.N (.L 0x90c748d6c) (.L 0xa53214b60c81)) (.L 0x1008004895b1a3)) (.N (.L 0x100708869531a6) (.L 0x10030054e2b4cc)))) (.N (.N (.N (.N (.L 0xa1a51b8cc) (.L 0x1809400243a96c)) (.L 0x10683396c79c61)) (.N (.L 0x508a36b8d0) (.L 0x91a37a0a6))) (.N (.N (.N (.L 0x1e2d4a0c322d81) (.L 0x904e7c0e5)) (.L 0x1008029c231c70)) (.N (.L 0x110c8952da6) (.L 0x110d242bcc7))))))))
private def fTab_10 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x18073044b1a189) (.L 0x1c2a4188c69d61)) (.L 0x2023b5c02254b)) (.N (.N (.L 0x1807300884a96d) (.L 0x18083808d13cce)) (.L 0x3595a63a12c))) (.N (.N (.N (.L 0x1790c740d6c) (.L 0x3a9ae1a12c)) (.L 0x1f8c5a92838443)) (.N (.L 0x246aca64a981) (.L 0x180f300875b048)))) (.N (.N (.N (.N (.L 0x1007010c84b58a) (.L 0x246a8a63a121)) (.L 0x219a579c50)) (.N (.N (.L 0x9d09531a3) (.L 0x1c0b5206479d8d)) (.L 0x912d194c8))) (.N (.N (.N (.L 0xa8656a16c) (.L 0x89e3718a8)) (.L 0x130733d030056d)) (.N (.L 0x1c2a49c64634c1) (.L 0x17112d195e6))))) (.N (.N (.N (.N (.N (.L 0x100610ce82254c) (.L 0x3231af298e8)) (.L 0x802380864a9af)) (.N (.N (.L 0x1e2d524c322d81) (.L 0x1c08398012296c)) (.L 0x110d04794c7))) (.N (.N (.N (.L 0x1004120af3296c) (.L 0x180d505c331d24)) (.L 0x1008005a21b9e7)) (.N (.L 0x1006088674112a) (.L 0x21d4b13906)))) (.N (.N (.N (.N (.L 0x1806204495350c) (.L 0x102d1916e3a121)) (.L 0x10030056573d10)) (.N (.L 0x8053002478dae) (.L 0x100601d4d10d8e))) (.N (.N (.N (.L 0x102d1916531d41) (.L 0x904e79ca8)) (.L 0x1141c45150d)) (.N (.L 0x1807304434116c) (.L 0x1e0a4a0c4634eb)))))) (.N (.N (.N (.N (.N (.N (.L 0x18483086b62807) (.L 0x23231a531d21)) (.L 0x180b2090f3254d)) (.N (.N (.L 0x102d230a64a961) (.L 0xa53a14b68c81)) (.L 0x246a8a742dc1))) (.N (.N (.N (.L 0x1614c74256d) (.L 0x102d191e742541)) (.L 0x10080116c788c7)) (.N (.L 0x180b5044c425a7) (.L 0x100708869531ab)))) (.N (.N (.N (.N (.L 0x148cae234c7) (.L 0x1728656bd2c)) (.L 0x1c0d620221bd4b)) (.N (.L 0x1e0c59c811212a) (.L 0x1c0d398221a08b))) (.N (.N (.N (.L 0x1807304434ad8a) (.L 0x3238c74a96c)) (.L 0x120d44182710ea)) (.N (.L 0x18073044322de8) (.L 0x3a04e1b1a6))))) (.N (.N (.N (.N (.N (.L 0x1807304434a88b) (.L 0x1730857a54b)) (.L 0x180a4844742c8d)) (.N (.N (.L 0x10060048742d82) (.L 0x588b01990f)) (.L 0x1807304434314b))) (.N (.N (.N (.L 0x2322dae2a121) (.L 0x10070886952da4)) (.L 0x853a14b68864)) (.N (.L 0x1808385636912a) (.L 0x1006010e84a96c)))) (.N (.N (.N (.N (.L 0x1c2941864638e1) (.L 0x102d191c742541)) (.L 0x1c0c418221bceb)) (.N (.L 0x615cf8444d) (.L 0x110d2d214c7))) (.N (.N (.N (.L 0x1f2d524e619161) (.L 0x2304571d0f)) (.L 0x10070116313cc8)) (.N (.L 0x2192b609e8) (.L 0x90e952d8e))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1514e84b08d) (.L 0x170c8b794ea)) (.L 0x2610ad3254b)) (.N (.N (.L 0x2535cf310eb) (.L 0x1fad62d2838c81)) (.L 0x1cab49ccd51181))) (.N (.N (.N (.L 0x1006004875344f) (.L 0x180d385c34a88b)) (.L 0x1a083886052d8d)) (.N (.L 0x10060048752c4c) (.L 0x1006088685348b)))) (.N (.N (.N (.N (.L 0x1129633b1a6) (.L 0x488ae78da6)) (.L 0x1f8d62d4930443)) (.N (.L 0x1e2a4a0c469d61) (.L 0x1c0d398434388b))) (.N (.N (.N (.L 0x50cad7c16c) (.L 0x918d1b8c7)) (.L 0x10060048952d83)) (.N (.L 0x1c2a4a08d31d61) (.L 0x180a3118e3a56d))))) (.N (.N (.N (.N (.N (.L 0x2394c9531a4) (.L 0x1006088696356f)) (.L 0x182838d2e6ad81)) (.N (.N (.L 0xa12a6386d) (.L 0xa53214b68c81)) (.L 0x1138867c0aa))) (.N (.N (.N (.L 0x1006125a452d8f) (.L 0x4531d0952c64)) (.L 0x1c083980122da2)) (.N (.L 0x10060246f12d8e) (.L 0x180730443431ab)))) (.N (.N (.N (.N (.L 0x910950d8d) (.L 0x1c0c4a0063a963)) (.L 0x1807300245b1a3)) (.N (.L 0x20dae818af) (.L 0x1c0d398221a144))) (.N (.N (.N (.L 0x22da5139e7) (.L 0x904e798a8)) (.L 0x1c0d59c2f1a14c)) (.N (.L 0x218a813e11) (.L 0x110d042b8c7)))))) (.N (.N (.N (.N (.N (.N (.L 0x100d0a86531d0c) (.L 0x23231a53a121)) (.L 0x1f2c5a0e61a541)) (.N (.N (.L 0x1e0b52481718ed) (.L 0x688af80d0e)) (.L 0x1c2c41ccd72961))) (.N (.N (.N (.L 0x7ca6ad283902c) (.L 0x10291918f3a1a1)) (.L 0x1c083980122542)) (.N (.L 0x1e0c51882425a7) (.L 0x10261918f3a141)))) (.N (.N (.N (.N (.L 0x32350531d2a) (.L 0x90c7589c9)) (.L 0x886e798b0)) (.N (.L 0x1c2a4a0645b8e1) (.L 0x100601d6d1890c))) (.N (.N (.N (.L 0x246a9c53a121) (.L 0x89e3414c7)) (.L 0x106d3b94f43061)) (.N (.L 0x90c74a86d) (.L 0x180a485c431d6d))))) (.N (.N (.N (.N (.N (.L 0x98e8531a3) (.L 0x111d096914b)) (.L 0x322033ad8e)) (.N (.N (.L 0x246aca642981) (.L 0x1c08398044ada3)) (.L 0x179d0c6b94b))) (.N (.N (.N (.L 0x1006088674248a) (.L 0x453a12a5b064)) (.L 0x1c0d620221b94b)) (.N (.L 0x1c0b398224a984) (.L 0x10261918e3a1a1)))) (.N (.N (.N (.N (.L 0x23515c64ad81) (.L 0x1008004863a96d)) (.L 0x4054400120dcf)) (.N (.L 0x1006010e85b04f) (.L 0x9d4d78d0c))) (.N (.N (.N (.L 0x1c0b310224254d) (.L 0x22c4579910)) (.L 0x1a083886053206)) (.N (.L 0x1c28398644a961) (.L 0x1807308695316f))))))))
private def fTab_11 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1590a63a12d) (.L 0x21d6c139e6)) (.L 0x1798e86106b)) (.N (.N (.L 0x1809305e43a16d) (.L 0x1c0d41c2e19944)) (.L 0x1cab41ccd51181))) (.N (.N (.N (.L 0x110c8a694c7) (.L 0x1c0d4986f3a14c)) (.L 0x4531d0953022)) (.N (.L 0x178cc84916c) (.L 0x1808300874a96d)))) (.N (.N (.N (.N (.L 0x99024a96c) (.L 0x90e852d8f)) (.L 0x9122298e8)) (.N (.L 0x10060048950daf) (.L 0x1c0d398434298e))) (.N (.N (.N (.L 0x2372da53a581) (.L 0x10070048a5b1a3)) (.L 0x1fac5a92838c81)) (.N (.L 0x3a1a21a58e) (.L 0x10261916f425a1))))) (.N (.N (.N (.N (.N (.L 0x3b4451996c) (.L 0x1121a523ccb)) (.L 0x320433ad8e)) (.N (.N (.L 0x10060048742543) (.L 0x1c0d620647194b)) (.L 0x1130857994b))) (.N (.N (.N (.L 0x100e004871b4a6) (.L 0x102a1ade84b1a1)) (.L 0x1a083086052d8d)) (.N (.L 0x21c457196c) (.L 0x102d230a84a961)))) (.N (.N (.N (.N (.L 0x1006004e8531a3) (.L 0x1c0c4a00131d63)) (.L 0x1d08398430254b)) (.N (.L 0x89e36b8c5) (.L 0x1c0d398221a58e))) (.N (.N (.N (.L 0x1f2d5250619161) (.L 0x1fad6250730c81)) (.L 0x1fad6292838c81)) (.N (.L 0x1807304435116c) (.L 0x132a4392619161)))))) (.N (.N (.N (.N (.N (.N (.L 0x180c3050d19d69) (.L 0x1130857194b)) (.L 0x990968d6c)) (.N (.N (.L 0x1809405e431d6d) (.L 0x170cc74a964)) (.L 0x18293918d72961))) (.N (.N (.N (.L 0x100d004891b8a6) (.L 0x180d485c331d8b)) (.L 0x18083814d708c3)) (.N (.L 0x1006010e952da2) (.L 0x2322ca742541)))) (.N (.N (.N (.N (.L 0x18073002952c6d) (.L 0x218eb68909)) (.L 0xac45198e8)) (.N (.L 0x23234e532541) (.L 0x182e68c8b29d01))) (.N (.N (.N (.L 0x1fac5a50730d41) (.L 0x323d0952d8d)) (.L 0x1f0c5a50708864)) (.N (.L 0x2534863ade8) (.L 0x180d300244296c))))) (.N (.N (.N (.N (.N (.L 0x322cad3a12a) (.L 0x2214b139e6)) (.L 0x110c89535e6)) (.N (.N (.L 0x110d2a710e8) (.L 0x110833e0702c43)) (.L 0x1c2c49c6a5b4c1))) (.N (.N (.N (.L 0x160c8a798e8) (.L 0x4531d4b63464)) (.L 0x91a2298e8)) (.N (.L 0x20df012dc5) (.L 0x886c695c6)))) (.N (.N (.N (.N (.L 0x3514c74256c) (.L 0x102d191e63a541)) (.L 0x18083802d10dc6)) (.N (.L 0x21d0b609f0) (.L 0x2322dc742541))) (.N (.N (.N (.L 0x102d1aca63a581) (.L 0x1108339e7011a2)) (.L 0x696063bc62)) (.N (.L 0x90c75b050) (.L 0x182a30dc84b1a1))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x180c380284b466) (.L 0x1e0941cc32296c)) (.L 0x1c0b52448611a6)) (.N (.N (.L 0x180a305e43a56d) (.L 0xa531d4b68c81)) (.L 0x3594c74258d))) (.N (.N (.N (.L 0x914d13e05) (.L 0x102a1916f425a1)) (.L 0xa445198e8)) (.N (.L 0x170a3b4c408989) (.L 0x102d191e729921)))) (.N (.N (.N (.N (.L 0x2198e44296d) (.L 0x22532123235e1)) (.L 0x1053212a08864)) (.N (.L 0x916273ca6) (.L 0x1c0d398434288b))) (.N (.N (.N (.L 0x11212d2194e) (.L 0x18073044352d8d)) (.L 0x1c0d5183019d0b)) (.N (.L 0x110c8b794c7) (.L 0x231cf115a6))))) (.N (.N (.N (.N (.N (.L 0x100600487425aa) (.L 0x1125a5790cb)) (.L 0x408675b1d0)) (.N (.N (.L 0x1c0a4986b6b90f) (.L 0x688af1a1d0)) (.L 0x180c400263ada3))) (.N (.N (.N (.L 0x4066b80142563) (.L 0xa53216c68c81)) (.L 0x10080118d708c7)) (.N (.L 0x100a11de43356c) (.L 0x1731a42a54b)))) (.N (.N (.N (.N (.L 0x182930c8c6b901) (.L 0x21d6d63d09)) (.L 0x1f8d62d4938443)) (.N (.L 0x23235d042541) (.L 0x1807308685348b))) (.N (.N (.N (.L 0x18073008852dac) (.L 0x20c4e314e8)) (.L 0x1c0d620221b8ea)) (.N (.L 0x40243c0431d6c) (.L 0x10060212a70d8d)))))) (.N (.N (.N (.N (.N (.N (.L 0x100d0aca742583) (.L 0x192b49dc823541)) (.L 0x3212a11d6c)) (.N (.N (.L 0x2254b6b8c7) (.L 0x1c0d3982f22163)) (.L 0x4454306f6b801))) (.N (.N (.N (.L 0x100d004881b8a6) (.L 0x100d0b8674248b)) (.L 0x1068339ec3b461)) (.N (.L 0x20c4c6b8a6) (.L 0x2323ce84a9a1)))) (.N (.N (.N (.N (.L 0x1f0c5a0e40892a) (.L 0x22ca8139f0)) (.L 0x886e7c105)) (.N (.L 0x2471ca642961) (.L 0x1f2e4a0e619181))) (.N (.N (.N (.L 0x91095346c) (.L 0x180c40de63a54b)) (.L 0x180d409c432a0c)) (.N (.L 0x1c2941ccd72d81) (.L 0x180d505c43246c))))) (.N (.N (.N (.N (.N (.L 0x180b380c810d8a) (.L 0x91091b1ae)) (.L 0x10070048640d6c)) (.N (.N (.L 0x1006010e95b04e) (.L 0x1c083980452da3)) (.L 0x18073086822970))) (.N (.N (.N (.L 0x90c74a96c) (.L 0x1e08398600ad8d)) (.L 0x853a12a58864)) (.N (.L 0x10080886a635c7) (.L 0x100a0b8884adac)))) (.N (.N (.N (.N (.L 0x50cae7996c) (.L 0x18094002431d6d)) (.L 0x91a373ca8)) (.N (.L 0x23622798b0) (.L 0x80e7808b69446))) (.N (.N (.N (.L 0x1007088684a88b) (.L 0x2344531dcf)) (.L 0x1807304434258b)) (.N (.L 0x1130856a54b) (.L 0x21916e794c7))))))))
private def fTab_12 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1594c742583) (.L 0x100a0b8c9690eb)) (.L 0x1fab5250731181)) (.N (.N (.L 0x24a9cf310eb) (.L 0x18083844352d8d)) (.L 0x1807304434258d))) (.N (.N (.N (.L 0x806781221ad8e) (.L 0x102d191653a541)) (.L 0x1c0d41c221b8cc)) (.N (.L 0x243e0431d6c) (.L 0x60873cc02296d)))) (.N (.N (.N (.N (.L 0x1595a642583) (.L 0x804704492994b)) (.L 0x1c0a498224308d)) (.N (.N (.L 0x1124a63a16c) (.L 0x1c0d62064718e9)) (.L 0x1e0b5188113d30))) (.N (.N (.N (.L 0x2531d095b1a3) (.L 0x182838c8e331a1)) (.L 0x11388a2a18d)) (.N (.L 0x10090048750d8d) (.L 0x1006004874286c))))) (.N (.N (.N (.N (.N (.L 0x1c09398224308d) (.L 0x110ce84b1af)) (.L 0x912a689e7)) (.N (.N (.L 0x170da45952a) (.L 0x688b01a1cf)) (.L 0x110d0963946))) (.N (.N (.N (.L 0x1006004874296c) (.L 0x1f0d4a0e61916c)) (.L 0x1d08398430256c)) (.N (.L 0x20de2635c5) (.L 0x1c0b39848531a4)))) (.N (.N (.N (.N (.L 0x10080886953487) (.L 0x2196d73e02)) (.L 0x886e798a8)) (.N (.L 0x1e0a4a0c322dc7) (.L 0x1c0e418043a46c))) (.N (.N (.N (.L 0x110da4594c7) (.L 0x2344571d0f)) (.L 0x108810e063814d)) (.N (.L 0x1e0a4a0e66b96c) (.L 0x1c294188c69d61)))))) (.N (.N (.N (.N (.N (.N (.L 0x1414c74ad83) (.L 0x90e848d8d)) (.L 0x90c952c4e)) (.N (.N (.L 0x102d230a742961) (.L 0x9163298e8)) (.L 0x46a8a74256e))) (.N (.N (.N (.L 0x1006088674254b) (.L 0x3ada37212c)) (.L 0x10080048c1bcc7)) (.N (.L 0x1b0b51da608989) (.L 0x1808300875346c)))) (.N (.N (.N (.N (.L 0x98e872c6c) (.L 0x21a12c6b9e6)) (.L 0x100802d8d788e3)) (.N (.L 0x21916e298e8) (.L 0x11061218e01d6d))) (.N (.N (.N (.L 0x1c0a3982242d8e) (.L 0x23718e952d81)) (.L 0x694e873e03)) (.N (.L 0x1003004e56b92c) (.L 0x9c4e1b1a6))))) (.N (.N (.N (.N (.N (.L 0x110d24298e8) (.L 0x21d4b139e6)) (.L 0x33ce21ad8e)) (.N (.N (.L 0x1c0a4986c6bd0e) (.L 0x20e02718a8)) (.L 0xc531d4b79022))) (.N (.N (.N (.L 0x110ce84b566) (.L 0xa4ae31d03)) (.L 0x1fac5a92830c81)) (.N (.L 0x1006004895096c) (.L 0x180d300243a86c)))) (.N (.N (.N (.N (.L 0x110d2a634e8) (.L 0x1809400863a9a3)) (.L 0x1f0b5250608864)) (.N (.L 0x395af84443) (.L 0x23230a63a541))) (.N (.N (.N (.L 0x1807304434348b) (.L 0x916c1bcc7)) (.L 0x100d0bc6c238eb)) (.N (.L 0x2194b609e8) (.L 0x11254d21d6e))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x14073342258d09) (.L 0x90ea5b9e6)) (.L 0x34a96d31d0c)) (.N (.N (.L 0x1f2d5250719161) (.L 0x1fad62d2730c81)) (.L 0x182938c8a5b4c1))) (.N (.N (.N (.L 0x21914d794c7) (.L 0x10261916f3a5a1)) (.L 0x91a3714e8)) (.N (.L 0x2514c75b1f0) (.L 0x1e2d51cc322d81)))) (.N (.N (.N (.N (.L 0x180730c884a96c) (.L 0x10261918d79d01)) (.L 0x18073002b63443)) (.N (.L 0x2322ca63a141) (.L 0x1c0d398434a88b))) (.N (.N (.N (.L 0x1e2a41cc45b1c1) (.L 0x110d84298e8)) (.L 0x120d3394180d0c)) (.N (.L 0x218e852c49) (.L 0x102d230a642561))))) (.N (.N (.N (.N (.N (.L 0x108922d8d508e8) (.L 0x23231a531d01)) (.L 0x182730d2e6ad81)) (.N (.N (.L 0x110d2d710a6) (.L 0x1c0b41c647994d)) (.L 0x1c2c49c6a5b5c1))) (.N (.N (.N (.L 0x228ae3304f) (.L 0x1004089cd395eb)) (.L 0x91a373cb0)) (.N (.L 0x1c0a498477356c) (.L 0x180a40dc63a58d)))) (.N (.N (.N (.N (.L 0x1006004e84a963) (.L 0x3a9af1a12c)) (.L 0x853a54b60443)) (.N (.L 0x1c2a4186c71da1) (.L 0x1c0e418044a96d))) (.N (.N (.N (.L 0x22da5138c7) (.L 0x10080886952d84)) (.L 0x1c0d59c4323cca)) (.N (.L 0x10070890a6b96c) (.L 0x10060048848d8d)))))) (.N (.N (.N (.N (.N (.N (.L 0x434a652d83) (.L 0x322da531d09)) (.L 0x1006088eb7112a)) (.N (.N (.L 0x1807304434298d) (.L 0x1c08398434a96d)) (.L 0x1c2941c6452d81))) (.N (.N (.N (.L 0x100d004871b8a6) (.L 0x110d2c6bcc7)) (.L 0x1f8d5a92830443)) (.N (.L 0x180c300874a9a2) (.L 0x170d442bccd)))) (.N (.N (.N (.N (.L 0x100600509531a3) (.L 0x182938dc642981)) (.L 0x4054400110dcf)) (.N (.L 0x1c2a4a0ed72d81) (.L 0x1c0e418043a96c))) (.N (.N (.N (.L 0x4021b4072be11) (.L 0x488af198e8)) (.L 0x10070116d788c8)) (.N (.L 0x1006088684a96c) (.L 0x10261916f429a1))))) (.N (.N (.N (.N (.N (.L 0x803580263a14d) (.L 0x1c0b518223a12c)) (.L 0x1006088ee2254d)) (.N (.N (.L 0x11348b2990c) (.L 0x100823cec6b94b)) (.L 0x1c2941ccd72961))) (.N (.N (.N (.L 0x10090b1ae79d0b) (.L 0x10531d0e00482)) (.L 0x100803603138c7)) (.N (.L 0x98e810d2c) (.L 0x1e2d524e322d81)))) (.N (.N (.N (.N (.L 0xa8657196c) (.L 0x31d631212c)) (.L 0x1c0c41822790eb)) (.N (.L 0x22dc5809e6) (.L 0x90ed194c8))) (.N (.N (.N (.L 0x1e2a4a0e322d81) (.L 0x10080048273cc7)) (.L 0x18083802a14066)) (.N (.L 0x2190952c47) (.L 0x23231a532121))))))))
private def fTab_13 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x113085698e9) (.L 0x180c300274ade3)) (.L 0x1798e85306b)) (.N (.N (.L 0x1e2d41cc322d81) (.L 0x1e08398600a54c)) (.L 0x98ea5890c))) (.N (.N (.N (.L 0x9d0968d6c) (.L 0x1f0d520e61916c)) (.L 0x10c833a0778c01)) (.N (.L 0x2690ef814cc) (.L 0x1f2f5250719161)))) (.N (.N (.N (.N (.L 0x10060894b19d88) (.L 0x110ce82296f)) (.L 0x1053254b08864)) (.N (.L 0x910950daf) (.L 0x1206121c021d6d))) (.N (.N (.N (.L 0x23515a74ad81) (.L 0x10080044f19dc6)) (.L 0x1c6d620ee4a861)) (.N (.L 0x415e910dae) (.L 0x10261ade74b1a1))))) (.N (.N (.N (.N (.N (.L 0x1c08398644a96c) (.L 0x10060114b609cf)) (.L 0x1007010c84a96c)) (.N (.N (.L 0x180a48c8b7190d) (.L 0xa531d4b60c81)) (.L 0x90e32bd10))) (.N (.N (.N (.L 0x7ca72d073102c) (.L 0xa9af1a12c)) (.L 0x1f0d6292808864)) (.N (.L 0x100610c8952d8e) (.L 0x1808300243adac)))) (.N (.N (.N (.N (.L 0x1006004e85306d) (.L 0x1c0b398484a984)) (.L 0x1c0d59c228110a)) (.N (.L 0x40322c2f3212a) (.L 0x182e68c8b29d41))) (.N (.N (.N (.L 0x1f0a4a0e61916c) (.L 0x1e08398600a54b)) (.L 0x1c6d59ccf42861)) (.N (.L 0x90cb6090f) (.L 0x130a439261916c)))))) (.N (.N (.N (.N (.N (.N (.L 0x11308531d2d) (.L 0x180b30447431aa)) (.L 0x1c0a498223a16c)) (.N (.N (.L 0x479d4b6b909) (.L 0x170ce42a18d)) (.L 0x1c2c41c6a5b4c1))) (.N (.N (.N (.L 0x1006004e84a86d) (.L 0x100608869531ab)) (.L 0x1c0c5a0221bcea)) (.N (.L 0x1006010e952c4d) (.L 0x906c794c8)))) (.N (.N (.N (.N (.L 0x1006004884a86d) (.L 0x18094002431d4b)) (.L 0x1c2d6206479d61)) (.N (.L 0x110d0953587) (.L 0x100d08868710a7))) (.N (.N (.N (.L 0x1807304434248e) (.L 0x808780221b8c7)) (.L 0x1c0d6204e21d4b)) (.N (.L 0x218e852c4f) (.L 0x180a491c63a16d))))) (.N (.N (.N (.N (.N (.L 0x1808384434a9a4) (.L 0x10060048852d8f)) (.L 0x18283916e6a541)) (.N (.N (.L 0x100601d095b04e) (.L 0x22df0115c8)) (.L 0x40243c0431d4b))) (.N (.N (.N (.L 0x1e0941cc160c8b) (.L 0x531d0952d8d)) (.L 0x853212a58864)) (.N (.L 0x388ae7c16c) (.L 0x1026238e84ada1)))) (.N (.N (.N (.N (.L 0x1e0c5986009d09) (.L 0x90c7589e9)) (.L 0x12683bda673061)) (.N (.L 0x1c294186b635c1) (.L 0x102d191c729941))) (.N (.N (.N (.L 0x180a385c33258d) (.L 0x100801182719e7)) (.L 0x1c083982280d4b)) (.N (.L 0x1008004863a56c) (.L 0x91091b1af))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1595a742583) (.L 0x246a8a642561)) (.L 0x182a4918e31d01)) (.N (.N (.L 0x912d194c7) (.L 0x234458190e)) (.L 0x90c748d8d))) (.N (.N (.N (.L 0x2610ad7c0ea) (.L 0x90ed7160f)) (.L 0x805380221b9f0)) (.N (.L 0x2495a63a96c) (.L 0x1006004875346c)))) (.N (.N (.N (.N (.L 0x1514c74308d) (.L 0x2246c6b9e6)) (.L 0x1c08398221b98d)) (.N (.L 0x1c2a4188d3ad81) (.L 0x1808300243a9a3))) (.N (.N (.N (.L 0x489e342d8d) (.L 0xa53a14b60c81)) (.L 0x1c0d59c221bd0c)) (.N (.L 0x90c742c4f) (.L 0x508ae78da6))))) (.N (.N (.N (.N (.N (.L 0x1c083982a1912d) (.L 0x1125a523ccb)) (.L 0x1f2a4a0e622d81)) (.N (.N (.L 0x914373ca6) (.L 0x1c0b41c647998d)) (.L 0x91236b8a8))) (.N (.N (.N (.L 0x9d0950da6) (.L 0xa531d0968c81)) (.L 0x1c0d620221b8eb)) (.N (.L 0x8067814312d8e) (.L 0x1c0b390224254d)))) (.N (.N (.N (.N (.L 0x906c6b8a6) (.L 0x178d2d214ea)) (.L 0x1f8d5a92730443)) (.N (.L 0x203235c1798aa) (.L 0x1006004874a96d))) (.N (.N (.N (.L 0x916273cc7) (.L 0x1c0d41c2e19984)) (.L 0x1c0d59c4323d0c)) (.N (.L 0x218ea5b04f) (.L 0x23595a642981)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c0d398221a089) (.L 0x1c0d618013a163)) (.L 0x2192a6bce2)) (.N (.N (.L 0x10ad29d0950c81) (.L 0x1c083980122563)) (.L 0x2037b5c00a4ac))) (.N (.N (.N (.L 0x228ad3304f) (.L 0x100d1918531d2a)) (.L 0x10683bd4d73061)) (.N (.L 0x1dcc5a8ed31049) (.L 0x102d1918532141)))) (.N (.N (.N (.N (.L 0x1808384434a96c) (.L 0x916d2a5cf)) (.L 0x1d083984302d8d)) (.N (.L 0x1253212a191a1) (.L 0x1f0d59cc40894e))) (.N (.N (.N (.L 0x1807300244254b) (.L 0x18073086a5b1a4)) (.L 0xc0672b90f)) (.N (.L 0x218ea5b048) (.L 0x21a14c6b8c7))))) (.N (.N (.N (.N (.N (.L 0x180a3808642562) (.L 0x1c2c4a06a6b8e1)) (.L 0x2590ad7992a)) (.N (.N (.L 0x90e85b04e) (.L 0x1c0d6202e198e4)) (.L 0x1c2941c6452e01))) (.N (.N (.N (.L 0x98e21a16c) (.L 0x8067002413ce8)) (.L 0x853296c68864)) (.N (.L 0xac656b92c) (.L 0x180a305c44256d)))) (.N (.N (.N (.N (.L 0x1e2a41cc45b1a1) (.L 0x21d4b6b909)) (.L 0x1c083980122962)) (.N (.L 0x408b088dae) (.L 0x180d305c33a12c))) (.N (.N (.N (.L 0x180c300284a963) (.L 0x22445740e8)) (.L 0x100803206708e3)) (.N (.L 0x182730c8952d81) (.L 0x100300545331ed))))))))
private def fTab_14 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1590ad31d09) (.L 0x21d0b139e6)) (.L 0xc53254b69022)) (.N (.N (.L 0x180a38c8b7190d) (.L 0x453212a63464)) (.L 0x218e952c48))) (.N (.N (.N (.L 0x50cae7c16c) (.L 0x10080048652dac)) (.L 0xb4451b9e8)) (.N (.L 0x91627c0a6) (.L 0x1c0f418012254b)))) (.N (.N (.N (.N (.L 0x990969c6c) (.L 0x100c004e84a86d)) (.L 0x321e33ad8e)) (.N (.N (.L 0x10040b92531d4b) (.L 0x1c0d6202e19d64)) (.L 0x1006010ea5b448))) (.N (.N (.N (.L 0x1007088695b1a6) (.L 0x454254b63464)) (.L 0x186c41dc952c61)) (.N (.L 0xa04578dae) (.L 0x91232bccd))))) (.N (.N (.N (.N (.N (.L 0x1006004e84ad83) (.L 0x352dcd3a12c)) (.L 0x18283916d72541)) (.N (.N (.L 0x1e2a49cc322d81) (.L 0x1e0b41c618298d)) (.L 0x1037b5d0004e5))) (.N (.N (.N (.L 0x160cad31d09) (.L 0x18094002431c6c)) (.L 0x10080048d1b9e7)) (.N (.L 0x21d2a6896c) (.L 0x1808300874a96c)))) (.N (.N (.N (.N (.L 0x100608869534e8) (.L 0x31da21a12c)) (.L 0x1c08398014a843)) (.N (.L 0x203235c17a8a6) (.L 0x1c0e418012256d))) (.N (.N (.N (.L 0x1e2a4a0c322d81) (.L 0x18073044352da4)) (.L 0x1c0d59c227910a)) (.N (.L 0x1c2a4a064634c1) (.L 0x1e2c4a0c35b4e1)))))) (.N (.N (.N (.N (.N (.N (.L 0x2610a63a54d) (.L 0xa4a66386d)) (.L 0x1007004864254c)) (.N (.N (.L 0x2322ca63a121) (.L 0xa531d0b68c81)) (.L 0x180c400274a96d))) (.N (.N (.N (.L 0x10040b0a74256d) (.L 0x180d485c33a14c)) (.L 0x1f0d62d0708864)) (.N (.L 0x1ccb524ed4182c) (.L 0x1e0d5988171d2a)))) (.N (.N (.N (.N (.L 0x1807300284a963) (.L 0x409cf1b1a6)) (.L 0x1008035c21bcc7)) (.N (.L 0x1007088684a96c) (.L 0x1c0e4180121c6c))) (.N (.N (.N (.L 0x1c294186452d81) (.L 0x110d25798e8)) (.L 0x1c0d51c43240c8)) (.N (.L 0x653212a6b861) (.L 0x24a9ae218eb))))) (.N (.N (.N (.N (.N (.L 0x1807304434a88c) (.L 0xc0c798014254b)) (.L 0x1c28398644a9a1)) (.N (.N (.L 0x1006004874256c) (.L 0x89f019ca8)) (.L 0x1e0b518811412f))) (.N (.N (.N (.L 0x1fcb525073102c) (.L 0x1808380244a963)) (.L 0x11388b2a18d)) (.N (.L 0x1c0a490476b96c) (.L 0x2322ca642541)))) (.N (.N (.N (.N (.L 0x23595ae32981) (.L 0x1c0c4a0063ada3)) (.L 0x18083002c10de7)) (.N (.L 0x24a9e431d6c) (.L 0x102d191c729901))) (.N (.N (.N (.L 0x23594c74a981) (.L 0x1e08398600a96c)) (.L 0x100d0bc68611cb)) (.N (.L 0x2416063ad8f) (.L 0x91036bca6))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x100708868225a6) (.L 0x1006004874256f)) (.L 0x2190952da2)) (.N (.N (.L 0x10060bc874256d) (.L 0x1c0d41c647192a)) (.L 0x1e4b4a0e66a88c))) (.N (.N (.N (.L 0x21d0a689e6) (.L 0x170c8b795a7)) (.L 0x18083802460de6)) (.N (.L 0x1614c74254b) (.L 0x110da479ca6)))) (.N (.N (.N (.N (.L 0x90c74254c) (.L 0x23595a63a181)) (.L 0x1f8c5a92730443)) (.N (.L 0x11254d21d6c) (.L 0x1006004875b448))) (.N (.N (.N (.L 0x395f06086d) (.L 0x4531d0a5b064)) (.L 0x120d33d4180ceb)) (.N (.L 0x11254d218eb) (.L 0x180d300243a123))))) (.N (.N (.N (.N (.N (.L 0x1d08398690ad8d) (.L 0x180b30909635ea)) (.L 0x88675b1cf)) (.N (.N (.L 0x1006004874a86d) (.L 0x1c0d6206e31d4b)) (.L 0x26914f844ab))) (.N (.N (.N (.L 0x180e300274306d) (.L 0x1c08398435b1a4)) (.L 0x22465118e8)) (.N (.L 0x10060106f12d8e) (.L 0x180a40d6e3a58d)))) (.N (.N (.N (.N (.L 0x10060050952c6d) (.L 0x1c0b51c8c7992d)) (.L 0xb4451b8e8)) (.N (.L 0x1798e84b483) (.L 0x1006004e21a18e))) (.N (.N (.N (.L 0x10070112b139e6) (.L 0x2344531d0e)) (.L 0x1f0d5a92708864)) (.N (.L 0x100610c8b63e11) (.L 0x100608868531a7)))))) (.N (.N (.N (.N (.N (.N (.L 0x100d0aca642583) (.L 0x110ce84b1ab)) (.L 0x18283116d72541)) (.N (.N (.L 0x1f2d524e619181) (.L 0x20de271ca8)) (.L 0x1c2c49ccd72961))) (.N (.N (.N (.L 0x1e2941cc322961) (.L 0x180d505c33a48b)) (.L 0x1f8d62d4940443)) (.N (.L 0x1e0c5a882425a7) (.L 0x1026231e752da1)))) (.N (.N (.N (.N (.L 0x806680284a983) (.L 0x1809400863a96d)) (.L 0x106833ceb73461)) (.N (.L 0x1daa4a0ed30d81) (.L 0x102d191653a141))) (.N (.N (.N (.L 0x1c294186a72d81) (.L 0x688a331d0f)) (.L 0x10070296f11903)) (.N (.L 0x1807304434254b) (.L 0x3a9c230d8d))))) (.N (.N (.N (.N (.N (.L 0x9d0a60d6d) (.L 0x111d097114b)) (.L 0x1007004cd1ad8e)) (.N (.N (.L 0x110d44298e8) (.L 0x1c0d6202e19d2b)) (.L 0x253a14b635c1))) (.N (.N (.N (.L 0x1029235cf3a161) (.L 0x904f414ce)) (.L 0x1c08398432416d)) (.N (.L 0x1808384434a98d) (.L 0x24614e84a961)))) (.N (.N (.N (.N (.L 0x1c29418645b1c1) (.L 0x102d230a742561)) (.L 0x10683396f3b461)) (.N (.L 0x203235c1820a6) (.L 0x18eb51de849881))) (.N (.N (.N (.L 0x1f2d5250619181) (.L 0x1c0d41c2e19964)) (.L 0x18083808a1c046)) (.N (.L 0x2192a5b047) (.L 0x2610ae798eb))))))))
private def fTab_15 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1407334221a089) (.L 0x21d2b139e6)) (.L 0x180b205e63a12a)) (.N (.N (.L 0x102d230a63a561) (.L 0x1fac5a50730c81)) (.L 0x1a29419a322d81))) (.N (.N (.N (.L 0x11212e21d4d) (.L 0x1004135e72996e)) (.L 0x10030054573e08)) (.N (.L 0x21d0b609e6) (.L 0x90e952dac)))) (.N (.N (.N (.N (.L 0x18083044952cec) (.L 0x50cad73ccc)) (.L 0x853296c68443)) (.N (.L 0x1e0c59c817212a) (.L 0x100601d421a18e))) (.N (.N (.N (.L 0x906b635e8) (.L 0xa54296c68c81)) (.L 0xc0770c01635e8)) (.N (.L 0x1808384434b1c6) (.L 0x10261ade9531a1))))) (.N (.N (.N (.N (.N (.L 0x1006011a35b04a) (.L 0x906c6bca6)) (.L 0x10060886742d8e)) (.N (.N (.L 0x90e84a86d) (.L 0x588a331d0f)) (.L 0x11212c6b94b))) (.N (.N (.N (.L 0x1c0941c2c6914e) (.L 0x180d505c331d8b)) (.L 0x1c0d620221bcc7)) (.N (.L 0x1c0a498225b0e8) (.L 0x182a30de742581)))) (.N (.N (.N (.N (.L 0x90e84a86c) (.L 0x102d1adc63a581)) (.L 0x1fad5a92730c81)) (.N (.L 0x914f1b5c5) (.L 0x1006010e95b448))) (.N (.N (.N (.L 0x110d09531ab) (.L 0x2244573e08)) (.L 0x10080048a68a07)) (.N (.L 0x1141457996c) (.L 0x138a4392730c8c)))))) (.N (.N (.N (.N (.N (.N (.L 0x180a3008742562) (.L 0x4615c64254b)) (.L 0x2190953447)) (.N (.N (.L 0x4a9ae198ec) (.L 0x1807304434a96d)) (.L 0x180c400e952dae))) (.N (.N (.N (.L 0x1c0941c2c7114b) (.L 0x180b2092a6b8c7)) (.L 0x10080056c10de7)) (.N (.L 0x10060048a5898d) (.L 0x100d1916531d09)))) (.N (.N (.N (.N (.L 0x9123694c7) (.L 0x1809400243a96d)) (.L 0x1fab5250730c81)) (.N (.L 0x1c294186b69dc1) (.L 0x40533c0468c4e))) (.N (.N (.N (.L 0x1e2c5a4e3534c1) (.L 0x182730c8f42d81)) (.L 0x110dc92a18d)) (.N (.L 0x18073044322e08) (.L 0x180a485c431d0b))))) (.N (.N (.N (.N (.N (.L 0x1c08398221a54d) (.L 0x8067008952c4f)) (.L 0x912a688ef)) (.N (.N (.L 0x91236b8a6) (.L 0x180c405c33a564)) (.L 0x2710cf814ea))) (.N (.N (.N (.L 0x91236b9e5) (.L 0x182838dc65b1a1)) (.L 0x1053214b08864)) (.N (.L 0x180c580ea139e6) (.L 0x10261918e3a9a1)))) (.N (.N (.N (.N (.L 0x10060048848d6c) (.L 0x218eb72049)) (.L 0x18083818d708c3)) (.N (.L 0x1141a4594cc) (.L 0x1007088684a98b))) (.N (.N (.N (.L 0x23230a742541) (.L 0x140833804689e7)) (.L 0x10060048952d8d)) (.N (.L 0x2192a5b1f0) (.L 0xb86c695e6))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x2610a63a12a) (.L 0x1e2c41cc352da1)) (.L 0x1e0b52482438cd)) (.N (.N (.L 0x1007004884a96d) (.L 0x22c4571d10)) (.L 0x1807304434258a))) (.N (.N (.N (.L 0x10040b0a63a12b) (.L 0x102a1ade63a581)) (.L 0x10080298f118e3)) (.N (.L 0x19ca49da83102c) (.L 0x170ce84a98b)))) (.N (.N (.N (.N (.L 0x112c663b10d) (.L 0x182940c8c6bce1)) (.L 0xa4ae798e8)) (.N (.L 0x21c65139e6) (.L 0x10060116d6090e))) (.N (.N (.N (.L 0x2246b635e8) (.L 0x10080048d1b8c7)) (.L 0xc0682bcee)) (.N (.L 0x1134863ade8) (.L 0x58cae788cd))))) (.N (.N (.N (.N (.N (.L 0x90c74286b) (.L 0x10090b8664114b)) (.L 0x110ce85a54d)) (.N (.N (.L 0x1006005095bc6d) (.L 0x20de2314e8)) (.L 0xa5e3431ae))) (.N (.N (.N (.L 0x1c0941c2c1b5cb) (.L 0x1fcd62d4939864)) (.L 0x1008005a21b8c7)) (.N (.L 0x100411ca64a96c) (.L 0x1e2d49cc322d81)))) (.N (.N (.N (.N (.L 0x1f2a4a0e619181) (.L 0x18094008752dac)) (.L 0x18083816d708c3)) (.N (.L 0x22532143235c1) (.L 0x914d194c8))) (.N (.N (.N (.L 0x17b1a42a54b) (.L 0x23445321cf)) (.L 0x100802d8e118e3)) (.N (.L 0x90cb609f0) (.L 0x100408905718eb)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006010e81ad8a) (.L 0x10060048740d8d)) (.L 0x2590ad7c12a)) (.N (.N (.L 0x102d230a63a961) (.L 0x1c0d398647a14b)) (.L 0x9c43431ae))) (.N (.N (.N (.L 0x1004089e92994b) (.L 0x102d191653a121)) (.L 0x906e7c105)) (.N (.L 0x10060054b131ae) (.L 0x102d1916531d01)))) (.N (.N (.N (.N (.L 0x3230ad3212a) (.L 0x90ed19509)) (.L 0x906e7c0e5)) (.N (.L 0x910950dae) (.L 0x180e685eb1948a))) (.N (.N (.N (.L 0x916d114c7) (.L 0x2053a1e00904e)) (.L 0x694e8741e3)) (.N (.L 0x246aca742981) (.L 0x180d505c431c6c))))) (.N (.N (.N (.N (.N (.L 0x1c0b51c064244c) (.L 0x9ca663c6d)) (.L 0x219a581c4f)) (.N (.N (.L 0x4531d0b63822) (.L 0x1fad6290730c81)) (.L 0x11388b844aa))) (.N (.N (.N (.L 0x1008004863a54c) (.L 0x1c083980122d83)) (.L 0x1c0d59c4f2190a)) (.N (.L 0x1c2a4a064635c1) (.L 0x180d300244256c)))) (.N (.N (.N (.N (.L 0x10060044f1ad8e) (.L 0x9d4e1a12c)) (.L 0x8531d4b60443)) (.N (.L 0x415f030dae) (.L 0x1006010ea5b84f))) (.N (.N (.N (.L 0x689e3614c7) (.L 0x1c0c41c703296d)) (.L 0x1c0b5182242584)) (.N (.L 0x2352da63a181) (.L 0x11254d21d6f))))))))
private def fTab : FTree := (.N (.N (.N (.N fTab_0 fTab_1) (.N fTab_2 fTab_3)) (.N (.N fTab_4 fTab_5) (.N fTab_6 fTab_7))) (.N (.N (.N fTab_8 fTab_9) (.N fTab_10 fTab_11)) (.N (.N fTab_12 fTab_13) (.N fTab_14 fTab_15))))

private def liveSeeds : ℕ → List (List ℕ)
  | 7 => [[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,5,5,5,5,5],[0,0,5,5,5,9,20],[0,0,5,9,10,18,20],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,9,9],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,2,9,10,20,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,20,20],[0,1,5,9,10,18,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[0,5,5,9,10,18,18],[1,1,1,4,5,8,9],[1,1,1,4,5,9,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,9,9,20],[1,1,4,5,9,20,20],[1,2,5,9,10,18,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,20,20],[1,5,9,10,18,18,20],[5,5,9,10,10,18,20]]
  | 8 => [[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,1,5,5,9,9],[0,0,5,5,5,5,5],[0,0,5,5,5,9,20],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,4,5,9,9],[0,1,1,5,5,9,9],[0,1,1,5,5,9,20],[0,1,4,5,5,5,5],[0,1,4,5,5,9,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,1,5,5,9,20,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[1,1,1,4,5,9,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,9,9,20],[1,1,4,5,9,20,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,10],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,20,20]]
  | 9 => [[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,0,5,5,5,9,20],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,5,5,9,9],[0,1,4,5,5,5,5],[0,1,4,5,5,9,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,5,5,5,5,9,20],[0,5,5,5,9,9,10],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[1,1,1,4,5,9,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,9,9,20],[1,1,4,5,9,20,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,20,20]]
  | 10 => [[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,0,5,5,5,9,20],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,1,5,5,9,9],[0,1,4,5,5,5,5],[0,1,4,5,5,9,20],[0,1,5,5,5,9,9],[0,1,5,5,5,9,20],[0,1,5,5,9,9,10],[0,5,5,5,5,9,20],[0,5,5,5,9,9,20],[0,5,5,9,9,10,10],[1,1,1,4,5,9,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,9,9],[1,1,4,5,5,9,20],[1,1,4,5,9,9,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,20],[1,4,5,9,9,9,20],[1,4,5,9,9,20,20]]
  | 11 => [[0,0,0,1,1,1,1],[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[0,1,4,5,5,9,20],[0,1,5,5,5,9,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,9,20],[1,1,4,5,9,9,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,20]]
  | 12 => [[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[0,1,4,5,5,9,20],[0,1,5,5,5,9,20],[0,5,5,5,5,9,20],[0,5,5,5,9,9,20],[1,1,4,4,5,5,5],[1,1,4,4,5,9,20],[1,1,4,5,5,9,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,20]]
  | 13 => [[0,0,0,5,5,5,5],[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[0,5,5,5,5,9,20],[1,1,4,4,5,5,5],[1,1,4,5,5,9,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,20]]
  | _ => [[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[0,5,5,5,5,9,20],[1,1,4,4,5,5,5],[1,1,4,5,5,9,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,20]]

private def roundCerts7 : List (List ℕ × Cert) := [
  ([0,0,5,9,10,18,20], .A 0 [0,1,2,3,4,5,6] [.A 0 [7,8,9,10,11,12,6] [.M 0x7d6918900,.M 0x7d6918900,.M 0x7d6918900],.M 0x7c6d31500,.A 0 [13,14,15,16,17,18,5,6,19,20] [],.M 0x7c4d31520,.M 0x7da82a462,.M 0x7da82a462,.A 0 [21,22,23,3,24,0,5,6,25] [.M 0x7d6918900,.M 0x7d6918900,.M 0x7c682ac20,.M 0x7cae10c80],.M 0x7cad18820,.A 0 [26,27,28,2,29,0,1,6,30] [.M 0x7d6918900,.M 0x7d6918900,.M 0x7cae18820,.M 0x7d4813080],.M 0x7cad10c80]),
  ([0,1,2,9,10,20,20], .A 3 [31,32,33,34,35,36,37,38] [.M 0x7c672a020,.M 0x7c672a020,.A 3 [39,40,41,33,38,42,36,31] [.M 0x7dc92a820],.A 0 [43,35,41,33,44,31,45,38,46] [.M 0x7c6e314e0,.M 0x7da460820],.M 0x7da92a820,.M 0x7da92a820,.M 0x7da92a820,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7cad18820,.M 0x7cad18820,.M 0x7cad18820]),
  ([0,1,5,9,10,18,20], .A 0 [0,2,3,47,48,49] [.A 2 [3,50,51,52,0,53,54,55,56,57,58,2,59,60,61] [.M 0x7c0e51582,.M 0x7c0e51582,.M 0x7dc82b080,.M 0x7cad70820,.M 0x7ca470820],.A 2 [3,62,9,63,64,65,2,54,0,5,66,67] [.M 0x7d6918900,.M 0x7c472ac80,.M 0x7dc82b080,.M 0x7ca470820,.M 0x7ca470820,.M 0x7ca470820,.M 0x7ca470820],.M 0x7da82a462,.M 0x7c0c2a862,.M 0x7c0c2a862]),
  ([0,5,5,9,10,18,18], .A 0 [68,69,70,71] [.A 1 [72,73,74,68,75,76,77,78,79,80] [.M 0x7c8a29c41],.M 0x7da72a462,.A 1 [68,81,76,75,82,83,84,9,85,86,87,88] [.M 0x7dc92ac83,.M 0x7dca2ac83,.M 0x7d6772462,.M 0x7c8a29c41,.M 0x7c8a29c41,.M 0x7c8a29c41,.M 0x7c8a29c41,.M 0x7c8a29c41,.M 0x7c8a29c41,.M 0x7c8a29c41,.M 0x7c8a29c41,.M 0x7dc92ac80],.M 0x7da72a462,.M 0xa418820,.M 0x7cad18820,.A 3 [89,90,91,92,70,75,93,94] [.M 0x7dc92a820],.M 0x7c492ac80,.M 0x7c492ac80,.M 0x7c492ac80,.M 0x7c492ac80,.M 0x7c492ac80,.M 0x7c492ac80,.M 0x7c492ac80]),
  ([1,1,1,4,5,8,9], .A 2 [95,96,97,98,99,100,101,102,103,104,105] [.A 2 [106,107,108,109,110,99,102,100,103,98,105] [.M 0x7c0e59522,.M 0x7ca470820,.M 0x7ca470820],.M 0x7c0d59522,.A 2 [106,111,112,113,101,103,98,105] [.M 0x7c0e59522,.M 0x7ca470820,.M 0x7ca470820],.A 2 [114,110,115,116,96,99,102,100,103,98,105] [.M 0x7c0e59522,.M 0x7ca470820,.M 0x7ca470820],.A 2 [117,110,118,96,119,120,102,100,101,103,105,121] [.M 0x7c0e59522,.M 0x7ca470820,.M 0x7ca470820,.M 0x7ca470820,.M 0x7ca470820],.M 0x7ca468820,.M 0x7ca468820,.M 0x7ca468820]),
  ([1,2,5,9,10,18,20], .A 0 [2,122,123,124,125,126,127,128,129] [.A 0 [130,131,132,133,122] [.M 0x7d6918900],.A 0 [134,132,135,136,122] [.M 0x7d6918900],.M 0x7da82a462,.M 0x7cad18820,.M 0x7c0c2a862,.M 0x7cad10c80,.M 0x7c0c2a862,.M 0x7cad10c80,.M 0x7c0c2a862]),
  ([1,5,9,10,18,18,20], .A 2 [137,138,139,140,141,142,143,144,145] [.M 0x7c8d414e2,.A 4 [141,146,139,137,143,147,138] [.M 0x7da62b080,.M 0x7d0b23041,.M 0x7dca2b041,.M 0x7d2713080,.M 0x7c8929c41,.M 0x7c8929c41],.M 0x7da62b080,.M 0x7c462ac80,.M 0x7c462ac80,.M 0x7da72b080,.M 0x7c462ac80,.M 0x7da72b080,.M 0x7c462ac80,.M 0x7da72b080,.M 0x7c462a880,.A 4 [148,149,139,137,143] [.M 0x7d0a23041],.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7c0c2a462,.M 0x7c0c2a462]),
  ([5,5,9,10,10,18,20], .A 0 [150,151,152,153,154] [.A 0 [155,156,157,151] [.M 0x7d68188c0,.M 0x7c482ac80],.A 2 [158,159,151,160,146,161] [.M 0x7dc62b080],.M 0x7c6d594c0,.M 0x7c6d594c0,.A 0 [162,151,156] [.A 2 [163,164,165,160,151] [],.M 0x7d68188c0],.M 0x7c482ac80,.M 0x7c482ac80,.M 0x7c482ac80])
]
set_option maxHeartbeats 16000000 in
private theorem round7_ok : checkRound fTab liveSeeds 7 roundCerts7 = true := by decide +kernel

private def roundCerts8 : List (List ℕ × Cert) := [
  ([0,0,1,5,5,9,9], .A 2 [97,166,99,167,104,100,168,101,169,170] [.A 2 [171,172,108,173,99,98,174,169,170] [.M 0x7ca470820],.M 0x7cc910c80,.M 0x7cc910c80,.A 2 [175,171,176,177,103,170,178,99] [],.A 2 [175,179,180,166,99,167,170,181,101] [.M 0x7ca470820],.M 0x7ca468820,.A 2 [182,183,184,180,185,167,170,99,186,174] [.M 0x7cc910c80,.M 0x7ca470820,.M 0x7ca470820],.M 0x7ca468820,.M 0x7ca468820]),
  ([0,1,1,4,5,9,9], .A 2 [97,103,99,104,187,100,96,188,98,105,189] [.A 2 [190,191,108,192,193,99,105,96,98,187,189,194,195] [.M 0x7ca470820,.M 0x7ca470820],.A 2 [196,174,192,197,105,190,198,96,187,189,199] [.M 0x7ca470820],.M 0x7cca10c80,.M 0x7cca10c80,.A 2 [200,201,202,111,203,99,105] [],.A 2 [200,180,204,205,99,102,100,193,206,105] [.M 0x7ca470820],.M 0x7ca468820,.M 0x7ca468820,.M 0x7ca468820,.M 0x7ca468820,.M 0x7ca468820]),
  ([0,1,1,5,5,9,20], .A 2 [207,208,209,210,99,211,100,212] [.A 2 [213,214,215,216,99,174,217] [.A 4 [218,219,220,221,222,223,209,224] [.A 4 [225,226,219] []]],.A 2 [227,228,216,207,210,212,209] [.A 4 [218,219,220,221,229,223,209,224] [.A 4 [225,226,219] []],.A 4 [218,219,220,230,231,207,232] [.M 0x7caf20c41,.A 4 [225,226,219] []]]]),
  ([0,1,5,5,9,20,20], .A 0 [233,234,54,235,236,237] [.A 2 [238,237,239,240,241,242] [.A 4 [243,244,245,246,247,248,249,250,251,252] [.M 0x7cc458820,.A 4 [253,254,255,249,244,248] [],.A 4 [256,257,258,259,260,261,251] [.A 13 [262,263,264,265,266] []]]],.A 2 [238,237,239,241,242,267] [.A 14 [268,269,270,271,272,242,273,235] [.M 0x7cc770820,.A 14 [274,275,276,277,243] [],.A 14 [278,279,271,280,272,281,273] [.A 3 [282,283,284,285] []]]]]),
  ([1,4,5,5,9,9,10], .A 2 [286,287,288,289,290,291,292] [.A 2 [293,294,295,288,296,289,292] [.M 0x7c8c29c41],.A 2 [297,292,286,287,298,291,289] [.M 0x7c8c29c41,.M 0x7c8c29c41],.M 0x7c8c29c41,.M 0x7c8c29c41])
]
set_option maxHeartbeats 16000000 in
private theorem round8_ok : checkRound fTab liveSeeds 8 roundCerts8 = true := by decide +kernel

private def roundCerts9 : List (List ℕ × Cert) := [
  ([0,5,5,5,9,9,10], .A 2 [286,287,288,241,289,233] [.A 2 [293,299,233,286,288,291] [.A 13 [300,301,302,233,303,304,305,306,307,308,309,310,311,312,313,314] [.M 0x7da72b020,.A 13 [300,315,316,317,318,319,301,233,320,321,302,322,288,323] [],.A 13 [300,315,316,301,308,302,305,321,324,325,326,307] [],.M 0x7cc41b020]],.M 0x7cc710c80,.A 2 [327,328,288,286,233] [.A 14 [300,329,302,233,330,304,331,332,333,308,334,335,311,336,337,338] [.M 0x7dc72b020,.A 14 [300,339,316,340,341,319,329,233,342,321,302,343,288,323] [],.A 14 [300,339,316,329,308,302,331,321,344,325,345,333] [],.M 0x7cc41b020]],.A 2 [346,347,288,348,289,233] [.A 6 [349,350,351,352,302,353,304,354,355,356,357,358,359,360] [.M 0x7cc910c80,.M 0x7cc910c80,.M 0x7cc910c80,.A 6 [361,349,290,351,353,352,362,360,286,363,359] [.M 0x7ccb18820,.M 0x7cca1b020,.M 0x7cca1b020,.M 0x7ccb18820,.M 0x7ccb188e0,.M 0x7cc418820],.A 15 [233,355,300,364,365,366] [],.M 0x7dea18920,.A 6 [367,349,368,369,351,370,353,371,363,372,373,302,359,374,375] [.M 0x7ccb18820,.M 0x7cca18820,.M 0x7cca18820,.M 0x7ccb18820,.M 0x7cca18820,.M 0x7ccb18820,.M 0x7ccb188e0,.M 0x7cca1b020,.M 0x7cca1b020,.M 0x7ccb18820,.M 0x7ccb188e0,.M 0x7cc41b020],.A 6 [349,350,351,352,302,353,304,354,355,356,357,376,358,359] [.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cca18820,.M 0x7ccb18820,.M 0x7ccb188e0,.M 0x7cc41b020],.M 0x7cc418820,.M 0x7cc418820,.M 0x7ccb18820,.M 0x7c8c29c41,.M 0x7ccb18820,.M 0x7c8c29c41,.M 0x7cc41b020]]]),
  ([1,1,4,5,9,20,20], .A 2 [377,378,379,380] [.A 0 [381,382,383,384,385,237,386,387] [.A 4 [388,389,390,391,392,393,394,395,396,397,377] [.A 4 [398,399,400,401,224,402,403] [.A 14 [404,405,406,407] []],.M 0x7caf20c41,.A 4 [408,409,410,411,412,413,224] [.M 0x7cb020c41],.A 4 [414,415,416,393,417,418,419] [.A 14 [404,405,406,407] []]],.A 4 [388,389,390,391,392,393,420,421,377,422,423,424] [.A 4 [398,399,400,401,224,402,425] [.A 10 [405,406,407,426,427,428,429,430,431,432] [.A 6 [433,434,435,436,437,438] [.M 0x7cf233441],.M 0x7d045c420,.M 0x7d3159201]],.M 0x7caf20c41,.A 4 [408,409,410,411,379,377,224,439] [.M 0x7cb020c41],.A 4 [414,415,416,393,417,418,440] [.A 10 [405,406,407,426,427,428,429,430,431,432] [.A 6 [433,434,435,441,437,438] [.M 0x7cf233441],.M 0x7d045c420,.M 0x7d31591e1]]]]])
]
set_option maxHeartbeats 16000000 in
private theorem round9_ok : checkRound fTab liveSeeds 9 roundCerts9 = true := by decide +kernel

private abbrev Vr10 := verify fTab false (liveSeeds 10)
private def r10c0 : Cert := .A 0 [442,443,174,444] [.A 2 [445,209,446,97,208,447] [],.A 3 [448,449,450,451,452,224,453,454,455,456,457,443,458,459,460,461,462] [.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ca41b820,.A 14 [445,463,97,464,465,466] [],.A 3 [467,450,448,452,224,449,451,456,461,468,444,443,458,459,460] [.M 0x7ccb18820,.A 3 [469,470,468,471,472,467,473,460,474] [],.A 3 [475,476,477,478,479,480,458,481,482,483,460,484,485,459,467] [.M 0x7ccb18820,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7ccd10d60],.M 0x7ccd10d60],.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ccd10d60,.A 4 [486,487,445,488,489,312,490,455,482,451,491,492,493,494,495,496,497,223,498,499,500,501,502,503,504,505] [.M 0x7ce460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [474,506,174,507,508,509,510] [],.A 4 [511,512,445,488,312,513,482,505,492,514,223,480,459,500,502,496,503,504,493,494] [.M 0x7cc460820,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7cca10c80,.M 0x7c2b2b083,.M 0x7cca10c80,.M 0x7ccd13080,.M 0x7cca10c80],.M 0x7ced13080,.A 3 [515,516,517,448,462,518,519,520,506,521,499,522,523,524,525,526,312,484,485,461,527,528,458,174,459,529,460,530,531,532] [.M 0x7ceb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7ce910c80,.M 0x7ca41c020,.M 0x7ced10d60,.M 0x7c2b2b083,.M 0x7ced10d60,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7ce910c80,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7ce910c80,.M 0x7ce910c80,.M 0x7ccd10d60],.M 0x7ced13080,.M 0x7ced13080,.A 3 [533,516,515,534,524,535,536,537,455,484,538,539,514,540,460,532,541,458,499,459,542,530,461,531] [.M 0x7ccb18820,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7cea10c80,.M 0x7ced10d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7cea10c80,.M 0x7ccd10d60,.M 0x7cea10c80],.M 0x7ced13080,.M 0x7ccd13080,.M 0x7cca10c80,.M 0x7ccd13080,.M 0x7ccd13080,.A 3 [516,457,448,543,462,518,544,545,482,546,224,547,524,484,548,549,550,551,499,312,485,552,443,458,455,459,460,530,461,531] [.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ced10d60,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cc910c80,.M 0x7cc910c80,.M 0x7ccb18940,.M 0x7ccb18940,.M 0x7ccd10d60,.M 0x7cc910c80,.M 0x7ccb18940,.M 0x7ccd10d60,.M 0x7cc910c80,.M 0x7cc910c80,.M 0x7ccb18940],.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7ccd13080,.A 3 [553,516,312,534,554,555,449,556,544,484,505,524,514,458,481,482,557,459,542,460,530,558,461,531,527,494] [.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ce910c80,.M 0x7c2b2b083,.M 0x7ced10d60,.M 0x7ca41c020,.M 0x7cc910c80,.M 0x7cc910c80,.M 0x7ccb18940,.M 0x7ccd10d60,.M 0x7cc810c80,.M 0x7cc910c80,.M 0x7cc910c80,.M 0x7ccb18940],.M 0x7cca10c80,.M 0x7ccd13080,.M 0x7cca10c80],.M 0x7ccd10d60,.A 4 [559,486,560,561,562,563,482,564,455,492,565,502,566,567,568,457,223,459,569,503,570] [.M 0x7cc460820,.M 0x7cc460820,.A 4 [511,562,560,510,571,563,445,505,488,457,223,567,459,502,503,572] [.M 0x7cc460820,.M 0x7c2b2b083,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7ccd13080,.M 0x7cc910c80,.M 0x7cca10c80],.M 0x7cca10c80,.A 3 [573,448,574,575,517,576,577,578,224,529,579,580,581,481,482,531,582,458,583,455,460,584,485,461,462,585,586,587,588] [.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ced10d60,.M 0x7cc810c80,.M 0x7ca41c020,.M 0x7ccb18940,.M 0x7ccb18940,.M 0x7ccd10d60,.M 0x7cc810c80,.M 0x7cc810c80,.M 0x7ccb18920,.M 0x7ccb18940],.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7ccd13080,.M 0x7cca10c80,.M 0x7ccd13080,.M 0x7cc910c80,.M 0x7cca10c80],.M 0x7ccd10d60]]
set_option maxHeartbeats 16000000 in
private theorem r10t0 : Vr10 12 (seedRowsMissed [0,0,5,5,5,9,20]) 13 r10c0 = true := by decide +kernel
private def r10c1 : Cert := .A 2 [97,589,188,590,99,100,104,187,96,105,189] [.A 2 [591,177,191,108,99,590,170,96,187,189] [.A 2 [592,593,594,595,98,596] [],.A 2 [597,591,598,599,99,590,600,108,189] [.A 4 [601,602,603,604,605,606,607,608,609,610,611] [.M 0x7ce981062]]],.A 13 [612,613,614,104,233,615,616,617] [.A 13 [618,619,174,99,617] []],.A 2 [591,620,201,99,188,105,96,187,189,113] [.A 2 [592,621,622,620,105] [],.A 2 [623,624,625,626] []],.A 3 [627,628,612,629,613,630,455,631,457,632,583,499,633,634] [.A 3 [635,636,637,638,628,631,224,583,627,639] [],.A 3 [635,640,641,642,643,637,644,99] [],.A 2 [645,646,171,206,215,647,99,589,100,104,170,189,648,649] [.A 2 [650,651,652,653] [],.A 2 [650,651,652,653] []],.A 14 [645,654,589,171,206,655,656] [.A 2 [650,651,652,653] []]],.A 13 [612,613,628,614,657,658,99,659,206] [.A 13 [635,660,639,628,661] [],.A 13 [635,662,663,664,644] [],.A 13 [665,666,613,667,668,658,551] [.A 3 [669,670,671,672] []]],.A 13 [614,612,613,659,99,457,615,673,674] [.A 13 [675,676,635,662,614,674] []]]
set_option maxHeartbeats 16000000 in
private theorem r10t1 : Vr10 12 (seedRowsMissed [0,1,1,5,5,9,9]) 13 r10c1 = true := by decide +kernel
private def r10c2 : Cert := .A 2 [97,589,590,233,677,678,679] [.A 2 [591,680,108,681,211] [],.A 2 [591,682,678,681,113] [],.A 2 [645,683,589,684,206,677] [.A 1 [685,686,687,688,689,657,222,690,691,692,693,694,659,695,696,624,697,698,457,699,700,701] [.A 4 [702,703,704,705,706,707,708,709] [],.A 4 [702,710,711,703,709] [],.A 15 [712,713,714,174] [],.A 15 [715,206,645,716,713] [],.A 4 [717,718,719,720,721,233,722,723] [.A 7 [724,725,726,717,727,728,729,224,583,459] [.A 4 [730,731,732,716,718] []]],.A 4 [702,710,704,206,457,716,705,707,708] [.A 4 [724,703,733] []],.A 4 [718,717,696,703,720,721,722,723] [.A 4 [724,734,717,716,735,736,737,738] [.A 6 [739,740,741,724,742,615,323,743,455] [.M 0x7cc418820,.M 0x7cc810c80,.M 0x7cc910c80,.M 0x7cca10c80]]],.A 15 [716,703,744,745] [],.A 1 [685,686,687,688,746,689,690,233,693,747,697,457,659,624,691,748,458,699,700,701,696] [.A 3 [749,750,751,174,752,753] [],.A 3 [754,755,678,756,757,457,758,759] [],.A 4 [760,761,762,720,721,233,722,723] [.A 8 [763,764,765,766,757] []],.A 4 [767,756,703,705,457,768,707,708] [.A 4 [763,703,769] []],.A 3 [770,746,771,678,772,773,224,774,499] [],.A 3 [749,775,776,777,752] [],.A 3 [749,750,778,174,779] []],.A 3 [714,780,781,782,783,698,784,785,786,499,459,222,629] [.A 3 [749,776,787,782,174,786,499,788] []]]]]
set_option maxHeartbeats 16000000 in
private theorem r10t2 : Vr10 12 (seedRowsMissed [0,1,5,5,5,9,9]) 13 r10c2 = true := by decide +kernel
private def r10c3 : Cert := .A 3 [233,789,790,791,311,286,323,792,793] [.A 3 [794,795,796,269,789,792] [.M 0x7ca41b820],.A 13 [286,287,241,233,797,798,799,551,800,801,802,803,804,805,806,807,808,809] [.M 0x7dac2a441,.M 0x7dac2a441,.M 0x7dac2a441,.M 0x7dc72b020,.M 0x7da92b020,.M 0x7da92b020,.M 0x7da92b020,.M 0x7da92b020],.M 0x7ca41b420,.A 3 [810,795,811,311,286,233] [.M 0x7ca41b820],.A 3 [812,813,814,789,815,792] [.A 14 [286,287,814,241,816,817,233,818,819,820,821,822,812,823,824,825,826,827,828] [.M 0x7dc82b020,.M 0x7dc82b020,.M 0x7dc82b020],.A 1 [829,830,831,832,820,833,233,834] [.M 0x7caf20c41,.M 0x7c8c2a041,.M 0x7c8c2a441,.A 1 [835,836,830] []],.M 0x7ca41b820],.M 0x7ca41b420]
set_option maxHeartbeats 16000000 in
private theorem r10t3 : Vr10 12 (seedRowsMissed [0,1,5,5,9,9,10]) 13 r10c3 = true := by decide +kernel
private def r10c4 : Cert := .A 0 [233,837,838,68] [.A 3 [839,68,840,75] [.A 1 [841,842,840,843,844,845,233,846,847,84,848,849,850,851] [.M 0x7cc41ac20,.A 1 [852,853,854,855,233,68,856,84,850] [],.A 1 [857,858,859,860,845,861,862,233,863,844] [.M 0x7da72a462]],.A 1 [841,842,864,865,75,845,68,84,850,844,866,851] [.M 0x7cc41ac20,.A 1 [852,854,855,850,84,233] [],.A 1 [857,858,864,860,865,845,844] [.M 0x7da72a462]]],.M 0x7cad10c80,.A 3 [68,867,868,869] [.M 0x7ca41b820,.A 1 [841,842,864,865,75,845,68,84,850,870,871,872] [.M 0x7cc41ac20,.A 1 [852,854,855,850,84,233] [],.A 1 [857,858,864,860,865,845,870] [.M 0x7dae39523]],.A 1 [841,842,864,865,75,845,68,873,84,850] [.M 0x7cc41ac20,.A 1 [852,854,855,850,874] [],.A 1 [852,854,855,850,84,233] [],.A 1 [857,858,864,860,865,845,873] [.A 7 [875,876,877,878,879,880,881] [.M 0x7cca1ac20]]]]]
set_option maxHeartbeats 16000000 in
private theorem r10t4 : Vr10 12 (seedRowsMissed [0,5,5,9,9,10,10]) 13 r10c4 = true := by decide +kernel
private def r10c5 : Cert := .A 2 [882,192,883,884,885,209] [.A 2 [886,887,888,889,884] [.A 4 [890,891,892,893,894,895,896,897,898,899,900,901] [.A 4 [902,903,904,905] [],.M 0x7caf20c41,.A 4 [906,907,904,225] [],.A 4 [225,890,904,905] []]],.A 2 [908,192,217,882,884,885,209] [.A 4 [890,891,909,893,894,895,910,897,898,217,911,912] [.A 4 [902,903,904,905] [],.M 0x7caf20c41,.A 4 [906,907,904,225] [],.A 4 [225,890,904,905] []],.A 13 [913,914,915,916,917,614,521,918,919,920,921,922] [.A 13 [923,924,925,926,927,917,921] [.A 3 [928,929,930,931,932,933,934,935,458,936,224,786,583,459] [.M 0x7e2b68820,.M 0x7d2b1c420,.M 0x7e2b6bd00,.M 0x7d2b1c420,.M 0x7e2b68940]],.A 13 [923,937,938,939,99,919,917,918] [.M 0x7ca41c020],.M 0x7ca41bc20,.A 13 [940,941,942,917,614,914,918] [.A 3 [928,929,930,931,932,943,934,935,458,936,224,786,583,459] [.M 0x7e2b68820,.M 0x7d2b1c420,.M 0x7e2b6bd00,.M 0x7d2b1c420,.M 0x7e2b68940]]]]]
set_option maxHeartbeats 16000000 in
private theorem r10t5 : Vr10 12 (seedRowsMissed [1,1,1,4,5,9,20]) 13 r10c5 = true := by decide +kernel
private def r10c6 : Cert := .A 2 [97,446,381,944,945,946,947] [.A 2 [948,949,108,681,950,945,951] [],.A 2 [176,952,949,113,946] [],.A 2 [180,118,945,951,681,953,954,944] [.A 3 [955,946,956,678,957,958,959,960,901,961,962,963,964,965,499,966,967,968,969] [.A 3 [970,971,960,678,972,957,958,959,499,973,583,455,459,966] [.A 3 [974,970,975,976,977,174,978,979,583,980] [.A 8 [981,982,983,984,985,986] []]],.A 3 [970,987,988,946,964,678,979,989,960,961,224,459,901,990] [.A 3 [974,991,992,989,174,224,993,583] []],.A 3 [994,995,678,996,997,962,973,224,583,998,459,967,990] [.A 3 [974,991,999,996,174,224,993,583] []],.A 3 [976,1000,988,1001,1002,1003,979,678,968,969,960,1004,963,224,583,455,499,978] [.A 3 [974,1005,1006,976,977,174,978,979,583,980] [.A 8 [981,982,983,984,985,986] []],.A 3 [991,976,1007,1000,678,977,968,1004,583,1008] [.A 8 [981,982,983,984,985,986] []]]]]]
set_option maxHeartbeats 16000000 in
private theorem r10t6 : Vr10 12 (seedRowsMissed [1,1,4,5,5,9,9]) 13 r10c6 = true := by decide +kernel
private def r10c7 : Cert := .A 3 [1009,1010,1011,1012,1013,1014,1015] [.A 3 [1016,1017,1018,1013,1019] [.A 1 [1020,1021,1022,1023,1024,1025,1026,402,1027,1028,1029,1009,1030,1031,1032,1033,1034] [.M 0x7ccf48c41,.M 0x7deb1b4c0,.M 0x7ccf48c41,.M 0x7deb1b4c0,.M 0x7ccf48c41,.M 0x7d0f48dc1,.M 0x7c2d39523,.M 0x7c2d39523,.M 0x7c2d39523,.M 0x7c2d39523,.M 0x7d0f48dc1,.M 0x7deb18900,.M 0x7d0f48dc1,.A 13 [1035,292,1036,1037,1016,1030,1038,1039,1040,1041] [.A 13 [1042,1043,1035,1044] [],.M 0x7cb020c41],.M 0x7c2d61523,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2d39523,.M 0x7caf20c41,.M 0x7caf20c41]],.A 3 [1016,1045,1046,1009,1014,1013] [.M 0x7ca41b820],.M 0x7ca41b420,.A 3 [1047,1048,1049,1013,1010] [.A 1 [1020,1050,1051,1052,1053,1054,1055,402,1027,1028,1029,1009,1030,1056,1057,1058,1034] [.M 0x7ccf48c41,.M 0x7deb1b4c0,.M 0x7ccf48c41,.M 0x7deb1b4c0,.M 0x7ccf48c41,.M 0x7d0f48da1,.M 0x7c2e39523,.M 0x7c2e39523,.M 0x7c2e39523,.M 0x7c2e39523,.M 0x7d0f48da1,.M 0x7deb18900,.M 0x7d0f48da1,.A 14 [1035,292,1036,1037,1059,1030,1060,1039,1040,1061] [.A 14 [1042,1062,1035,1044] [],.M 0x7cb020c41],.M 0x7c2e61523,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2e39523,.M 0x7caf20c41,.M 0x7caf20c41]]]
set_option maxHeartbeats 16000000 in
private theorem r10t7 : Vr10 12 (seedRowsMissed [1,4,5,9,9,9,20]) 13 r10c7 = true := by decide +kernel
private def r10c8 : Cert := .A 0 [292,1063,1064,1065] [.A 2 [1065,1066,1067,1068,1069] [.A 3 [1070,1071,1072,1063,1073,1074,1075,1076,1065,1064,1013,1077,1078,1079,1080] [.A 3 [1081,1082,1083,1084,1085,1065,1077,1086,1073] [.A 3 [1087,1088,1089,1090,1069] []],.M 0x7dc62ac80,.A 3 [1091,1092,1089,1093,1075,1070,1019,1065,837,1094,1095] [.M 0x7dc62ac80],.A 3 [1096,1083,1097,1074,1080,1094,1098,1065,1099,1090,1077] [.A 3 [1087,1096,1089,1090,1069] []]],.A 4 [1100,1101,1102,1103,1104,1105,1106,1107,1108,1109,1110] [.A 4 [1111,1112,1113,1114,1115,1107] [.A 13 [1116,1117,1118,1119,1109] []],.A 4 [1114,1100,1120,1101,1105,1106,1108] [.M 0x7da72a462],.M 0x7da72a462,.A 4 [1121,1122,1123,1104,1100,1110] [.A 13 [1116,1121,1118,1119,1109] []]]],.M 0x7cad18820,.A 2 [1065,1068,1067,1124,1125] [.M 0x7ca470820,.A 3 [1070,1071,1072,1126,1127,1128,1078,1129,1130,1131,1132] [.A 3 [1081,1133,1134,1135,1077,1129] [.A 14 [1087,1088,1089,1136,1137] []],.M 0x7dcd594c0,.A 3 [1091,1070,1093,1071,1128,1078,1131] [.M 0x7dcd594c0],.A 3 [1096,1138,1083,1127,1070,1132] [.A 14 [1087,1096,1089,1136,1137] []]],.A 3 [1070,1071,1072,1126,1127,1128,1139,1140] [.A 3 [1081,1133,1134,1135,1077,1140] [.A 4 [1118,1106,1141,1102,1142,1104,1100,292,1143,1144,1145,1146] [.M 0x7c2f39523,.M 0x7c2f39523]],.A 3 [1081,1147,1148,1127,1149,1065,270,1139,1150] [],.A 3 [1081,1147,1148,1127,1149,1065,270,1139] [.A 11 [1087,1151,1152,285,1153,1154,1155] [.M 0x7ce91c0c0]],.A 3 [1091,1070,1093,1071,1128,1078,1156] [.A 11 [1087,1157,1152,285,1158,1154,1155] [.M 0x7ce91bcc0]],.A 3 [1096,1138,1083,1127,1070,1139] [.A 4 [1118,1106,1159,1102,1160,1104,1100,292,1143,1161,1145,1162] [.M 0x7c3039523,.M 0x7c3039523]]]]]
set_option maxHeartbeats 16000000 in
private theorem r10t8 : Vr10 12 (seedRowsMissed [1,4,5,9,9,20,20]) 13 r10c8 = true := by decide +kernel
private def roundCerts10 : List (List ℕ × Cert) := [
  ([0,0,5,5,5,9,20], r10c0),
  ([0,1,1,5,5,9,9], r10c1),
  ([0,1,5,5,5,9,9], r10c2),
  ([0,1,5,5,9,9,10], r10c3),
  ([0,5,5,9,9,10,10], r10c4),
  ([1,1,1,4,5,9,20], r10c5),
  ([1,1,4,5,5,9,9], r10c6),
  ([1,4,5,9,9,9,20], r10c7),
  ([1,4,5,9,9,20,20], r10c8)
]
private theorem round10_ok : checkRound fTab liveSeeds 10 roundCerts10 = true := by
  unfold checkRound; rw [Bool.and_eq_true]; refine ⟨by decide +kernel, ?_⟩
  simp only [roundCerts10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨r10t0, r10t1, r10t2, r10t3, r10t4, r10t5, r10t6, r10t7, r10t8⟩

private def roundCerts11 : List (List ℕ × Cert) := [
  ([0,0,0,1,1,1,1], .A 0 [1163,1164,1165,1166] [.A 2 [1167,1168,1169,1170,1171,1172,1173,1174,1175] [.A 2 [1167,1168,1169,1176,1170,1171,1174,1175] [.A 2 [1177,1178,1179,1180,1181,1182,1183] [],.A 8 [1184,1185,1186,1187,1188,1189,1190,1191,1192,1193,1194,1195,1196,1197,1198,1199,1200,1201,1202] [.A 8 [1203,1204,1185,1205,1206,1207,1208,1209,1210,1211,1196] [],.A 6 [1212,1213,1214,1215,1216,1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1211,1230,1231,1232] []]],.A 2 [1233,1234,1235,1236,1237,1238,1239,1169,1240,1241,1166,1174,1242,1175,1243,1244,1173,1245] [.A 8 [1184,1246,1247,1248,1249,1250,1251,1252,1253,1254,1255,1211,1256,1257,1258,1259,1260,1261,1262,1263,1264,1265,1266,1267,1268,1200,1244] [.A 8 [1203,1269,1246,1270,1205,1219,1271,1272,1273,1266,1259,1274,1275,1276] []],.A 2 [1277,1278,1279,1280,1264,1281,1257,1282,1204,1174,1283,1284,1200,1285,1243] [.A 1 [1286,1287,1288,1289,1290,1268,1291,1292,1293,1218,1294,1295,1296,1297] []],.A 2 [1298,1299,1236,1300,1301,1302,1209,1168,1303,1304,1265,1225,1305,1173,1306] [.A 2 [1307,1308,1235,1309,1310] []],.A 8 [1311,1312,1313,1314,1315,1230,1316,1317,1251,1261,1283,1318,1319,1320,1321,1218,1322,1323,1324,1325,1264,1326,1327,1328,1329,1330,1331,1332,1309,1333,1174,1334,1335,1336] [.A 8 [1203,1269,1314,1317,1337,1338,1339,1204,1270,1340,1341,1296,1342,1332,1330] [],.A 2 [1215,1343,1204,1344,1261,1345,1346,1347,1198,1348,1230,1265,1174,1244] []],.A 8 [1349,1270,1350,1247,1189,1351,1240,1352,1353,1354,1355,1356,1241,1357,1358,1359,1275,1211,1266,1201,1261,1360,1361,1244,1362] [.A 8 [1203,1363,1270,1269,1287,1353,1356,1350,1275,1364,1361,1365,1366,1367,1199] []]],.A 8 [1368,1369,1370,1371,1190,1372,1188,1198,1373,1193,1374,1375,1376,1197,1377,1200,1378,1199,1379,1380,1202] [.A 3 [1381,1382,1383,1365,1384,1385,1386,1387,1217,1388,1389,1373,1390,1309,1391,1199,1392,1379,1380,1393,1394] [.A 8 [1395,1369,1396,1397,1398,1399,1188,1400,1401,1193,1376,1198,1370,1371,1309,1199,1200,1335] [.M 0x7cc980c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [1402,1403,1404,1405,1406,1209,1407,1408,1409,1410,1411,1412,1413,1385,1414,1415,1365,1416,1388,1417,1418,1419,1420,1386,1392,1379,1421,1422,1423] [.A 2 [1424,1425,1170,1426,1427,1428,1429,1430,1431,1432,1433,1331,1434,1435,1436,1437,1166] [],.A 9 [1438,1439,1440,1441,1442,1443,1444,1445,1254,1446,1423,1447,1448,1449,1450,1451,1452,1453,1211,1406,1454,1455,1456,1218,1457,1458,1459,1460,1461,1264,1279,1392,1421,1462,1463,1464,1465] [.M 0x7cc418820],.A 9 [1466,1467,1468,1469,1470,1471,1472,1473,1474,1254,1422,1475,1476,1477,1478,1217,1479,1480,1209,1373,1481,1455,1482,1251,1413,1483,1484,1198,1244,1232,1199,1230,1264,1379,1421,1231,1485,1486,1487] [.M 0x7cc418820]],.A 13 [1488,1489,1490,1491,1492,1451,1493,1481,1494,1495,1496,1355,1497,1498,1397,1499,1500,1501,1502,1503,1450,1504,1505,1374,1506,1201,1245,1388,1507,1223,1310,1264,1244,1462,1362,1173,1508,1509,1510,1511] [.M 0x7cc418820,.A 6 [1512,1513,1514,1515,1516,1209,1517,1518,1519,1182,1223,1198,1520,1521,1522,1264] [.M 0x7cc418820],.A 9 [1512,1513,1514,1523,1516,1524,1182,1525,1526,1527,1453,1528,1529,1264,1198,1530,1531,1377,1532,1230,1296,1362] [.M 0x7cc418820]]]]]),
  ([1,1,4,5,9,9,20], .A 2 [381,1533,1534,1535,1536,1537] [.A 2 [1538,1539,1540,1534,1535,1541] [.M 0x7ca470820],.A 13 [1542,1543,1544,958,1545,1546,1547,1548,1549,1534,1550,1551,1552,1553,1554,1555,1556,1557,1558,1559,1560,1561,1562] [.M 0x7da92b080,.M 0x7da72b080,.M 0x7da92b080,.M 0x7da72b080,.M 0x7ca41b820,.M 0x7dab2b080],.M 0x7ca468820,.A 2 [1563,1539,1564,1541] [.M 0x7ca470820],.A 2 [1565,1566,1567,1568,1569,1536,1533,1535] [.A 3 [1534,1542,1543,958,1570,1571,1572,1573,1574,1575,1576,1577,1578,955,1566,1579,1580] [.M 0x7dc92b080,.M 0x7dc72b080,.M 0x7ca41bc20,.M 0x7dca2b080],.A 3 [1534,1542,1543,958,1581,1582,1583,1584,1585,1586,1587,1588,1589,1590,1591,1592,955,1566,1593] [.A 15 [1594,1595,1596,1597,1598,1599,1600,1601,1566,1602,1603,1604,1605,1606] [.A 15 [1607,1608,1609,1610,1611] []],.A 3 [1612,1613,1614,1589,1615,1616,1617,1543,423,1579,1618,1566,1593,1619] [.A 3 [1612,1620,1621,1613,1622,1596,1593] [.A 12 [982,1623,1624,1621,1596,1625,1626,1627,1628,1610,1629,1630] []],.A 4 [1610,1599,1631,1632,1633,1634,360,1635,1636,1637,1638,1548,1639] [.M 0x7e2c7b4c5,.M 0x7e2f61543,.M 0x7e2f61563,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7c2a2b083,.M 0x7cb120c41,.M 0x7cb120c41]],.A 3 [1612,1640,1641,1615,1591,1534,1642,1643,402,1627,1586,1644,1582,1645] [.A 3 [1612,1646,1647,1640,1641,1648,1593] [.M 0x7ca41c420],.M 0x7ca41c020],.M 0x7ca41bc20,.A 3 [1649,1614,1650,577,1651,1652,1644,1653,1587,1654,1642,1655,1566,1593,1656,1616,1619] [.A 3 [1649,1657,1614,1658,1659,1660,1661,1542] [.A 12 [982,1623,1624,1662,1596,1663,1626,1627,1628,1610,1629,1630] []],.A 4 [1610,1599,1631,1664,1633,1634,360,1665,1666,1534,1637,1638,1548,1667] [.M 0x7e2c834c5,.M 0x7e3061543,.M 0x7e3061563,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7c2a2b083,.M 0x7cb120c41,.M 0x7cb120c41]]],.M 0x7ca470820],.M 0x7ca468820])
]
set_option maxHeartbeats 16000000 in
private theorem round11_ok : checkRound fTab liveSeeds 11 roundCerts11 = true := by decide +kernel

private abbrev Vr12 := verify fTab false (liveSeeds 12)
private def r12c0 : Cert := .A 0 [442,1668,174,444] [.A 2 [209,446,97,1669,228,1670] [.A 6 [1671,1672,1673,1674,1675,1676,1677,1678,1679,1680,1681,1682,1683,1684,1685,1686,1687,1688,460,1689,1690,1691,1692,1693,1694,1695,1696,1697,1698,1699,458,1700,1701,1702,1703,1704,1705,1706,1707,1708,1709,1710] [.A 6 [1711,1712,1713,1675,1714,1672,1715,1716,1717,1693,1718,1719,1680,1687,1720,1721,1704,1722,1723,1724,1703,1725,1697,1698,457,174,1701,485,1683,1726,1709] [.M 0x60b2b083],.A 6 [1711,1675,1672,1717,1727,1728,1729,1730,1731,1724,1732,1733,1734,1735,1680,1736,1737,1738,1739,1689,1740,1741,1742,1743,1744,1745,1746,1747,1748,1749,530,1750,1751,1721,1752,485,1696,1725,1753,1704,1709] [.M 0x60b2b083],.M 0x5eb2b083]],.M 0x7cad18820,.A 3 [448,1754,1755,482,451,1756,1757,522,583,457,1758,462,499,1759,571,483,460,461,1760,1761,551,444,458,459,485,531] [.A 14 [209,1762,1763,1764,97,1765,457,1766,1767] [],.A 14 [209,97,1768,1762,457,1769,1770,1766,1771] [],.A 14 [209,97,1762,457,1772,1773] [],.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ca41b820,.M 0x7ca41b820,.A 14 [463,1762,1669,1774,209,945,1775,1776] [],.A 3 [448,1754,1755,482,451,1756,1757,522,583,457,1758,462,499,1759,571,483,460,461,1760,1761,551,444,458,459,485,531] [.A 15 [209,1762,97,1777,457,1765,1778] [],.A 15 [209,1779,1780,1781,1782,97,1770,1783,1784] [],.A 15 [209,1762,97,1785,457,1786] [],.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7ccd10d60],.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.A 14 [209,1779,1770,1787,97,1769,1670] [.A 3 [1788,1789,1790,1791,1792,1793,1794,1795,1796,442,523,1797,1798,1799,1779,1800,459,530,1801,1802,1803] [.M 0x7c2b2b083,.M 0x7c2b2b083]],.A 3 [448,457,1804,1805,462,1806,1807,540,1808,1809,224,575,174,483,1810,1811,499,312,1812,1813,1757,461,1814,547,549,458,1754,583,460,530,485,531] [.A 15 [209,1762,97,1777,457,1765,1815,1816] [],.A 15 [209,1779,1817,1818,1782,97,1819,1820,1821] [],.A 15 [209,1762,97,1785,457,1786] [],.M 0x7ccb18820,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7ccd10d60],.A 4 [1822,1823,1782,563,1824,529,1825,1670,497,1826,583,1827,1828,457,492,1829,1830,1831,97,455,502,223,499,1779,482,569,1832,567,503,504,1833,572,1834] [.M 0x7cad79062,.M 0x7cad79062,.M 0x7cad79062,.M 0x7cad79062,.A 15 [1807,474,1765,1755,521,448,1835] [],.M 0x7cad79062,.M 0x7dea2ac62,.A 15 [442,1836,1837,1769,538,1838,1839,1840,1815] [],.A 15 [442,1769,1841,1759,1842,551,1836,1843] [],.A 15 [442,1836,174,1779,457,1785] [],.A 1 [659,1844,1845,1846,529,1847,1848,583,1849,1850,1851,1852,1853,224,571,1854,1855,1856,1857,453,457,458,1858,455,460,485,461,531,523,462,568,1859,223,1779,544,1759,482,450,502,1827,567,503,504,494,1842] [.M 0x7c2f41584,.M 0x7ced82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7d2b83083,.M 0x7d4b83083,.M 0x7d4b83083,.M 0x7dae61563,.M 0x7c2f41584,.M 0x7d0464020,.M 0x7ced82c62,.M 0x7dae39563,.M 0x7c2f41584,.M 0x7d0464020,.M 0x7dae61563,.M 0x7d0464020,.M 0x7d2b83083,.M 0x7dae61563,.M 0x7d4b83083,.M 0x7c2f59584,.M 0x7dae61563,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7cf023041,.M 0x7cf023041,.M 0x7ccd13080,.M 0x7c2b2b083,.M 0x7ccd13080,.M 0x7c2b2b083,.M 0x7ccd13080,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7d041c020,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7d041c020,.M 0x7d041c020,.M 0x7c2b2b083,.M 0x7ccd10d60],.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ccd13080,.M 0x7ccd13080,.M 0x7ccd13080,.M 0x7ced7ac62,.M 0x7ced7ac62,.M 0x7ccd13080,.M 0x7c2b2b083,.M 0x7ccd13080,.M 0x7c2b2b083,.M 0x7ccd13080],.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ccd10d60,.A 3 [1860,448,1861,1756,1757,1758,1862,522,583,442,1850,1863,540,483,460,474,1864,458,499,459,485,450,461,531,1865] [.M 0x7ccb18820,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7d0d70d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7ccd10d60],.A 3 [1866,448,1805,577,483,1867,312,451,519,224,1863,1806,462,1811,549,524,659,499,1841,1757,1868,461,1869,458,538,786,583,460,530,558,485,531,532] [.A 15 [209,1870,1779,1871,97,1872,1770] [],.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7ccd10d60],.M 0x7ccd10d60,.A 4 [1822,457,1873,1874,572,1875,1876,1877,487,1827,1878,1879,224,492,529,1880,514,312,482,569,567,503,1881,1828,1882,551,223,499,1883,502,496,504] [.M 0x7d0463820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7d0770c80,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d0d73080,.M 0x7c2b2b083,.M 0x7d0d73080,.M 0x7d0d73080,.M 0x7c2b2b083,.M 0x7d0d73080,.M 0x7ccd13080,.M 0x7ccd13080,.M 0x7ccd13080,.M 0x7c2b2b083,.M 0x7d0770c80,.M 0x7d0770c80,.M 0x7d0770c80,.M 0x7c2b2b083,.M 0x7cca10c80,.M 0x7ccd13080,.M 0x7cca10c80,.M 0x7ccd13080,.M 0x7cca10c80],.M 0x7ccd10d60,.A 3 [1884,448,529,1756,1885,577,578,583,462,580,1863,1757,494,1765,540,1758,461,1886,458,499,459,460,485,450,531,1887,1888,586,587,588] [.A 15 [209,1870,1779,1871,97,1889,1770] [],.M 0x7ccb18820,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7ccd10d60,.M 0x7c2b2b083,.M 0x7ccd10d60],.M 0x7ccd10d60]]
set_option maxHeartbeats 16000000 in
private theorem r12t0 : Vr12 12 (seedRowsMissed [0,1,4,5,5,9,20]) 13 r12c0 = true := by decide +kernel
private def r12c1 : Cert := .A 2 [207,209,211,681] [.A 4 [209,1774,1890,482,1829,224,884,1891,1828,1883,1892,211,174,487,499,569,681,223,455,459,544,1670,502,503,504,1833,1830] [.M 0x7da72b080,.M 0x7da72b080,.A 14 [442,474,1893,174,1894,1895,1858,1896,589] [],.M 0x7da72b080,.M 0x7cad71062,.M 0x7dab2b080,.A 14 [442,233,241,538,1769,1897,174,1670,1898] [],.A 14 [442,1769,1841,1899,551,174,207,1900] [],.M 0x7dcc2ac62,.A 14 [442,233,241,1769,174,1898] [],.A 4 [1901,1902,1774,482,884,209,224,1891,1828,1903,1892,446,504,551,223,455,569,502,503,1833] [.M 0x7cc460820,.M 0x7cc460820,.M 0x7da72b080,.A 4 [1904,1901,1902,446,1905,1874,224,207,884,786,529,1833,223,1533,502,496,572] [.M 0x7cc460820,.M 0x7cc460820,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7ccd71182,.M 0x7ccd71182],.M 0x7da72b080,.M 0x7cef23041,.A 4 [1901,1902,529,1774,1906,1828,1891,1903,560,455,209,1907,681,482,1908,502,1833,488,1909,551,223,567,503,504,572,1892] [.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cf023041,.M 0x7da72b080,.M 0x7ccd71182,.M 0x7da72b080,.M 0x7ccd71182],.M 0x7ccd71182],.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7da72b080,.M 0x7cae20c41,.M 0x7cae20c41,.A 14 [442,233,241,1769,174,1670,1910] [],.A 3 [448,233,1911,1912,1913,482,241,1670,1914,224,450,549,1915,457,1916,1850,1917,174,786,459,312,1918,458,455,499,544,460,456,530,461,531,1696,1919,1830] [.M 0x7caf6b883,.M 0x7daa2b080,.A 15 [463,207,97,490,1920,1921,457] [],.M 0x7caf6b883,.M 0x7daa2b080,.M 0x7de92b080,.A 15 [209,207,495,1922,1923,561,1924,1820,1925] [],.A 15 [209,207,1922,1926,457,463,1927] [],.M 0x7daa2b080,.A 15 [209,207,97,1769,457,1928] [],.A 1 [1763,1929,1930,1921,482,1931,1932,224,1933,1934,1850,1935,1853,786,571,1936,1937,1938,453,505,1939,1940,1941,457,458,460,530,461,531,1942,494,223,1765,1943,544,500,450,502,496,503,504,523,1944,1945] [.M 0x7cf058c41,.M 0x7daa2b080,.M 0x7d0b83083,.M 0x7d2b83083,.M 0x7daa2b080,.M 0x7c2f39563,.M 0x7daa2b080,.M 0x7dab2b080,.M 0x7c2f39563,.M 0x7daa2b080,.M 0x7daa2b080,.M 0x7dab2b080,.M 0x7cf058c41,.M 0x7daa2b080,.M 0x7daa2b080,.M 0x7dab2b080,.M 0x7d2b83083,.M 0x7daa2b080,.M 0x7c2f39563,.M 0x7c2f61563,.M 0x7dab2b080,.M 0x7da72b080,.M 0x7dab2b080,.M 0x7daa2b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cf020c41,.M 0x7dab2b080,.M 0x7daa2b080,.M 0x7ccd71182,.M 0x7ccd71182,.M 0x7daa2b080,.M 0x7daa2b080,.M 0x7daa2b080,.M 0x7daa2b080,.M 0x7daa2b080,.M 0x7ccd72c62,.M 0x7daa2b080,.M 0x7daa2b080,.M 0x7ccd72c62,.M 0x7d501adc1],.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7caf191c1,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ccd72c62,.M 0x7daa2b080,.M 0x7ccd72c62,.M 0x7c2b2b083,.M 0x7daa2b080,.M 0x7ccd72c62,.M 0x7ccd72c62],.A 4 [1910,1946,513,209,482,1891,224,544,884,1892,504,1828,589,681,223,451,502,503,1833] [.A 4 [1947,1948,1949,1950,1951,207,503,1833,1952] [],.M 0x7cc460820,.M 0x7cc460820,.M 0x7c2b2b083,.M 0x7da72b080,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7cae20c41,.M 0x7cae20c41,.A 14 [442,1769,1953,174,1954,207,1670,1955] [],.M 0x7da72b080,.A 4 [1956,1957,513,209,482,884,1891,1958,224,1892,101,174,504,1828,589,681,223,459,1883,502,503,1833,1830] [.M 0x7cee23041,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7ccd79182,.M 0x7da72b080,.M 0x7c2b2b083,.M 0x7c2b2b083],.A 3 [1959,448,1960,1961,1962,482,456,1918,1963,451,224,1757,462,1964,1965,1830,1966,323,583,450,461,575,458,499,529,460,485,531,1696,523,1967,1968,1969] [.M 0x7daa2b080,.M 0x7dea2b080,.M 0x7daa2b080,.A 3 [1929,1959,1960,451,482,1965,1970,1971,1972,224,575,1918,1892,1973,1974,442,485,450,531,1937,458,529,460,461,1696,523] [.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7da92b080,.M 0x7da92b080,.M 0x7da92b080,.M 0x7da92b080,.M 0x7da92b080,.M 0x7c2b2b083,.M 0x7da92b080,.M 0x7c2b2b083,.M 0x7cc910c80,.M 0x7cca10c80],.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7c2b2b083,.M 0x7cca10c80,.M 0x7c2b2b083,.M 0x7cc910c80,.M 0x7cca10c80],.A 4 [1975,513,209,482,1976,1873,1977,1978,493,224,1979,1980,492,1883,1891,1892,498,499,312,500,474,496,1828,1981,223,1906,455,1775,1982,502,503,504,1833,1830,1983] [.M 0x7cad79062,.A 15 [442,1984,233,1960,1769,241,174,457,1985] [],.M 0x7dab2b080,.M 0x7ccd79182,.M 0x7dec2ac62,.A 15 [442,233,474,241,174,1985] [],.M 0x7ccd79182,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7ccd79182,.M 0x7ccd79182,.M 0x7c2b2b083,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7da72b080,.M 0x7da72b080,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083]],.A 13 [442,241,521,1986,661,692,174,1987,1988,1989,207,1990,1754,1991,1992,1993] [.A 14 [213,206,1994,699,1995,1996,1986,589,1997,1998,1999,2000,1901,457,768,2001] [.M 0x7dc460820,.M 0x7dc418820],.A 14 [214,213,1994,233,2002,2003,2004,1996,589,2005] [.M 0x7dca2ac62,.M 0x7dc418820],.M 0x7dc72b080,.A 14 [214,213,233,1994,589,2006] [],.A 14 [214,213,2007,2008,2009,2010,2011,2012,2013,1533,2014,2015,2016] [.M 0x7de72b080,.M 0x7de82b080,.M 0x7de460820,.M 0x7ded39582,.M 0x7dec2ac62,.A 15 [2017,2018,2019,2020,2021,2022,2023] [],.M 0x7cc460820,.M 0x7caf70c41,.M 0x7caf70c41],.M 0x7dca2b080,.A 14 [214,213,1994,1996,2001,2002,207,444,2024,2025] [.A 14 [2026,2027,2028,2010,2029] []],.M 0x7dc72b080,.A 14 [214,213,2030,1996,509,681,2014] [],.M 0x7cc768820,.M 0x7cc768820,.M 0x7ca41b820,.A 13 [442,241,521,1986,661,692,174,1987,1988,1989,207,1990,1754,1991,1992,1993] [.A 4 [2031,213,2032,2033,1774,2034,2035,222,223,2036,2037,2038] [.M 0x7c2b2b083],.A 13 [2039,2040,2041,924,207,1986,2042,2043] [.M 0x7e072b080],.M 0x7de72b080,.A 13 [2039,2040,2044,924,1986,2042] [.M 0x7e072b080],.A 13 [2039,2045,2040,2046,925,2047] [],.M 0x7dea2b080,.A 13 [2039,2045,2040,2048,1986,925,2049] [],.M 0x7de72b080,.A 15 [214,213,2030,1996,509,681,925] [],.M 0x7cc768820,.M 0x7cc768820,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083],.M 0x7ca41b820,.A 13 [442,241,521,692,2050,551,661,2051,538,2052,1987,2053,1988,1989,174,207,1754,1991,2054,1992,1993] [.A 13 [2055,2056,2057,2041,661,2058,2050,2059,1989,457,1991,2060] [.M 0x7cc768820,.M 0x7c2b2b083],.A 13 [2055,2061,2062,442,2063,1986,661,2064] [.M 0x7cc768820,.M 0x7c2b2b083],.M 0x7de72b080,.A 13 [2055,2061,2065,2066,442,2067,206,2068] [.M 0x7c2b2b083],.A 13 [2055,2061,2062,442,2069,538,661,2070,206,2071] [.M 0x7cc768820,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7dea2b080,.A 13 [2055,2061,2069,442,2063,2062,661,206] [.M 0x7cc768820,.M 0x7c2b2b083],.M 0x7de72b080,.A 15 [214,213,1996,207,1994,2072,925] [],.M 0x7cc768820,.M 0x7cc768820,.M 0x7cc768820,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083]]]
set_option maxHeartbeats 16000000 in
private theorem r12t1 : Vr12 12 (seedRowsMissed [0,1,5,5,5,9,20]) 13 r12c1 = true := by decide +kernel
private def r12c2 : Cert := .A 2 [2073,1980,54,233,2074] [.A 3 [442,308,2075,288,311,2076,402,577,1587,2077,1546,241,2078,2079,2080,2081,2082] [.A 14 [1538,2083,2084,2085,2086,2087,2088,2089,2090,2091,2092,2093,2094] [.M 0x7de72b080,.M 0x7de72b080,.M 0x7de460820,.M 0x7dec2a862,.M 0x7dec2ac62,.A 15 [2017,2095,2096,2097,2098,2099,2100] [],.M 0x7cc460820,.M 0x7caf20c41,.M 0x7caf20c41],.A 14 [2083,2099,2101,288,2102,2103,2104,2105,2106,2107,2108,2109,218,551] [.M 0x7de418820,.M 0x7de418820],.M 0x7dc92b080,.A 14 [1538,2083,2101,233,2110,2111,2112,2103,54,2093] [.M 0x7de418820,.M 0x7dcd51522],.A 14 [1538,2083,2101,2103,2110,299,2113,2087,2114] [.A 14 [2115,2116,2117,2087,2118] []],.M 0x7dca2b080,.M 0x7dca2b080,.A 14 [1538,2083,233,2101,54,2119] [],.A 14 [1538,2083,2120,2103,289,233,2093] [],.M 0x7cca18820,.M 0x7cca18820,.M 0x7ca41b820,.A 3 [442,308,2075,288,311,2076,402,577,1587,2077,1546,241,2078,2079,2080,2081,2082] [.A 3 [2121,2122,2123,1613,2124,2125] [],.A 4 [2126,2083,2127,2128,2129,2130,2131,2132,2133,2134,2135] [.M 0x7c2a2b083],.M 0x7de92b080,.A 3 [2121,2123,1613,2136,288,233,2137,2138] [.M 0x7e0a2b080],.A 3 [2121,2122,2123,1613,288,2139,2140] [],.M 0x7dea2b080,.M 0x7dea2b080,.A 3 [2121,2123,2141,1613,288,2136] [.M 0x7e0a2b080],.A 15 [1538,2083,2120,2103,233,289,1613] [],.M 0x7cca18820,.M 0x7cca18820,.M 0x7ca41bc20,.M 0x7c2a2b083,.M 0x7ca41bc20,.M 0x7c2a2b083],.M 0x7ca41b820,.A 3 [442,241,2075,2076,2142,311,1754,2143,402,2144,577,1587,2077,2145,1546,2078,2079,2080,2146,2081,2082] [.A 3 [2147,2148,2149,442,2150,311,1754,2151,288,2146] [.M 0x7cca18820,.M 0x7c2a2b083,.M 0x7c2a2b083],.A 3 [2147,2152,2153,2137,311,2154,2142,2155,2156,1754,2079,2082] [.M 0x7cca18820,.M 0x7c2a2b083],.M 0x7de92b080,.A 3 [2147,2148,2149,442,2157,288,311,2158] [.M 0x7cca18820,.M 0x7c2a2b083],.A 3 [2147,2148,2149,442,2157,2150,311,288] [.M 0x7cca18820,.M 0x7c2a2b083],.M 0x7dea2b080,.M 0x7dea2b080,.A 3 [2147,2148,2159,2160,288,2161,1040,2162] [.M 0x7c2a2b083],.A 15 [1538,2083,2103,233,2163,1613,1546] [],.M 0x7cca18820,.M 0x7cca18820,.M 0x7cca18820,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2a2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2a2b083,.M 0x7c2a2b083]],.A 4 [1541,2083,2002,2129,2132,551,402,2164,1587,2077] [.A 14 [442,2165,2166,2167,449,2168,2169,2170,241,323,219,2171] [.M 0x7da87b8e0,.A 15 [2172,2173,2174,720,2175] [],.M 0x7cca18820,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20],.A 14 [442,2165,2120,2176,2177,2178,2170,1754,2179,623,2180,241,2108] [],.A 14 [442,2165,1893,2181,2177,2120,2182,2183,2184,1754,2111] [.M 0x7dcc2ac62],.A 14 [442,2165,1893,2177,1754,2073,233,2185,623] [.A 14 [2186,2187,2188,2189,2185,623] []],.M 0x7dcc2a862,.M 0x7dcc2ac62,.A 14 [288,442,233,241,219] [],.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cae20c41,.M 0x7cae20c41,.A 4 [1910,1541,2083,2132,2190,402] [.A 4 [2191,1910,2192,2193,2127] [],.A 4 [2192,2193,2194,2073] [],.A 4 [2191,1910,2127,2193,2195] [],.A 4 [2191,2196,2193,2194] [],.M 0x7dec2a862,.M 0x7dec2ac62,.A 4 [2191,2197,2194,2193] [],.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2a2b083],.M 0x7cae20c41,.M 0x7cae20c41,.A 4 [1541,2129,2002,2120,2198,2132,2199,1537,1980,402,2144,1587,2077] [.A 4 [2200,2201,2202,2203,2132,2204,2205,2206,2207] [.M 0x7cc460820,.M 0x7c2a2b083,.M 0x7c2a2b083],.A 4 [2200,2208,2209,2120,2210,2132,2211,2077,2212] [.M 0x7cc460820,.M 0x7cc460820,.M 0x7c2a2b083],.A 4 [2200,2213,2214,2215,2110,2132,2083,2216] [.M 0x7cc460820,.M 0x7cc460820,.M 0x7c2a2b083],.A 4 [2200,2201,2202,2215,2203,2132,2104] [.M 0x7cc460820,.M 0x7c2a2b083],.M 0x7dec2a862,.M 0x7dec2ac62,.A 4 [2217,2218,2200,2120] [],.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2a2b083,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2a2b083,.M 0x7caf20c41,.M 0x7c2a2b083]]]
set_option maxHeartbeats 16000000 in
private theorem r12t2 : Vr12 12 (seedRowsMissed [0,5,5,5,9,9,20]) 13 r12c2 = true := by decide +kernel
private def r12c3 : Cert := .A 0 [442,2219,2220,174] [.M 0x7cad18820,.A 3 [2221,448,452,2222,1806,538,224,2223,482,451,2224,2225,786,571,450,461,458,459,460,530,1939] [.A 14 [209,2226,2227,2228,2220,490,551,2229] [],.A 3 [2221,448,452,2230,2223,224,312,2224,544,2231,1869,786,455,1806,450,2232,458,2233,449,459,460,530,461] [.A 3 [2234,2235,452,2236,482,571,460,2225,2220,530,461,458,2223,1939] [.A 3 [2237,2238,2239,1858,1806,1939] [.M 0x7ca41c420],.M 0x7d2464020,.A 3 [2237,2238,2240,2241,2239,540,1939] [.M 0x7ca41c420],.A 3 [2237,2238,2241,2239,2242] [],.M 0x7ca41c020,.M 0x7d2464020,.A 3 [2237,2243,2242,2244] []],.A 1 [521,1782,2245,2246,786,450,482,2247,505,492,2248,2221,2249,1806,2225,2239,2250,1869,457,458,224,455,2251,460,530,461,2252,493,1763,223,2253,449,1765,2223,502,496,503,527] [.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7c2e39563,.M 0x7c2e39563,.M 0x7cf058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cf058c41,.M 0x7c2e39563,.M 0x7cf058c41,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7c2e49563,.M 0x7d2b83080,.M 0x7c2e61563,.M 0x7d4b83083,.M 0x7c2e61563,.M 0x7c2e61563,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7d2b1bc20,.M 0x7d2b1bc20,.A 1 [521,457,1780,2254,450,455,2255,2256,2231,523,540,2257,2249,499,2258,2259,2246,527,2250,2260,2261,1858,1765,571,2248,2262,2263,458,2264,224,487,449,2265,460,530,461,531,1828,223,786,2239,1932,2266,2221,569,2247,502,496,503,504,1939,2267] [.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cd058c41,.M 0x7c2e61563,.M 0x7cd058c41,.M 0x7c2e39563,.M 0x7c2e39563,.M 0x7cf058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cf058c41,.M 0x7c2e39563,.M 0x7cf058c41,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7c2e49563,.M 0x7d2b83080,.M 0x7c2e61563,.M 0x7d5058de1,.M 0x7c2e61563,.M 0x7c2e61563,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cb020c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7d5058de1,.M 0x7c2b2b083,.M 0x7d5058de1,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083],.A 1 [521,2268,1936,482,2248,224,2269,450,548,2266,2270,2271,2272,2273,494,2274,2275,2221,1932,2225,1763,312,1806,505,1869,458,786,455,2239,460,530,461,531,2247,493,488,2276,2277,223,449,1765,502,496,2262,503,504,527,2257] [.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7c2e49563,.M 0x7c2e49563,.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cd058c41,.M 0x7c2e61563,.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7c2e39563,.M 0x7cf058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cf058c41,.M 0x7c2e39563,.M 0x7cf058c41,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7c2e49563,.M 0x7d2b83080,.M 0x7c2e61563,.M 0x7d4b83083,.M 0x7c2e61563,.M 0x7c2e61563,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083],.M 0x7ca41bc20,.M 0x7d2b1bc20,.M 0x7d2b1bc20,.A 1 [521,1782,2245,2246,786,450,482,2257,505,2248,2259,492,2249,1765,1806,2225,2250,2221,1869,2278,458,224,2251,460,530,461,2252,493,2279,223,2239,2223,2247,502,496,503,527] [.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7c2e49563,.M 0x7c2e49563,.M 0x7cf058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cf058c41,.M 0x7c2e61563,.M 0x7cf058c41,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7c2e49563,.M 0x7d2b83080,.M 0x7c2e61563,.M 0x7d5058de1,.M 0x7c2e61563,.M 0x7c2e61563,.M 0x7cb020c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7d5058de1,.M 0x7c2b2b083,.M 0x7d5058de1,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083]],.A 3 [2221,448,452,2222,1806,538,224,2223,482,451,2224,2225,786,571,450,461,458,459,460,530,1939] [.A 15 [209,2280,2281,2272,2282,490,2283] [],.A 1 [521,1782,2284,2246,786,450,482,2247,505,492,2248,2221,2249,1806,2225,2239,2285,1869,457,458,224,455,2251,460,530,461,2252,493,1763,223,2253,449,1765,2223,502,496,503,527] [.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7c2f39563,.M 0x7c2f39563,.M 0x7cf058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cf058c41,.M 0x7c2f39563,.M 0x7cf058c41,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7c2f49563,.M 0x7d2b83080,.M 0x7c2f61563,.M 0x7d4b83083,.M 0x7c2f61563,.M 0x7c2f61563,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083],.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7ca41b820,.M 0x7ca41b820,.A 14 [209,2282,2286,2228,2220,2287] [],.A 3 [2287,448,2288,577,2231,571,483,2289,2290,786,450,2291,462,1887,2292,549,1806,2293,1757,2294,461,531,2295,2296,457,458,583,2297,529,2224,460,530,485] [.A 15 [209,2226,2239,2298,2282,1774,2283] [],.M 0x7d2b1b820,.M 0x7d2b1b820,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2d70d60,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7d2d70d60,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2d70d60,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7d2d70d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2d70d60],.A 3 [2221,516,312,2231,2299,549,2300,2225,224,449,544,450,548,571,2301,1806,531,2302,524,458,786,2297,460,2293,530,461,1939] [.A 15 [209,2226,2228,2281,2303,1769,1883,2283] [],.A 1 [521,457,1780,2254,450,455,2304,482,2249,523,2225,2299,2305,1763,494,2274,2262,2271,2306,2247,524,1765,1932,1806,2295,458,786,487,449,540,2275,460,530,2307,461,531,1936,493,488,1895,223,2239,2221,2294,2248,502,496,503,2246,504,527,505,2308,2309] [.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cd058c41,.M 0x7c2f61563,.M 0x7cd058c41,.M 0x7c2f39563,.M 0x7c2f39563,.M 0x7cf058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cf058c41,.M 0x7c2f39563,.M 0x7cf058c41,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7c2f49563,.M 0x7d2b83080,.M 0x7c2f61563,.M 0x7d5058dc1,.M 0x7c2f61563,.M 0x7c2f61563,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cb020c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7d5058dc1,.M 0x7c2b2b083,.M 0x7d5058dc1,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083],.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083],.A 3 [2220,448,2299,2219,312,2310,2265,2221,2311,549,2312,224,2313,2223,548,1869,2314,2297,544,1806,531,2231,1696,101,458,956,786,455,482,2224,460,530,450,461,2315,2232,2316] [.A 15 [209,2309,2226,2317,2228,2318] [],.A 1 [1763,1930,457,521,1933,2254,224,1934,1931,514,482,2225,2221,2319,571,455,450,2272,2275,1905,2320,2265,2276,458,492,460,530,461,531,2247,2262,1939,1828,452,2321,2322,223,2253,786,449,1765,500,2223,502,496,503,2246,504,2323] [.M 0x7cf058c41,.M 0x7d2b83080,.M 0x7c2f49563,.M 0x7c2f49563,.M 0x7c2f39563,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7ccd82c62,.M 0x7dae31563,.M 0x7c2f39563,.M 0x7d2b83080,.M 0x7cf058c41,.M 0x7dae61563,.M 0x7cf058c41,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7dae49563,.M 0x7d2b83080,.M 0x7dae61563,.M 0x7d4b83083,.M 0x7c2f61563,.M 0x7dae61563,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ccd82c62,.M 0x7ccd82c62,.M 0x7c2b2b083,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083],.M 0x7cad78c80,.M 0x7de72b080,.M 0x7d2d78d60,.A 3 [2324,2220,2299,2219,312,549,2325,2326,2294,2327,224,452,2312,2221,450,2225,2315,2328,1806,461,531,1869,2314,458,786,2224,460,2293,530,2223,1696,2329] [.M 0x7d2780c80,.M 0x7dab2b083,.M 0x7d2d80d60,.M 0x7dab2b083,.M 0x7d2780c80,.M 0x7dab2b083,.A 3 [2237,2330,2331,2220,2240,174,312] [],.M 0x7c2b2b083,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083],.M 0x7d2d78d60,.A 1 [1763,2332,457,521,450,2254,2333,455,540,523,2334,2249,2289,499,2299,2246,482,2274,1934,2335,2265,2272,2295,488,2336,458,786,487,2261,460,530,461,531,2231,2262,1828,2321,2337,2338,223,449,2307,502,496,503,504,527,2309] [.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cd058c41,.M 0x7dae61563,.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cf058c41,.M 0x7dae61563,.M 0x7cf058c41,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7dae49563,.M 0x7d2b83080,.M 0x7dae61563,.M 0x7c2f39563,.M 0x7c2f61563,.M 0x7dae61563,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083],.A 1 [521,2339,1936,482,2248,224,2316,450,548,2266,2340,2271,2272,2273,494,2274,2275,2221,1932,2225,1763,312,1806,505,1869,458,786,455,2239,460,530,461,531,2247,493,488,2276,2341,223,449,1765,502,496,2262,503,504,527,2299] [.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7c2f49563,.M 0x7c2f49563,.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cd058c41,.M 0x7c2f61563,.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7c2f39563,.M 0x7cf058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cf058c41,.M 0x7c2f39563,.M 0x7cf058c41,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7c2f49563,.M 0x7d2b83080,.M 0x7c2f61563,.M 0x7d4b83083,.M 0x7c2f61563,.M 0x7c2f61563,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083],.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7d2d78d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2d78d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7d2d78d60,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7ca41b820,.A 3 [2221,1885,312,448,2271,1911,483,786,2342,1869,2265,581,588,1765,571,2301,460,2302,457,458,583,2224,1806,1813,530,1757,485,450,461,527] [.A 15 [209,2226,2272,2281,2282,490,2283] [],.M 0x7d2b1b820,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2d70d60,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7d2d70d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d2d70d60],.A 4 [2247,2228,2343,513,2282,312,2344,1874,2345,2346,1533,224,2248,568,1877,548,2347,884,567,2246,1833,2348,2349,223,786,455,482,502,496,503,2350,2351] [.M 0x7d2463820,.M 0x7cad79062,.M 0x7de92ac62,.M 0x7ced7ac62,.M 0x7d2463820,.M 0x7d2463820,.A 4 [2352,2247,2343,2346,312,2353,492,2354,2355,224,2356,1539,1680,2345,455,209,2248,496,560,2357,223,482,502,567,503,1833,572] [.M 0x7d2463820,.M 0x7d2463820,.M 0x7d2463820,.M 0x7d2670c80,.M 0x7d2770c80,.M 0x7cf023041,.M 0x7d2770c80,.M 0x7d2770c80,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7d2463820,.M 0x7d2463820,.M 0x7d2670c80,.M 0x7d2770c80,.M 0x7d2770c80,.M 0x7d2770c80,.M 0x7d2770c80,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7ced7ac62,.M 0x7d2770c80,.M 0x7d2770c80,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083],.A 3 [2299,448,2297,2220,571,2230,2223,224,544,482,2358,2225,548,2359,101,459,450,1869,2312,2219,458,956,786,2224,2221,460,1806,530,461,1696,2315] [.M 0x7cad78c80,.A 15 [209,2360,2226,2361,2228,2362] [],.A 13 [2363,2364,482,2365,2366,2367,523,2368,1858,1850,2369,1670,2370,2371,2372,446,1934,2233,1939,945,2219,2261,2373,2312,101,956,2265,2272,460,530,461,531,1696,2249,1828,2315,2374,2359,2375,1533,1848,2307,502,496,503,504,1833,527,2329,2376] [.M 0x7d2b83080,.M 0x7ccd82c62,.M 0x7d2b83080,.M 0x7ced82c62,.M 0x7d2b83080,.M 0x7dae39563,.M 0x7dae61563,.M 0x7cad81062,.M 0x7ccd82c62,.M 0x7ced82c62,.M 0x7dab2b083,.M 0x7dab2b083,.M 0x7cad80c80,.M 0x7dab2b083,.M 0x7dab2b083,.M 0x7d2d80d60,.M 0x7dab2b083,.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7cd058c41,.M 0x7dae61563,.M 0x7d2b83080,.M 0x7d5058dc1,.M 0x7dae39563,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7dae49563,.M 0x7dae61563,.M 0x7dae61563,.M 0x7cb020c41,.M 0x7cd058c41,.M 0x7cd058c41,.M 0x7ced82c62,.M 0x7d5058dc1,.M 0x7c2b2b083,.M 0x7d5058dc1,.M 0x7c2b2b083,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020],.M 0x7d2d78d60,.A 4 [2228,2377,2282,2226,2378,2379,2375,884,482,505,2380,2381,2246,223,2382,569,496,1833,2383,681,2366,2344,2248,502,503,2351,2384] [.M 0x7cea82c62,.M 0x7cea82c62,.M 0x7dab2b083,.M 0x7dab2b083,.A 3 [2385,2220,2386,452,2221,2233,786,312,2225,1869,2312,460,1806,461,1696,2359,2338,2219,458,2282,530,2315] [.M 0x7dab2b083,.M 0x7d2d88c80,.M 0x7c2b2b083,.M 0x7d241c420,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c420,.M 0x7d241c420,.M 0x7d241c420],.M 0x7cb020c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083],.A 1 [521,1782,2284,2246,786,450,482,2299,505,2248,2309,492,2249,1765,1806,2225,2285,2221,1869,2387,458,224,2251,460,530,461,2252,493,2279,223,2239,2223,2247,502,496,503,527] [.M 0x7cd058c41,.M 0x7d2b83080,.M 0x7c2f49563,.M 0x7c2f49563,.M 0x7cf058c41,.M 0x7d2b83080,.M 0x7d2b83080,.M 0x7cf058c41,.M 0x7c2f61563,.M 0x7cf058c41,.M 0x7d0b83080,.M 0x7d2b83080,.M 0x7c2f49563,.M 0x7d2b83080,.M 0x7c2f61563,.M 0x7d5058dc1,.M 0x7c2f61563,.M 0x7c2f61563,.M 0x7cb020c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2b2b083,.M 0x7d5058dc1,.M 0x7c2b2b083,.M 0x7d5058dc1,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7d2b1c020,.M 0x7d2b1c020,.M 0x7c2b2b083],.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7d2d78d60,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7d2d78d60,.M 0x7c2b2b083,.M 0x7c2b2b083]]]
set_option maxHeartbeats 16000000 in
private theorem r12t3 : Vr12 12 (seedRowsMissed [1,1,4,4,5,9,20]) 13 r12c3 = true := by decide +kernel
private def roundCerts12 : List (List ℕ × Cert) := [
  ([0,1,4,5,5,9,20], r12c0),
  ([0,1,5,5,5,9,20], r12c1),
  ([0,5,5,5,9,9,20], r12c2),
  ([1,1,4,4,5,9,20], r12c3)
]
private theorem round12_ok : checkRound fTab liveSeeds 12 roundCerts12 = true := by
  unfold checkRound; rw [Bool.and_eq_true]; refine ⟨by decide +kernel, ?_⟩
  simp only [roundCerts12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨r12t0, r12t1, r12t2, r12t3⟩

private def roundCerts13 : List (List ℕ × Cert) := [
  ([0,0,0,5,5,5,5], .A 0 [1429,99,2388,1166,2389] [.A 3 [2390,2391,2392,2393,1199,1392,2394,2395,2396,1237,2397,2398,1394,2399] [.A 14 [2400,2401,2402,2403] [.M 0xcaf20c41],.A 14 [2400,2404,2405,99,2406,1302,457,2407,2408,2409] [],.A 14 [2400,2410,2411,2412,1234,2408] [.M 0xcaf20c41],.A 4 [2413,1302,2414,1168,1380,2396,2397,2415,1199,1392,1421,2394,1237,2416,1394,1508,2399,2417,1234,2418] [.A 15 [99,2419,2420,2400,2421,2422] [],.A 3 [2423,2424,2425,2426,2427,2428,2429,2397,2430,1199,2431,1392,1421,2394,2432,1231,1462,2433,2434,2435,2436] [.M 0x7ce418820],.M 0x7cc418820,.M 0x7cc418820,.A 4 [2437,2438,2439,2440,2441,2442,2443,2444,2445,2446,2447,2415,1166,1199,1392,1379,1421,2394,2432,1231,2448,1462,2433,2449] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820],.A 14 [1166,2411,2450,2451,2452,2453] [.M 0xcaf20c41],.A 4 [2454,2455,2456,2457,2458,2459,2460,2461,2446,2462,2452,2463,2464,1199,1392,1379,2394,1168,2395,2432,1231,2448,2433,1394,2399,1202,2465,2466,2467] [.A 15 [2468,2469,1519,2470,2471,2472] [],.A 4 [2473,2474,2459,2456,2475,2476,2446,2460,2477,1199,2431,1392,1379,2394,2432,1231,2448,2433,2478,2479,2480] [.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 4 [2481,2482,2454,2456,2483,2459,2446,2484,1166,1199,2431,1392,2394,2432,1231,2448,2433,2397,2467,2478] [.M 0x7cc418820,.M 0x7cc418820],.A 4 [2485,2454,2486,2487,2456,2459,1168,2461,2446,1249,2488,1199,2389,1392,2394,2432,1231,2448,2433,2397,1394,2399,2465,2478,2489] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xca41b820,.A 3 [2490,2491,2492,2396,2468,1199,1392,2394,1237,2397,2429,2399] [.A 15 [1166,2411,2493,2451,2490,2494] [],.A 4 [2492,2454,2495,2496,2456,2400,2459,2446,2497,1199,2431,1392,2394,2432,1231,2448,2433,2397,2490,2498] [.M 0x7cc418820,.M 0x7cc418820],.M 0xca41bc20,.A 3 [2499,2500,2501,2502,2503,2504,2505,2429,2506,2507,1199,2508,2394,2509,1393,2510] [.A 3 [2511,2512,2500,2513,2514,2515,2516,2517] []]],.A 3 [2518,2390,2519,2426,2425,1168,2520,2521,2429,2397,1199,2389,2522,1392,1421,2394,2432,1231,1462,2433,1394,1508,2399,2417,2523,2524] [.A 15 [1166,2411,2525,2389,2451,2422] [],.A 3 [2526,2527,2426,2528,2404,2457,2429,2529,2524,1199,2431,2394,2432,1462,2433,1394,2518] [],.A 15 [2400,2525,1166,108,2530,2531] [],.A 15 [1166,2411,2389,2525,2451,2494] [],.A 3 [2532,2533,2495,2500,2534,2535,2518,2536,2537,2538,2502,2429,2539,2507,1199,2508,2394,2432,2433,2509,1485,2510] [],.A 3 [2532,2495,2540,2500,2527,2541,2426,2429,1199,2431,2394,2432,2433] [],.A 3 [2517,2533,2542,2543,2544,2501,2545,2457,2546,2547,2548,2506,2507,1379,1462,2509,1393,2510] [.A 3 [2511,2512,2517,2496,2549,2515,2501,2533,2516,2542] []],.A 3 [2527,2550,2529,2525,2535,2537,2536,2518,2502,2429,2519,2551,2507,1199,2389,2508,2394,2432,1462,2433,2509,1485,2510,1394,2417,2523,2524] [.A 9 [2552,2553,2554,2555,2556,2446,2557,2558,2529,2559,2509,2560,1199,2508,2394,2432,2433,1485,2510,2417,2551] []],.A 4 [2561,2562,2400,2563,2564,2565,2525,2566,2567,2446,2568,102,1199,2508,2394,2432,1462,2433,1380,2509,1485,2510,1394,2417,2569] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ccc10c80,.M 0x7ccd10c80],.A 3 [2533,2501,2539,2500,2570,2534,2571,2572,1418,2535,2519,2573,2574,1199,2575,1392,2394,2576,2432,2577,2433,2429,2578,2579,2580,2581,2582,1508,2417,2583,2584] [.A 3 [2511,2512,2501,2500,2533,2515,2585,2586,2516,2587] [],.A 3 [2512,2501,2500,2533,2586,2468,1392,1508,2519] [],.A 3 [2511,2512,2501,2500,2533,2515,2586,2588,2395,2516] []],.A 3 [2501,2527,2533,2541,2535,2500,2589,2590,2502,2539,2429,2519,2506,2507,1199,2508,1379,2394,2432,2433,2509,1393,2510] [.M 0x7ccd10c80,.A 3 [2511,2512,2501,2500,2591,2515,2533,2527,2395,2516] []]],.A 4 [2476,2398,2592,2593,2594,2595,2596,2597,2598,2599,2600,2460,2446,2458,2601,2506,102,1199,2389,2508,1392,1379,2394,1168,2602,2509,1393,1232,2510,1237,1394,2399,1202,2465,2603] [.A 15 [2468,2400,2411,2604,2605,2412,2483] [.M 0xca41c020],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xcaf20c41,.A 4 [2482,2606,2484,2607,2400,2461,2608,2446,2609,2610,2611,1199,2508,1392,2394,2509,1393,1232,2510,2397,2399,2465,2612] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 9 [2613,2614,2615,2616,2617,2618,1166,2619,2560,1392,1393,2399] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ccc10c80,.M 0x7cca10c80],.M 0x7ccd10c80,.M 0x7ccc10c80],.A 4 [2485,2454,2486,2487,2461,2459,1168,102,2620,2446,2621,1484,2447,2442,2622,2608,1199,2389,2508,1392,2394,2432,1231,2448,2433,2509,1393,1232,2510,1394,2399,2465,2623,2488,2489,2624] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 9 [2625,2626,2627,2628,1168,2629,1166,2630,2558,2631,2632,2633,2577,2502,2433,2582,2634,1199,2508,2575,2635,2394,2432,1462,2509,1485,2510,2429,2581,2417,2636,2637] [.M 0x7d0418820,.M 0x7daf20dc1],.M 0x7ccc10c80,.M 0x7ccd10c80,.M 0x7ccc10c80],.A 4 [2638,2639,2640,2454,2615,1418,2593,2641,2461,2458,2428,2642,2643,111,2397,2644,2645,2607,2646,2600,2647,1166,2506,102,1199,2508,2575,1392,1379,1421,2394,1700,2648,2509,2649,1393,1232,1485,2510,2446,2578,2579,2580,2581,2582,1508,2399,1202,2465,2417,2650,2651,2652] [.M 0x7ce418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 9 [2625,2626,2653,2654,1168,2629,1166,2655,2558,2656,2657,2658,2577,2502,2433,2582,2634,1199,2508,2575,2635,2394,2432,1462,2509,1485,2510,2429,2581,2417,2636,2637] [.M 0x7d0418820,.M 0x7db020dc1],.A 9 [2613,2614,2615,2659,2617,1166,2616,2660,2661,2662,1392,1393,2579,2399] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ccc10c80,.M 0x7cea10c80],.M 0x7ced10c80,.M 0x7ced10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccc10c80,.A 1 [2613,2614,2615,2663,2616,2637,2645,2664,2506,2397,2665,2666,1393,2579,1508] [.M 0x7ce418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ccc10c80,.M 0x7cea10c80,.M 0x7d71191e1,.M 0x7cc418820,.M 0x7cc418820],.A 9 [2613,2667,2614,2615,2668,2663,1166,2669,2616,2666,1392,1393] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ccc10c80,.M 0x7cc418820],.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccc10c80],.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccc10c80,.A 8 [2640,2670,2671,2672,2673,2674,2675,2676,2677,2678,2679,2680,2681,2682,2560,2683,2396,2592,2507,1199,2508,2684,1379,2394,2685,2686,2509,2687,1232,2510,2688,2689,2690,1202,2465,2691,2598,2692,2693,1166,102,2599,2694,2695,2696] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ccd10c80,.M 0x7ccb10c80],.M 0x7ccd10c80,.M 0x7ccc10c80]]])
]
set_option maxHeartbeats 16000000 in
private theorem round13_ok : checkRound fTab liveSeeds 13 roundCerts13 = true := by decide +kernel


private theorem solve_target : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V _ _ G _ hdeg ht htf hsc
  have hcan : ∀ s ∈ liveSeeds 7, s.length = 7 ∧ canon6 s = s ∧ ∀ m ∈ s, m < 32 := by decide +kernel
  have r7 : RoundInv G (liveSeeds 7) := roundInv_of_seedClause htf hcan hsc
  have r8 := round_step hdeg htf ht round7_ok r7
  have r9 := round_step hdeg htf ht round8_ok r8
  have r10 := round_step hdeg htf ht round9_ok r9
  have r11 := round_step hdeg htf ht round10_ok r10
  have r12 := round_step hdeg htf ht round11_ok r11
  have r13 := round_step hdeg htf ht round12_ok r12
  have r14 := round_step hdeg htf ht round13_ok r13
  exact seedClause_of_roundInv htf r14

end

end OMA

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact OMA.solve_target
