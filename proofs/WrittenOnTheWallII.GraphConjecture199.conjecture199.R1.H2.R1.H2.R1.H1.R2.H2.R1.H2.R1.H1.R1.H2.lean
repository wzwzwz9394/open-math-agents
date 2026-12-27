import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-!
Conjecture 199 k = 7 dominating pentagons, intersection size 1.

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



omit [DecidableRel G.Adj] in
private lemma verifyInitDom_sound (ht : largestInducedTreeSize G ≤ 9) {surv : List (List ℕ)} :
    ∀ (rem : ℕ) (r : Rows) (n : ℕ) (chosen alpha xs : List ℕ) (cert : InitCert) (f : ℕ → V),
      verifyInitDom surv rem r n chosen alpha cert = true →
      alpha.Pairwise (· ≤ ·) →
      xs.length = rem →
      xs.Pairwise (· ≤ ·) →
      (∀ m ∈ xs, m ∈ alpha) →
      Labelled G (extendSeqDom r n xs) (n + rem) f →
      (chosen.reverse ++ xs) ∈ surv := by
  intro rem
  induction rem with
  | zero =>
    intro r n chosen alpha xs cert f hv _ hlen _ _ hl
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      cases cert with
      | T w =>
        rw [verifyInitDom] at hv
        obtain ⟨_, hc, htree⟩ := tree_of_order (by simpa [extendSeqDom] using hl) _ hv
        have h := (card_le_largestInducedTreeSize htree).trans ht
        rw [hc, length_unpack5] at h; omega
      | S =>
        rw [verifyInitDom] at hv
        simpa using List.contains_iff_mem.mp hv
      | B _ => simp [verifyInitDom] at hv
  | succ d ih =>
    intro r n chosen alpha xs cert f hv ha hlen hxs hsub hl
    cases cert with
    | T w =>
      rw [verifyInitDom] at hv
      have hl0 : Labelled G r n f := labelled_extendSeqDom_prefix xs r n (by rwa [hlen])
      obtain ⟨_, hc, htree⟩ := tree_of_order hl0 _ hv
      have h := (card_le_largestInducedTreeSize htree).trans ht
      rw [hc, length_unpack5] at h; omega
    | S => simp [verifyInitDom] at hv
    | B cs =>
      cases xs with
      | nil => simp at hlen
      | cons a as =>
        rw [verifyInitDom] at hv
        have hlen_as : as.length = d := by simpa using hlen
        have hxs_cons := List.pairwise_cons.mp hxs
        have aux : ∀ (al : List ℕ) (cs' : List InitCert),
            verifyInitDomGo (verifyInitDom surv d) r n chosen al cs' = true →
            al.Pairwise (· ≤ ·) →
            (∀ y ∈ a :: as, y ∈ al) →
            (chosen.reverse ++ (a :: as)) ∈ surv := by
          intro al
          induction al with
          | nil =>
            intro _ _ _ hmem
            exact (List.not_mem_nil (hmem a List.mem_cons_self)).elim
          | cons m ms ih_al =>
            intro cs' hgo hal hmem
            cases cs' with
            | nil => simp [verifyInitDomGo] at hgo
            | cons c cs'' =>
              rw [verifyInitDomGo, Bool.and_eq_true] at hgo
              by_cases ham : a = m
              · subst ham
                have hrev : chosen.reverse ++ (a :: as) = (a :: chosen).reverse ++ as := by
                  simp [List.reverse_cons, List.append_assoc]
                rw [hrev]
                have hl' : Labelled G (extendSeqDom (extend r n a) (n + 1) as) ((n + 1) + d) f := by
                  simpa [extendSeqDom, Nat.add_assoc, Nat.add_comm 1] using hl
                exact ih (extend r n a) (n + 1) (a :: chosen) (a :: ms) as c f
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

private def fTab : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1299641a12c) (.L 0x1118f0411cf)) (.N (.L 0x15b5f01a18e) (.L 0x180b4086c794c9))) (.N (.N (.L 0x18062808342987) (.L 0x2698ea225d0)) (.N (.L 0x10050106852d87) (.L 0x102510cf032160)))) (.N (.N (.N (.L 0x1114c761109) (.L 0x180b481a229d0a)) (.N (.L 0x180b501c531d23) (.L 0xb5f04b86c))) (.N (.N (.L 0x1114c78248f) (.L 0x102b131e63a120)) (.L 0x20d423bca6)))) (.N (.N (.N (.N (.L 0x1e2b520a21b0e0) (.L 0x6b8ca1a56c)) (.N (.L 0x1806280834ac47) (.L 0x180b501a2298e9))) (.N (.N (.L 0x239f0114c7) (.L 0x180a301c342c47)) (.N (.L 0x102a19dc532180) (.L 0x112963635f0)))) (.N (.N (.N (.L 0x1806288643a14b) (.L 0x2694c772c90)) (.N (.L 0x88c764109) (.L 0x180940022298ec))) (.N (.N (.L 0x180c484e36b911) (.L 0x1335f04106c)) (.L 0x1114c7591cf))))) (.N (.N (.N (.N (.N (.L 0x1e07314402254b) (.L 0x33b9a95b0ca)) (.N (.L 0x203225812b5d0) (.L 0x12adaf20d2c))) (.N (.N (.L 0x1f2b4a0c510d80) (.L 0x102913ca63a960)) (.N (.L 0x180b4886c6990a) (.L 0x23e02298ee)))) (.N (.N (.N (.L 0x1806288643a12a) (.L 0x180a308677150b)) (.N (.L 0x180b5086c714c9) (.L 0x1026131c542560))) (.N (.N (.L 0x1f2b5250610d80) (.L 0x102b13cc742540)) (.L 0x91d0118ef)))) (.N (.N (.N (.N (.L 0x1511ae1a58f) (.L 0x1e2b524c21b0e0)) (.N (.L 0x2714c74914b) (.L 0x11296363509))) (.N (.N (.L 0x12b5d1191f0) (.L 0x180a2820332047)) (.N (.L 0x1e2b524a21b0e0) (.L 0x2694c74114b)))) (.N (.N (.N (.L 0x1009004463a96c) (.L 0x180a301c54ad82)) (.N (.L 0x2694c74112b) (.L 0x1026131c542540))) (.N (.N (.L 0x18094002252c6c) (.L 0x1535f04b86c)) (.L 0x1114c753c8e)))))) (.N (.N (.N (.N (.N (.N (.L 0x1806280834256c) (.L 0x1118ec239f0)) (.N (.L 0x709036412b) (.L 0x1005010684a96c))) (.N (.N (.L 0x1e07314402214b) (.L 0x23a0a788c7)) (.N (.L 0x180b481a63a143) (.L 0x90463a5d0)))) (.N (.N (.N (.L 0x1806280834a847) (.L 0x1028131e63a540)) (.N (.L 0x1006010684ad87) (.L 0x180c1854b7a1a9))) (.N (.N (.L 0x180a308702a12b) (.L 0x7216f118ea)) (.L 0x102a10cef29920)))) (.N (.N (.N (.N (.L 0x1032212c095ae) (.L 0x1e07314402212b)) (.N (.L 0x1008004463a96c) (.L 0x6992e1a96c))) (.N (.N (.L 0x1809400223a96c) (.L 0x1114c772490)) (.N (.L 0x132daf20d2c) (.L 0x2694c77a88e)))) (.N (.N (.N (.L 0x10080044531d4c) (.L 0x1f0a4a0c510d87)) (.N (.L 0x2694c75112b) (.L 0x88c75b909))) (.N (.N (.L 0x1044be1109dae) (.L 0x138daf8112c)) (.L 0x2694ea811cf))))) (.N (.N (.N (.N (.N (.L 0x1e29418a21b0e0) (.L 0x32254b634a6)) (.N (.L 0x1535d04bc6c) (.L 0x15b868635f0))) (.N (.N (.L 0x1535c880d2c) (.L 0x1029131e53a140)) (.N (.L 0x321d2b634a6) (.L 0x1512034b1af)))) (.N (.N (.N (.L 0x1f2a4a0c510ce0) (.L 0x1118ea5b909)) (.N (.L 0x1511a34b1d0) (.L 0x2346a5b0a6))) (.N (.N (.L 0x10322591099ae) (.L 0x12b5e820d2c)) (.L 0x1118ef411d0)))) (.N (.N (.N (.N (.L 0x1f8b525062886c) (.L 0x72182798ea)) (.N (.L 0x94cf1a12c) (.L 0x180b501a22a46c))) (.N (.N (.L 0x1114c75408f) (.L 0x1809404453a96c)) (.L 0x688c753d2b))) (.N (.N (.N (.L 0x15b5e34258e) (.L 0x180b481a229d0c)) (.N (.L 0x1299441a12c) (.L 0x180b501a229d09))) (.N (.N (.L 0x1809400222a86c) (.L 0x180a301c32a587)) (.L 0x1806280884a982))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x18094044652c6c) (.L 0x1118eb239f0)) (.N (.L 0x1335d04106c) (.L 0x110daf8448e))) (.N (.N (.L 0x102a19de532d80) (.L 0x2698ea22dd0)) (.N (.L 0x180628c884a96c) (.L 0x90463a1d0)))) (.N (.N (.N (.L 0x708a63a14c) (.L 0x180a301c84ad82)) (.N (.L 0x180b5086c71909) (.L 0x1511e34b1b0))) (.N (.N (.L 0x1f2b5250610ce0) (.L 0x102b131e53a540)) (.L 0x102a10cef32120)))) (.N (.N (.N (.N (.L 0x1e2b525021b0e0) (.L 0x1c2a398ae42562)) (.N (.L 0x88a63a96c) (.L 0x10080044531d4b))) (.N (.N (.L 0x18062808342847) (.L 0x2352b114c7)) (.N (.L 0x1806280834a987) (.L 0x1329af8106c)))) (.N (.N (.N (.L 0x1806288643a54b) (.L 0x1806280884ad82)) (.N (.L 0x20453e02714c7) (.L 0x102610cee2a160))) (.N (.N (.L 0x138dae22591) (.L 0x689036412b)) (.L 0x2045b9e2694c7))))) (.N (.N (.N (.N (.N (.L 0x18094044532c6c) (.L 0x12994e1a12c)) (.N (.L 0x15b5e3431d0) (.L 0x15ba03431af))) (.N (.N (.L 0x15b6034258e) (.L 0x1118ea63909)) (.N (.L 0x15b9e34258d) (.L 0x788c76392b)))) (.N (.N (.N (.L 0x1f2b5250510ce0) (.L 0x1009004453a96c)) (.N (.L 0xb5d04bc6c) (.L 0x180b501a23a12c))) (.N (.N (.L 0x1335c823e11) (.L 0x1f0b524c510d87)) (.L 0x1114ef411d0)))) (.N (.N (.N (.N (.L 0x11296363d09) (.L 0x180b4886c6950a)) (.N (.L 0x321d4b638a6) (.L 0x180b5086c69909))) (.N (.N (.L 0x1114c7611f0) (.L 0x1118ea225d0)) (.L 0x9d437212c))) (.N (.N (.N (.L 0x26388531d2b) (.L 0x180a2820642582)) (.N (.L 0x180b481a231d0a) (.L 0x10251320642560))) (.N (.N (.L 0x1f0b520c510d87) (.L 0x180b401e531d23)) (.L 0x2694c77ac8e)))))) (.N (.N (.N (.N (.N (.N (.L 0x1114c759109) (.L 0x1118f0491cf)) (.N (.L 0x12b5cf80d2c) (.L 0x12adaf8106c))) (.N (.N (.L 0x1005010684a962) (.L 0x180940022298eb)) (.N (.L 0x1e07314402212a) (.L 0x23d6231dd0)))) (.N (.N (.N (.L 0x2714c74112b) (.L 0x20d0c3bca6)) (.N (.L 0x180b501c22a46c) (.L 0x180b481e2298e8))) (.N (.N (.L 0x1e2a4a0c21b0e0) (.L 0x2694c753a04)) (.L 0x91c231df0)))) (.N (.N (.N (.N (.L 0x18062808352c47) (.L 0x1005010684ad87)) (.N (.L 0x1f8b5250628867) (.L 0x94ce1a12c))) (.N (.N (.L 0x1e2b498a21b0e0) (.L 0x180a282064ad82)) (.N (.L 0xb5eb70d2c) (.L 0x1114c7511cf)))) (.N (.N (.N (.L 0x18094002229d4c) (.L 0x2190ee828a6)) (.N (.L 0x688a63a14c) (.L 0x23c4531dd0))) (.N (.N (.L 0x18094002531d43) (.L 0x15b9e3431b0)) (.L 0x1114f0411cf))))) (.N (.N (.N (.N (.N (.L 0x1f2a4a0c510d80) (.L 0x180a301c32ad87)) (.N (.L 0x2714c74114b) (.L 0x2694c74914b))) (.N (.N (.L 0x102a19e0532d80) (.L 0x102913cc742960)) (.N (.L 0x1590684b1af) (.L 0x32254b635f0)))) (.N (.N (.N (.L 0x1806288643a12b) (.L 0x2694c772490)) (.N (.L 0x708c74c14b) (.L 0x180b5098d31d09))) (.N (.N (.L 0x1511ae88d2c) (.L 0x15b9f01a18d)) (.L 0x2698ef591d0)))) (.N (.N (.N (.N (.L 0x2714c75112b) (.L 0x2635c63a92b)) (.N (.L 0x11296363909) (.L 0x180b5086c694c9))) (.N (.N (.L 0x2714c782c8f) (.L 0x180b481a231d4c)) (.L 0x88ea5bd09))) (.N (.N (.N (.L 0x1809400223286c) (.L 0x180a2820332447)) (.N (.L 0x180628c874254c) (.L 0x180b481e231d0a))) (.N (.N (.L 0x1f0b5250510d87) (.L 0x180b481a22a06c)) (.L 0x90a63a12c)))))))) (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x10050106952d87) (.L 0x78ca23c0ca)) (.N (.L 0x12b5d04106c) (.L 0x1535f04386c))) (.N (.N (.L 0x321d2b638a6) (.L 0x1118ea221d0)) (.N (.L 0x102a19dc642d80) (.L 0x102510cf032560)))) (.N (.N (.N (.L 0x1806289844254b) (.L 0x102813ca63a560)) (.N (.L 0x1809400222ac6c) (.L 0x1591e342590))) (.N (.N (.L 0x18094044552c6c) (.L 0x2698e85392b)) (.L 0x180b481a23a14c)))) (.N (.N (.N (.N (.L 0x1f2b5250510d80) (.L 0x180b481a23206c)) (.N (.L 0x180b501c231d09) (.L 0x180b501a231d2c))) (.N (.N (.L 0x2045be02714c7) (.L 0x10090044531d6c)) (.N (.L 0x180b4086c7992a) (.L 0x12a9af8106c)))) (.N (.N (.N (.L 0x1f2b524c510ce0) (.L 0x23a05788c7)) (.N (.L 0x1114c7511f0) (.L 0x88c753909))) (.N (.N (.L 0x1335d1491f0) (.L 0x12b5f04906c)) (.L 0x235cf114c7))))) (.N (.N (.N (.N (.N (.L 0x1e2a4a0a21b0e0) (.L 0x180628c874a96c)) (.N (.L 0x1114c751109) (.L 0x180a301c32a187))) (.N (.N (.L 0x1f2b524c510d80) (.L 0x180b481a2298e8)) (.N (.L 0x1335e820d2c) (.L 0x2694c772890)))) (.N (.N (.N (.L 0x10090044531d4b) (.L 0x1028131e53a540)) (.N (.L 0x1511b01a58e) (.L 0x180b481e231d4c))) (.N (.N (.L 0x12b5d08b08f) (.L 0x2216f114c7)) (.L 0x2694ea791d0)))) (.N (.N (.N (.N (.L 0x1335cf4106c) (.L 0x180b4886c694c8)) (.N (.L 0x7192f1a96c) (.L 0x180b501a531d23))) (.N (.N (.L 0x91f0114c7) (.L 0x180a288678192b)) (.L 0x180b48ced2990a))) (.N (.N (.N (.L 0x180b481c2298e8) (.L 0x1028131e53a560)) (.N (.L 0x180b4898d298e8) (.L 0x180b4898f29d0a))) (.N (.N (.L 0x180a301e32ad87) (.L 0x180b481a531d03)) (.L 0x1114c77a48e)))))) (.N (.N (.N (.N (.N (.N (.L 0x1e2a418a21b0e0) (.L 0x104439f0088c7)) (.N (.L 0x1511ae80d2c) (.L 0x132daf8106c))) (.N (.N (.L 0x1e2b4a0a21b0e0) (.L 0x180a308677152b)) (.N (.L 0x69d437256c) (.L 0x2794c75112b)))) (.N (.N (.N (.L 0x1e2b518a21b0e0) (.L 0x102813ca74a960)) (.N (.L 0x1f0b5250610d87) (.L 0x88c763909))) (.N (.N (.L 0x90a61a12c) (.L 0x102b131e742540)) (.L 0x102a10cef32560)))) (.N (.N (.N (.N (.L 0x18062808352d87) (.L 0x1006010684a987)) (.N (.L 0x18094002231d4b) (.L 0x321d4b634a6))) (.N (.N (.L 0x18094002229943) (.L 0x180a301c542d82)) (.N (.L 0x15b8684b1af) (.L 0x88c763d09)))) (.N (.N (.N (.L 0x1e2a498a21b0e0) (.L 0x1114c753a04)) (.N (.L 0x1009034463a14c) (.L 0x263c8531d2b))) (.N (.N (.L 0x1335d14906c) (.L 0x203225812b5f0)) (.L 0x20d423c0a6))))) (.N (.N (.N (.N (.N (.L 0x18062808342587) (.L 0x1806280834296c)) (.N (.L 0x88a652c6c) (.L 0x896364109))) (.N (.N (.L 0x1809400263a963) (.L 0x18094002229d4b)) (.N (.L 0x1535e870d2c) (.L 0xb5f05b86c)))) (.N (.N (.N (.L 0x1f2b4a0c510ce0) (.L 0x1114c753890)) (.N (.L 0x239e2298f0) (.L 0x180b5098d29d09))) (.N (.N (.L 0x12b5d08a48f) (.L 0x91af1a590)) (.L 0x1118ef491d0)))) (.N (.N (.N (.N (.L 0x2694c751109) (.L 0x180c1802d5a1e9)) (.N (.L 0x10261bca84ad80) (.L 0x180b501a23246c))) (.N (.N (.L 0x1591a34258e) (.L 0x102b13ca742540)) (.L 0x180b489a531d0a))) (.N (.N (.N (.L 0xb5c878d2c) (.L 0x180a288678190b)) (.N (.L 0x6994e1a56c) (.L 0x180b501a229d2c))) (.N (.N (.L 0x18094002232c6c) (.L 0x180b401e63a543)) (.L 0x18062808342c47))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1298e32212c) (.L 0x2698e8239f0)) (.N (.L 0x12b5d04906c) (.L 0x12b5cf84464))) (.N (.N (.L 0x1535c878d2c) (.L 0x180a301c542582)) (.N (.L 0x102a19dc64ad80) (.L 0x2354231dd0)))) (.N (.N (.N (.L 0x180b4898e31d0a) (.L 0xb8463a909)) (.N (.L 0x1867315e952c40) (.L 0x688c76394b))) (.N (.N (.L 0x180b4886e2990a) (.L 0x2694c753890)) (.L 0x102a10cef32160)))) (.N (.N (.N (.N (.L 0x91ae1a12c) (.L 0x180b481a22a86c)) (.N (.L 0x180b501c2298e9) (.L 0x10080044531d6c))) (.N (.N (.L 0x18062808952d82) (.L 0x2254f114c7)) (.N (.L 0x186a395c642440) (.L 0x235c2298ef)))) (.N (.N (.N (.L 0x20d0952c47) (.L 0x1028131e74a960)) (.N (.L 0x18062808342447) (.L 0x102610cee2a560))) (.N (.N (.L 0x1118f1411f0) (.L 0x1511af80d2c)) (.L 0x91cf118f0))))) (.N (.N (.N (.N (.N (.L 0x1c07288044254b) (.L 0x180a301c32a12c)) (.N (.L 0x1335d04906c) (.L 0x10060106952d87))) (.N (.N (.L 0x719501a56c) (.L 0x1029131e53a160)) (.N (.L 0xb5e870d2c) (.L 0x180b481e23a14c)))) (.N (.N (.N (.L 0x18094044531d6c) (.L 0x180a3086771509)) (.N (.L 0x1591a342590) (.L 0x180b489e531d0a))) (.N (.N (.L 0x13b5c823e11) (.L 0x1591e34258d)) (.L 0x1114ef491d0)))) (.N (.N (.N (.N (.L 0x1591ae1a18f) (.L 0x13296e1a12c)) (.N (.L 0x1806280834ad87) (.L 0x1867315c952c40))) (.N (.N (.L 0x12b5c820d2c) (.L 0x72d82798ea)) (.L 0x152daf70d2c))) (.N (.N (.N (.L 0x1335c820d2c) (.L 0x1028131e63a560)) (.N (.L 0x26348531d2b) (.L 0x1809404463a96c))) (.N (.N (.L 0x1809400222986c) (.L 0x180b4086c7952a)) (.L 0x1114c77a08e)))))) (.N (.N (.N (.N (.N (.N (.L 0x10050106952c47) (.L 0x2698f0591cf)) (.N (.L 0x138dae8112c) (.L 0x152daf8386c))) (.N (.N (.L 0x1809404453286c) (.L 0x72582798ea)) (.N (.L 0x102a19dc532d80) (.L 0x1026131c84a960)))) (.N (.N (.N (.L 0x180b481c231d0a) (.L 0x180a301c32a447)) (.N (.L 0x180b501c23246c) (.L 0x23d2b114c7))) (.N (.N (.L 0x1e2b4a0c21b0e0) (.L 0x102b131e53a120)) (.L 0x2694ea7c08e)))) (.N (.N (.N (.N (.L 0x904531d09) (.L 0x10060106852d87)) (.N (.L 0x180b501c231d2c) (.L 0x10261b8a84ad80))) (.N (.N (.L 0x138dae23e11) (.L 0x180a3098e2a12b)) (.N (.L 0x180b481a23286c) (.L 0x204539e2694c7)))) (.N (.N (.N (.L 0x1e2b418a21b0e0) (.L 0x180b481a231d0c)) (.N (.L 0x18094002231d4c) (.L 0x20c47740a6))) (.N (.N (.L 0x18094002531d63) (.L 0x1335f04906c)) (.L 0x1114f0491cf))))) (.N (.N (.N (.N (.N (.L 0x1f2b520c510d80) (.L 0x1006010684a96c)) (.N (.L 0x18094002231d6c) (.L 0x180b501a231d09))) (.N (.N (.L 0x1114c7591f0) (.L 0x234695b0a6)) (.N (.L 0x112c6c6bd09) (.L 0x151069635f0)))) (.N (.N (.N (.L 0x1f2b520c510ce0) (.L 0x1114c772090)) (.N (.L 0x180b501c23a12c) (.L 0x102610cee2a540))) (.N (.N (.L 0x12b5d088c8f) (.L 0x12b5f04106c)) (.L 0x1114c75408e)))) (.N (.N (.N (.N (.L 0x18094044531d4b) (.L 0x180940022298ea)) (.N (.L 0x1e2b520c21b0e0) (.L 0x1511f01a58d))) (.N (.N (.L 0x1114c78208f) (.L 0x102b13ca63a540)) (.L 0x180b4898d31d0a))) (.N (.N (.N (.L 0x1809404a63a963) (.L 0x180a2886781909)) (.N (.L 0x102a1b8a642580) (.L 0x102510cf032540))) (.N (.N (.L 0x91ae1a590) (.L 0x180b401e23246c)) (.L 0x18094002229d6c)))))))))

private def dom1SurvSeeds : List (List ℕ) := [[2,2,8,8,10,10,10,20],[2,2,8,10,10,16,18,20],[2,2,10,16,16,18,18,20],[2,4,8,10,10,16,20,20],[2,4,10,16,16,18,20,20],[4,4,10,16,16,20,20,20]]
private def initDom1Cert : InitCert := .B [.B [.B [.B [.B [.B [.T 0x1114c742543,.T 0x1114c74246a,.T 0x1114c74246a,.T 0x1208a63a12a,.T 0x1208a63a12a,.T 0x1114c742543,.T 0x1114c74246a],.B [.T 0x1114c740d2a,.T 0x1114c740d2a,.T 0x1208a63a149,.T 0x1208a63a149,.T 0x1114c742869,.T 0x1114c740d2a],.B [.T 0x1114c740d2a,.B [.T 0x1208a63a14b,.T 0x1214c740d69,.T 0x1114c742c69,.T 0x1114c740d69],.T 0x1214c740d49,.T 0x1114c742869,.T 0x1114c740d49],.B [.T 0x1208a63a12a,.T 0x1208a63a12a,.B [.T 0x1114c742963,.T 0x1114c74286b],.B [.T 0x1114c740d4b]],.B [.T 0x1208a63a12a,.B [.T 0x1114c742963,.T 0x1214c740d2b],.T 0x1214c740d2a],.B [.T 0x1114c742543,.T 0x1114c74246a],.B [.T 0x1114c740d2a]],.B [.B [.T 0x1114c71a12a,.T 0x1114c71a12a,.T 0x1208a63a909,.T 0x1208a63a909,.T 0x1114c750d09,.T 0x1114c71a12a],.B [.T 0x1114c71a12a,.B [.T 0x1208a63a968,.T 0x22298e34112b,.T 0x1114c758d09,.T 0x1114c71a169],.T 0x22298e34112a,.T 0x1114c750d09,.T 0x1114c71a149],.B [.T 0x1208a63a548,.T 0x1208a63a548,.B [.T 0x1114c752c68,.T 0x1114c750d0b],.B [.T 0x1114c71a14b]],.B [.T 0x1208a63a548,.B [.T 0x1114c752c68,.T 0x1114c750d0b],.B [.T 0x1114c71a14b]],.B [.T 0x1114c74a868,.T 0x1114c748d0a],.B [.T 0x1114c71a12a]],.B [.B [.T 0x1114c71a12a,.B [.B [.T 0x1208a63a96c,.T 0x1214c71b109,.T 0x1114c760d09,.T 0x1114c71b109],.T 0x1214c71ad09,.T 0x1114c758d09,.T 0x1114c71ad09],.T 0x1214c71a909,.T 0x1114c750d09,.T 0x1114c71a909],.B [.B [.T 0x1208a63a54b,.T 0x1208a63a54b,.B [.T 0x1114c75b068,.T 0x1114c758d88],.B [.T 0x1114c71ad88]],.B [.T 0x1214c71a968,.B [.T 0x1114c75b068,.T 0x1214c71a988],.T 0x1214c71a968],.B [.T 0x1114c752c68,.T 0x1114c750d68],.B [.T 0x1114c71a968]],.B [.T 0x1214c71a548,.B [.T 0x1114c752c68,.T 0x1214c71a568],.T 0x1214c71a548],.B [.T 0x1114c74a868,.T 0x1114c748d48],.B [.T 0x1114c71a548]],.B [.B [.T 0x1208a63a12a,.T 0x1208a63a12a,.B [.T 0x1114c74254b,.T 0x1114c74254b],.B [.T 0x1114c74254b]],.B [.T 0x1208a63a12a,.B [.B [.T 0x1114c752d83,.T 0x1114c752c6c],.B [.T 0x1214c71a56c]],.B [.T 0x1214c71a54b]],.B [.B [.T 0x1114c74a963,.T 0x1114c74a86b],.B [.T 0x1114c748d4b]],.B [.B [.T 0x1114c71a54b]]],.B [.B [.T 0x1208a63a12a,.B [.B [.T 0x1114c752d83,.T 0x1214c71a12c],.T 0x1214c71a12b],.T 0x1214c71a12a],.B [.B [.T 0x1114c74a963,.T 0x1114c74a86b],.B [.T 0x1214c71a14b]],.B [.T 0x1214c71a12a]],.B [.B [.T 0x1114c742543,.T 0x1114c74246a],.B [.T 0x1114c740d2a]],.B [.B [.T 0x1114c71a12a]]],.B [.B [.B [.T 0x1114c33a12a,.T 0x1114c33a12a,.T 0x1208a651d09,.T 0x1208a651d09,.T 0x1114ca19d09,.T 0x1114c33a12a],.B [.T 0x1114c33a12a,.B [.T 0x1208a652ce8,.T 0x22298674112b,.T 0x1114cb19d09,.T 0x1114c33a169],.T 0x22298674112a,.T 0x1114ca19d09,.T 0x1114c33a149],.B [.T 0x1208a64a8e8,.T 0x1208a64a8e8,.B [.T 0x1114ca58ce8,.T 0x1114ca19d0b],.B [.T 0x1114c33a14b]],.B [.T 0x1208a64a8e8,.B [.T 0x1114ca58ce8,.T 0x1114ca19d0b],.B [.T 0x1114c33a14b]],.B [.T 0x1114c950ce8,.T 0x1114c919d0a],.B [.T 0x1114c33a12a]],.B [.B [.T 0x1114c33a12a,.B [.B [.T 0x1208a652d87,.T 0x22298672212c,.T 0x1114cc19d09,.T 0x1114c33b109],.T 0x22298672212b,.T 0x1114cb19d09,.T 0x1114c33ad09],.T 0x22298672212a,.T 0x1114ca19d09,.T 0x1114c33a909],.B [.B [.T 0x1208a64a967,.T 0x1208a64a967,.B [.T 0x1114cb60ce8,.T 0x1114cb19d88],.B [.T 0x1114c33ad88]],.B [.T 0x22298672214b,.B [.T 0x1114cb60ce8,.T 0x1114cb19d88],.B [.T 0x1114c33ad88]],.B [.T 0x1114ca58ce8,.T 0x1114ca19d68],.B [.T 0x1114c33a968]],.B [.T 0x22298672212a,.B [.T 0x1114ca58ce8,.T 0x1114ca19d68],.B [.T 0x1114c33a968]],.B [.T 0x1114c950ce8,.T 0x1114c919d48],.B [.T 0x1114c33a548]],.B [.B [.T 0x1208a642547,.T 0x1208a642547,.B [.T 0x1114c84a967,.T 0x1114c84a8eb],.B [.T 0x1114c849d4b]],.B [.T 0x1208a642547,.B [.B [.T 0x1114ca5b067,.T 0x1114ca58cec],.B [.T 0x1114ca19d6c]],.B [.B [.T 0x1114c33a96c]]],.B [.B [.T 0x1114c952c67,.T 0x1114c950ceb],.B [.T 0x1114c919d4b]],.B [.B [.T 0x1114c33a54b]]],.B [.B [.T 0x1208a642547,.B [.B [.T 0x1114ca5b067,.T 0x1114ca58cec],.B [.T 0x1214c34256c]],.B [.T 0x1214c34254b]],.B [.B [.T 0x1114c952c67,.T 0x1114c950ceb],.B [.T 0x1114c919d4b]],.B [.B [.T 0x1114c33a54b]]],.B [.B [.T 0x1114c84a867,.T 0x1114c848cea],.B [.T 0x1114c819d2a]],.B [.B [.T 0x1114c33a12a]]],.B [.B [.B [.T 0x1114c33a12a,.B [.B [.T 0x4188e84a96c,.T 0x1214c361d09,.T 0x1114cc19d09,.T 0x1114c361d09],.T 0x1214c359d09,.T 0x1114cb19d09,.T 0x1114c359d09],.T 0x1214c351d09,.T 0x1114ca19d09,.T 0x1114c351d09],.B [.B [.B [.T 0x1208a64a96c,.T 0x1208a64a96c,.T 0x41b0474254b,.S],.B [.T 0x1214c35b0e8,.T 0x41ad823a12a,.T 0x1214c35b0e8],.B [.T 0x1114cb60ce8,.T 0x1114cb1b0e8],.B [.T 0x1114c35b0e8]],.B [.T 0x1214c352ce8,.B [.T 0x1114cb60ce8,.T 0x1214c3530e8],.T 0x1214c352ce8],.B [.T 0x1114ca58ce8,.T 0x1114ca1ace8],.B [.T 0x1114c352ce8]],.B [.T 0x1214c34a8e8,.B [.T 0x1114ca58ce8,.T 0x1214c34ace8],.T 0x1214c34a8e8],.B [.T 0x1114c950ce8,.T 0x1114c91a8e8],.B [.T 0x1114c34a8e8]],.B [.B [.B [.T 0x1208a64254b,.T 0x1208a64254b,.B [.T 0x1114c84a96c,.T 0x1114c84a96c],.B [.T 0x1114c84a96c]],.B [.T 0x1208a64254b,.B [.T 0x41a96c11d09,.S],.B [.T 0x1214c352d87]],.B [.B [.T 0x1114ca5b067,.T 0x1114ca58d87],.B [.T 0x1114ca1ad87]],.B [.B [.T 0x1114c352d87]]],.B [.B [.T 0x1214c34a967,.B [.T 0x41a54b608e8,.T 0x1214c34a987],.T 0x1214c34a967],.B [.B [.T 0x1114ca5b067,.T 0x1114ca58d87],.B [.T 0x1214c34ad87]],.B [.T 0x1214c34a967]],.B [.B [.T 0x1114c952c67,.T 0x1114c950d67],.B [.T 0x1114c91a967]],.B [.B [.T 0x1114c34a967]]],.B [.B [.T 0x1214c342547,.B [.B [.T 0x1114ca5b067,.T 0x1214c342587],.T 0x1214c342567],.T 0x1214c342547],.B [.B [.T 0x1114c952c67,.T 0x1114c950d67],.B [.T 0x1214c342967]],.B [.T 0x1214c342547]],.B [.B [.T 0x1114c84a867,.T 0x1114c848d47],.B [.T 0x1114c81a547]],.B [.B [.T 0x1114c342547]]],.B [.B [.B [.T 0x1208a63a12a,.T 0x1208a63a12a,.B [.T 0x1114c74254b,.T 0x1114c74254b],.B [.T 0x1114c74254b]],.B [.T 0x1208a63a12a,.B [.B [.T 0x1114c74296c,.T 0x1114c74296c],.B [.T 0x1214c74256c]],.B [.T 0x1214c74254b]],.B [.B [.T 0x1114c74254b,.T 0x1114c74254b],.B [.T 0x1114c74254b]],.B [.B [.T 0x1114c74254b]]],.B [.B [.T 0x1208a63a12a,.B [.B [.T 0x41a12a5b047,.S],.B [.T 0x1214c34256c]],.B [.T 0x1214c34254b]],.B [.B [.B [.T 0x1114c952d83,.T 0x1114c952c6c],.B [.T 0x1114c950d6c]],.B [.B [.T 0x1214c34296c]]],.B [.B [.T 0x1214c34254b]]],.B [.B [.B [.T 0x1114c84a963,.T 0x1114c84a86b],.B [.T 0x1114c848d4b]],.B [.B [.T 0x1114c81a54b]]],.B [.B [.B [.T 0x1114c34254b]]]],.B [.B [.B [.T 0x1208a63a12a,.B [.B [.T 0x419d0952d82,.T 0x1214c33a12c],.T 0x1214c33a12b],.T 0x1214c33a12a],.B [.B [.B [.T 0x1114c952d83,.T 0x1114c952c6c],.B [.T 0x1214c33a16c]],.B [.T 0x1214c33a14b]],.B [.T 0x1214c33a12a]],.B [.B [.B [.T 0x1114c84a963,.T 0x1114c84a86b],.B [.T 0x1114c848d4b]],.B [.B [.T 0x1214c33a54b]]],.B [.B [.T 0x1214c33a12a]]],.B [.B [.B [.T 0x1114c742543,.T 0x1114c74246a],.B [.T 0x1114c740d2a]],.B [.B [.T 0x1114c71a12a]]],.B [.B [.B [.T 0x1114c33a12a]]]],.B [.B [.B [.B [.T 0x1114663a12a,.T 0x1114663a12a,.T 0x1208aa31d09,.T 0x1208aa31d09,.T 0x11154331d09,.T 0x1114663a12a],.B [.T 0x1114663a12a,.B [.T 0x1208aa598e8,.T 0x2228cc74112b,.T 0x11156331d09,.T 0x1114663a169],.T 0x2228cc74112a,.T 0x11154331d09,.T 0x1114663a149],.B [.T 0x1208a9518e8,.T 0x1208a9518e8,.B [.T 0x11154b198e8,.T 0x11154331d0b],.B [.T 0x1114663a14b]],.B [.T 0x1208a9518e8,.B [.T 0x11154b198e8,.T 0x11154331d0b],.B [.T 0x1114663a14b]],.B [.T 0x11152a198e8,.T 0x11152331d0a],.B [.T 0x1114663a12a]],.B [.B [.T 0x1114663a12a,.B [.T 0x41890952cc7,.T 0x2228cc72212b,.T 0x11156331d09,.T 0x1114663ad09],.T 0x2228cc72212a,.T 0x11154331d09,.T 0x1114663a909],.B [.B [.T 0x1208a952cc7,.T 0x1208a952cc7,.T 0x41ac484a8c7,.B [.T 0x1114663ad88]],.B [.T 0x2228cc72214b,.T 0x41a962424c7,.B [.T 0x1114663ad88]],.B [.T 0x11154b198e8,.T 0x11154331d68],.B [.T 0x1114663a968]],.B [.T 0x2228cc72212a,.B [.T 0x11154b198e8,.T 0x11154331d68],.B [.T 0x1114663a968]],.B [.T 0x11152a198e8,.T 0x11152331d48],.B [.T 0x1114663a548]],.B [.B [.T 0x1208a84a8c7,.T 0x1208a84a8c7,.B [.T 0x41a962424c7,.T 0x111509518eb],.B [.T 0x11150931d4b]],.B [.T 0x1208a84a8c7,.B [.T 0x41a54b120c7,.B [.T 0x11154331d6c]],.B [.B [.T 0x1114663a96c]]],.B [.B [.T 0x11152a58cc7,.T 0x11152a198eb],.B [.T 0x11152331d4b]],.B [.B [.T 0x1114663a54b]]],.B [.B [.T 0x1208a84a8c7,.B [.T 0x41a12a588c7,.B [.T 0x11154331d6c]],.B [.B [.T 0x1114663a96c]]],.B [.B [.T 0x11152a58cc7,.T 0x11152a198eb],.B [.T 0x11152331d4b]],.B [.B [.T 0x1114663a54b]]],.B [.B [.T 0x11150950cc7,.T 0x111509198ea],.B [.T 0x11150331d2a]],.B [.B [.T 0x1114663a12a]]],.B [.B [.B [.T 0x1114663a12a,.B [.T 0x4188e84a966,.T 0x2228cc43a12b,.T 0x11156331d09,.T 0x11146659d09],.T 0x2228cc43a12a,.T 0x11154331d09,.T 0x11146651d09],.B [.B [.T 0x4188e84a966,.T 0x41ac4742546,.T 0x41ac4742546,.B [.T 0x1114665b0e8]],.B [.T 0x2228cc43a14b,.T 0x41a9623a126,.B [.T 0x1114665b0e8]],.B [.T 0x11154b198e8,.T 0x11154332ce8],.B [.T 0x11146652ce8]],.B [.T 0x2228cc43a12a,.B [.T 0x11154b198e8,.T 0x11154332ce8],.B [.T 0x11146652ce8]],.B [.T 0x11152a198e8,.T 0x111523328e8],.B [.T 0x1114664a8e8]],.B [.B [.B [.T 0x1208a84a966,.T 0x1208a84a966,.T 0x41ac4742546,.B [.T 0x1115095196c]],.B [.T 0x1208a84a966,.T 0x41a9623a126,.B [.S]],.B [.T 0x41a9623a126,.B [.T 0x11154332d87]],.B [.B [.T 0x11146652d87]]],.B [.B [.T 0x2228cc43a54b,.T 0x41a54b11d06,.B [.T 0x12146952d87]],.B [.T 0x41a54b11d06,.B [.T 0x11154332d87]],.B [.B [.T 0x11146652d87]]],.B [.B [.T 0x11152a58cc7,.T 0x11152a19967],.B [.T 0x11152332967]],.B [.B [.T 0x1114664a967]]],.B [.B [.T 0x2228cc43a12a,.B [.T 0x41a12a588e6,.B [.T 0x1214684ad87]],.B [.T 0x1214684a967]],.B [.B [.T 0x11152a58cc7,.T 0x11152a19967],.B [.T 0x11152332967]],.B [.B [.T 0x1114664a967]]],.B [.B [.T 0x11150950cc7,.T 0x11150919947],.B [.T 0x11150332547]],.B [.B [.T 0x11146642547]]],.B [.B [.B [.T 0x1208a742546,.T 0x1208a742546,.B [.T 0x41a9623a126,.T 0x1114e84a8cb],.B [.T 0x1114e84994b]],.B [.T 0x1208a742546,.B [.T 0x41a54b11d06,.B [.T 0x1114e85196c]],.B [.B [.T 0x1114e83296c]]],.B [.B [.T 0x41a54b11d06,.T 0x1114e84a8cb],.B [.T 0x1114e84994b]],.B [.B [.T 0x1114e83254b]]],.B [.B [.T 0x1208a742546,.B [.T 0x41a12a588e6,.B [.S]],.B [.B [.T 0x1214684a96c]]],.B [.B [.T 0x41a12a588e6,.B [.T 0x11152a1996c]],.B [.B [.T 0x1115233296c]]],.B [.B [.B [.T 0x1114664a96c]]]],.B [.B [.B [.T 0x11150952c66,.T 0x11150950ccb],.B [.T 0x1115091994b]],.B [.B [.T 0x1115033254b]]],.B [.B [.B [.T 0x1114664254b]]]],.B [.B [.B [.T 0x1208a742546,.B [.T 0x419d0952c46,.B [.T 0x1214674256c]],.B [.T 0x1214674254b]],.B [.B [.T 0x419d0952c46,.B [.T 0x11152a1996c]],.B [.B [.T 0x1214674296c]]],.B [.B [.T 0x1214674254b]]],.B [.B [.B [.T 0x11150952c66,.T 0x11150950ccb],.B [.T 0x1115091994b]],.B [.B [.T 0x1115033254b]]],.B [.B [.B [.T 0x1114664254b]]]],.B [.B [.B [.T 0x1114e84a866,.T 0x1114e848cca],.B [.T 0x1114e81992a]],.B [.B [.T 0x1114e33212a]]],.B [.B [.B [.T 0x1114663a12a]]]],.B [.B [.B [.B [.T 0x1114663a12a,.B [.T 0x4188c74254b,.T 0x12146b31d09,.T 0x11156331d09,.T 0x11146b31d09],.T 0x12146a31d09,.T 0x11154331d09,.T 0x11146a31d09],.B [.B [.T 0x4188c74254b,.T 0x41ac463a12a,.T 0x41ac463a12a,.B [.T 0x11146b618e8]],.B [.T 0x12146a598e8,.T 0x41a96231d09,.T 0x12146a598e8],.B [.T 0x11154b198e8,.T 0x111543598e8],.B [.T 0x11146a598e8]],.B [.T 0x121469518e8,.B [.T 0x11154b198e8,.T 0x121469598e8],.T 0x121469518e8],.B [.T 0x11152a198e8,.T 0x111523518e8],.B [.T 0x111469518e8]],.B [.B [.B [.T 0x4188c74254b,.T 0x41ac463a12a,.T 0x41ac463a12a,.B [.T 0x41ad863a12a]],.B [.T 0x41a96231d09,.T 0x41a96231d09,.B [.T 0x12146a5b0c7]],.B [.T 0x41a96231d09,.B [.T 0x1115435b0c7]],.B [.B [.T 0x11146a5b0c7]]],.B [.B [.T 0x12146952cc7,.T 0x41a54b118e8,.T 0x12146952cc7],.B [.T 0x41a54b118e8,.B [.T 0x1214695b0c7]],.B [.T 0x12146952cc7]],.B [.B [.T 0x11152a58cc7,.T 0x11152a1acc7],.B [.T 0x11152352cc7]],.B [.B [.T 0x11146952cc7]]],.B [.B [.T 0x1214684a8c7,.B [.T 0x41a12a588c7,.T 0x1214684acc7],.T 0x1214684a8c7],.B [.B [.T 0x11152a58cc7,.T 0x11152a1acc7],.B [.T 0x12146852cc7]],.B [.T 0x1214684a8c7]],.B [.B [.T 0x11150950cc7,.T 0x1115091a8c7],.B [.T 0x1115034a8c7]],.B [.B [.T 0x1114684a8c7]]],.B [.B [.B [.B [.T 0x1208a74254b,.T 0x1208a74254b,.T 0x41ac463a12a,.B [.T 0x1114e84a96c]],.B [.T 0x1208a74254b,.T 0x41a96231d09,.B [.T 0x1214e84a96c]],.B [.T 0x41a96231d09,.B [.T 0x1114e84a96c]],.B [.B [.T 0x1114e84a96c]]],.B [.B [.T 0x1208a74254b,.T 0x41a54b118e8,.B [.T 0x12146952d86]],.B [.T 0x41a54b118e8,.B [.T 0x41a54b618e8]],.B [.B [.T 0x12146952d86]]],.B [.B [.T 0x41a54b118e8,.B [.T 0x11152a1ad86]],.B [.B [.T 0x11152352d86]]],.B [.B [.B [.T 0x11146952d86]]]],.B [.B [.B [.T 0x1214684a966,.T 0x41a12a588c7,.T 0x1214684a966],.B [.T 0x41a12a588c7,.B [.T 0x1214684ad86]],.B [.T 0x1214684a966]],.B [.B [.T 0x41a12a588c7,.B [.T 0x11152a1ad86]],.B [.B [.T 0x12146852d86]]],.B [.B [.T 0x1214684a966]]],.B [.B [.B [.T 0x11150952c66,.T 0x11150950d66],.B [.T 0x1115091a966]],.B [.B [.T 0x1115034a966]]],.B [.B [.B [.T 0x1114684a966]]]],.B [.B [.B [.T 0x12146742546,.B [.T 0x419d0952c46,.T 0x12146742566],.T 0x12146742546],.B [.B [.T 0x419d0952c46,.B [.T 0x12146742d86]],.B [.T 0x12146742966]],.B [.T 0x12146742546]],.B [.B [.B [.T 0x11150952c66,.T 0x11150950d66],.B [.T 0x1115091a966]],.B [.B [.T 0x1214674a966]]],.B [.B [.T 0x12146742546]]],.B [.B [.B [.T 0x1114e84a866,.T 0x1114e848d46],.B [.T 0x1114e81a546]],.B [.B [.T 0x1114e342546]]],.B [.B [.B [.T 0x11146742546]]]],.B [.B [.B [.B [.T 0x1208a63a12a,.T 0x1208a63a12a,.B [.T 0x41a96231d09,.T 0x1114c74254b],.B [.T 0x1114c74254b]],.B [.T 0x1208a63a12a,.B [.T 0x41a54b118e8,.B [.T 0x1214c74256c]],.B [.T 0x1214c74254b]],.B [.B [.T 0x41a54b118e8,.T 0x1114c74254b],.B [.T 0x1114c74254b]],.B [.B [.T 0x1114c74254b]]],.B [.B [.T 0x1208a63a12a,.B [.T 0x41a12a588c7,.B [.T 0x1214c74256c]],.B [.T 0x1214c74254b]],.B [.B [.T 0x41a12a588c7,.B [.T 0x1114c74a96c]],.B [.B [.T 0x1214c74296c]]],.B [.B [.T 0x1214c74254b]]],.B [.B [.B [.T 0x41a12a588c7,.T 0x1114c74254b],.B [.T 0x1114c74254b]],.B [.B [.T 0x1114c74254b]]],.B [.B [.B [.T 0x1114c74254b]]]],.B [.B [.B [.T 0x1208a63a12a,.B [.T 0x419d0952c46,.B [.T 0x1214674256c]],.B [.T 0x1214674254b]],.B [.B [.T 0x419d0952c46,.B [.T 0x419d0952d86]],.B [.B [.T 0x1214674296c]]],.B [.B [.T 0x1214674254b]]],.B [.B [.B [.T 0x419d0952c46,.B [.T 0x11150950d6c]],.B [.B [.T 0x1115091a96c]]],.B [.B [.B [.T 0x1214674a96c]]]],.B [.B [.B [.T 0x1214674254b]]]],.B [.B [.B [.B [.T 0x1114e84a963,.T 0x1114e84a86b],.B [.T 0x1114e848d4b]],.B [.B [.T 0x1114e81a54b]]],.B [.B [.B [.T 0x1114e34254b]]]],.B [.B [.B [.B [.T 0x1114674254b]]]]],.B [.B [.B [.B [.T 0x1208a63a12a,.B [.T 0x4198e84a962,.T 0x1214663a12b],.T 0x1214663a12a],.B [.B [.T 0x4198e84a962,.B [.T 0x1214663a16c]],.B [.T 0x1214663a14b]],.B [.T 0x1214663a12a]],.B [.B [.B [.T 0x4198e84a962,.B [.T 0x11150950d6c]],.B [.B [.T 0x1214663a96c]]],.B [.B [.T 0x1214663a54b]]],.B [.B [.T 0x1214663a12a]]],.B [.B [.B [.B [.T 0x1114e84a963,.T 0x1114e84a86b],.B [.T 0x1114e848d4b]],.B [.B [.T 0x1114e81a54b]]],.B [.B [.B [.T 0x1214664254b]]]],.B [.B [.B [.T 0x1214663a12a]]]],.B [.B [.B [.B [.T 0x1114c742543,.T 0x1114c74246a],.B [.T 0x1114c740d2a]],.B [.B [.T 0x1114c71a12a]]],.B [.B [.B [.T 0x1114c33a12a]]]],.B [.B [.B [.B [.T 0x1114663a12a]]]]],.B [.B [.B [.B [.B [.T 0x110ca63a12a,.T 0x110ca63a12a,.T 0x12094531d09,.T 0x12094531d09,.T 0x11286531d09,.T 0x110ca63a12a],.B [.T 0x110ca63a12a,.T 0x41892a298e8,.T 0x41a849298e8,.T 0x11286531d09,.T 0x110ca63a149],.B [.T 0x12092a298e8,.T 0x12092a298e8,.T 0x41a849298e8,.B [.T 0x110ca63a14b]],.B [.T 0x12092a298e8,.T 0x41a542298e8,.B [.T 0x110ca63a14b]],.B [.T 0x112543298e8,.T 0x11246531d0a],.B [.T 0x110ca63a12a]],.B [.B [.T 0x110ca63a12a,.T 0x418909514c7,.T 0x41a848494c7,.T 0x11286531d09,.T 0x110ca63a909],.B [.T 0x418909514c7,.T 0x41a848494c7,.T 0x41a848494c7,.B [.T 0x110ca63a968]],.B [.T 0x41a542414c7,.T 0x41a542414c7,.B [.T 0x110ca63a968]],.B [.T 0x112543298e8,.T 0x11246531d48],.B [.T 0x110ca63a548]],.B [.B [.T 0x120909514c7,.T 0x120909514c7,.T 0x41a848494c7,.B [.T 0x11212531d4b]],.B [.T 0x120909514c7,.T 0x41a542414c7,.B [.B [.T 0x110ca63a96c]]],.B [.T 0x41a542414c7,.B [.T 0x11246531d4b]],.B [.B [.T 0x110ca63a54b]]],.B [.B [.T 0x120909514c7,.T 0x41a12a114c7,.B [.B [.T 0x110ca63a96c]]],.B [.T 0x41a12a114c7,.B [.T 0x11246531d4b]],.B [.B [.T 0x110ca63a54b]]],.B [.B [.T 0x11212a194c7,.T 0x112123298ea],.B [.T 0x11206531d2a]],.B [.B [.T 0x110ca63a12a]]],.B [.B [.B [.T 0x110ca63a12a,.T 0x4188e84a8a6,.T 0x41a847424a6,.T 0x11286531d09,.T 0x110ca651d09],.B [.T 0x4188e84a8a6,.T 0x41a847424a6,.T 0x41a847424a6,.B [.T 0x110ca652ce8]],.B [.T 0x41a5423a0a6,.T 0x41a5423a0a6,.B [.T 0x110ca652ce8]],.B [.T 0x112543298e8,.T 0x112465328e8],.B [.T 0x110ca64a8e8]],.B [.B [.T 0x4188e84a8a6,.T 0x41a847424a6,.T 0x41a847424a6,.B [.B [.T 0x110ca652d87]]],.B [.T 0x41a5423a0a6,.T 0x41a5423a0a6,.B [.B [.T 0x110ca652d87]]],.B [.T 0x41a5423a0a6,.B [.T 0x11246532967]],.B [.B [.T 0x110ca64a967]]],.B [.B [.T 0x41a12a11ca6,.T 0x41a12a11ca6,.B [.B [.T 0x110ca652d87]]],.B [.T 0x41a12a11ca6,.B [.T 0x11246532967]],.B [.B [.T 0x110ca64a967]]],.B [.B [.T 0x11212a194c7,.T 0x11212329947],.B [.T 0x11206532547]],.B [.B [.T 0x110ca642547]]],.B [.B [.B [.T 0x1208e84a8a6,.T 0x1208e84a8a6,.T 0x41a847424a6,.B [.T 0x111d092994b]],.B [.T 0x1208e84a8a6,.T 0x41a5423a0a6,.B [.B [.T 0x111d053296c]]],.B [.T 0x41a5423a0a6,.B [.T 0x111d092994b]],.B [.B [.T 0x111d053254b]]],.B [.B [.T 0x1208e84a8a6,.T 0x41a12a11ca6,.B [.B [.S]]],.B [.T 0x41a12a11ca6,.B [.B [.T 0x1124653296c]]],.B [.B [.B [.T 0x110ca64a96c]]]],.B [.B [.T 0x41a12a11ca6,.B [.T 0x1121232994b]],.B [.B [.T 0x1120653254b]]],.B [.B [.B [.T 0x110ca64254b]]]],.B [.B [.B [.T 0x1208e84a8a6,.T 0x419d09508a6,.B [.B [.T 0x120ce84a96c]]],.B [.T 0x419d09508a6,.B [.B [.T 0x1124653296c]]],.B [.B [.B [.T 0x110ca64a96c]]]],.B [.B [.T 0x419d09508a6,.B [.T 0x1121232994b]],.B [.B [.T 0x1120653254b]]],.B [.B [.B [.T 0x110ca64254b]]]],.B [.B [.B [.T 0x111d0950ca6,.T 0x111d09194ca],.B [.T 0x111d032992a]],.B [.B [.T 0x111c653212a]]],.B [.B [.B [.T 0x110ca63a12a]]]],.B [.B [.B [.B [.T 0x110ca63a12a,.T 0x4188c742545,.T 0x41a8463a125,.T 0x11286531d09,.T 0x110caa31d09],.B [.T 0x4188c742545,.T 0x41a8463a125,.T 0x41a8463a125,.B [.T 0x110caa598e8]],.B [.T 0x41a54231d05,.T 0x41a54231d05,.B [.T 0x110caa598e8]],.B [.T 0x112543298e8,.T 0x112465518e8],.B [.T 0x110ca9518e8]],.B [.B [.T 0x4188c742545,.T 0x41a8463a125,.T 0x41a8463a125,.B [.B [.T 0x110caa5b0c7]]],.B [.T 0x41a54231d05,.T 0x41a54231d05,.B [.B [.T 0x110caa5b0c7]]],.B [.T 0x41a54231d05,.B [.T 0x11246552cc7]],.B [.B [.T 0x110ca952cc7]]],.B [.B [.T 0x41a12a118e5,.T 0x41a12a118e5,.B [.T 0x120d0952cc7]],.B [.T 0x41a12a118e5,.B [.T 0x11246552cc7]],.B [.B [.T 0x110ca952cc7]]],.B [.B [.T 0x11212a194c7,.T 0x1121232a8c7],.B [.T 0x1120654a8c7]],.B [.B [.T 0x110ca84a8c7]]],.B [.B [.B [.T 0x4188c742545,.T 0x41a8463a125,.T 0x41a8463a125,.B [.B [.T 0x111d092a96c]]],.B [.T 0x41a54231d05,.T 0x41a54231d05,.B [.B [.T 0x41a54b618e8]]],.B [.T 0x41a54231d05,.B [.B [.T 0x11246552d86]]],.B [.B [.B [.T 0x110ca952d86]]]],.B [.B [.T 0x41a12a118e5,.T 0x41a12a118e5,.B [.B [.T 0x120d0952d86]]],.B [.T 0x41a12a118e5,.B [.B [.T 0x11246552d86]]],.B [.B [.B [.T 0x110ca952d86]]]],.B [.B [.T 0x41a12a118e5,.B [.T 0x1121232a966]],.B [.B [.T 0x1120654a966]]],.B [.B [.B [.T 0x110ca84a966]]]],.B [.B [.B [.T 0x419d09508c5,.T 0x419d09508c5,.B [.T 0x120ce84a966]],.B [.T 0x419d09508c5,.B [.B [.T 0x120ce852d86]]],.B [.B [.T 0x120ce84a966]]],.B [.B [.T 0x419d09508c5,.B [.T 0x1121232a966]],.B [.B [.T 0x1120654a966]]],.B [.B [.B [.T 0x110ca84a966]]]],.B [.B [.B [.T 0x111d0950ca6,.T 0x111d0919546],.B [.T 0x111d032a546]],.B [.B [.T 0x111c6542546]]],.B [.B [.B [.T 0x110ca742546]]]],.B [.B [.B [.B [.T 0x1208c742545,.T 0x1208c742545,.T 0x41a8463a125,.B [.T 0x1118e84954b]],.B [.T 0x1208c742545,.T 0x41a54231d05,.B [.B [.T 0x1118e82a96c]]],.B [.T 0x41a54231d05,.B [.T 0x1118e84954b]],.B [.B [.T 0x1118e82a54b]]],.B [.B [.T 0x1208c742545,.T 0x41a12a118e5,.B [.B [.T 0x1218e84a96c]]],.B [.T 0x41a12a118e5,.B [.B [.T 0x1118e92a96c]]],.B [.B [.B [.T 0x1118e54a96c]]]],.B [.B [.T 0x41a12a118e5,.B [.T 0x1118e84954b]],.B [.B [.T 0x1118e82a54b]]],.B [.B [.B [.T 0x1118e54254b]]]],.B [.B [.B [.T 0x1208c742545,.T 0x419d09508c5,.B [.B [.T 0x120ce84a96c]]],.B [.T 0x419d09508c5,.B [.B [.T 0x419d0952d86]]],.B [.B [.B [.T 0x120ce84a96c]]]],.B [.B [.T 0x419d09508c5,.B [.B [.T 0x1121232a96c]]],.B [.B [.B [.T 0x1120654a96c]]]],.B [.B [.B [.B [.T 0x110ca84a96c]]]]],.B [.B [.B [.T 0x419d09508c5,.B [.T 0x111d091954b]],.B [.B [.T 0x111d032a54b]]],.B [.B [.B [.T 0x111c654254b]]]],.B [.B [.B [.B [.T 0x110ca74254b]]]]],.B [.B [.B [.B [.T 0x1208c742545,.T 0x4198e84a845,.B [.T 0x120cc74254b]],.B [.T 0x4198e84a845,.B [.B [.T 0x120cc74296c]]],.B [.B [.T 0x120cc74254b]]],.B [.B [.T 0x4198e84a845,.B [.B [.T 0x1121232a96c]]],.B [.B [.B [.T 0x120cc74a96c]]]],.B [.B [.B [.T 0x120cc74254b]]]],.B [.B [.B [.T 0x4198e84a845,.B [.T 0x111d091954b]],.B [.B [.T 0x111d032a54b]]],.B [.B [.B [.T 0x111c654254b]]]],.B [.B [.B [.B [.T 0x110ca74254b]]]]],.B [.B [.B [.B [.T 0x1118e84a865,.T 0x1118e848caa],.B [.T 0x1118e81952a]],.B [.B [.T 0x1118e32a12a]]],.B [.B [.B [.T 0x1118653a12a]]]],.B [.B [.B [.B [.T 0x110ca63a12a]]]]],.B [.B [.B [.B [.B [.T 0x110ca63a12a,.T 0x4188a63a12a,.T 0x120d4531d09,.T 0x11286531d09,.T 0x110d4531d09],.B [.T 0x4188a63a12a,.T 0x41a84531d09,.T 0x41a84531d09,.B [.T 0x110d4b298e8]],.B [.T 0x120d2a298e8,.T 0x41a542298e8,.T 0x120d2a298e8],.B [.T 0x112543298e8,.T 0x11246a298e8],.B [.T 0x110d2a298e8]],.B [.B [.T 0x4188a63a12a,.T 0x41a84531d09,.T 0x41a84531d09,.B [.T 0x41a96531d09]],.B [.T 0x41a542298e8,.T 0x41a542298e8,.B [.T 0x120d2a594c7]],.B [.T 0x41a542298e8,.B [.T 0x11246a594c7]],.B [.B [.T 0x110d2a594c7]]],.B [.B [.T 0x120d09514c7,.T 0x41a12a114c7,.T 0x120d09514c7],.B [.T 0x41a12a114c7,.B [.T 0x120d0a594c7]],.B [.T 0x120d09514c7]],.B [.B [.T 0x11212a194c7,.T 0x112123514c7],.B [.T 0x112069514c7]],.B [.B [.T 0x110d09514c7]]],.B [.B [.B [.T 0x4188a63a12a,.T 0x41a84531d09,.T 0x41a84531d09,.B [.T 0x41a96531d09]],.B [.T 0x41a542298e8,.T 0x41a542298e8,.B [.T 0x41a54b298e8]],.B [.T 0x41a542298e8,.B [.T 0x41a54b298e8]],.B [.B [.T 0x41a54b298e8]]],.B [.B [.T 0x41a12a114c7,.T 0x41a12a114c7,.B [.T 0x120d0952ca6]],.B [.T 0x41a12a114c7,.B [.T 0x41a12a594c7]],.B [.B [.T 0x120d0952ca6]]],.B [.B [.T 0x41a12a114c7,.B [.T 0x11212352ca6]],.B [.B [.T 0x11206952ca6]]],.B [.B [.B [.T 0x110d0952ca6]]]],.B [.B [.B [.T 0x120ce84a8a6,.T 0x419d09508a6,.T 0x120ce84a8a6],.B [.T 0x419d09508a6,.B [.T 0x120ce852ca6]],.B [.T 0x120ce84a8a6]],.B [.B [.T 0x419d09508a6,.B [.T 0x11212352ca6]],.B [.B [.T 0x120ce952ca6]]],.B [.B [.T 0x120ce84a8a6]]],.B [.B [.B [.T 0x111d0950ca6,.T 0x111d091a8a6],.B [.T 0x111d034a8a6]],.B [.B [.T 0x111c684a8a6]]],.B [.B [.B [.T 0x110ce84a8a6]]]],.B [.B [.B [.B [.T 0x4188a63a12a,.T 0x41a84531d09,.T 0x41a84531d09,.B [.T 0x41a96531d09]],.B [.T 0x41a542298e8,.T 0x41a542298e8,.B [.T 0x41a54b298e8]],.B [.T 0x41a542298e8,.B [.T 0x41a54b298e8]],.B [.B [.T 0x41a54b298e8]]],.B [.B [.T 0x41a12a114c7,.T 0x41a12a114c7,.B [.T 0x41a12a594c7]],.B [.T 0x41a12a114c7,.B [.T 0x41a12a594c7]],.B [.B [.T 0x41a12a594c7]]],.B [.B [.T 0x41a12a114c7,.B [.T 0x41a12a594c7]],.B [.B [.T 0x41a12a594c7]]],.B [.B [.B [.T 0x41a12a594c7]]]],.B [.B [.B [.T 0x419d09508a6,.T 0x419d09508a6,.B [.T 0x120ce84a965]],.B [.T 0x419d09508a6,.B [.T 0x419d0952ca6]],.B [.B [.T 0x120ce84a965]]],.B [.B [.T 0x419d09508a6,.B [.T 0x419d0952ca6]],.B [.B [.T 0x419d0952ca6]]],.B [.B [.B [.T 0x120ce84a965]]]],.B [.B [.B [.T 0x419d09508a6,.B [.T 0x111d091a965]],.B [.B [.T 0x111d034a965]]],.B [.B [.B [.T 0x111c684a965]]]],.B [.B [.B [.B [.T 0x110ce84a965]]]]],.B [.B [.B [.B [.T 0x120cc742545,.T 0x4198e84a845,.T 0x120cc742545],.B [.T 0x4198e84a845,.B [.T 0x120cc742965]],.B [.T 0x120cc742545]],.B [.B [.T 0x4198e84a845,.B [.T 0x4198e84a965]],.B [.B [.T 0x120cc74a965]]],.B [.B [.T 0x120cc742545]]],.B [.B [.B [.T 0x4198e84a845,.B [.T 0x111d091a965]],.B [.B [.T 0x111d034a965]]],.B [.B [.B [.T 0x120cc84a965]]]],.B [.B [.B [.T 0x120cc742545]]]],.B [.B [.B [.B [.T 0x1118e84a865,.T 0x1118e848d45],.B [.T 0x1118e81a545]],.B [.B [.T 0x1118e342545]]],.B [.B [.B [.T 0x11186742545]]]],.B [.B [.B [.B [.T 0x110cc742545]]]]],.B [.B [.B [.B [.B [.T 0x1208a63a12a,.T 0x1208a63a12a,.T 0x41a84531d09,.B [.T 0x1114c74254b]],.B [.T 0x1208a63a12a,.T 0x41a542298e8,.B [.T 0x1214c74254b]],.B [.T 0x41a542298e8,.B [.T 0x1114c74254b]],.B [.B [.T 0x1114c74254b]]],.B [.B [.T 0x1208a63a12a,.T 0x41a12a114c7,.B [.T 0x1214c74254b]],.B [.T 0x41a12a114c7,.B [.T 0x41a12a594c7]],.B [.B [.T 0x1214c74254b]]],.B [.B [.T 0x41a12a114c7,.B [.T 0x1114c74254b]],.B [.B [.T 0x1114c74254b]]],.B [.B [.B [.T 0x1114c74254b]]]],.B [.B [.B [.T 0x1208a63a12a,.T 0x419d09508a6,.B [.T 0x1214c74254b]],.B [.T 0x419d09508a6,.B [.T 0x419d0952ca6]],.B [.B [.T 0x1214c74254b]]],.B [.B [.T 0x419d09508a6,.B [.T 0x419d0952ca6]],.B [.B [.T 0x419d0952ca6]]],.B [.B [.B [.T 0x1214c74254b]]]],.B [.B [.B [.T 0x419d09508a6,.B [.T 0x1114c74254b]],.B [.B [.T 0x1114c74254b]]],.B [.B [.B [.T 0x1114c74254b]]]],.B [.B [.B [.B [.T 0x1114c74254b]]]]],.B [.B [.B [.B [.T 0x1208a63a12a,.T 0x4198e84a845,.B [.T 0x120cc74254b]],.B [.T 0x4198e84a845,.B [.T 0x4198e84a965]],.B [.B [.T 0x120cc74254b]]],.B [.B [.T 0x4198e84a845,.B [.T 0x4198e84a965]],.B [.B [.T 0x4198e84a965]]],.B [.B [.B [.T 0x120cc74254b]]]],.B [.B [.B [.T 0x4198e84a845,.B [.T 0x4198e84a965]],.B [.B [.T 0x4198e84a965]]],.B [.B [.B [.T 0x4198e84a965]]]],.B [.B [.B [.B [.T 0x120cc74254b]]]]],.B [.B [.B [.B [.T 0x4198e84a845,.B [.T 0x1118e848d4b]],.B [.B [.T 0x1118e81a54b]]],.B [.B [.B [.T 0x1118e34254b]]]],.B [.B [.B [.B [.T 0x1118674254b]]]]],.B [.B [.B [.B [.B [.T 0x110cc74254b]]]]]],.B [.B [.B [.B [.B [.T 0x1208a63a12a,.T 0x4194c742542,.T 0x120ca63a12a],.B [.T 0x4194c742542,.B [.T 0x120ca63a14b]],.B [.T 0x120ca63a12a]],.B [.B [.T 0x4194c742542,.B [.T 0x4194c74254b]],.B [.B [.T 0x120ca63a54b]]],.B [.B [.T 0x120ca63a12a]]],.B [.B [.B [.T 0x4194c742542,.B [.T 0x4194c74254b]],.B [.B [.T 0x4194c74254b]]],.B [.B [.B [.T 0x120ca64254b]]]],.B [.B [.B [.T 0x120ca63a12a]]]],.B [.B [.B [.B [.T 0x4194c742542,.B [.T 0x1118e848d4b]],.B [.B [.T 0x1118e81a54b]]],.B [.B [.B [.T 0x1118e34254b]]]],.B [.B [.B [.B [.T 0x120ca74254b]]]]],.B [.B [.B [.B [.T 0x120ca63a12a]]]]],.B [.B [.B [.B [.B [.T 0x1114c742543,.T 0x1114c74246a],.B [.T 0x1114c740d2a]],.B [.B [.T 0x1114c71a12a]]],.B [.B [.B [.T 0x1114c33a12a]]]],.B [.B [.B [.B [.T 0x1114663a12a]]]]],.B [.B [.B [.B [.B [.T 0x110ca63a12a]]]]]]
set_option maxHeartbeats 16000000 in
private theorem initDom1_ok : verifyInitDom dom1SurvSeeds 8 baseRows 5 [] dom1Masks initDom1Cert = true := by decide +kernel

private abbrev VD := verify fTab true []
private def dom1Cert0 : Cert := .M 0x7ce460820
private theorem dom1_0_ok : VD 12 (seedRowsDom8 (dom1SurvSeeds.getD 0 [])) 13 dom1Cert0 = true := by decide +kernel
private def dom1Cert1 : Cert := .M 0x7ce460820
private theorem dom1_1_ok : VD 12 (seedRowsDom8 (dom1SurvSeeds.getD 1 [])) 13 dom1Cert1 = true := by decide +kernel
private def rw0 : Rows := seedRowsDom8 (dom1SurvSeeds.getD 2 [])
private def sc0 : Cert := .A 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.A 2 [19,20,2,0,9,21,22,3,10,23,14,17,18] [.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.A 2 [24,25,26,27,28] []],.A 3 [29,30,31,32,33,34,35,36,12,22,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,5,53,54,55,16,56,57,58] [.M 0x7d2578c41,.A 2 [59,60,61,62,63,12,64,65,66,67,68,69,37,23,70,14,71,72,15,73,17,2] [.M 0x7c102bc62,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d502bc62],.M 0x7d2f18820,.A 3 [29,30,31,32,33,34,35,36,12,22,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,5,53,54,55,16,56,57,58] [.M 0x7d2580c41,.A 2 [59,74,75,76,71,12,77,65,78,69,37,21,23,70,62,14,72,15,73,17,2] [.M 0x7c112c062,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d512c062],.M 0x7d3018820,.A 3 [79,80,81,33,82,23,12,83,37,84,51,36,85,44,40,45,46,47,48,49,50,5,53,55,86] [.A 0 [87,88,89,90] [],.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d71189c0],.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d3018820,.A 0 [91,92,93,94,59,12,95,76,37,18,96,48,97,50,2,23,44,45,47,49,42,98,99,100,40,46,101,5,53,14,71,9,102,55,86,72,10,69,103,15,73,17,104] [.M 0x7cb138c80,.M 0x7e2580c41,.M 0x7d1160820,.M 0x7d1160820,.M 0x7d3160820,.M 0x7d3160820,.M 0x7d3160820,.M 0x7cb138c80,.M 0x7cb138c80,.A 10 [105,106,107,95,91,108,92,44] [],.M 0x7d1160820,.M 0x7d1160820,.M 0x7d1160820,.M 0x7d3160820,.M 0x7d3160820,.M 0x7d3160820,.M 0x7d3160820,.M 0x7cd138c80,.M 0x7cd138c80,.M 0x7e2e41062,.A 10 [109,107,105,110,111,112] [],.M 0x7e2a20c41,.M 0x7e2b20c41,.A 10 [105,113,107,114,115,116,23,95,117] [],.M 0x7d1160820,.M 0x7d1160820,.M 0x7d1160820,.M 0x7d3160820,.M 0x7d3160820,.M 0x7d71609c0,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d71189c0,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d5110e00],.M 0x7d70189c0,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d70189c0],.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d2f18820,.M 0x7d2f18820,.M 0x7d2f18820,.M 0x7d2f18820,.A 2 [93,59,67,91,118,119,120,12,121,6,63,3,122,18,64,73,123,124,62,14,71,9,125,72,10,69,103,15,17,97,104,2,28,126] [.M 0x7cb041062,.M 0x7cd041062,.A 2 [127,128,129,130,131,132,72] [],.A 2 [133,134,135,136,3,137,91] [],.M 0x7d502bc62,.A 2 [127,138,131,139,140,101,53,141,93] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d5010de0],.M 0x7d6f189c0,.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d2f18820,.M 0x7d2f18820,.M 0x7d6f189c0],.A 3 [6,142,143,144,145,146,147,46,5,148,50,42,149,150,32,43,151,44,47,51,12,37,152] [.M 0x7d2578c41,.A 2 [0,153,154,155,156,157,119,9,21,158,159,160,13,161,28,162,163,11,123,14,102,125,10,164,15,16,17,104,2,18,126,165,166,167,168] [.M 0x7cb041062,.M 0x7cb041062,.M 0x7cd041062,.M 0x7c102bc62,.M 0x7c102bc62,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 2 [169,128,158,129,126,130,28] [],.A 2 [169,138,131,139,170,101,53,141,171] [],.A 2 [172,138,158,18,123,28,17,104,126,165] [.M 0x7cb141062,.M 0x7cd141062,.M 0x7cb110c80]],.M 0x7d2578c41,.M 0x7d6e2bc62,.A 3 [6,142,143,144,145,146,147,46,5,148,50,42,149,150,32,43,151,44,47,51,12,37,152] [.M 0x7d2580c41,.A 3 [96,173,174,94,46,5,83,84,175,176,42,98,150,23,44,144,47,50,51] [.M 0x7d2588c41,.M 0x7d6e2c462,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d51189c0],.M 0x7d2580c41,.M 0x7d6e2c062,.A 3 [177,178,142,144,46,5,84,175,23,50,51,150,179,44,22,47] [.M 0x7d2588c41,.M 0x7d6e2c462,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d51189c0],.M 0x7d3018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d70189c0,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d50189c0],.M 0x7d2f18820,.M 0x7d2f18820,.M 0x7d2f18820,.M 0x7d6f189c0,.M 0x7d0f18820,.M 0x7d2f18820,.M 0x7d4f189c0]]
set_option maxHeartbeats 16000000 in
private theorem st0 : VD 11 (extend rw0 13 3301) 14 sc0 = true := by decide +kernel
private def sc1 : Cert := .A 3 [137,180,31,33,32,181,36,182,12,183,48,37,184,185,42,186,44,40,45,46,22,47,41,49,50,51,52,5,53,9,55,86,16,187] [.M 0x7d2570c41,.A 2 [188,189,190,191,192,71,193,101,12,194,195,196,197,198,69,37,21,2,199,23,62,14,72,15,73,17,200] [.M 0x7c0f2b862,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 2 [201,202,203,62,63,12,64,204,199,205,68,69,37,23,70,14,71,72,15,73,17,2] [.M 0x7c102b862,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d502b862],.M 0x7d4f2b862,.A 2 [206,207,62,188,64,208,12,71,200,209,210,16,199,73,2,68,14,72,69,15,17,211] [.M 0x7c102b862,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d502b862,.M 0x7d502b862,.M 0x7d502b862],.M 0x7d4f2b862,.A 2 [212,213,214,215,12,3,64,216,217,218,219,15,208,23,14,71,72,69,73,17,200] [.M 0x7c102b862,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d502b862],.M 0x7d4f2b862],.M 0x7d2e18820,.A 3 [137,180,31,33,32,181,36,182,12,183,48,37,184,185,42,186,44,40,45,46,22,47,41,49,50,51,52,5,53,9,55,86,16,187] [.M 0x7d2578c41,.A 3 [137,220,187,221,222,149,184,12,33,223,43,37,224,36,42,225,226,227,44,40,45,46,47,48,49,50,5,53,55,16,56,228,229] [.A 3 [230,231,224,5,46,49,44,47,53,37] [.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820],.A 3 [232,233,224,234,5,235,44] [],.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d3018820,.A 3 [232,231,236,237,238,23,51,103,239] [],.M 0x7d70189a0,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d70189a0],.M 0x7d2f18820,.A 3 [240,241,242,33,82,23,12,83,37,84,51,36,85,44,40,45,46,47,48,49,50,5,53,55,86] [.A 3 [243,244,245,246,5,247,44] [],.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d70189a0],.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d2f18820,.M 0x7d2f18820,.M 0x7d2f18820,.M 0x7d2f18820,.A 3 [248,249,250,251,252,253,83,12,225,46,254,37,126,48,98,101,255,23,179,36,44,40,144,45,22,47,49,50,42,150,5,53,55,122] [.A 3 [243,233,234,256,257,5,235,44] [],.A 3 [258,259,260,261,6,3,251] [],.M 0x7d0580c41,.M 0x7d2580c41,.A 3 [243,231,256,262,263,23,51,103,248] [],.M 0x7d6d2c062,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d70189a0],.M 0x7d6f189a0,.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d0f18820,.M 0x7d2f18820,.M 0x7d2f18820,.M 0x7d6f189a0],.M 0x7d0e18820,.M 0x7d0e18820,.M 0x7d0e18820,.M 0x7d0e18820,.M 0x7d0e18820,.M 0x7d2e18820,.M 0x7d2e18820,.M 0x7d2e18820,.M 0x7d2e18820,.A 2 [101,264,265,266,267,268,269,118,217,270,271,119,53,272,13,3,69,159,97,273,274,198,64,0,28,275,23,276,123,62,14,71,9,277,125,72,10,278,103,15,16,279,73,216,280,17,104,2,18,126,281,282,200,283] [.M 0x7caf41062,.M 0x7caf41062,.M 0x7de419c20,.M 0x7ccf49062,.M 0x7ccf41062,.M 0x7ccf41062,.A 3 [184,284,285,286,287,32,255,288,289,290,291,292,12,143,185,225,252,37,293,294,48,42,149,98,150,186,295,296,297,23,36,44,137,40,45,47,49,52,5,53,122,298,299,300] [.M 0x7d2680c41,.M 0x7c0f34062,.M 0x7e0460820,.M 0x7d2580c41,.M 0x7c0f2c062,.M 0x7d0580c41,.M 0x7d2580c41,.M 0x7c0f2c062,.M 0x7d6d2c062,.A 3 [301,302,303,291,304,252,285,305,12,306,225,37,307,22,48,51,42,98,150,36,44,40,45,47,49,50,53,308,122] [.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7c0f2c462,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d71189a0],.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.A 3 [309,310,285,306,32,255,311,312,313,314,12,36,37,225,315,40,48,42,149,98,150,316,295,296,307,317,44,45,47,49,53,122,299,318,319] [.M 0x7c0f34462,.M 0x7c0f2c462,.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7c0f2c462,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d71189a0],.M 0x7d70189a0,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.A 3 [309,320,321,23,322,323,285,324,5,306,255,280,45,51,42,150,316,296,325,44,326,47,49,98,53,37,159,122,295,299] [.M 0x7c0f34462,.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820],.M 0x7d70189a0,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d70189a0],.A 3 [23,180,327,328,41,329,330,312,183,331,82,6,290,50,12,332,333,143,37,18,334,150,32,335,316,336,179,36,44,137,40,144,45,46,47,49,42,98,5,55,337,16,159,122,216,338,187,295,299,325,339] [.M 0x7c0f34062,.M 0x7d0580c41,.M 0x7d2580c41,.M 0x7c0f2c062,.M 0x7d0580c41,.M 0x7d2580c41,.M 0x7c0f2c062,.M 0x7d6d2c062,.M 0x7d3018820,.A 3 [340,301,304,305,252,291,253,50,12,225,303,37,144,6,46,22,48,51,42,98,150,179,36,44,40,45,47,49,5,53,308,55,122] [.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7c0f2c462,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d71189a0],.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d3018820,.A 3 [309,310,252,341,342,331,46,143,225,295,319,12,343,36,37,165,253,50,333,42,329,334,318,179,44,40,144,45,47,49,98,150,5,55,16,159,122,216,299,325,344,345] [.M 0x7c0f34462,.M 0x7c0f2c462,.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7c0f2c462,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d71189a0],.M 0x7d70189a0,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d3018820,.A 3 [309,346,322,324,323,23,5,306,255,296,321,280,325,45,6,51,42,150,316,179,44,253,144,326,46,47,49,98,53,37,159,122,295,299] [.M 0x7c0f34462,.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820],.M 0x7d70189a0,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d70189a0],.M 0x7d4f2b862,.A 3 [6,347,285,330,329,348,187,349,23,306,333,350,5,351,352,86,143,83,298,18,316,353,48,31,150,186,295,296,354,36,44,45,47,49,50,51,42,98,52,53,122,180,291,325] [.M 0x7d2680c41,.M 0x7c0f34062,.M 0x7e0460820,.M 0x7d2580c41,.M 0x7c0f2c062,.M 0x7d0580c41,.M 0x7d2580c41,.M 0x7c0f2c062,.M 0x7d6d2c062,.A 3 [355,303,304,356,340,252,285,306,12,225,305,37,286,22,48,42,98,150,3,357,36,44,45,47,49,50,5,53,308,122] [.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7c0f2c462,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d71189a0],.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.A 3 [358,310,285,306,32,255,311,312,359,314,12,36,16,225,48,49,50,149,98,150,187,296,360,317,44,45,47,42,5,53,9,55,122,329,295,325,318,345] [.M 0x7c0f34462,.M 0x7c0f2c462,.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7c0f2c462,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d71189a0],.M 0x7d70189a0,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.A 3 [358,321,322,361,346,323,285,290,5,255,359,324,362,187,45,42,98,3,296,44,326,47,49,150,53,122,329,295,325] [.M 0x7c0f34462,.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820],.M 0x7d70189a0,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d70189a0],.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 2 [363,201,205,364,118,119,120,12,270,6,63,3,122,18,64,73,123,124,62,14,71,9,125,72,10,69,103,15,17,97,104,2,28,126] [.M 0x7cb041062,.M 0x7cd041062,.A 2 [365,366,367,368,369,370,72] [],.A 2 [371,134,372,373,3,137,364] [],.M 0x7d502b862,.A 2 [365,374,369,375,376,101,53,141,363] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d5010dc0],.M 0x7d4f10dc0,.A 2 [206,207,118,377,378,64,161,282,379,63,12,210,125,16,280,196,380,381,308,68,123,124,62,14,71,9,102,72,10,69,103,15,73,216,17,97,104,2,28,18,126,382,273,281,200,383,384,209] [.M 0x7cb041062,.M 0x7cd041062,.A 2 [368,367,385,206,188,308,207,15,13,14,28] [.A 5 [386,387,388] [],.A 5 [386,387,388] []],.A 2 [375,369,376,206,188,308,207,73,13,14,28] [.A 5 [386,387,388] [],.A 5 [386,387,388] []],.M 0x7d502b862,.A 2 [389,390,391,206,268,122,207,73,13,15,28] [.A 5 [386,387,388] [],.A 5 [386,387,388] []],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d5010dc0,.M 0x7d5010dc0,.M 0x7d5010dc0],.M 0x7d4f10dc0,.A 2 [206,212,219,392,377,254,118,64,308,282,69,280,196,23,15,393,123,101,13,124,62,14,71,72,103,73,216,17,104,28,18,126,273,281,200] [.M 0x7cb041062,.M 0x7cd041062,.A 2 [365,394,369,375,376,101,53,141,206] [],.A 2 [371,134,372,373,3,137,277,395,392] [],.M 0x7d502b862,.A 2 [365,396,369,375,390,397,72] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d5010dc0],.M 0x7d4f10dc0],.M 0x7d6e189a0,.M 0x7d0e18820,.M 0x7d0e18820,.M 0x7d0e18820,.M 0x7d2e18820,.M 0x7d2e18820,.M 0x7d6e189a0]
set_option maxHeartbeats 16000000 in
private theorem st1 : VD 11 (extend rw0 13 1509) 14 sc1 = true := by decide +kernel
private def sc2 : Cert := .A 3 [6,398,143,144,399,146,400,46,5,149,50,42,150,32,43,401,44,402,47,51,12,403,37] [.M 0x7d2570c41,.A 2 [0,404,405,155,406,407,119,9,21,408,159,409,13,161,28,410,411,11,123,14,102,125,10,164,15,16,17,104,2,18,126,165,412,413,414] [.M 0x7caf41062,.M 0x7caf41062,.M 0x7ccf41062,.M 0x7c0f2b862,.M 0x7c0f2b862,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 2 [0,404,405,155,406,407,119,9,21,408,159,409,13,161,28,410,411,11,123,14,102,125,10,164,15,16,17,104,2,18,126,165,412,413,414] [.M 0x7cb041062,.M 0x7cb041062,.M 0x7cd041062,.M 0x7c102b862,.M 0x7c102b862,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 2 [415,366,408,367,126,368,28] [],.A 2 [415,374,369,375,416,101,53,141,417] [],.A 2 [418,374,408,18,123,28,17,104,126,165] [.M 0x7cb141062,.M 0x7cd141062,.M 0x7cb110c80]],.A 3 [6,419,420,421,422,348,423,400,424,425,33,333,5,426,427,137,86,143,18,428,429,430,36,253,144,31,150,431,82,44,45,47,49,42,98,432,52,53,55,337,433,434,435,436,437] [.M 0x7d0680c41,.M 0x7d2680c41,.A 3 [438,439,420,33,32,84,440,441,430,442,5,443,36,362,253,144,45,42,98,348,444,445,434,435,446,447,44,47,49,150,53,55,431,448,449] [.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7d4d2c462,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d51189a0,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d51189a0,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d51189a0],.A 3 [438,450,451,452,440,453,420,454,455,12,429,348,47,49,51,42,98,150,434,435,441,44,45,333,5,53,55,431] [.M 0x7d1118820,.M 0x7d3118820,.M 0x7d51189a0,.M 0x7d71189a0,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d51189a0],.M 0x7d0580c41,.M 0x7d2580c41,.M 0x7d4d2c062,.M 0x7d6d2c062,.A 3 [456,303,457,340,252,420,458,33,304,12,426,333,459,253,47,49,42,98,150,36,44,137,144,45,51,5,53,308,55] [.M 0x7d0588c41,.M 0x7d2588c41,.M 0x7d4d2c462,.M 0x7d6d2c462,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d1118820,.M 0x7d3118820,.M 0x7d3118820,.M 0x7d51189a0],.M 0x7d1018820,.M 0x7d3018820,.M 0x7d50189a0,.M 0x7d70189a0,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d50189a0,.M 0x7d70189a0,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d3018820,.M 0x7d50189a0],.A 2 [0,404,405,155,406,407,119,9,21,408,159,409,13,161,28,410,411,11,123,14,102,125,10,164,15,16,17,104,2,18,126,165,412,413,414] [.M 0x7cb041062,.M 0x7cb041062,.M 0x7cd041062,.M 0x7c102b862,.M 0x7c102b862,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 2 [460,394,408,18,123,28,17,104,126,165] [.M 0x7cb141062,.M 0x7cd141062,.M 0x7cb110c80],.A 2 [460,396,390,389,461,101,55,141,462] [],.A 2 [463,464,465,466,308,390,28] []]],.M 0x7d2570c41,.M 0x7d6d2b862,.A 3 [6,398,143,144,399,146,400,46,5,149,50,42,150,32,43,401,44,402,47,51,12,403,37] [.M 0x7d2578c41,.A 3 [249,467,468,144,46,333,5,250,426,469,50,42,98,150,84,23,44,47,51] [.M 0x7d2580c41,.M 0x7d6d2c062,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d50189a0],.M 0x7d2578c41,.M 0x7d6d2bc62,.A 3 [470,471,472,144,46,5,84,426,23,50,51,150,179,44,22,47] [.M 0x7d2580c41,.M 0x7d6d2c062,.M 0x7d1018820,.M 0x7d3018820,.M 0x7d50189a0],.M 0x7d2f18820,.M 0x7d2f18820,.M 0x7d2f18820,.M 0x7d6f189a0,.M 0x7d0f18820,.M 0x7d2f18820,.M 0x7d4f189a0],.M 0x7d2e18820,.M 0x7d2e18820,.M 0x7d2e18820,.M 0x7d6e189a0,.M 0x7d0e18820,.M 0x7d2e18820,.M 0x7d4e189a0]
set_option maxHeartbeats 16000000 in
private theorem st2 : VD 11 (extend rw0 13 997) 14 sc2 = true := by decide +kernel
private def dom1Cert2 : Cert := .A 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,sc0,sc1,sc2]
set_option maxHeartbeats 16000000 in
private theorem dom1_2_ok : VD 12 rw0 13 dom1Cert2 = true := by
  refine verify_ask_split (surv := [3461,3973,1317,3237,421,1445,3493,1957,3301,1509,997]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 11 (extend rw0 13 3461) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 11 (extend rw0 13 3973) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 11 (extend rw0 13 1317) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 11 (extend rw0 13 3237) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 11 (extend rw0 13 421) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 11 (extend rw0 13 1445) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 11 (extend rw0 13 3493) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 11 (extend rw0 13 1957) 14 (.M 0x7ccd10c80) = true),st0,st1,st2⟩
private def dom1Cert3 : Cert := .M 0x7ce458820
private theorem dom1_3_ok : VD 12 (seedRowsDom8 (dom1SurvSeeds.getD 3 [])) 13 dom1Cert3 = true := by decide +kernel
private def dom1Cert4 : Cert := .M 0x7cc419c20
private theorem dom1_4_ok : VD 12 (seedRowsDom8 (dom1SurvSeeds.getD 4 [])) 13 dom1Cert4 = true := by decide +kernel
private def dom1Cert5 : Cert := .M 0x7ca419c20
private theorem dom1_5_ok : VD 12 (seedRowsDom8 (dom1SurvSeeds.getD 5 [])) 13 dom1Cert5 = true := by decide +kernel

private lemma extendSeqDom_eq_seedRowsDom8 {s : List ℕ} (hs : s.length = 8) :
    ∀ i < 13, extendSeqDom baseRows 5 s i = seedRowsDom8 s i := by
  rcases s with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hs
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem solve_target : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro V _ _ G _ hdeg ht htf hdom v w hv hw ha hwind hwout hwn0
  let obs (u : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5
  have hobs_dom1 : ∀ a : Fin 8, obs (w a) ∈ dom1Masks := by
    intro a
    have hvm := valid_c5_mask htf v ha (w a)
    have hnz : obs (w a) ≠ 0 := by
      obtain ⟨i, hwi⟩ := hdom v hv ha (w a)
      intro hz
      have hb := (observe_bit (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) (w a) 5 i.val).mpr
        ⟨i.isLt, by simpa [Fin.ext_iff, Nat.mod_eq_of_lt i.isLt] using hwi⟩
      dsimp only [obs] at hz; rw [hz] at hb; simp at hb
    have hb0 : (obs (w a)).testBit 0 = false := by
      rw [Bool.eq_false_iff]; intro hb
      obtain ⟨_, hadj⟩ := (observe_bit (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (w a) 5 0).mp hb
      exact hwn0 a hadj
    have hdec : ∀ m ∈ validMasks, m ≠ 0 → m.testBit 0 = false → m ∈ dom1Masks := by decide +kernel
    exact hdec (obs (w a)) hvm hnz hb0
  let W := (List.finRange 8).map w
  have hW_nd : W.Nodup := (List.nodup_finRange 8).map hw
  have hW_len : W.length = 8 := by simp [W]
  let W' := sortByKey obs W
  have hpermW : W'.Perm W := perm_sortByKey obs W
  have hW'_nd : W'.Nodup := hpermW.nodup_iff.mpr hW_nd
  have hW'_len : W'.length = 8 := by rw [hpermW.length_eq, hW_len]
  set s := sortList (W.map obs)
  have hW'_map : W'.map obs = s := map_sortByKey obs W
  have hs_len : s.length = 8 := by rw [← hW'_map, List.length_map, hW'_len]
  have hs_sorted : s.Pairwise (· ≤ ·) := sorted_sortList _
  have hs_mem : ∀ m ∈ s, m ∈ dom1Masks := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (mem_sortList.mp hm)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    exact hobs_dom1 a
  let f : ℕ → V := fun i => if h : i < 5 then v ⟨i, h⟩ else W'.getD (i - 5) (v 0)
  have hf_lt5 (i : ℕ) (hi : i < 5) : f i = v ⟨i, hi⟩ := dif_pos hi
  have hf_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi13 : i < 13) : f i = W'[i - 5]'(by omega) := by
    simp [f, show ¬ i < 5 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 5 < W'.length by omega)]
  have hW'_inW : ∀ u ∈ W', ∃ a : Fin 8, w a = u := fun u hu => by
    obtain ⟨a, _, ha'⟩ := List.mem_map.mp (hpermW.subset hu); exact ⟨a, ha'⟩
  have hs_get (j : ℕ) (hj : j < 8) : s.getD j 0 = obs (W'[j]'(by omega)) := by
    rw [← hW'_map]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < W'.length by omega)]
  have hrow_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi13 : i < 13) : seedRowsDom8 s i = s.getD (i - 5) 0 := by
    have : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hl : Labelled G (seedRowsDom8 s) 13 f := by
    constructor
    · intro i hi j hj hij
      by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
      · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij; exact congrArg Fin.val (hv hij)
      · rw [hf_lt5 i hi5, hf_ge5 j (by omega) hj] at hij
        obtain ⟨a, ha'⟩ := hW'_inW _ (List.getElem_mem _)
        exact (hwout a _ (ha'.trans hij.symm)).elim
      · rw [hf_ge5 i (by omega) hi, hf_lt5 j hj5] at hij
        obtain ⟨a, ha'⟩ := hW'_inW _ (List.getElem_mem _)
        exact (hwout a _ (ha'.trans hij)).elim
      · rw [hf_ge5 i (by omega) hi, hf_ge5 j (by omega) hj] at hij
        have heq := (List.Nodup.getElem_inj_iff hW'_nd).mp hij; omega
    · intro i hi j hj
      by_cases hij : i = j
      · subst hij; simp [edge_self]
      wlog hlt : i < j generalizing i j
      · rw [edge_symm, adj_comm]; exact this j hj i hi (Ne.symm hij) (by omega)
      by_cases hj5 : j < 5
      · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]; exact seedRowsDom8_c5 s ⟨i, by omega⟩ ⟨j, hj5⟩
      · rw [edge_of_lt _ hlt, hf_ge5 j (by omega) hj, hrow_ge5 j (by omega) hj, hs_get (j - 5) (by omega)]
        by_cases hi5 : i < 5
        · rw [hf_lt5 i hi5]
          simp only [obs, observe_bit, hi5, true_and, adj_comm]
          have hm : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨i, hi5⟩ := Fin.ext (Nat.mod_eq_of_lt hi5)
          rw [hm]
        · rw [hf_ge5 i (by omega) hi]
          have hlt32 : obs (W'[j - 5]'(by omega)) < 2 ^ 5 := observe_lt_two_pow _ _ 5
          rw [Nat.testBit_lt_two_pow (hlt32.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp only [Bool.false_eq_true, false_iff]
          intro hadj
          obtain ⟨a, ha'⟩ := hW'_inW _ (List.getElem_mem _)
          obtain ⟨b, hb'⟩ := hW'_inW _ (List.getElem_mem _)
          rw [← ha', ← hb'] at hadj
          exact hwind a b hadj
  have hl_ext : Labelled G (extendSeqDom baseRows 5 s) (5 + 8) f := by
    have heq := extendSeqDom_eq_seedRowsDom8 hs_len
    exact ⟨hl.inj, fun i hi j hj => by simpa [edge, heq i hi, heq j hj] using hl.adj i hi j hj⟩
  have hsurv : s ∈ dom1SurvSeeds := by
    have hd1 : dom1Masks.Pairwise (· ≤ ·) := by decide +kernel
    simpa using verifyInitDom_sound ht 8 baseRows 5 [] dom1Masks s initDom1Cert f
      initDom1_ok hd1 hs_len hs_sorted hs_mem hl_ext
  have hcases : s = dom1SurvSeeds.getD 0 [] ∨ s = dom1SurvSeeds.getD 1 [] ∨
      s = dom1SurvSeeds.getD 2 [] ∨ s = dom1SurvSeeds.getD 3 [] ∨
      s = dom1SurvSeeds.getD 4 [] ∨ s = dom1SurvSeeds.getD 5 [] := by
    simp only [dom1SurvSeeds, List.mem_cons, List.not_mem_nil, or_false] at hsurv ⊢; exact hsurv
  rcases hcases with h | h | h | h | h | h <;> rw [h] at hl
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_0_ok
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_1_ok
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_2_ok
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_3_ok
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_4_ok
  · exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom8_c5 _) hl dom1_5_ok

end

end OMA

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  exact OMA.solve_target
