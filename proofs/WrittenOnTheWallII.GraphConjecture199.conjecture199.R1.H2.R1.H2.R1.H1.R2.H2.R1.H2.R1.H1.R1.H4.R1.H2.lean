import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1

/-!
Conjecture 199 k = 7 dominating pentagons, extremal seed [2,2,8,8,10,10,10] other 23 masks.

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



omit [Fintype V] in
private lemma labelled_big_seed
    (v : Fin 5 → V) (w : Fin 7 → V)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hwind : ∀ a b : Fin 7, ¬ G.Adj (w a) (w b))
    (hwout : ∀ a : Fin 7, ∀ i : Fin 5, w a ≠ v i)
    (hwc : ∀ a : Fin 7, ∀ i : Fin 5, G.Adj (w a) (v i) ↔
      if a.val < 2 then i = 1 else if a.val < 4 then i = 3 else (i = 1 ∨ i = 3)) :
    let f : ℕ → V := fun k => if h : k < 5 then v ⟨k, h⟩ else if h2 : k < 12 then w ⟨k - 5, by omega⟩ else v 0
    Labelled G (seedRowsDom7 [2,2,8,8,10,10,10]) 12 f := by
  intro f
  have hf_lt5 (k : ℕ) (hk : k < 5) : f k = v ⟨k, hk⟩ := dif_pos hk
  have hf_ge5 (k : ℕ) (hk5 : 5 ≤ k) (hk12 : k < 12) : f k = w ⟨k - 5, by omega⟩ := by
    simp [f, show ¬ k < 5 by omega, hk12]
  constructor
  · intro i hi j hj hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · rw [hf_lt5 i hi5, hf_lt5 j hj5] at hij; exact congrArg Fin.val (hv hij)
    · rw [hf_lt5 i hi5, hf_ge5 j (by omega) hj] at hij; exact (hwout _ _ hij.symm).elim
    · rw [hf_ge5 i (by omega) hi, hf_lt5 j hj5] at hij; exact (hwout _ _ hij).elim
    · rw [hf_ge5 i (by omega) hi, hf_ge5 j (by omega) hj] at hij
      have := congrArg Fin.val (hw hij); dsimp at this; omega
  · intro i hi j hj
    by_cases hij : i = j
    · subst hij; simp [edge_self]
    wlog hlt : i < j generalizing i j
    · rw [edge_symm, adj_comm]; exact this j hj i hi (Ne.symm hij) (by omega)
    by_cases hj5 : j < 5
    · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]; exact seedRowsDom7_c5 _ ⟨i, by omega⟩ ⟨j, hj5⟩
    · rw [hf_ge5 j (by omega) hj]
      by_cases hi5 : i < 5
      · rw [hf_lt5 i hi5, adj_comm, hwc]
        have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        have hj_cases : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
        rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;>
          rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Fin.ext_iff] <;> decide
      · rw [hf_ge5 i (by omega) hi]
        have hfalse : edge (seedRowsDom7 [2,2,8,8,10,10,10]) i j = false := by
          have hi_c : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
          have hj_c : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
          rcases hi_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hj_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hfalse]; simp [hwind]

private def fTab_0 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x102510ce84a960) (.L 0x918e78db0)) (.N (.L 0x158d8f21d0d) (.L 0x18051009031d0b))) (.N (.N (.L 0x158d8d21dd0) (.L 0x1331f020dae)) (.L 0x65718e852c40))) (.N (.N (.N (.L 0x1808380241152b) (.L 0x150df021d8e)) (.L 0x1008004822994b)) (.N (.N (.L 0x1006011e229d0b) (.L 0x18092808f1190a)) (.L 0x180b501a2298e8)))) (.N (.N (.N (.N (.L 0x1806280834254b) (.L 0x10692b4c742840)) (.L 0x9046540e8)) (.N (.N (.L 0x100b011a531d2a) (.L 0x18093008d114eb)) (.L 0x150d9021daf))) (.N (.N (.N (.L 0x100a011c229909) (.L 0xb2081b5cf)) (.L 0x180a4808e1190b)) (.N (.N (.L 0x1809101e531d4b) (.L 0x1009134853a14b)) (.L 0x180b50182298e9))))) (.N (.N (.N (.N (.N (.L 0x1806280831254b) (.L 0x18091008f29d0a)) (.L 0x18062808311d0a)) (.N (.N (.L 0x180910090298eb) (.L 0x614ce58daf)) (.L 0x180b401e231d2a))) (.N (.N (.N (.L 0x148d8d74088) (.L 0x10292b8c742960)) (.L 0x182a489c531d00)) (.N (.N (.L 0x24065308e8) (.L 0x158dc43b1f0)) (.L 0x18093008e114e8)))) (.N (.N (.N (.N (.L 0xb1ae38df0) (.L 0x1331ae8106f)) (.L 0x23e02424eb)) (.N (.N (.L 0x18091020531d4b) (.L 0x23a0532448)) (.L 0x10020120531d2b))) (.N (.N (.N (.L 0x180b5008e114e8) (.L 0x614cf50dae)) (.L 0x148d8d7a1d0)) (.N (.N (.L 0x180b401a229d2a) (.L 0x241a64a14b)) (.L 0x918e7c06d))))))
private def fTab_1 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x1007004853254b) (.L 0x100a0118231d09)) (.N (.L 0x918d7c0e8) (.L 0x158c87639f0))) (.N (.N (.L 0x2344531d2a) (.L 0x1002011e53a12b)) (.L 0x100b0344531d09))) (.N (.N (.N (.L 0x150d8d74088) (.L 0x91836b9f0)) (.L 0x236022990b)) (.N (.N (.L 0x180b48090114c8) (.L 0x110dcf21d10)) (.L 0x18093008e1150b)))) (.N (.N (.N (.N (.L 0x1806280833a54b) (.L 0x180b5008c114e9)) (.L 0x1006010623a12b)) (.N (.N (.L 0x100a011e229d09) (.L 0x18081008e31d4b)) (.L 0x180b509a531d09))) (.N (.N (.N (.L 0x150d8d21d10) (.L 0x1033b5cf004a6)) (.L 0x100203ca63a54b)) (.N (.N (.L 0x1808380222a54b) (.L 0x10692bcc742840)) (.L 0x100a0118229909))))) (.N (.N (.N (.N (.N (.L 0x918d73e03) (.L 0x10292b4c742960)) (.L 0x1009011e22990a)) (.N (.N (.L 0x94c980dcf) (.L 0x99436b9f0)) (.L 0x18091008e3214b))) (.N (.N (.N (.L 0x1806280833a12b) (.L 0x1829309e53a960)) (.L 0x1807101e64254b)) (.N (.N (.L 0x10020120531d09) (.L 0x180b4008e298ea)) (.L 0x15b1cf21d10)))) (.N (.N (.N (.N (.L 0x1531ae3c088) (.L 0xb1d058daf)) (.L 0x1009011e2298ea)) (.N (.N (.L 0x12b1af8206e) (.L 0x1002038a63a12a)) (.L 0x240653214b))) (.N (.N (.N (.L 0x180b5008e298e8) (.L 0x102923cc742962)) (.L 0x148d8d7c088)) (.N (.N (.L 0x88a6540e8) (.L 0x94c96be03)) (.L 0x18091008d298ea))))))
private def fTab_2 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x1826288684a960) (.L 0x180b5008c114c8)) (.N (.L 0x918d7c06e) (.L 0x18081008f31d2b))) (.N (.N (.L 0x180b501a2298e9) (.L 0x10662bce84ac40)) (.L 0x1002011c531d0a))) (.N (.N (.N (.L 0x1fcb5250730804) (.L 0x150e043b1cf)) (.L 0x180b481e231d0a)) (.N (.N (.L 0x100a011e53a12b) (.L 0x1331cf8106d)) (.L 0x18093008e2a14b)))) (.N (.N (.N (.N (.L 0x1806280831212a) (.L 0x180b4008e31d2a)) (.L 0x238453a12b)) (.N (.N (.L 0x180b4008d298e9) (.L 0x1009011a23a14b)) (.L 0x808a619d0b))) (.N (.N (.N (.L 0x1002011e531d0a) (.L 0x18091008f3214b)) (.L 0x1002011e53212b)) (.N (.N (.L 0x1806288674254b) (.L 0x100b0118229909)) (.L 0x2304531d09))))) (.N (.N (.N (.N (.N (.L 0x918d70ce8) (.L 0xb1c81b5f0)) (.L 0x180a3008e114e8)) (.N (.N (.L 0x90a61b9f0) (.L 0x18092808f31d0b)) (.L 0x18091008e298eb))) (.N (.N (.N (.L 0x1806280831212b) (.L 0xb0e36b9f0)) (.L 0x182a489c63a160)) (.N (.N (.L 0x240653090b) (.L 0x1026134a742960)) (.L 0x1131cf21d10)))) (.N (.N (.N (.N (.L 0x12b1ae38df0) (.L 0x241a249d0a)) (.L 0x1809401e2298eb)) (.N (.N (.L 0x180910090298e8) (.L 0x714c96c1e3)) (.L 0x18093008f2a14b))) (.N (.N (.N (.L 0x1829309e53a160) (.L 0x94cf38dae)) (.L 0x1002011e531d09)) (.N (.N (.L 0xb1af40dd0) (.L 0x1002012053214b)) (.L 0x150dcf21d90))))))
private def fTab_3 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x20c474254b) (.L 0x150dc43b1f0)) (.L 0x180a309c53a12b)) (.N (.N (.L 0x918d1b9f0) (.L 0x1002011e53214b)) (.L 0x100a011a2298e9))) (.N (.N (.N (.L 0x180838024114ca) (.L 0x614c74c14b)) (.L 0x236023290b)) (.N (.N (.L 0x182a489e531d60) (.L 0x1535cf21d10)) (.L 0x18093008e1150a)))) (.N (.N (.N (.N (.L 0x918d70df0) (.L 0x180b5008c29d09)) (.L 0x180b3808f11909)) (.N (.N (.L 0x1331b038dcf) (.L 0x1331c81b5f0)) (.L 0x180b5008d11509))) (.N (.N (.N (.L 0x100a011c2298e8) (.L 0x12b2041b5cf)) (.L 0x1002011e531d4b)) (.N (.N (.L 0x100a011c23a12b) (.L 0x241a649d0b)) (.L 0x10692b4c852c40))))) (.N (.N (.N (.N (.N (.L 0x234453254b) (.L 0x1002011a53214b)) (.L 0x9045340e8)) (.N (.N (.L 0x182628ce84a960) (.L 0x1009011a229d0a)) (.L 0x100a011a2298e8))) (.N (.N (.N (.L 0x1005010674254b) (.L 0x23c453a14b)) (.L 0x180a4808e118e8)) (.N (.N (.L 0x182a309c542560) (.L 0x2406531d4b)) (.L 0x180b401e229d2a)))) (.N (.N (.N (.N (.L 0x180838024114c9) (.L 0x100a0118531d09)) (.L 0x100a138853a12b)) (.N (.N (.L 0x12b1b038c88) (.L 0x18093008d29d0a)) (.L 0x1829309c542960))) (.N (.N (.N (.L 0x23a023a14b) (.L 0x238453a14b)) (.L 0x180b501a231d09)) (.N (.N (.L 0x18091008f2990b) (.L 0x1829309a53a140)) (.L 0x18091008d2990b))))))
private def fTab_4 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x1808380243254b) (.L 0xb1cf40db0)) (.N (.L 0x1531af3b888) (.L 0x1808101e531d2a))) (.N (.N (.L 0x1531af21d10) (.L 0x12b1d020daf)) (.L 0x180b5008d31d09))) (.N (.N (.N (.L 0x1808380242992b) (.L 0x150de43b1d0)) (.L 0x100903c4531d0a)) (.N (.N (.L 0x1009012022990a) (.L 0x619235b5f0)) (.L 0x18093008e114eb)))) (.N (.N (.N (.N (.L 0x180b401c531d2a) (.L 0x180b4008e114ea)) (.L 0x100510c874254b)) (.N (.N (.L 0x180b4008d118e9) (.L 0x18093008d2a14b)) (.L 0x150d843b5f0))) (.N (.N (.N (.L 0x180b5008e31d09) (.L 0x1002011e63a14b)) (.L 0x180a4808e31d0b)) (.N (.N (.L 0x100203ca63a14b) (.L 0x10662bce84a840)) (.L 0x100a0304531d09))))) (.N (.N (.N (.N (.N (.L 0x1331ae79c64) (.L 0x110d8e235f0)) (.L 0x18062808311d4b)) (.N (.N (.L 0x103439f00958d) (.L 0x94c973c6d)) (.L 0x18091008e2990a))) (.N (.N (.N (.L 0x180a481c2298e8) (.L 0x12b1c41b5f0)) (.L 0x1009011c2298e8)) (.N (.N (.L 0x23c4531d0b) (.L 0x180b401c229d2a)) (.L 0x236023a14b)))) (.N (.N (.N (.N (.L 0x15b1b021d0e) (.L 0x148d8e811af)) (.L 0x91af82ce8)) (.N (.N (.L 0x1331b040dcf) (.L 0x714c96bc70)) (.L 0x180b100902990a))) (.N (.N (.N (.L 0x180b509c531d09) (.L 0x24818e84a962)) (.L 0x100203ca63a12a)) (.N (.N (.L 0x180a3008e2a12b) (.L 0x94cd38df0)) (.L 0x28152d2214b))))))
private def fTab_5 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x1fcb5250728804) (.L 0x150dd021d8f)) (.L 0x10080344531d2a)) (.N (.N (.L 0x1005010623a12b) (.L 0x241e23214b)) (.L 0x158d8f21d10))) (.N (.N (.N (.L 0x918d740e8) (.L 0x608c74c14b)) (.L 0x1009011e231d0a)) (.N (.N (.L 0x180b4008d118ea) (.L 0x158dcf21d90)) (.L 0x18081008f31d4b)))) (.N (.N (.N (.N (.L 0x100b0384531d2a) (.L 0x180b5008c298e9)) (.L 0x180b3808f3212a)) (.N (.N (.L 0x12b1af8106e) (.L 0x714cd10df0)) (.L 0x180b5008d118e8))) (.N (.N (.N (.L 0x150d8d21dd0) (.L 0x103535cf030a6)) (.L 0x180b4008d114c7)) (.N (.N (.L 0x180a3008e29d2b) (.L 0x241a649d0a)) (.L 0x10692b4c742c40))))) (.N (.N (.N (.N (.N (.L 0x1008004453254b) (.L 0x23a023250b)) (.L 0x1331af38dd0)) (.N (.N (.L 0x12b1b040dcf) (.L 0x1829309a542960)) (.L 0x1002011c531d0b))) (.N (.N (.N (.L 0x180b501c531d09) (.L 0xb2071b5cf)) (.L 0x1807101e53212a)) (.N (.N (.L 0x182a489c53a160) (.L 0x808a619d0a)) (.L 0x180b401e2298ea)))) (.N (.N (.N (.N (.L 0x1531ae3bc88) (.L 0x241a249d4b)) (.L 0x12b1ae7a070)) (.N (.N (.L 0x203439e1331b0) (.L 0x180b101c53212a)) (.L 0x1808380241154b))) (.N (.N (.N (.L 0x180b5008e29d09) (.L 0x6679d0952c40)) (.L 0x180a481a2298e8)) (.N (.N (.L 0x18091008f298e8) (.L 0x1002012064254b)) (.L 0x18091008d31d0a))))))
private def fTab_6 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x18262886742960) (.L 0x18091008d298e8)) (.N (.L 0x150d8d7c088) (.L 0x132d8e78db0))) (.N (.N (.L 0x100b0344531d2a) (.L 0x1332071b5cf)) (.L 0x180b5008d11909))) (.N (.N (.N (.L 0x918d7406f) (.L 0x150e04431cf)) (.L 0x180b481e229d0a)) (.N (.N (.L 0x180a3008f2a12b) (.L 0x18093008d114e8)) (.L 0x1009011c23a14b)))) (.N (.N (.N (.N (.L 0x1fcb4a0e628804) (.L 0x180b5008c114c7)) (.L 0x18093808f114c8)) (.N (.N (.L 0x180b4008d29d2a) (.L 0x18093008d29d0b)) (.L 0x180b5008d114e8))) (.N (.N (.N (.L 0x180b5008e11909) (.L 0x88a61b5d0)) (.L 0x1331ae79070)) (.N (.N (.L 0x180a3008e11509) (.L 0x203235e1331d0)) (.L 0x1029234a742962))))) (.N (.N (.N (.N (.N (.L 0x150d8d7110f) (.L 0x23a053250b)) (.L 0x180a3008e29d0b)) (.N (.N (.L 0x94d038dcf) (.L 0x24814c742962)) (.L 0x18091008e31d0b))) (.N (.N (.N (.L 0x180b501c231d09) (.L 0x234474254b)) (.L 0x100203ca64254b)) (.N (.N (.L 0x180b10090298ea) (.L 0xe679d0a59440)) (.L 0x150d8f21d10)))) (.N (.N (.N (.N (.L 0x180b4008e114c7) (.L 0x241e649d0b)) (.L 0x1806280831214b)) (.N (.N (.L 0x180b10090298e8) (.L 0x71923135f0)) (.L 0x1009011e229d0b))) (.N (.N (.N (.L 0x180b5008e114c8) (.L 0x180b5018229909)) (.L 0x1002011e53a12a)) (.N (.N (.L 0x1331af40dd0) (.L 0x18092808f31d0a)) (.L 0x10292b4c742962))))))
private def fTab_7 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x110d8d710e8) (.L 0x180b401c231d2a)) (.L 0x1809381e23214b)) (.N (.N (.L 0xb1a71b9f0) (.L 0x614c970daf)) (.L 0x180b401e2298e9))) (.N (.N (.N (.L 0x180838024114cb) (.L 0x88c36c1cf)) (.L 0x180b4808f298e8)) (.N (.N (.L 0x182a489e532160) (.L 0x1809309a53a14b)) (.L 0x18093008e29d0a)))) (.N (.N (.N (.N (.L 0x12b1ae38c88) (.L 0x180b4008e29d2a)) (.L 0x180b3808f2990a)) (.N (.N (.L 0x1809100902990a) (.L 0x18092808f118eb)) (.L 0x100b011a229909))) (.N (.N (.N (.L 0x90a64c0e8) (.L 0x94cf40dae)) (.L 0x1331ae7a070)) (.N (.N (.L 0x18062808311d09) (.L 0x241a649d4b)) (.L 0x180b5008c29909))))) (.N (.N (.N (.N (.N (.L 0x18062808311d2a) (.L 0x1829309e742960)) (.L 0x1002012063a12a)) (.N (.N (.L 0x182a309e542560) (.L 0x1808101c531d2a)) (.L 0x100a011a231d09))) (.N (.N (.N (.L 0x102610ce84a960) (.L 0x1002011c531d4b)) (.L 0x180a4808e118eb)) (.N (.N (.L 0x100a011c229d09) (.L 0x180a38090114c8)) (.L 0x23e023250b)))) (.N (.N (.N (.N (.L 0x1808380241192a) (.L 0x241e64a14b)) (.L 0x1006010623a12a)) (.N (.N (.L 0x158d843a1b0) (.L 0x614cd58df0)) (.L 0x1009011c229d0a))) (.N (.N (.N (.L 0x1131af21d10) (.L 0x180b5008c298e8)) (.L 0x180b501a531d09)) (.N (.N (.L 0x1008004822992a) (.L 0x1002012054254b)) (.L 0x18091008d31d4b))))))
private def fTab_8 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x90453254b) (.L 0x110d8e791b0)) (.N (.L 0x1331af38c88) (.L 0x99233b5f0))) (.N (.N (.L 0x12b1ae7c083) (.L 0x1002011e63a12b)) (.L 0x100a011a229909))) (.N (.N (.N (.L 0x1808380241192b) (.L 0x150df02218e)) (.L 0x150d8d7a1d0)) (.N (.N (.L 0x2406531d2b) (.L 0x23a053244b)) (.L 0x180b501a229d09)))) (.N (.N (.N (.N (.L 0x1808380223254b) (.L 0x234a63a14b)) (.L 0x182a309c53a120)) (.N (.N (.L 0x182a315e742560) (.L 0x1808101c531d2b)) (.L 0x150d90221af))) (.N (.N (.N (.L 0x18262886742560) (.L 0xb20b1b5cf)) (.L 0x180a4808e2990b)) (.N (.N (.L 0x1809101e531d0a) (.L 0x10662bce952c40)) (.L 0x180a48182298e8))))) (.N (.N (.N (.N (.N (.L 0x148d8d7110f) (.L 0x918e1b5f0)) (.L 0x18062808311d0b)) (.N (.N (.L 0x1331a71b9f0) (.L 0x94ce38daf)) (.L 0x18091008e298ea))) (.N (.N (.N (.L 0x1331ae7c083) (.L 0x88a36bdd0)) (.L 0x182a489c531d60)) (.N (.N (.L 0x1808380222992a) (.L 0x180b401c2298ea)) (.L 0x180b1008f3212a)))) (.N (.N (.N (.N (.L 0x1331ae38df0) (.L 0xb1d040daf)) (.L 0x15b1c43a1af)) (.N (.N (.L 0x203239e1331b0) (.L 0x1331cf20db0)) (.L 0x1009011e53a14b))) (.N (.N (.N (.L 0x102913ca742960) (.L 0x614cf58dae)) (.L 0x1002011e63a54b)) (.N (.N (.L 0x180a3008e29d09) (.L 0x808c96a14b)) (.L 0x918e7c0e8))))))
private def fTab_9 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x1fcb524e628804) (.L 0x28152d21d0b)) (.L 0x1809381e22990a)) (.N (.N (.L 0x1029238a63a162) (.L 0x1332081b5cf)) (.L 0x28152e2214b))) (.N (.N (.N (.L 0x92024ace8) (.L 0xb1036b9f0)) (.L 0x23c4531d0a)) (.N (.N (.L 0x102913ca63a160) (.L 0x1135cf21d10)) (.L 0x18093008e29d0b)))) (.N (.N (.N (.N (.L 0x1fcb5250628804) (.L 0x180b5008c118e9)) (.L 0x180b3808f11509)) (.N (.N (.L 0x918d80dcf) (.L 0x94cd40df0)) (.L 0x100a011a531d09))) (.N (.N (.N (.L 0x158d8d21d10) (.L 0x94ca1b5cf)) (.L 0x1808101e531d4b)) (.N (.N (.L 0x180b401a231d2a) (.L 0x10692bcc752c40)) (.L 0x180b5008c31d09))))) (.N (.N (.N (.N (.N (.L 0x238453254b) (.L 0x1331ae20df0)) (.L 0x1809381e22a14b)) (.N (.N (.L 0x94ca80dcf) (.L 0x1029134a742960)) (.L 0x110d8d791d0))) (.N (.N (.N (.L 0x2384531d09) (.L 0x91901b5cf)) (.L 0x1009011c231d0b)) (.N (.N (.L 0x1007004822994b) (.L 0x2406531d0a)) (.L 0x1809309c53a14b)))) (.N (.N (.N (.N (.L 0x100901202298e8) (.L 0x241e649d4b)) (.L 0x1809401e229d4b)) (.N (.N (.L 0x1331b038c88) (.L 0x18093008d1150a)) (.L 0x18093008f1150b))) (.N (.N (.N (.L 0x180b5008e11509) (.L 0x1026138a742960)) (.L 0x180b3808f1190a)) (.N (.N (.L 0x150d8d791d0) (.L 0x1829289e63a140)) (.L 0x18091008d2990a))))))
private def fTab_10 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x1fca4a0e628804) (.L 0x100a01182298e8)) (.N (.L 0x236023a50b) (.L 0x232053254b))) (.N (.N (.L 0x230453254b) (.L 0x180b5008c114e8)) (.L 0x10692b8c852c40))) (.N (.N (.N (.L 0x102a13ca742560) (.L 0x918e7c14b)) (.L 0x180b481e22990a)) (.N (.N (.L 0x180a3008f114e8) (.L 0x1009011a53a14b)) (.L 0x1808101e53a54b)))) (.N (.N (.N (.N (.L 0x1806280833a12a) (.L 0x1008004822992b)) (.L 0x180a10090298e8)) (.N (.N (.L 0x180b4008d298ea) (.L 0x18093008d1150b)) (.L 0x808a61a14b))) (.N (.N (.N (.L 0x10692bcc852c40) (.L 0x12b1e41b5d0)) (.L 0x148d8d791d0)) (.N (.N (.L 0x180b401a2298e9) (.L 0x1331d040daf)) (.L 0x180b5018531d09))))) (.N (.N (.N (.N (.N (.L 0x1fcb5250731404) (.L 0x148d8e235f0)) (.L 0x180a3008e114eb)) (.N (.N (.L 0x12b1a71b9f0) (.L 0x18092808f3214b)) (.L 0x18091008e2990b))) (.N (.N (.N (.L 0x1808380222992b) (.L 0xb1436b9f0)) (.L 0x180b101e53212a)) (.N (.N (.L 0x180a4808f114c8) (.L 0x234453a14b)) (.L 0x158d8f21db0)))) (.N (.N (.N (.N (.L 0x100b011c2298ea) (.L 0x180a380901192b)) (.L 0x1809401e231d4b)) (.N (.N (.L 0x1007004822992b) (.L 0x9923435f0)) (.L 0x1002012053212a))) (.N (.N (.N (.L 0x100a011c531d09) (.L 0x180b50182298e8)) (.L 0x180b1008f2990a)) (.N (.N (.L 0x12b1ae79070) (.L 0x1809289e63a14b)) (.L 0x100a01182298e9))))))
private def fTab_11 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x20321d012b1ae) (.L 0x180b401c2298e9)) (.L 0x1809381e22990b)) (.N (.N (.L 0x12b1b020dcf) (.L 0x94ce40daf)) (.L 0x10292b8c742962))) (.N (.N (.N (.L 0x1826288674a960) (.L 0x88a36c1cf)) (.L 0x1009011e531d0a)) (.N (.N (.L 0x1009011e2298e8) (.L 0x15b5cf21d10)) (.L 0x180b101e63a12a)))) (.N (.N (.N (.N (.L 0x12b1ae8106f) (.L 0x180b4008e118ea)) (.L 0x180b3808f29909)) (.N (.N (.L 0x24065308e9) (.L 0x94c96c06f)) (.L 0x180b5008d29d09))) (.N (.N (.N (.L 0x18061009029d0a) (.L 0x88a61b5cf)) (.L 0x2384531d0b)) (.N (.N (.L 0x1809101e63a14b) (.L 0x808c969d0b)) (.L 0x180b5008c11909))))) (.N (.N (.N (.N (.N (.L 0x1331ae38c88) (.L 0x240453a14b)) (.L 0x9045540e8)) (.N (.N (.L 0x180b4008d114e9) (.L 0x100b01182298e9)) (.L 0x18091008e298e8))) (.N (.N (.N (.L 0x102923ca742962) (.L 0xb20a1b5cf)) (.L 0x180a4808e298e8)) (.N (.N (.L 0x182a315c742560) (.L 0x808a619d4b)) (.L 0x23e022990b)))) (.N (.N (.N (.N (.L 0x1808380241152a) (.L 0x1008011c231d2a)) (.L 0x20343a000b1af)) (.N (.N (.L 0x1531b03bc88) (.L 0x1002011c531d09)) (.L 0x1829309c53a160))) (.N (.N (.N (.L 0x110d8d21d10) (.L 0xe679d0959440)) (.L 0x2344531d09)) (.N (.N (.L 0x1331af8106e) (.L 0x1002012053a12b)) (.L 0x18091008d31d0b))))))
private def fTab_12 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x1005010623a12a) (.L 0x1002011a531d0b)) (.N (.L 0x12b1af38c88) (.L 0x18081008f298eb))) (.N (.N (.L 0x15b1af21d10) (.L 0x6579d0952c40)) (.L 0x10692b8c742c40))) (.N (.N (.N (.L 0x1808380242a54b) (.L 0xb1cf58db0)) (.L 0x180b481e2298e8)) (.N (.N (.L 0x100a011e229d0b) (.L 0x1331cf40db0)) (.L 0x1808101e531d2b)))) (.N (.N (.N (.N (.L 0x158d8d21d0e) (.L 0x10692b4c752c40)) (.L 0x10020120531d0b)) (.N (.N (.L 0x1008004853254b) (.L 0x1808101c53a54b)) (.L 0x100b011a2298e8))) (.N (.N (.N (.L 0x10692bcc742c40) (.L 0x18091008f31d0b)) (.L 0x1002011e53212a)) (.N (.N (.L 0x1808380253254b) (.L 0x18061008f2a12b)) (.L 0x180b5018231d09))))) (.N (.N (.N (.N (.N (.L 0x158d8d710ef) (.L 0xb1cb1b5f0)) (.L 0x1006010674254b)) (.N (.N (.L 0x88a61b9f0) (.L 0x18092808f1190b)) (.L 0x18091008e31d0a))) (.N (.N (.N (.L 0x100a0384531d09) (.L 0x88a61b5f0)) (.L 0x182a489c532160)) (.N (.N (.L 0x1002012053212b) (.L 0x10e933ce851440)) (.L 0x110d8f21d10)))) (.N (.N (.N (.N (.L 0x90a6540e8) (.L 0x241e649d0a)) (.L 0x100903c4531d4b)) (.N (.N (.L 0x10020120531d0a) (.L 0x714c96be03)) (.L 0x18093008f114e8))) (.N (.N (.N (.L 0x1829309e542960) (.L 0x24814e84a962)) (.L 0x180b101e531d0a)) (.N (.N (.L 0x918d78dd0) (.L 0x1002012063a12b)) (.L 0x158dcf21d10))))))
private def fTab_13 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x1007004453254b) (.L 0x150dd02218f)) (.L 0x100903c453214b)) (.N (.N (.L 0x102923ca63a162) (.L 0x1329901b5cf)) (.L 0x150d8f21db0))) (.N (.N (.N (.L 0x14b1ae3bc88) (.L 0x88a36b9f0)) (.L 0x180b4808f1190a)) (.N (.N (.L 0x182a489e531d00) (.L 0x150dcf21d10)) (.L 0x1002011e531d2b)))) (.N (.N (.N (.N (.L 0x15b1af21d0e) (.L 0x180b5008c11509)) (.L 0x182a309c53a160)) (.N (.N (.L 0xb1b038dcf) (.L 0x714c96c06f)) (.L 0x180b5008d298e8))) (.N (.N (.N (.L 0x1005010623a14b) (.L 0x90a61b5cf)) (.L 0x1002011e531d2a)) (.N (.N (.L 0x1809101e53a14b) (.L 0x808c969d0a)) (.L 0x1002011a531d0a))))) (.N (.N (.N (.N (.N (.L 0x180b501c2298e9) (.L 0x12b1ae20df0)) (.L 0xb1af38dd0)) (.N (.N (.L 0x182a489e53a160) (.L 0x1829309a53a160)) (.L 0x180b5008d114c8))) (.N (.N (.N (.L 0x1806280833a14b) (.L 0x1331d020daf)) (.L 0x180a4808e114c8)) (.N (.N (.L 0x102a138a742560) (.L 0x180a38090114cb)) (.L 0x18093008e29d4b)))) (.N (.N (.N (.N (.L 0x1808384453254b) (.L 0x180a3809011909)) (.L 0x1009011e531d4b)) (.N (.N (.L 0x2406531d09) (.L 0x180b101c63a12a)) (.L 0x1029138a742960))) (.N (.N (.N (.L 0x1009011e229d0a) (.L 0xe67a12a59440)) (.L 0x100a0344531d09)) (.N (.N (.L 0x18091008f2990a) (.L 0x94c96c1e3)) (.L 0x18091008d298eb))))))
private def fTab_14 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x1808380242994b) (.L 0x148d8e791b0)) (.N (.L 0x15b1cf21d0d) (.L 0x158de43b1d0))) (.N (.N (.L 0x180b401a531d2a) (.L 0x2406531d0b)) (.L 0x180b5008d29909))) (.N (.N (.N (.L 0x23a023a50b) (.L 0x24714c742962)) (.L 0x180b4808f114c8)) (.N (.N (.L 0x180a3008f11509) (.L 0x232023a14b)) (.L 0x180b501a229909)))) (.N (.N (.N (.N (.L 0x1808380222994b) (.L 0x180b5008c118e8)) (.L 0x158d843a1af)) (.N (.N (.L 0x180b4008d31d2a) (.L 0x1002011c531d2a)) (.L 0x238474254b))) (.N (.N (.N (.L 0x180b5008e29909) (.L 0x24794c742962)) (.L 0x1002011e54254b)) (.N (.N (.L 0x1809101e531d0b) (.L 0x132d8e80daf)) (.L 0x65698e852c40))))) (.N (.N (.N (.N (.N (.L 0x1fcb520e628804) (.L 0x1009011a531d0a)) (.L 0x100a011c53a12b)) (.N (.N (.L 0x94d040dcf) (.L 0x20dcf824a6)) (.L 0x18091008e31d4b))) (.N (.N (.N (.L 0x1007004822992a) (.L 0x238a63a14b)) (.L 0x180a489c531d0b)) (.N (.N (.L 0x10020120531d4b) (.L 0x1829315a742960)) (.L 0x1531cf21d10)))) (.N (.N (.N (.N (.L 0x14b1ae3c088) (.L 0x241a249d0b)) (.L 0x180a3008e1150b)) (.N (.N (.L 0x1809100902990b) (.L 0x94c96bc70)) (.L 0x1009011e22a14b))) (.N (.N (.N (.L 0x180b5008e118e8) (.L 0x180b5018229d09)) (.L 0x14b1af3b888)) (.N (.N (.L 0x1002011e531d0b) (.L 0x18092808f31d4b)) (.L 0x1002011a63a14b))))))
private def fTab_15 : FTree := (.N (.N (.N (.N (.N (.N (.L 0x158d8d710e8) (.L 0x24694c742962)) (.L 0x180b401a2298ea)) (.N (.N (.L 0x100b011a2298ea) (.L 0x614ce50daf)) (.L 0x1002011c63a14b))) (.N (.N (.N (.L 0x1808380241194b) (.L 0x1009011c531d0a)) (.L 0x1029138a63a160)) (.N (.N (.L 0x182a489e63a160) (.L 0x18093008d29d4b)) (.L 0x1009011c53a14b)))) (.N (.N (.N (.N (.L 0x1131ae3c088) (.L 0x918e80daf)) (.L 0x180b3808f2a12a)) (.N (.N (.L 0xb1b040dcf) (.L 0x20daf824a6)) (.L 0x18081020531d2a))) (.N (.N (.N (.L 0x10090120229d0b) (.L 0x614c978dae)) (.L 0x23e064a848)) (.N (.N (.L 0x18062808311d2b) (.L 0x808c969d4b)) (.L 0x100b0304531d09))))) (.N (.N (.N (.N (.N (.L 0x180b401c22992a) (.L 0x180b5098531d09)) (.L 0x100a011c229d0b)) (.N (.N (.L 0x18262886742540) (.L 0x1002038a63a54b)) (.L 0x28152e21d0b))) (.N (.N (.N (.L 0x65798e852c40) (.L 0x1002011c53214b)) (.L 0x180a4808e298eb)) (.N (.N (.L 0x1809101e53214b) (.L 0x1008011c2298ea)) (.L 0x158d843b5f0)))) (.N (.N (.N (.N (.L 0x1808380242992a) (.L 0x241a24a14b)) (.L 0x1331af8206e)) (.N (.N (.L 0x1c0b49c04808a8) (.L 0x132d8e1b5f0)) (.L 0x180b101e531d2a))) (.N (.N (.N (.L 0x920252ce8) (.L 0x1002011e63a12a)) (.L 0x1029238a742962)) (.N (.N (.L 0x1007004823254b) (.L 0x1002012063a14b)) (.L 0x18091008d3214b))))))
private def fTab : FTree := (.N (.N (.N (.N fTab_0 fTab_1) (.N fTab_2 fTab_3)) (.N (.N fTab_4 fTab_5) (.N fTab_6 fTab_7))) (.N (.N (.N fTab_8 fTab_9) (.N fTab_10 fTab_11)) (.N (.N fTab_12 fTab_13) (.N fTab_14 fTab_15))))

private abbrev VD := verify fTab true []
private def bigRootU : ℕ := 0
private def bigRootForests : List ℕ := [0,1,2,3,4,5,6,7,8,9,10]
private def bigOtherMasks : List ℕ := [5,517,1541,3589,645,1669,3717,1925,3973,549,1573,3621,165,677,1701,3749,933,1957,1637,3685,741,485,997]
private def bigBc0 : Cert := .M 0x7cac10c80
private theorem bigBt0 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 5) 13 bigBc0 = true := by decide +kernel
private def bigBc1 : Cert := .M 0x7cac10c80
private theorem bigBt1 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 517) 13 bigBc1 = true := by decide +kernel
private def bigBc2 : Cert := .M 0x7cac10c80
private theorem bigBt2 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 1541) 13 bigBc2 = true := by decide +kernel
private def bigBc3 : Cert := .M 0x7cac10c80
private theorem bigBt3 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 3589) 13 bigBc3 = true := by decide +kernel
private def bigBc4 : Cert := .M 0x7cac10c80
private theorem bigBt4 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 645) 13 bigBc4 = true := by decide +kernel
private def bigBc5 : Cert := .M 0x7cac10c80
private theorem bigBt5 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 1669) 13 bigBc5 = true := by decide +kernel
private def bigBc6 : Cert := .M 0x7cac10c80
private theorem bigBt6 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 3717) 13 bigBc6 = true := by decide +kernel
private def bigBc7 : Cert := .M 0x7cac10c80
private theorem bigBt7 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 1925) 13 bigBc7 = true := by decide +kernel
private def bigBc8 : Cert := .M 0x7cac10c80
private theorem bigBt8 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 3973) 13 bigBc8 = true := by decide +kernel
private def bigBc9 : Cert := .M 0x7ccc10c80
private theorem bigBt9 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 549) 13 bigBc9 = true := by decide +kernel
private def bigBc10 : Cert := .M 0x7ccc10c80
private theorem bigBt10 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 1573) 13 bigBc10 = true := by decide +kernel
private def bigBc11 : Cert := .M 0x7ccc10c80
private theorem bigBt11 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 3621) 13 bigBc11 = true := by decide +kernel
private def bigBc12 : Cert := .M 0x7ccc10c80
private theorem bigBt12 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 165) 13 bigBc12 = true := by decide +kernel
private def bigBc13 : Cert := .M 0x7ccc10c80
private theorem bigBt13 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 677) 13 bigBc13 = true := by decide +kernel
private def bigBc14 : Cert := .M 0x7ccc10c80
private theorem bigBt14 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 1701) 13 bigBc14 = true := by decide +kernel
private def bigBc15 : Cert := .M 0x7ccc10c80
private theorem bigBt15 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 3749) 13 bigBc15 = true := by decide +kernel
private def bigBc16 : Cert := .M 0x7ccc10c80
private theorem bigBt16 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 933) 13 bigBc16 = true := by decide +kernel
private def bigBc17 : Cert := .M 0x7ccc10c80
private theorem bigBt17 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 1957) 13 bigBc17 = true := by decide +kernel
private def bigBc18 : Cert := .A 12 [1,11,12] [.M 0x7ce46ac20]
private theorem bigBt18 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 1637) 13 bigBc18 = true := by decide +kernel
private def rw0 : Rows := extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 3685
private def sc0 : Cert := .A 13 [1,11,12] [.M 0x7ce472c20]
private theorem st0 : VD 10 (extend rw0 13 1637) 14 sc0 = true := by decide +kernel
private def sc1 : Cert := .A 0 [0,1,2,3,4,5,6,7,8,9,10] [.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.A 14 [1,11,12,13] [],.A 0 [14,15,2,12,13,5,7,16,10] [.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 0 [17,18,19,20,21] [],.A 0 [22,18,20,19,23] [.A 4 [24,25,12,20,11] []]],.A 14 [1,26,12,27] [.M 0x7ce47a820],.A 4 [28,29,26,30,11,31,32,12,33,34,35,36,5,37,38,39,9,40,41,10,42] [.M 0x7d0479420,.A 15 [1,43,12] [],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [1,43,12] [],.M 0x7d6e13c80,.A 4 [28,29,26,30,11,31,32,12,33,34,35,36,5,37,38,39,9,40,41,10,42] [.M 0x7d0481420,.A 2 [44,45,46,47,48] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 10 [44,49,50,48,46,29,51] [],.M 0x7d6e14080,.A 11 [44,48,52,53,54,35] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 9 [44,45,46,55,48] [],.M 0x7d6e14080,.A 10 [44,45,46,56,48] [],.M 0x7d6e14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6e14080,.A 9 [44,45,46,57,48] [],.M 0x7d6e14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [1,43,12] [],.M 0x7d6e13c80,.A 0 [35,29,58,46,59,60,61,62,63,5,64,65,66,38,7,23,1,16,9,41,67,10,2,68,69] [.M 0x7cb038c80,.M 0x7cd038c80,.A 0 [70,71] [],.A 0 [70,72,12] [],.M 0x7d502bc80,.A 0 [70,73] [],.A 0 [70,35,43] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [70,74] [],.A 0 [70,72,12] [],.M 0x7d5013c80,.M 0x7d5013c80,.A 0 [70,35,43] [],.M 0x7d5013c80],.M 0x7d6e13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d6e13c80,.A 0 [29,43,75,76,58,2,77,12,62,63,5,78,38,79,7,9,41,0,10,21] [.M 0x7cb038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 0 [70,74] [],.A 0 [70,80,1] [],.M 0x7d302bc80,.M 0x7d502bc80,.M 0x7d502bc80,.A 0 [70,81,35] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013c80,.M 0x7d3013c80,.M 0x7d5013c80],.M 0x7d6e13c80],.A 14 [12,1,82] [.M 0x7ce47a420],.A 4 [11,12,83,84,85,86,87,88,33,89,90,5,39,23,91,9,32,10,92] [.M 0x7d0479420,.A 15 [1,12,93,94] [.M 0x7c7079420],.M 0x7d0479420,.M 0x7d6e2bc80,.A 0 [0,95,1,96,65,97,98,99,3,66,4,100,101,60,5,6,23,9,10,2,102,103] [.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302bc80,.A 0 [70,74] [],.A 0 [70,74] [],.M 0x7d302bc80,.M 0x7d302bc80,.A 0 [70,81,104] [],.A 0 [70,81,105] [],.M 0x7d302bc80,.M 0x7d302bc80,.A 0 [70,81,106] []],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [1,107,12,0] [.M 0x7cb048c80],.M 0x7d6e13c80,.A 4 [11,12,83,84,85,86,87,88,33,89,90,5,39,23,91,9,32,10,92] [.M 0x7d0481420,.A 10 [44,48,45,108,109] [],.M 0x7d0481420,.M 0x7d6e2c080,.A 10 [44,48,45,108] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 9 [44,48,52,110,107] [],.M 0x7d6e14080,.A 10 [44,48,52,108] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6e14080,.A 9 [44,48,45,111,112] [],.M 0x7d4e14080,.M 0x7d6e14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4e14080,.M 0x7d6e14080,.M 0x7d4e14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d6e13c80,.A 0 [94,113,1,59,114,97,12,0,115,96,4,116,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,117,118,119,120,121,102,103,122,98,123] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 0 [70,124] [],.M 0x7d302bc80,.A 0 [70,125,126] [],.A 0 [70,125,126] [],.M 0x7d302bc80,.M 0x7d302bc80,.A 0 [70,127] [],.A 0 [70,128,129] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013c80,.A 0 [70,74] [],.A 0 [70,74] [],.M 0x7d3013c80,.M 0x7d3013c80,.A 0 [70,104,130] [],.A 0 [70,105,131] [],.M 0x7d3013c80,.M 0x7d3013c80,.A 0 [70,106,129] []],.M 0x7d4e13c80,.M 0x7d6e13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4e13c80,.M 0x7d6e13c80,.M 0x7d4e13c80]]
set_option maxHeartbeats 16000000 in
private theorem st1 : VD 10 (extend rw0 13 3685) 14 sc1 = true := by decide +kernel
private def sc2 : Cert := .A 13 [1,26,12,132] [.M 0x7ce472820]
private theorem st2 : VD 10 (extend rw0 13 741) 14 sc2 = true := by decide +kernel
private def rw1 : Rows := extend rw0 13 1765
private def sc4 : Cert := .A 14 [1,137,12] [.M 0x7c6f71420]
private theorem st4 : VD 9 (extend rw1 14 2544) 15 sc4 = true := by decide +kernel
private def sc5 : Cert := .A 14 [1,138,12,0] [.M 0x7caf50c80]
private theorem st5 : VD 9 (extend rw1 14 2964) 15 sc5 = true := by decide +kernel
private def sc6 : Cert := .A 4 [26,133,134,30,11,32,12,33,135,36,5,37,38,39,91,9,40,41,10,92,136] [.M 0x7d0479420,.A 15 [1,12,139] [.M 0x7c7079420],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [12,1,0] [.M 0x7cb050c80],.M 0x7d6d13c80,.A 4 [26,133,134,30,11,32,12,33,135,36,5,37,38,39,91,9,40,41,10,92,136] [.M 0x7d0481420,.A 11 [140,141,142,143,144] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 10 [140,145,146,147,148,142] [],.M 0x7d6d14080,.A 11 [140,142,149,147] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 9 [140,141,150,151,152,142] [],.M 0x7d6d14080,.A 10 [140,141,150,151,153,142] [],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.A 9 [140,141,142,57,154] [],.M 0x7d6d14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [1,12,94,155] [.M 0x7c7079420],.M 0x7d6d13c80,.A 0 [94,69,1,0,59,156,12,157,158,159,160,161,77,162,60,87,61,62,63,5,65,66,38,7,23,8,9,163,41,67,10,2,68,164,165,166,167,168] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd050c80,.M 0x7cd040c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 10 [169,170,171,172,173,174,175] [],.A 16 [12,1,26,176,177] [],.M 0x7d502bc80,.A 10 [169,170,175,178,179,180,181,182] [],.A 9 [169,175,170,180,174,183,178] [.M 0x7e2479420],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 9 [169,171,184,185,186,187] [],.M 0x7d5013c80,.A 10 [169,170,188,189,171] [],.A 10 [169,170,188,189,171] [],.M 0x7d5013c80,.A 9 [169,175,190,170,191,192,193] [],.A 9 [169,175,170,171,172,194,195] [.M 0x7e2479420],.M 0x7d5013c80,.M 0x7d5013c80,.A 10 [169,170,171,190,195,175] [],.M 0x7d5013c80,.A 16 [12,1,26,177,134] [],.A 10 [169,170,184,196,197,198,168] [.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420],.M 0x7d5013c80,.M 0x7d5013c80,.A 10 [169,170,184,190,195,199] [.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420],.M 0x7d5013c80,.M 0x7d5013c80,.A 9 [169,175,170,178,57,194,200] [.M 0x7e2479420],.M 0x7d5013c80],.M 0x7d6d13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d6d13c80,.A 0 [0,201,1,6,59,202,203,159,160,204,3,77,205,206,76,87,62,63,5,38,79,7,8,9,4,163,41,10,2,21,165,167,207] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 2 [169,170,171,184,208,209] [],.M 0x7d502bc80,.A 2 [169,170,175,190,210,171] [],.A 2 [169,170,175,211,171,205,1] [],.M 0x7d502bc80,.A 2 [169,170,184,212,160,213,26,136,214] [],.A 2 [169,170,184,215,213,210,87,26] [.M 0x7e2479420],.M 0x7d302bc80,.M 0x7d502bc80,.M 0x7d502bc80,.A 2 [169,170,175,216,136,213,179] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d5013c80,.A 9 [169,170,188,205,171] [],.A 9 [169,170,188,205,171] [],.M 0x7d3013c80,.M 0x7d5013c80,.M 0x7d5013c80,.A 9 [169,170,171,205,175] [],.M 0x7d3013c80,.M 0x7d5013c80,.M 0x7d5013c80,.A 9 [169,170,184,205,213,217] [.M 0x7e2479420],.M 0x7d3013c80,.M 0x7d3013c80,.M 0x7d5013c80],.M 0x7d6d13c80]
set_option maxHeartbeats 16000000 in
private theorem st6 : VD 9 (extend rw1 14 3988) 15 sc6 = true := by decide +kernel
private def sc7 : Cert := .A 14 [1,12,94,218] [.M 0x7c6f71420]
private theorem st7 : VD 9 (extend rw1 14 2484) 15 sc7 = true := by decide +kernel
private def sc8 : Cert := .A 0 [94,219,1,0,59,156,12,157,220,159,160,221,77,162,60,87,61,62,63,5,65,66,38,7,23,8,9,163,41,67,10,2,68,164,165,166,167,222] [.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7ccf50c80,.M 0x7ccf40c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.A 15 [1,12,223,11] [.M 0x7ce480820],.A 15 [1,12,26,224] [.M 0x7ce480820],.M 0x7d4f2b880,.A 15 [1,12,225,134,136] [.M 0x7ce480820],.A 4 [26,12,226,134,11,227,228,225,1,229,230,231,232,233,234,235,236,100,237,238,36,5,37,239,84,65,38,88,23,9,40,41,32,10,68,136,240,241,242] [.M 0x7d0482820,.M 0x7d0481820,.M 0x7c4f34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f3c080,.A 2 [243,244,245,246,100,247,248,249] [],.M 0x7d6d14080,.A 9 [243,244,245,250,251,252,246] [.M 0x7e2471420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f34080,.M 0x7d6d14080,.M 0x7d2f34080,.M 0x7d6d14080,.A 11 [243,244,245,253,100,143,249,254] [],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f2c080,.M 0x7d6d14080,.M 0x7d2f2c080,.M 0x7d6d14080,.A 5 [243,249,244,246,100,251,255] [.M 0x7e241a420],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.M 0x7d2f2c080,.M 0x7d6d14080,.M 0x7d6d14080],.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 15 [1,26,12,11] [.M 0x7ce482420],.M 0x7d4f13880,.A 15 [1,26,12,11,136,134] [],.A 0 [256,257,258,259,59,60,61,62,63,5,64,65,66,38,7,23,1,16,9,41,67,10,2,68,219] [.M 0x7cb038c80,.M 0x7cd038c80,.A 0 [260,261] [],.A 0 [260,262,12] [],.M 0x7d502b880,.A 0 [260,73] [],.A 0 [260,256,263] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [260,264] [],.A 0 [260,262,12] [],.M 0x7d5013880,.M 0x7d5013880,.A 0 [260,256,263] [],.M 0x7d5013880],.M 0x7d4f13880,.A 15 [1,12,11,143,134,265] [.M 0x7ce482420],.A 4 [11,12,266,267,228,209,136,134,268,269,232,229,270,227,271,236,87,240,265,238,272,36,5,37,273,239,84,65,38,88,274,23,91,9,40,41,32,10,92,68,275,21,233,276,230,241,277,278,234,242,279,280,281] [.M 0x7ce482420,.M 0x7ce482420,.M 0x7d0482820,.A 2 [243,245,282,283,284,244,159] [],.M 0x7ce481820,.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d2f34080,.A 2 [243,253,245,283,244,285,249] [],.M 0x7d6d34080,.A 2 [243,253,245,283,244,286,136,287] [.M 0x7e2471420],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d2f2c080,.A 2 [243,282,249,283,288,244,289] [],.M 0x7d6d2c080,.A 5 [243,282,283,244,92,290] [.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e2d38c80],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d2f2c080,.M 0x7d6d2c080,.M 0x7d2f2c080,.M 0x7d6d2c080,.A 2 [243,253,283,244,216,291,292,293] [.M 0x7e2481820],.M 0x7d6d2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f14080,.A 9 [243,244,245,283,51,276,280] [],.M 0x7d6d14080,.A 9 [243,244,245,283,282,280,287] [.M 0x7e2471420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f14080,.M 0x7d6d14080,.M 0x7d2f14080,.M 0x7d6d14080,.A 9 [243,244,245,253,294,280,249] [],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f14080,.M 0x7d6d14080,.M 0x7d2f14080,.M 0x7d6d14080,.A 5 [243,249,283,282,244,3,107] [.M 0x7e241a820],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.M 0x7d2f14080,.M 0x7d6d14080,.M 0x7d6d14080],.M 0x7d4f13880,.M 0x7d4f13880,.A 0 [295,296,59,157,219,297,159,1,167,298,92,156,60,61,62,63,5,64,65,66,38,7,23,16,9,41,67,10,94,2,68,162,164,165,166,222,299,300,301,302,303] [.M 0x7cb038c80,.M 0x7cd038c80,.A 0 [260,261] [],.A 0 [260,304] [],.M 0x7d502b880,.A 0 [260,73] [],.A 0 [260,295,305] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [260,306] [],.M 0x7d5013880,.A 0 [260,295,305] [],.M 0x7d5013880,.M 0x7d5013880,.A 0 [260,295,305] [],.M 0x7d5013880,.M 0x7d5013880,.M 0x7d5013880,.A 0 [260,295,305] [],.M 0x7d5013880],.M 0x7d4f13880,.A 15 [1,12,26,143,134] [.M 0x7ce482420],.A 4 [26,12,134,307,133,228,209,11,268,308,232,240,309,227,135,236,238,272,36,5,37,273,239,84,65,38,88,310,23,91,9,40,41,32,10,92,68,275,21,136,162,276,230,241,311,278,234,242,279,312,313] [.M 0x7ce482420,.M 0x7d0482820,.M 0x7d0482420,.M 0x7d0482420,.M 0x7d0482420,.A 16 [1,12,94,0,245] [],.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d2f34080,.A 16 [1,12,253,0,219] [],.M 0x7d6d34080,.A 9 [243,314,245,253,315,307] [.M 0x7e2471420,.M 0x7e2471420,.M 0x7e2471420,.M 0x7e2471420],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d2f2c080,.A 16 [1,12,316,94,317] [],.M 0x7d6d2c080,.A 0 [243,317,1,94,318] [],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d2f2c080,.M 0x7d6d2c080,.M 0x7d2f2c080,.M 0x7d6d2c080,.A 5 [243,249,253,319,92,3] [.M 0x7e2481820,.M 0x7e2481820,.M 0x7e2481820,.M 0x7e2481820],.M 0x7d6d2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f14080,.A 16 [1,12,94,0,222,219] [],.M 0x7d6d14080,.A 10 [243,245,314,279,276,242,222] [.M 0x7e2471420,.M 0x7e2471420,.M 0x7e2471420,.M 0x7e2471420,.M 0x7e2471420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f14080,.M 0x7d6d14080,.M 0x7d2f14080,.M 0x7d6d14080,.A 9 [243,314,245,253,249,312,217,320] [.M 0x7e2471420],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f14080,.M 0x7d6d14080,.M 0x7d2f14080,.M 0x7d6d14080,.A 5 [243,249,321,92,272,32,3] [.M 0x7e241a820,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241a820,.M 0x7e241a820],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.M 0x7d2f14080,.M 0x7d6d14080,.M 0x7d6d14080],.M 0x7d4f13880,.M 0x7d4f13880,.A 0 [295,296,59,157,219,159,1,167,92,156,220,60,87,61,62,63,5,65,66,38,7,23,16,9,41,67,10,94,2,68,162,164,165,166,222,299] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 0 [260,261] [],.A 0 [260,262,12] [],.M 0x7d502b880,.A 0 [260,73] [],.A 0 [260,295,305] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [260,262,12] [],.M 0x7d5013880,.A 0 [260,295,305] [],.M 0x7d5013880,.M 0x7d5013880,.A 0 [260,262,12] [],.M 0x7d5013880,.M 0x7d5013880,.M 0x7d5013880,.A 0 [260,295,305] [],.M 0x7d5013880],.M 0x7d4f13880,.M 0x7d4f13880,.A 4 [26,12,134,322,11,228,209,268,323,85,1,240,324,39,135,236,232,136,325,238,36,5,37,273,239,84,38,88,274,310,23,91,9,40,41,32,10,92,33,68,275,21,162,230,241,277,311,278,234,242,279,205,326] [.M 0x7ce482420,.M 0x7d0482820,.M 0x7d0482420,.A 9 [243,244,245,246,205,280,327,328] [],.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d2f34080,.A 2 [243,253,245,244,249,329,87,280] [],.M 0x7d6d34080,.A 9 [243,244,245,253,205,280,327] [.M 0x7e2471420],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d2f2c080,.A 9 [243,244,246,249,280,330,331,332] [],.M 0x7d6d2c080,.A 9 [243,244,246,333,205,334,331] [.M 0x7e2471420,.M 0x7e241ac20,.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e2f40c80],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d2f2c080,.M 0x7d6d2c080,.M 0x7d2f2c080,.M 0x7d6d2c080,.A 9 [243,244,253,249,280,330,331] [.M 0x7e2481820],.M 0x7d6d2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f14080,.A 9 [243,244,245,246,205,280,249] [],.M 0x7d6d14080,.A 9 [243,244,245,246,205,280,327] [.M 0x7e2471420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f14080,.M 0x7d6d14080,.M 0x7d2f14080,.M 0x7d6d14080,.A 9 [243,244,245,253,205,280,249] [],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2f14080,.M 0x7d6d14080,.M 0x7d2f14080,.M 0x7d6d14080,.A 9 [243,244,246,249,280,330,331] [.M 0x7e241a820],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.M 0x7d2f14080,.M 0x7d6d14080,.M 0x7d6d14080],.M 0x7d4f13880]
set_option maxHeartbeats 16000000 in
private theorem st8 : VD 9 (extend rw1 14 2996) 15 sc8 = true := by decide +kernel
private def sc9 : Cert := .A 0 [0,335,1,6,59,202,336,159,160,337,3,77,338,339,76,87,62,63,5,38,79,7,8,9,4,163,41,10,2,21,165,167,340] [.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7ccf48c80,.M 0x7ccf40c80,.M 0x7ccf40c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.A 15 [1,26,12,11] [.M 0x7ce480820],.M 0x7d4f2b880,.A 15 [1,12,11,341,136,134] [.M 0x7ce480820],.A 4 [133,11,266,342,12,228,343,39,233,344,136,134,345,271,346,272,36,5,37,273,38,274,310,91,16,9,40,41,10,21,347,348,349,350,351,352,353,354,355] [.M 0x7d0482420,.M 0x7c4f44080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.A 2 [243,245,244,355,347,87,136] [],.M 0x7d6d14080,.A 2 [243,245,244,356,283,338,1] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [243,357,244,355,36,87,136] [],.M 0x7d6d14080,.A 2 [243,244,358,283,249,355,136,107] [.M 0x7e2471820],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.A 2 [243,357,244,359,283,3,1] [],.M 0x7d6d14080],.M 0x7d4f2b880,.A 15 [1,136,266,12,134] [.M 0x7ce480820],.A 4 [26,133,134,12,360,228,343,39,233,11,345,361,33,272,36,209,5,37,273,38,274,310,91,9,40,41,32,10,21,136,362,347,348,349,350,352,353,354,363] [.M 0x7d0482420,.M 0x7c4f3c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [243,245,314,51,248,249,26] [],.M 0x7d6d14080,.A 2 [243,245,314,364,347,365,87,26] [.M 0x7e2471420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [243,357,366,367,358,26] [],.M 0x7d6d14080,.A 5 [243,249,358,366,92,3] [.M 0x7e2471820,.M 0x7e2471820,.M 0x7e2471820,.M 0x7e2471820],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.A 2 [243,357,368,369,36,12,87,26] [.M 0x7e2471820],.M 0x7d6d14080],.M 0x7d2f2b880,.M 0x7d4f2b880,.M 0x7d4f2b880,.A 4 [133,26,134,370,12,228,343,39,233,371,11,345,33,136,341,272,36,5,37,273,38,274,310,91,9,40,41,32,10,21,362,347,348,350,351,352,353,354,372] [.M 0x7d0482420,.M 0x7c4f3c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [243,245,244,372,100,136,347] [],.M 0x7d6d14080,.A 2 [243,245,244,372,136,347,100] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [243,357,244,355,36,87,136] [],.M 0x7d6d14080,.A 2 [243,244,358,249,100,355,136,373] [.M 0x7e2471820],.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.A 2 [243,357,244,374,36,136,355] [],.M 0x7d6d14080],.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7d4f13880,.A 15 [1,26,12,11,136,134] [],.A 0 [257,263,375,76,258,2,77,12,62,63,5,78,38,79,7,9,41,0,10,21] [.M 0x7cb038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 0 [260,264] [],.A 0 [260,376,1] [],.M 0x7d302b880,.M 0x7d502b880,.M 0x7d502b880,.A 0 [260,81,256] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880,.M 0x7d3013880,.M 0x7d5013880],.M 0x7d2f13880,.M 0x7d4f13880,.M 0x7d4f13880,.A 0 [295,335,76,159,12,202,377,2,6,165,338,336,302,62,63,5,78,38,79,7,16,9,41,0,10,21,167,340,298] [.M 0x7cb038c80,.M 0x7cd040c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7d502b880,.A 0 [260,81,295] [],.M 0x7d502b880,.A 0 [260,81,295] [],.M 0x7d302b880,.M 0x7d502b880,.M 0x7d502b880,.A 0 [260,81,295] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [260,306] [],.M 0x7d3013880,.M 0x7d5013880,.M 0x7d3013880,.M 0x7d5013880,.M 0x7d3013880,.M 0x7d3013880,.M 0x7d5013880],.M 0x7d2f13880,.M 0x7d4f13880,.M 0x7d4f13880,.A 0 [295,335,76,159,12,202,2,6,165,338,336,87,62,63,5,78,38,79,7,16,9,41,0,10,21,167,340] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd040c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7d502b880,.A 0 [260,81,295] [],.M 0x7d502b880,.A 0 [260,376,1] [],.M 0x7d302b880,.M 0x7d502b880,.M 0x7d502b880,.A 0 [260,81,295] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [260,376,1] [],.M 0x7d3013880,.M 0x7d5013880,.M 0x7d3013880,.M 0x7d5013880,.M 0x7d3013880,.M 0x7d3013880,.M 0x7d5013880],.M 0x7d2f13880,.M 0x7d2f13880,.M 0x7d4f13880]
set_option maxHeartbeats 16000000 in
private theorem st9 : VD 9 (extend rw1 14 2548) 15 sc9 = true := by decide +kernel
private def sc3 : Cert := .A 4 [26,133,134,30,11,32,12,33,135,36,5,37,38,39,91,9,40,41,10,92,136] [.M 0x7d0471420,sc4,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,sc5,.M 0x7d6d13880,sc6,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,sc7,.M 0x7d6d13880,sc8,.M 0x7d6d13880,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d6d13880,sc9,.M 0x7d6d13880]
set_option maxHeartbeats 16000000 in
private theorem st3 : VD 10 rw1 14 sc3 = true := by
  refine verify_ask_split (surv := [2224,2544,20,532,2580,1556,3604,788,1812,3860,2196,660,2708,1684,3732,2964,1940,3988,2100,564,2612,1588,3636,308,820,2868,1844,3892,180,2228,692,2740,1716,3764,2484,948,2996,1972,2676,1652,3700,2420,884,2932,1908,2292,756,2804,1780,500,2548,1012]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 9 (extend rw1 14 2224) 15 (.M 0x7d0471420) = true),st4,(by decide +kernel : VD 9 (extend rw1 14 20) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 532) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2580) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 1556) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 3604) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 788) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 1812) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 3860) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2196) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 660) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2708) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 1684) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 3732) 15 (.M 0x7d0470820) = true),st5,(by decide +kernel : VD 9 (extend rw1 14 1940) 15 (.M 0x7d6d13880) = true),st6,(by decide +kernel : VD 9 (extend rw1 14 2100) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 564) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2612) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 1588) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 3636) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 308) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 820) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2868) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 1844) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 3892) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 180) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2228) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 692) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2740) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 1716) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 3764) 15 (.M 0x7d0470820) = true),st7,(by decide +kernel : VD 9 (extend rw1 14 948) 15 (.M 0x7d6d13880) = true),st8,(by decide +kernel : VD 9 (extend rw1 14 1972) 15 (.M 0x7d6d13880) = true),(by decide +kernel : VD 9 (extend rw1 14 2676) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 1652) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 3700) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2420) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 884) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2932) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 1908) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2292) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 756) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 2804) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 1780) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw1 14 500) 15 (.M 0x7d6d13880) = true),st9,(by decide +kernel : VD 9 (extend rw1 14 1012) 15 (.M 0x7d6d13880) = true)⟩
private def sc10 : Cert := .A 13 [12,1,378] [.M 0x7ce472420]
private theorem st10 : VD 10 (extend rw0 13 485) 14 sc10 = true := by decide +kernel
private def rw2 : Rows := extend rw0 13 997
private def sc12 : Cert := .A 14 [1,12,383,94] [.M 0x7c6f71420]
private theorem st12 : VD 9 (extend rw2 14 3504) 15 sc12 = true := by decide +kernel
private def sc13 : Cert := .A 0 [0,384,1,385,65,97,386,387,3,66,4,388,389,60,5,6,23,9,10,2,390,391] [.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7c4f2b880,.M 0x7c4f2b880,.M 0x7c4f2b880,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7d2f2b880,.A 15 [1,12,11,381,392] [],.A 0 [0,384,1,385,65,97,386,387,3,66,4,388,389,60,5,6,23,9,10,2,390,391] [.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502b880,.M 0x7c502b880,.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b880,.A 0 [260,264] [],.A 0 [260,264] [],.M 0x7d302b880,.M 0x7d302b880,.A 0 [260,81,393] [],.A 0 [260,81,394] [],.M 0x7d302b880,.M 0x7d302b880,.A 0 [260,81,395] []],.M 0x7d2f2b880,.M 0x7d2f2b880,.A 15 [1,12,396,26,379] [],.A 4 [133,26,392,12,228,397,398,11,33,381,227,379,380,399,382,400,36,5,37,239,84,38,88,23,91,9,40,41,32,10,401,402,403,404,405,406,407,408] [.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.A 5 [243,409] [],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d4d2c080,.M 0x7d6d2c080,.A 5 [243,409] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [243,245,244,388,410,411,1,110] [],.M 0x7d4d14080,.M 0x7d6d14080,.A 10 [243,245,244,412,385,413] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080,.M 0x7d6d14080,.A 10 [243,244,358,357,385,414,390] [.M 0x7e2471820],.M 0x7d4d14080,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7d4d14080],.M 0x7d2f2b880,.M 0x7d2f2b880,.A 0 [0,384,1,385,65,97,386,387,3,66,4,388,389,60,5,6,23,9,10,2,390,391] [.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502b880,.M 0x7c502b880,.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b880,.A 0 [260,81,415] [],.A 0 [260,81,416] [],.M 0x7d302b880,.M 0x7d302b880,.A 0 [260,81,393] [],.A 0 [260,81,417] [],.M 0x7d302b880,.M 0x7d302b880,.A 0 [260,81,418] []]]
set_option maxHeartbeats 16000000 in
private theorem st13 : VD 9 (extend rw2 14 3568) 15 sc13 = true := by decide +kernel
private def sc14 : Cert := .A 14 [1,107,12,0] [.M 0x7caf48c80]
private theorem st14 : VD 9 (extend rw2 14 3476) 15 sc14 = true := by decide +kernel
private def sc15 : Cert := .A 4 [11,12,379,84,85,380,87,88,33,381,382,5,39,23,91,9,32,10,92] [.M 0x7d0479420,.A 15 [1,12,93,94] [.M 0x7c7079420],.M 0x7d0479420,.M 0x7d6d2bc80,.A 0 [0,1,95,385,65,97,386,99,3,66,4,100,101,60,5,6,23,9,10,2,390,391] [.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302bc80,.A 2 [169,170,171,381,412,419,420] [],.A 10 [169,171,170,412] [],.M 0x7d302bc80,.M 0x7d302bc80,.A 2 [169,170,175,100,385,250,421] [],.A 10 [169,170,175,412,385,250] [],.M 0x7d302bc80,.M 0x7d302bc80,.A 2 [169,170,100,78,385,391,1,250] [.M 0x7e2479420,.M 0x7e2479420]],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [12,1,0] [.M 0x7cb048c80],.M 0x7d6d13c80,.A 4 [11,12,379,84,85,380,87,88,33,381,382,5,39,23,91,9,32,10,92] [.M 0x7d0481420,.A 2 [140,142,141,147,150] [],.M 0x7d0481420,.M 0x7d6d2c080,.A 10 [140,142,141,412] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 9 [140,142,149,110,107] [],.M 0x7d6d14080,.A 10 [140,142,149,412] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.A 9 [140,142,141,111,422] [],.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7d4d14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d6d13c80,.A 0 [94,423,113,59,424,97,1,0,115,385,4,116,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,425,411,426,427,428,390,391,429,386,123] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 2 [169,171,178,208,170,209] [],.M 0x7d302bc80,.A 2 [169,175,170,178,212,419,430,431,411,214] [],.A 2 [169,175,170,178,432,411,381,217,26] [.M 0x7e2479420],.M 0x7d302bc80,.M 0x7d302bc80,.A 16 [12,1,379,177] [],.A 9 [169,170,433,434,78,435,436,437] [.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013c80,.A 9 [169,171,170,435,412,123] [],.A 9 [169,171,170,438,422] [],.M 0x7d3013c80,.M 0x7d3013c80,.A 9 [169,170,175,178,412,439,411,440] [],.A 10 [169,175,170,178,412,385,411] [.M 0x7e2479420],.M 0x7d3013c80,.M 0x7d3013c80,.A 9 [169,170,441,78,412,427,439,442] [.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420,.M 0x7e2479420]],.M 0x7d4d13c80,.M 0x7d6d13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4d13c80,.M 0x7d6d13c80,.M 0x7d4d13c80]
set_option maxHeartbeats 16000000 in
private theorem st15 : VD 9 (extend rw2 14 3988) 15 sc15 = true := by decide +kernel
private def sc16 : Cert := .A 0 [94,443,1,59,424,97,12,0,444,385,4,445,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,425,411,426,427,428,390,391,429,386,446] [.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7ccf48c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.A 15 [1,12,11] [.M 0x7ce480820],.M 0x7d2f2b880,.A 15 [1,12,26,447,381,392] [.M 0x7ce480820],.A 4 [26,12,379,360,85,11,228,448,1,449,450,451,39,380,452,453,33,381,454,5,273,239,84,88,274,310,23,91,9,41,32,10,68,21,455,456,457,363,458] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7c4f3c080,.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4f34080,.M 0x7d6d34080,.M 0x7c4f34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7d4d2c080,.M 0x7d6d2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [243,244,245,246,110,381,357,26] [],.M 0x7d6d14080,.A 2 [243,244,245,246,459,411,381,217,26] [.M 0x7e2471420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.A 2 [243,244,245,253,357,385,1,26] [],.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6d14080,.A 2 [243,244,246,357,459,390,381,255,26] [.M 0x7e241a420],.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7d4d14080],.M 0x7d2f2b880,.M 0x7d2f2b880,.A 15 [1,12,379,381] [.M 0x7ce480820],.A 4 [11,12,392,370,209,228,85,381,379,448,460,341,39,449,457,461,87,232,454,272,36,5,273,84,38,88,310,23,91,9,32,10,33,68,21,390,462,456,452,372] [.M 0x7d0482420,.M 0x7d0482420,.M 0x7c4f3c080,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4f34080,.M 0x7d4d34080,.M 0x7d6d34080,.M 0x7c4f34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d4d2c080,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4d2c080,.M 0x7d6d2c080,.M 0x7c4f2c080,.M 0x7d4d2c080,.M 0x7d4d2c080,.M 0x7d6d2c080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 16 [1,12,94,0,446,443] [],.M 0x7d4d14080,.M 0x7d6d14080,.A 9 [243,245,463,373,78,464,452,355] [.M 0x7e2471420,.M 0x7e2471420,.M 0x7e2471420,.M 0x7e2471420,.M 0x7e2471420,.M 0x7e2471420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080,.M 0x7d6d14080,.A 2 [243,245,253,357,363,60,381,385,370] [],.M 0x7d4d14080,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080,.M 0x7d6d14080,.A 5 [243,357,92,465,238,65,32,355] [.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420],.M 0x7d4d14080,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7d4d14080],.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7d2f13880,.A 15 [1,12,11,381,392] [],.A 0 [94,443,1,59,424,97,12,0,444,385,4,445,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,425,411,426,427,428,390,391,429,386,446] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 0 [260,466] [],.M 0x7d302b880,.A 0 [260,467,468] [],.A 0 [260,467,468] [],.M 0x7d302b880,.M 0x7d302b880,.A 0 [260,127] [],.A 0 [260,469,129] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880,.A 0 [260,264] [],.A 0 [260,264] [],.M 0x7d3013880,.M 0x7d3013880,.A 0 [260,470,471] [],.A 0 [260,394,472] [],.M 0x7d3013880,.M 0x7d3013880,.A 0 [260,395,129] []],.M 0x7d2f13880,.M 0x7d2f13880,.A 15 [1,12,396,26,379] [],.A 4 [26,12,392,398,11,228,39,379,473,1,232,381,448,400,227,455,454,449,474,272,36,5,37,273,239,84,65,38,88,274,310,23,91,9,40,41,32,10,92,68,275,21,380,460,462,450,456,457,475,452,463,476] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7d0482420,.A 10 [243,244,245,246,412,385,411,477] [],.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.A 2 [243,253,245,244,357,381,87,385] [],.M 0x7d4d34080,.M 0x7d6d34080,.A 10 [243,244,245,253,412,385,411] [.M 0x7e2471420],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.A 10 [243,244,246,357,385,414,390,478] [],.M 0x7d4d2c080,.M 0x7d6d2c080,.A 10 [243,244,246,425,381,427,390] [.M 0x7e2471420,.M 0x7e241ac20,.M 0x7e241a420,.M 0x7e241ac20,.M 0x7e2d40c80],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4d2c080,.M 0x7d6d2c080,.A 10 [243,244,253,357,385,414,390] [.M 0x7e2481820],.M 0x7d4d2c080,.M 0x7d4d2c080,.M 0x7d6d2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 10 [243,244,245,246,412,385,357] [],.M 0x7d4d14080,.M 0x7d6d14080,.A 10 [243,244,245,246,412,385,411] [.M 0x7e2471420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080,.M 0x7d6d14080,.A 10 [243,244,245,253,412,385,357] [],.M 0x7d4d14080,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080,.M 0x7d6d14080,.A 10 [243,244,246,357,385,414,390] [.M 0x7e241a420],.M 0x7d4d14080,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7d4d14080],.M 0x7d2f13880,.M 0x7d2f13880,.A 0 [94,443,1,59,424,97,12,0,444,385,4,445,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,425,411,426,427,428,390,391,429,386,446] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 0 [260,466] [],.M 0x7d302b880,.A 0 [260,417,129] [],.A 0 [260,417,129] [],.M 0x7d302b880,.M 0x7d302b880,.A 0 [260,127] [],.A 0 [260,479,129] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880,.A 0 [260,416,129] [],.A 0 [260,416,129] [],.M 0x7d3013880,.M 0x7d3013880,.A 0 [260,418,129] [],.A 0 [260,417,129] [],.M 0x7d3013880,.M 0x7d3013880,.A 0 [260,418,129] []]]
set_option maxHeartbeats 16000000 in
private theorem st16 : VD 9 (extend rw2 14 3508) 15 sc16 = true := by decide +kernel
private def sc11 : Cert := .A 4 [11,12,379,84,85,380,87,88,33,381,382,5,39,23,91,9,32,10,92] [.M 0x7d0471420,sc12,.M 0x7d0471420,.M 0x7d6d2b880,sc13,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,sc14,.M 0x7d6d13880,sc15,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d6d13880,sc16,.M 0x7d4d13880,.M 0x7d6d13880,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d4d13880,.M 0x7d6d13880,.M 0x7d4d13880]
set_option maxHeartbeats 16000000 in
private theorem st11 : VD 10 rw2 14 sc11 = true := by
  refine verify_ask_split (surv := [1200,3504,3312,1520,3568,20,532,1556,1172,660,1684,3732,3476,1940,3988,1076,564,1588,3636,180,1204,3252,692,1716,3764,1460,3508,948,1972,3188,1652,3700,1268,3316,756,1780,500,1524,1012]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 9 (extend rw2 14 1200) 15 (.M 0x7d0471420) = true),st12,(by decide +kernel : VD 9 (extend rw2 14 3312) 15 (.M 0x7d0471420) = true),(by decide +kernel : VD 9 (extend rw2 14 1520) 15 (.M 0x7d6d2b880) = true),st13,(by decide +kernel : VD 9 (extend rw2 14 20) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw2 14 532) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw2 14 1556) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw2 14 1172) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 660) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 1684) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 3732) 15 (.M 0x7d0470820) = true),st14,(by decide +kernel : VD 9 (extend rw2 14 1940) 15 (.M 0x7d6d13880) = true),st15,(by decide +kernel : VD 9 (extend rw2 14 1076) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw2 14 564) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw2 14 1588) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw2 14 3636) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw2 14 180) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 1204) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 3252) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 692) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 1716) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 3764) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 1460) 15 (.M 0x7d6d13880) = true),st16,(by decide +kernel : VD 9 (extend rw2 14 948) 15 (.M 0x7d4d13880) = true),(by decide +kernel : VD 9 (extend rw2 14 1972) 15 (.M 0x7d6d13880) = true),(by decide +kernel : VD 9 (extend rw2 14 3188) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw2 14 1652) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw2 14 3700) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw2 14 1268) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 3316) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 756) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 1780) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw2 14 500) 15 (.M 0x7d4d13880) = true),(by decide +kernel : VD 9 (extend rw2 14 1524) 15 (.M 0x7d6d13880) = true),(by decide +kernel : VD 9 (extend rw2 14 1012) 15 (.M 0x7d4d13880) = true)⟩
private def bigBc19 : Cert := .A 0 [0,1,2,3,4,5,6,7,8,9,10] [.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,sc0,sc1,sc2,sc3,sc10,sc11]
set_option maxHeartbeats 16000000 in
private theorem bigBt19 : VD 11 rw0 13 bigBc19 = true := by
  refine verify_ask_split (surv := [5,517,1541,3589,645,1669,3717,1925,3973,549,1573,3621,165,677,1701,3749,933,1957,1637,3685,741,1765,485,997]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 10 (extend rw0 13 5) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 517) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 1541) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 3589) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 645) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 1669) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 3717) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 1925) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 3973) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 549) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 1573) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 3621) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 165) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 677) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 1701) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 3749) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 933) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw0 13 1957) 14 (.M 0x7ccd10c80) = true),st0,st1,st2,st3,st10,st11⟩
private def bigBc20 : Cert := .A 12 [1,26,12,480] [.M 0x7ce46a820]
private theorem bigBt20 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 741) 13 bigBc20 = true := by decide +kernel
private def bigBc22 : Cert := .A 12 [12,481,1] [.M 0x7ce46a420]
private theorem bigBt22 : VD 11 (extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 485) 13 bigBc22 = true := by decide +kernel
private def rw3 : Rows := extend (seedRowsDom7 [2,2,8,8,10,10,10]) 12 997
private def sc17 : Cert := .A 13 [12,486,1,94] [.M 0x7c6e69420]
private theorem st17 : VD 10 (extend rw3 13 3504) 14 sc17 = true := by decide +kernel
private def sc18 : Cert := .A 0 [0,487,1,488,65,97,489,490,3,66,4,491,492,60,5,6,23,9,10,2,493,494] [.M 0x7cce38c80,.M 0x7cce38c80,.M 0x7c4e2b480,.M 0x7c4e2b480,.M 0x7c4e2b480,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7d2e2b480,.A 14 [1,12,11,484,495] [],.A 0 [0,487,1,488,65,97,489,490,3,66,4,491,492,60,5,6,23,9,10,2,493,494] [.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7c4f2b480,.M 0x7c4f2b480,.M 0x7c4f2b480,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7d2f2b480,.A 15 [1,12,11,484,495] [],.A 0 [0,487,1,488,65,97,489,490,3,66,4,491,492,60,5,6,23,9,10,2,493,494] [.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b480,.A 0 [496,497] [],.A 0 [496,497] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,81,498] [],.A 0 [496,81,499] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,81,500] []],.M 0x7d2f2b480,.M 0x7d2f2b480,.A 15 [1,12,501,26,482] [],.A 4 [25,26,495,12,228,502,398,11,33,484,227,482,483,503,485,400,36,5,37,239,84,38,88,23,91,9,40,41,32,10,504,505,506,507,508,509,510,511] [.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.A 5 [512,513] [],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.A 5 [512,513] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [512,245,514,491,515,516,1,110] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 10 [512,245,514,517,488,518] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 10 [512,514,358,519,488,520,493] [.M 0x7e2469820],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d2f2b480,.M 0x7d2f2b480,.A 0 [0,487,1,488,65,97,489,490,3,66,4,491,492,60,5,6,23,9,10,2,493,494] [.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b480,.A 0 [496,81,521] [],.A 0 [496,81,522] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,81,498] [],.A 0 [496,81,523] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,81,524] []]],.M 0x7d2e2b480,.M 0x7d2e2b480,.A 14 [12,1,501,482,26] [],.A 4 [26,12,495,228,502,525,1,11,33,484,227,482,483,503,485,526,36,5,37,239,84,38,88,23,91,9,40,41,32,10,504,505,506,507,508,509,510,511] [.M 0x7ce479420,.M 0x7d0479420,.M 0x7d0479420,.A 15 [1,12,527,491,94,528] [],.M 0x7ce479420,.M 0x7d0479420,.M 0x7d4c2bc80,.M 0x7d6c2bc80,.A 4 [26,12,495,228,502,525,1,11,33,484,227,482,483,503,485,526,36,5,37,239,84,38,88,23,91,9,40,41,32,10,504,505,506,507,508,509,510,511] [.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.A 5 [529,530] [],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.A 5 [529,530] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 7 [529,531,532,533,181,84,534] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,532,515,84,508,310,255] [.M 0x7e2469820,.M 0x7e241ac20],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 5 [529,533,532,531,84,138,255] [.M 0x7e2469820],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [12,1,0,535,536] [],.M 0x7d4c13c80,.M 0x7d6c13c80,.A 4 [26,12,495,228,502,525,1,11,33,484,227,482,483,503,485,526,36,5,37,239,84,38,88,23,91,9,40,41,32,10,504,505,506,507,508,509,510,511] [.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.A 7 [529,531,537,532,515,508,538] [],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.A 7 [529,531,532,515,84,508,310,255] [.M 0x7e2469820,.M 0x7e241ac20],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [529,539,532,491,515,516,1,110] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,539,531,78,515] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [529,537,532,531,515,540,541,508] [.M 0x7e2469820],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d6c13c80,.A 0 [94,536,1,542,0,59,543,544,487,159,12,490,545,546,115,97,484,547,548,77,116,60,76,87,61,62,63,5,78,181,549,64,65,66,38,79,23,9,4,41,67,10,2,68,21,550,516,551,552,553,554,555,493,494,556,489,511,557,558] [.M 0x7cb040c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb040c80,.M 0x7cb040c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd048c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b480,.A 2 [559,560,561,562,563,564,488,493,565] [],.A 2 [559,560,561,562,566,567,568] [],.A 10 [559,561,560,562,488,520,493] [.M 0x7e2469820],.M 0x7d302b480,.M 0x7d302b480,.M 0x7d302b480,.A 2 [559,560,562,568,569,570,181,65,571] [],.A 2 [559,560,562,491,572,60,503,62,489,565,1,573] [.M 0x7e2469820,.M 0x7e2469820,.M 0x7e2469820],.A 2 [559,560,562,568,515,65,503,1] [.M 0x7e2469820,.M 0x7e2469820],.M 0x7d302b480,.M 0x7d302b480,.M 0x7d302b480,.A 2 [559,560,561,562,574,493,575] [],.A 2 [559,560,561,562,491,572,484,255,493] [.M 0x7e2469820,.M 0x7e2469820],.A 2 [559,560,561,562,568,515,484,255] [.M 0x7e2469820],.M 0x7d302b480,.M 0x7d302b480,.M 0x7d302b480,.A 7 [559,568,560,562,181,65,255] [.M 0x7e2469820]],.M 0x7d4c13c80,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7d4c13c80],.M 0x7d2e2b480,.M 0x7d2e2b480,.A 0 [0,487,1,488,65,97,489,490,3,66,4,491,492,60,5,6,23,9,10,2,493,494] [.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7c4f2b480,.M 0x7c4f2b480,.M 0x7c4f2b480,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7d2f2b480,.A 15 [1,12,11,495,484] [],.A 0 [0,487,1,488,65,97,489,490,3,66,4,491,492,60,5,6,23,9,10,2,493,494] [.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b480,.A 0 [496,81,521] [],.A 0 [496,81,576] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,81,498] [],.A 0 [496,81,577] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,81,578] []],.M 0x7d2f2b480,.M 0x7d2f2b480,.A 15 [12,1,482,484,26] [],.A 4 [89,26,495,1,228,502,398,11,12,33,227,482,483,503,485,400,36,5,37,239,84,38,88,23,91,9,40,41,32,10,504,505,506,507,508,509,510,511] [.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.A 5 [512,513] [],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.A 5 [512,513] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [512,245,519,110,60,484] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [512,245,579,78,515] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [512,579,358,519,181,65,255] [.M 0x7e2469820],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d2f2b480,.M 0x7d2f2b480,.A 0 [0,487,1,488,65,97,489,490,3,66,4,491,492,60,5,6,23,9,10,2,493,494] [.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502b480,.M 0x7c502b480,.M 0x7c502b480,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b480,.A 0 [496,81,521] [],.A 0 [496,81,580] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,581] [],.A 0 [496,81,582] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,581] []]]]
set_option maxHeartbeats 16000000 in
private theorem st18 : VD 10 (extend rw3 13 3568) 14 sc18 = true := by decide +kernel
private def sc19 : Cert := .A 13 [12,0,1] [.M 0x7cae48c80]
private theorem st19 : VD 10 (extend rw3 13 3476) 14 sc19 = true := by decide +kernel
private def rw4 : Rows := extend rw3 13 3988
private def sc21 : Cert := .A 14 [12,1,383,94] [.M 0x7c6f71420]
private theorem st21 : VD 9 (extend rw4 14 3504) 15 sc21 = true := by decide +kernel
private def sc22 : Cert := .A 4 [11,482,12,405,84,85,483,399,87,88,33,484,485,5,39,23,91,9,32,10,406,408] [.M 0x7d0479420,.A 15 [12,1,583,94,388,528] [],.M 0x7d0479420,.M 0x7d6c2bc80,.A 4 [11,482,12,405,84,85,483,399,87,88,33,484,485,5,39,23,91,9,32,10,406,408] [.M 0x7d0481420,.A 4 [584,585,586] [],.M 0x7d0481420,.M 0x7d6c2c080,.A 4 [584,585,587] [],.M 0x7d0480820,.M 0x7d0480820,.A 4 [584,585,588] [],.M 0x7d6c14080,.A 4 [584,585,589] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 4 [584,585,590] [],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d0478820,.M 0x7d0478820,.A 15 [12,1,0,591,592] [],.M 0x7d6c13c80,.A 4 [11,482,12,405,84,85,483,399,87,88,33,484,485,5,39,23,91,9,32,10,406,408] [.M 0x7d0481420,.A 4 [584,585,586] [],.M 0x7d0481420,.M 0x7d6c2c080,.A 4 [584,585,593] [],.M 0x7d0480820,.M 0x7d0480820,.A 2 [584,594,595] [],.M 0x7d6c14080,.A 2 [584,594,595] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 2 [584,596,597,583,272,541] [],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d6c13c80,.A 0 [598,94,592,1,59,543,116,4,0,599,389,488,384,97,387,600,60,5,78,64,65,66,79,6,23,9,67,10,2,68,21,516,551,555,493,494,556,489] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502b880,.M 0x7c502b880,.M 0x7c502b880,.M 0x7c502b880,.M 0x7c502b880,.M 0x7c502b880,.M 0x7c502b880,.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b880,.A 2 [601,602,603,388,410,551,604] [],.A 2 [601,602,603,388,520,413,604] [],.M 0x7d302b880,.M 0x7d302b880,.A 2 [601,605,603,606,607,79,604] [],.A 2 [601,603,608,609,410,607,604,405] [.M 0x7e2471820],.M 0x7d302b880,.M 0x7d302b880,.A 2 [601,605,603,606,79,607,604] []],.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7d4c13c80]
set_option maxHeartbeats 16000000 in
private theorem st22 : VD 9 (extend rw4 14 3568) 15 sc22 = true := by decide +kernel
private def sc23 : Cert := .A 14 [12,0,1] [.M 0x7caf48c80]
private theorem st23 : VD 9 (extend rw4 14 3476) 15 sc23 = true := by decide +kernel
private def sc24 : Cert := .A 4 [11,482,12,84,85,483,87,88,33,484,485,5,39,23,91,9,32,10,92] [.M 0x7d0479420,.A 15 [12,1,94,93] [.M 0x7c7079420],.M 0x7d0479420,.M 0x7d6c2bc80,.A 4 [11,482,12,252,84,85,483,610,87,88,33,484,485,5,39,23,91,9,32,10,611,612] [.M 0x7d0481420,.A 4 [584,585,586] [],.M 0x7d0481420,.M 0x7d6c2c080,.A 4 [584,585,587] [],.M 0x7d0480820,.M 0x7d0480820,.A 2 [584,613,614] [],.M 0x7d6c14080,.A 2 [584,613,614] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 2 [584,596,597,615,272,541] [],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [12,0,1,616] [],.M 0x7d6c13c80,.A 4 [617,618,619,84,88,238,5,23,91,16,9,32] [.M 0x7d0481420,.M 0x7d6c2c080,.A 2 [584,620,621] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d6c13c80,.A 4 [622,623,624,273,625,32,1,11,238,5,84,88,310,23,91,16,9,10,68,21] [.A 2 [584,596,597,626,107,604] [],.A 2 [584,596,597,627,107,12] [],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6c2c080,.A 2 [584,596,597,628,272,604] [],.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7d4c13c80]
set_option maxHeartbeats 16000000 in
private theorem st24 : VD 9 (extend rw4 14 3988) 15 sc24 = true := by decide +kernel
private def sc25 : Cert := .A 4 [11,482,12,85,228,629,456,39,630,463,87,232,484,631,5,273,84,88,310,107,23,91,9,32,10,92,33,68,275,21,483,457,452] [.M 0x7d047a420,.A 15 [12,1,94,0] [.M 0x7dd07a420],.M 0x7d0479820,.M 0x7d0479820,.A 15 [12,1,0,632,446,443] [.M 0x7c7079820],.M 0x7d6c33c80,.A 0 [598,0,633,634,1,59,543,97,444,635,517,636,445,443,637,60,5,78,181,64,65,66,79,6,7,23,16,9,67,10,68,21,516,551,638,555,493,494,556,639] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c5033c80,.M 0x7d302b880,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7d302b880,.M 0x7d302b880,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880,.A 2 [601,602,640,639,641,12,551] [],.A 2 [601,602,640,639,642,517,1] [],.M 0x7d3013880,.M 0x7d3013880,.A 2 [601,605,640,610,79,107,636] [],.A 2 [601,640,642,608,609,641,484,217] [.M 0x7e2471420],.M 0x7d3013880,.M 0x7d3013880,.A 2 [601,605,640,369,642,217,1] []],.M 0x7ce479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.A 15 [12,636,633,1,443] [.M 0x7c7079420],.M 0x7d6c2bc80,.A 0 [94,598,443,1,643,59,543,97,444,0,488,644,4,60,5,78,64,65,66,79,6,7,23,9,67,10,2,68,21,516,645,551,638,555,493,494,489,446,374] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502bc80,.M 0x7d302b880,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7d302b880,.M 0x7d302b880,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880,.A 2 [601,602,646,647,420,609,94] [],.A 2 [601,602,646,648,551,484,107,94] [.M 0x7e241ac20],.M 0x7d3013880,.M 0x7d3013880,.A 2 [601,605,649,650,608,94] [],.A 7 [601,609,608,649,8,87] [.M 0x7e2471420,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241ac20],.M 0x7d3013880,.M 0x7d3013880,.A 2 [601,605,651,359,79,1,107,94] [.M 0x7e241a820]],.M 0x7ce479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d6c2bc80,.A 0 [598,94,443,95,1,59,543,97,444,99,0,488,4,446,101,60,5,78,64,65,66,79,6,23,9,67,10,2,68,21,516,645,551,555,493,494,556,489,100] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502bc80,.M 0x7d302b880,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7d302b880,.M 0x7d302b880,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880,.A 2 [601,602,640,100,247,551,636] [],.A 2 [601,602,640,100,520,636,250] [],.M 0x7d3013880,.M 0x7d3013880,.A 2 [601,605,640,364,652,79,636] [],.A 2 [601,640,608,609,247,652,636,252] [.M 0x7e2479820],.M 0x7d3013880,.M 0x7d3013880,.A 2 [601,605,640,364,79,636,652] []],.M 0x7d4c2bc80,.M 0x7d6c2bc80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [12,94,1,0,446,443] [],.M 0x7d6c13c80,.A 4 [653,654,655,273,656,32,1,11,238,5,84,88,310,23,91,16,9,10,68,21] [.A 2 [584,596,597,626,107,636] [],.A 2 [584,596,597,627,107,12] [],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6c2c080,.A 2 [584,596,597,657,272,636] [],.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d6c13c80,.A 4 [658,482,273,66,456,659,1,32,39,484,629,630,457,660,238,5,84,88,310,23,91,16,11,9,10,68,21,452,661] [.M 0x7d0481820,.M 0x7d6c34080,.A 2 [584,596,597,626,107,636] [],.M 0x7d0481420,.M 0x7d6c2c080,.A 2 [584,596,597,627,107,12] [],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6c2c080,.A 2 [584,596,597,662,272,636] [],.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7d0480820,.A 4 [584,663] [],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d6c13c80,.A 4 [658,482,273,66,456,1,32,39,484,629,630,457,238,5,84,88,310,107,23,91,16,11,9,10,68,21,452] [.M 0x7d0481820,.M 0x7d6c34080,.A 2 [584,596,597,626,107,636] [],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6c2c080,.A 2 [584,596,597,627,107,12] [],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6c2c080,.A 2 [584,596,597,662,272,636] [],.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7d0480820,.A 4 [584,664,1] [],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7d4c13c80]
set_option maxHeartbeats 16000000 in
private theorem st25 : VD 9 (extend rw4 14 3508) 15 sc25 = true := by decide +kernel
private def sc20 : Cert := .A 4 [11,482,12,84,85,483,87,88,33,484,485,5,39,23,91,9,32,10,92] [.M 0x7d0471420,sc21,.M 0x7d0471420,.M 0x7d6c2b880,sc22,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,sc23,.M 0x7d6c13880,sc24,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d6c13880,sc25,.M 0x7d4c13880,.M 0x7d6c13880,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d4c13880,.M 0x7d6c13880,.M 0x7d4c13880]
set_option maxHeartbeats 16000000 in
private theorem st20 : VD 10 rw4 14 sc20 = true := by
  refine verify_ask_split (surv := [1200,3504,3312,1520,3568,20,532,1556,1172,660,1684,3732,3476,1940,3988,1076,564,1588,3636,180,1204,3252,692,1716,3764,1460,3508,948,1972,3188,1652,3700,1268,3316,756,1780,500,1524,1012]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 9 (extend rw4 14 1200) 15 (.M 0x7d0471420) = true),st21,(by decide +kernel : VD 9 (extend rw4 14 3312) 15 (.M 0x7d0471420) = true),(by decide +kernel : VD 9 (extend rw4 14 1520) 15 (.M 0x7d6c2b880) = true),st22,(by decide +kernel : VD 9 (extend rw4 14 20) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw4 14 532) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw4 14 1556) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw4 14 1172) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 660) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 1684) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 3732) 15 (.M 0x7d0470820) = true),st23,(by decide +kernel : VD 9 (extend rw4 14 1940) 15 (.M 0x7d6c13880) = true),st24,(by decide +kernel : VD 9 (extend rw4 14 1076) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw4 14 564) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw4 14 1588) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw4 14 3636) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw4 14 180) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 1204) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 3252) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 692) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 1716) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 3764) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 1460) 15 (.M 0x7d6c13880) = true),st25,(by decide +kernel : VD 9 (extend rw4 14 948) 15 (.M 0x7d4c13880) = true),(by decide +kernel : VD 9 (extend rw4 14 1972) 15 (.M 0x7d6c13880) = true),(by decide +kernel : VD 9 (extend rw4 14 3188) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw4 14 1652) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw4 14 3700) 15 (.M 0x7ce470820) = true),(by decide +kernel : VD 9 (extend rw4 14 1268) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 3316) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 756) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 1780) 15 (.M 0x7d0470820) = true),(by decide +kernel : VD 9 (extend rw4 14 500) 15 (.M 0x7d4c13880) = true),(by decide +kernel : VD 9 (extend rw4 14 1524) 15 (.M 0x7d6c13880) = true),(by decide +kernel : VD 9 (extend rw4 14 1012) 15 (.M 0x7d4c13880) = true)⟩
private def rw5 : Rows := extend rw3 13 3508
private def sc27 : Cert := .A 14 [1,12,11] [.M 0x7ce478820]
private theorem st27 : VD 9 (extend rw5 14 3681) 15 sc27 = true := by decide +kernel
private def sc28 : Cert := .A 14 [1,12,669,26,495,670] [.M 0x7ce478820]
private theorem st28 : VD 9 (extend rw5 14 1761) 15 sc28 = true := by decide +kernel
private def sc29 : Cert := .A 4 [26,482,12,671,85,228,629,1,11,631,672,673,39,483,674,675,33,484,676,5,273,239,84,88,274,310,23,91,9,41,32,10,68,21,630,677,678,679,680] [.M 0x7ce47a420,.M 0x7d047a420,.M 0x7c4e3bc80,.M 0x7ce479820,.M 0x7ce479820,.M 0x7d0479820,.M 0x7d0479820,.M 0x7c4e33c80,.M 0x7d6c33c80,.M 0x7c4e33c80,.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7c4e2bc80,.M 0x7d6c2bc80,.M 0x7c4e2bc80,.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d6c2bc80,.M 0x7c4e2bc80,.M 0x7d4c2bc80,.M 0x7d6c2bc80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [12,1,94,0,668,665] [],.M 0x7d6c13c80,.A 4 [26,482,12,671,85,228,629,1,11,631,672,673,39,483,674,675,33,484,676,5,273,239,84,88,274,310,23,91,9,41,32,10,68,21,630,677,678,679,680] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7c4e3c080,.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4e34080,.M 0x7d6c34080,.M 0x7c4e34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4e2c080,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [529,532,681,682,539] [],.M 0x7d6c14080,.A 2 [529,532,681,682,539] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 2 [529,532,539,683,603,488,1] [],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 7 [529,532,684,685,181,488] [.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e2c40c80],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d6c13c80,.A 4 [26,482,12,671,85,228,629,1,11,631,672,673,686,39,483,674,675,661,33,484,5,273,239,84,88,274,310,23,91,9,41,32,10,68,21,630,668,677,678,679,680,659,660] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7c4e3c080,.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4e34080,.M 0x7d6c34080,.M 0x7c4e34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4e2c080,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [529,532,539,687,688,689] [],.M 0x7d6c14080,.A 2 [529,532,539,690,689,488,1] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 2 [529,532,539,691,533,488,1] [],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 2 [529,532,689,692,533,488,1] [],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d6c13c80,.A 4 [26,482,12,671,85,228,629,1,11,631,672,673,39,483,674,675,33,484,676,5,273,239,84,88,274,310,23,91,9,41,32,10,68,21,630,677,678,679,680] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7c4e3c080,.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4e34080,.M 0x7d6c34080,.M 0x7c4e34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4e2c080,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [529,532,693,694,684] [],.M 0x7d6c14080,.A 7 [529,532,684,695,181,488] [.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e2c40c80],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 2 [529,532,603,691,533,488,1] [],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 2 [529,532,693,694,684] [],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7d4c13c80]
set_option maxHeartbeats 16000000 in
private theorem st29 : VD 9 (extend rw5 14 3809) 15 sc29 = true := by decide +kernel
private def sc30 : Cert := .A 14 [12,484,482,1] [.M 0x7ce478820]
private theorem st30 : VD 9 (extend rw5 14 993) 15 sc30 = true := by decide +kernel
private def sc31 : Cert := .A 4 [11,495,12,696,209,228,85,484,482,629,697,698,39,631,678,699,87,232,676,272,36,5,273,84,38,88,310,23,91,9,32,10,33,68,21,493,700,677,674,701] [.M 0x7d047a420,.M 0x7d047a420,.M 0x7c4e3bc80,.M 0x7d0479820,.M 0x7d0479820,.M 0x7d0479820,.M 0x7c4e33c80,.M 0x7d4c33c80,.M 0x7d6c33c80,.M 0x7c4e33c80,.M 0x7ce479420,.M 0x7ce479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7c4e2bc80,.M 0x7d4c2bc80,.M 0x7d6c2bc80,.M 0x7c4e2bc80,.M 0x7ce479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d4c2bc80,.M 0x7d6c2bc80,.M 0x7c4e2bc80,.M 0x7d4c2bc80,.M 0x7d4c2bc80,.M 0x7d6c2bc80,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [12,1,94,0,668,665] [],.M 0x7d4c13c80,.M 0x7d6c13c80,.A 4 [11,495,12,696,209,228,85,484,482,629,697,698,39,631,678,699,87,232,676,272,36,5,273,84,38,88,310,23,91,9,32,10,33,68,21,493,700,677,674,701] [.M 0x7d0482420,.M 0x7d0482420,.M 0x7c4e3c080,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4e34080,.M 0x7d4c34080,.M 0x7d6c34080,.M 0x7c4e34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4e2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7d4c2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [529,531,702,682,539] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [529,531,702,682,539] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [529,531,539,683,603,181,484] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,703,685,181,79] [.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e241ac20],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d6c13c80,.A 4 [11,495,12,696,209,228,85,484,482,629,697,698,704,39,631,678,699,660,87,232,272,36,5,273,84,38,88,310,23,91,9,32,10,33,68,21,493,668,700,677,674,701,659,661] [.M 0x7d0482420,.M 0x7d0482420,.M 0x7c4e3c080,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4e34080,.M 0x7d4c34080,.M 0x7d6c34080,.M 0x7c4e34080,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4e2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7d4c2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [529,531,539,687,705,689] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [529,531,539,690,689,181,484] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [529,531,539,691,533,181,484] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [529,531,689,692,533,181,484] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d4c13c80,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d6c13c80,.A 4 [11,495,12,696,209,228,85,484,482,629,697,698,39,631,678,699,87,232,676,272,36,5,273,84,38,88,310,23,91,9,32,10,33,68,21,493,700,677,674,701] [.M 0x7d0482420,.M 0x7d0482420,.M 0x7c4e3c080,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4e34080,.M 0x7d4c34080,.M 0x7d6c34080,.M 0x7c4e34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4e2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7c4e2c080,.M 0x7d4c2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [529,531,706,694,533] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,703,695,181,79] [.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e241ac20],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [529,531,603,691,533,181,484] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [529,531,706,694,533] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d4c13c80,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7d4c13c80]
set_option maxHeartbeats 16000000 in
private theorem st31 : VD 9 (extend rw5 14 2017) 15 sc31 = true := by decide +kernel
private def sc32 : Cert := .A 14 [1,12,11,484,495] []
private theorem st32 : VD 9 (extend rw5 14 1637) 15 sc32 = true := by decide +kernel
private def sc33 : Cert := .A 0 [94,665,1,59,543,97,12,0,666,488,4,667,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,572,516,551,638,555,493,494,556,489,668] [.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7ccf48c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.A 15 [1,12,11] [.M 0x7ce480820],.M 0x7d2f2b480,.A 15 [1,12,26,447,484,495] [.M 0x7ce480820],.A 4 [26,12,482,360,85,11,228,629,1,631,672,451,39,483,674,453,33,484,676,5,273,239,84,88,274,310,23,91,9,41,32,10,68,21,630,677,678,363,458] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7c4f3c080,.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4f34080,.M 0x7d6c34080,.M 0x7c4f34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d6c2c080,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6c2c080,.M 0x7c4f2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [512,514,245,707,110,484,519,26] [],.M 0x7d6c14080,.A 2 [512,514,245,707,459,516,484,217,26] [.M 0x7e2469420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 2 [512,514,245,708,519,488,1,26] [],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 2 [512,514,707,519,459,493,484,255,26] [.M 0x7e241a420],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d2f2b480,.M 0x7d2f2b480,.A 15 [1,12,482,484] [.M 0x7ce480820],.A 4 [11,12,495,370,209,228,85,484,482,629,697,341,39,631,678,461,87,232,676,272,36,5,273,84,38,88,310,23,91,9,32,10,33,68,21,493,700,677,674,372] [.M 0x7d0482420,.M 0x7d0482420,.M 0x7c4f3c080,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4f34080,.M 0x7d4c34080,.M 0x7d6c34080,.M 0x7c4f34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7c4f2c080,.M 0x7d4c2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 16 [1,12,94,0,668,665] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 9 [512,245,709,373,78,710,674,355] [.M 0x7e2469420,.M 0x7e2469420,.M 0x7e2469420,.M 0x7e2469420,.M 0x7e2469420,.M 0x7e2469420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [512,245,708,519,363,60,484,488,370] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 5 [512,519,92,465,238,65,32,355] [.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7d2f13480,.A 15 [1,12,11,484,495] [],.A 0 [94,665,1,59,543,97,12,0,666,488,4,667,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,572,516,551,638,555,493,494,556,489,668] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 0 [496,711] [],.M 0x7d302b480,.A 0 [496,712,713] [],.A 0 [496,712,713] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,127] [],.A 0 [496,714,129] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013480,.A 0 [496,497] [],.A 0 [496,497] [],.M 0x7d3013480,.M 0x7d3013480,.A 0 [496,715,716] [],.A 0 [496,499,717] [],.M 0x7d3013480,.M 0x7d3013480,.A 0 [496,500,129] []],.M 0x7d2f13480,.M 0x7d2f13480,.A 15 [1,12,501,26,482] [],.A 4 [26,12,495,398,11,228,39,482,718,1,232,484,629,400,227,630,676,631,474,272,36,5,37,273,239,84,65,38,88,274,310,23,91,9,40,41,32,10,92,68,275,21,483,697,700,672,677,678,719,674,709,476] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7d0482420,.A 10 [512,514,245,707,517,488,516,477] [],.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.A 2 [512,708,245,514,519,484,87,488] [],.M 0x7d4c34080,.M 0x7d6c34080,.A 10 [512,514,245,708,517,488,516] [.M 0x7e2469420],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.A 10 [512,514,707,519,488,520,493,478] [],.M 0x7d4c2c080,.M 0x7d6c2c080,.A 10 [512,514,707,572,484,638,493] [.M 0x7e2469420,.M 0x7e241ac20,.M 0x7e241a420,.M 0x7e241ac20,.M 0x7e2c40c80],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.A 10 [512,514,708,519,488,520,493] [.M 0x7e2481820],.M 0x7d4c2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 10 [512,514,245,707,517,488,519] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 10 [512,514,245,707,517,488,516] [.M 0x7e2469420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 10 [512,514,245,708,517,488,519] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 10 [512,514,707,519,488,520,493] [.M 0x7e241a420],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d2f13480,.M 0x7d2f13480,.A 0 [94,665,1,59,543,97,12,0,666,488,4,667,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,572,516,551,638,555,493,494,556,489,668] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 0 [496,711] [],.M 0x7d302b480,.A 0 [496,523,129] [],.A 0 [496,523,129] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,127] [],.A 0 [496,720,129] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013480,.A 0 [496,522,129] [],.A 0 [496,522,129] [],.M 0x7d3013480,.M 0x7d3013480,.A 0 [496,524,129] [],.A 0 [496,523,129] [],.M 0x7d3013480,.M 0x7d3013480,.A 0 [496,524,129] []]]
set_option maxHeartbeats 16000000 in
private theorem st33 : VD 9 (extend rw5 14 3685) 15 sc33 = true := by decide +kernel
private def sc34 : Cert := .A 14 [12,1,501,482,26] []
private theorem st34 : VD 9 (extend rw5 14 741) 15 sc34 = true := by decide +kernel
private def sc35 : Cert := .A 4 [26,495,12,525,11,228,39,482,718,1,232,484,629,526,227,630,676,631,721,272,36,5,37,273,239,84,65,38,88,274,310,23,91,9,40,41,32,10,92,68,275,21,483,697,700,672,677,678,719,674,709,722] [.M 0x7ce47a420,.M 0x7d047a420,.M 0x7d047a420,.A 15 [12,1,94,0] [.M 0x7db07a420],.M 0x7ce479820,.M 0x7ce479820,.M 0x7d0479820,.M 0x7d0479820,.M 0x7d0479820,.A 15 [1,12,676,0,665,723] [.M 0x7c7079820],.M 0x7d4c33c80,.M 0x7d6c33c80,.A 0 [0,724,1,634,59,543,159,667,665,637,77,725,666,546,726,484,548,635,3,727,60,76,87,61,62,63,5,78,181,549,84,64,65,66,38,79,7,23,9,41,67,10,68,21,550,516,551,638,552,553,554,555,493,494,556,557,728,558,639] [.M 0x7cb040c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb040c80,.M 0x7cb040c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd048c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c5033c80,.M 0x7d302b480,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7d302b480,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7d302b480,.M 0x7d302b480,.M 0x7d302b480,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013480,.A 2 [559,708,45,561,729,730,488,516,731] [],.A 2 [559,708,45,561,647,420,568] [],.A 10 [559,561,45,708,517,488,516] [.M 0x7e2469420],.M 0x7d3013480,.M 0x7d3013480,.M 0x7d3013480,.A 2 [559,708,45,568,732,733,78,734] [],.A 2 [559,708,45,639,572,60,610,76,638,731,1,735] [.M 0x7e2469420,.M 0x7e2469420,.M 0x7e2469420],.A 2 [559,708,45,568,641,78,610,1] [.M 0x7e2469420,.M 0x7e2469420],.M 0x7d3013480,.M 0x7d3013480,.M 0x7d3013480,.A 2 [559,708,45,561,440,516,421] [],.A 2 [559,708,45,561,639,572,484,217,516] [.M 0x7e2469420,.M 0x7e2469420],.A 2 [559,708,45,561,568,641,484,217] [.M 0x7e2469420],.M 0x7d3013480,.M 0x7d3013480,.M 0x7d3013480,.A 7 [559,568,45,708,78,181,217] [.M 0x7e2469420]],.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.A 15 [12,1,736,94,668] [.M 0x7c7079420],.M 0x7d4c2bc80,.M 0x7d6c2bc80,.A 0 [94,665,1,643,12,59,543,159,0,667,737,4,546,484,666,548,738,97,6,60,76,87,61,62,63,5,78,181,549,64,65,66,38,79,7,23,9,41,10,2,68,21,550,516,551,638,552,553,554,555,493,494,489,668,557,728,374,739] [.M 0x7cb040c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb040c80,.M 0x7cb040c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd048c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502bc80,.M 0x7d302b480,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7d302b480,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7d302b480,.M 0x7d302b480,.M 0x7d302b480,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013480,.A 16 [1,12,26,11,484,482] [],.A 16 [1,12,26,740,495,11] [],.A 10 [559,561,741,572,484,638,493] [.M 0x7e2469420,.M 0x7e241ac20,.M 0x7e241a420,.M 0x7e241ac20,.M 0x7e2c40c80],.M 0x7d3013480,.M 0x7d3013480,.M 0x7d3013480,.A 16 [12,1,742,495,11,484,482] [],.A 0 [559,1,94,318,0,665,643] [],.A 5 [559,743,568,92,65,290,79] [.M 0x7e241ac20,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e241ac20],.M 0x7d3013480,.M 0x7d3013480,.M 0x7d3013480,.A 16 [12,1,669,26,495,484,482] [],.A 5 [559,741,561,92,290,551,493] [.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e2c40c80],.A 5 [559,741,561,568,92,290] [.M 0x7e241ac20,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241ac20],.M 0x7d3013480,.M 0x7d3013480,.M 0x7d3013480,.A 7 [559,568,743,8,87,66,79] [.M 0x7e2469420,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e241ac20]],.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7ce479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d0479420,.M 0x7d4c2bc80,.M 0x7d6c2bc80,.A 0 [94,665,1,95,59,543,159,0,667,744,77,12,666,546,745,156,484,548,668,99,60,76,87,61,62,63,5,78,181,549,84,64,65,66,38,79,23,9,41,67,10,2,68,21,550,516,551,552,553,554,555,493,494,556,489,557,558,100,612] [.M 0x7cb040c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb040c80,.M 0x7cb040c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd048c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502bc80,.M 0x7d302b480,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7d302b480,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7d302b480,.M 0x7d302b480,.M 0x7d302b480,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013480,.A 2 [559,708,561,562,746,747,488,493,565] [],.A 2 [559,708,561,562,748,749,568] [],.A 10 [559,561,708,562,488,520,493] [.M 0x7e2479820],.M 0x7d3013480,.M 0x7d3013480,.M 0x7d3013480,.A 2 [559,708,562,568,750,751,181,65,571] [],.A 2 [559,708,562,100,572,60,610,62,489,565,1,573] [.M 0x7e2479820,.M 0x7e2479820,.M 0x7e2479820],.A 2 [559,708,562,568,247,65,610,1] [.M 0x7e2479820,.M 0x7e2479820],.M 0x7d3013480,.M 0x7d3013480,.M 0x7d3013480,.A 2 [559,708,561,562,752,493,753] [],.A 2 [559,708,561,562,100,572,484,255,493] [.M 0x7e2479820,.M 0x7e2479820],.A 2 [559,708,561,562,568,247,484,255] [.M 0x7e2479820],.M 0x7d3013480,.M 0x7d3013480,.M 0x7d3013480,.A 7 [559,568,708,562,181,65,255] [.M 0x7e2479820]],.M 0x7d4c2bc80,.M 0x7d4c2bc80,.M 0x7d6c2bc80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 15 [12,1,94,0,668,665] [],.M 0x7d4c13c80,.M 0x7d6c13c80,.A 4 [26,495,12,525,11,228,39,482,718,1,232,484,629,526,227,630,676,631,721,272,36,5,37,273,239,84,65,38,88,274,310,23,91,9,40,41,32,10,92,68,275,21,483,697,700,672,677,678,719,674,709,722] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7d0482420,.A 2 [529,539,684,754,284,532,159] [],.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.A 2 [529,603,685,539,532,484,87,488] [],.M 0x7d4c34080,.M 0x7d6c34080,.A 2 [529,603,539,532,531,755,484,217] [.M 0x7e2469420],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.A 16 [12,1,94,736,684] [],.M 0x7d4c2c080,.M 0x7d6c2c080,.A 7 [529,531,532,684,8,87] [.M 0x7e2469420,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241ac20],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.A 2 [529,603,532,531,291,756,725,183] [.M 0x7e2481820],.M 0x7d4c2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 7 [529,531,702,754,539] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,702,754,539] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,539,685,181,603] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,532,684,685,181] [.M 0x7e241a820,.M 0x7e241ac20],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d6c13c80,.A 4 [26,495,12,525,11,228,39,482,718,757,1,232,484,629,526,227,630,676,631,721,272,36,5,37,273,239,84,65,38,88,274,310,23,91,9,40,41,32,10,92,68,275,21,483,697,700,672,677,678,719,674,709,722,704,758,686,659,660,759,661] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7d0482420,.A 2 [529,539,689,695,532,484,87,488,159] [],.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.A 2 [529,539,533,760,532,484,87,488,761] [],.M 0x7d4c34080,.M 0x7d6c34080,.A 2 [529,539,532,531,755,677,762,1,0] [.M 0x7e2469420,.M 0x7e2469420],.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.A 2 [529,689,533,763,532,484,87,488,764] [],.M 0x7d4c2c080,.M 0x7d6c2c080,.A 2 [529,689,532,531,765,659,766,1,94] [.M 0x7e2469420,.M 0x7e2479820],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.A 2 [529,533,532,531,291,84,756,1,665] [.M 0x7e2469420,.M 0x7e2479820],.M 0x7d4c2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 7 [529,531,539,687,181,689] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,539,695,181,689] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,539,760,181,533] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,689,763,181,533] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d4c13c80,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d6c13c80,.A 4 [26,495,12,525,11,228,39,482,718,1,232,484,629,526,227,630,676,631,721,272,36,5,37,273,239,84,65,38,88,274,310,23,91,9,40,41,32,10,92,68,275,21,483,697,700,672,677,678,719,674,709,722] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7d0482420,.A 16 [12,1,94,0,684] [],.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.A 2 [529,603,760,532,533,484,87,488] [],.M 0x7d4c34080,.M 0x7d6c34080,.A 2 [529,603,532,531,755,767,12,768] [.M 0x7e2469420],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.A 2 [529,684,533,760,769,484,532,764] [],.M 0x7d4c2c080,.M 0x7d6c2c080,.A 5 [529,684,532,531,92,290] [.M 0x7e241ac20,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241ac20],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.A 2 [529,603,532,533,531,291,484,255] [.M 0x7e2481820],.M 0x7d4c2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 7 [529,531,706,769,533] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,532,684,695,181] [.M 0x7e241a820,.M 0x7e241ac20],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [529,531,603,760,181,533] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 5 [529,533,760,769,693,532] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d4c13c80,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4c13c80,.M 0x7d4c13c80,.M 0x7d6c13c80,.M 0x7d4c13c80]
set_option maxHeartbeats 16000000 in
private theorem st35 : VD 9 (extend rw5 14 1765) 15 sc35 = true := by decide +kernel
private def sc36 : Cert := .A 0 [94,665,1,59,543,97,12,0,666,488,4,667,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,572,516,551,638,555,493,494,556,489,668] [.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7ccf48c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.A 15 [1,12,11] [.M 0x7ce480820],.M 0x7d2f2b480,.A 15 [12,1,495,770,26,484] [.M 0x7ce480820],.A 4 [482,12,26,360,85,228,629,1,11,631,672,451,39,483,674,453,33,484,676,5,273,239,84,88,274,310,23,91,9,41,32,10,68,21,630,677,678,363,458] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7c4f3c080,.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4f34080,.M 0x7d6c34080,.M 0x7c4f34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d6c2c080,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d6c2c080,.M 0x7c4f2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 16 [12,1,94,0,668,665] [],.M 0x7d6c14080,.A 9 [512,245,709,771,516,710,674,459] [.M 0x7e2469420,.M 0x7e2469420,.M 0x7e2469420,.M 0x7e2469420,.M 0x7e2469420,.M 0x7e2469420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 2 [512,245,708,519,363,60,1,488,360] [],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d6c14080,.A 5 [512,519,92,772,238,32,493,459] [.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a420],.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d2f2b480,.M 0x7d2f2b480,.A 15 [12,484,482,1] [.M 0x7ce480820],.A 4 [495,12,11,370,209,228,482,85,484,629,697,341,39,631,678,461,87,232,676,272,36,5,273,84,38,88,310,23,91,9,32,10,33,68,21,493,700,677,674,372] [.M 0x7d0482420,.M 0x7d0482420,.M 0x7c4f3c080,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7c4f34080,.M 0x7d4c34080,.M 0x7d6c34080,.M 0x7c4f34080,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7c4f2c080,.M 0x7d4c2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [512,579,245,519,773,1,774,495] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [512,579,245,774,355,78,1,517,495] [.M 0x7e2469420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [512,579,245,708,519,181,484,495] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 2 [512,579,519,774,355,65,1,138,495] [.M 0x7e241a420],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7d2f13480,.A 15 [1,12,11,495,484] [],.A 0 [94,665,1,59,543,97,12,0,666,488,4,667,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,572,516,551,638,555,493,494,556,489,668] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 0 [496,711] [],.M 0x7d302b480,.A 0 [496,577,129] [],.A 0 [496,577,129] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,127] [],.A 0 [496,775,129] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013480,.A 0 [496,576,129] [],.A 0 [496,576,129] [],.M 0x7d3013480,.M 0x7d3013480,.A 0 [496,578,129] [],.A 0 [496,577,129] [],.M 0x7d3013480,.M 0x7d3013480,.A 0 [496,578,129] []],.M 0x7d2f13480,.M 0x7d2f13480,.A 15 [12,1,482,484,26] [],.A 4 [495,12,26,398,482,228,39,11,718,1,232,484,629,400,227,630,676,631,474,272,36,5,37,273,239,84,65,38,88,274,310,23,91,9,40,41,32,10,92,68,275,21,483,697,700,672,677,678,719,674,709,476] [.M 0x7ce482420,.M 0x7d0482420,.M 0x7d0482420,.A 7 [512,579,245,774,78,477] [],.M 0x7ce481820,.M 0x7ce481820,.M 0x7d0481820,.M 0x7d0481820,.M 0x7d0481820,.A 2 [512,708,245,519,579,181,549,484] [],.M 0x7d4c34080,.M 0x7d6c34080,.A 7 [512,579,245,708,78,181,217] [.M 0x7e2469420],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.A 7 [512,579,519,774,181,65,478] [],.M 0x7d4c2c080,.M 0x7d6c2c080,.A 7 [512,579,774,8,87,66,79] [.M 0x7e2469420,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e241ac20,.M 0x7e241ac20],.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7ce481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d0481420,.M 0x7d4c2c080,.M 0x7d6c2c080,.A 7 [512,579,708,519,181,65,255] [.M 0x7e2481820],.M 0x7d4c2c080,.M 0x7d4c2c080,.M 0x7d6c2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 7 [512,579,245,519,181,774] [],.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [512,579,245,774,78,181,217] [.M 0x7e2469420],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [512,579,245,708,78,181,519] [],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d6c14080,.A 7 [512,579,519,774,181,65,255] [.M 0x7e241a420],.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4c14080,.M 0x7d4c14080,.M 0x7d6c14080,.M 0x7d4c14080],.M 0x7d2f13480,.M 0x7d2f13480,.A 0 [94,665,1,59,543,97,12,0,666,488,4,667,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,572,516,551,638,555,493,494,556,489,668] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd048c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7cd038c80,.A 0 [496,711] [],.M 0x7d302b480,.A 0 [496,582,129] [],.A 0 [496,582,129] [],.M 0x7d302b480,.M 0x7d302b480,.A 0 [496,127] [],.A 0 [496,776,129] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013480,.A 0 [496,580,129] [],.A 0 [496,580,129] [],.M 0x7d3013480,.M 0x7d3013480,.A 0 [496,581] [],.A 0 [496,582,129] [],.M 0x7d3013480,.M 0x7d3013480,.A 0 [496,581] []]]
set_option maxHeartbeats 16000000 in
private theorem st36 : VD 9 (extend rw5 14 997) 15 sc36 = true := by decide +kernel
private def sc26 : Cert := .A 0 [94,665,1,59,543,97,12,0,666,488,4,667,60,5,78,64,65,66,79,6,7,23,8,9,67,10,2,68,21,572,516,551,638,555,493,494,556,489,668] [.M 0x7cae38c80,.M 0x7cae38c80,.M 0x7cae38c80,.M 0x7cae38c80,.M 0x7cae38c80,.M 0x7cae38c80,.M 0x7cae38c80,.M 0x7cce48c80,.M 0x7cce38c80,.M 0x7cce38c80,.M 0x7cce38c80,.M 0x7cce38c80,.M 0x7cce38c80,.M 0x7cce38c80,.M 0x7cce38c80,sc27,.M 0x7d2e2b480,sc28,sc29,.M 0x7d2e2b480,.M 0x7d2e2b480,sc30,sc31,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7d2e13480,sc32,sc33,.M 0x7d2e13480,.M 0x7d2e13480,sc34,sc35,.M 0x7d2e13480,.M 0x7d2e13480,sc36]
set_option maxHeartbeats 16000000 in
private theorem st26 : VD 10 rw5 14 sc26 = true := by
  refine verify_ask_split (surv := [1665,3969,1217,3777,3521,1985,4033,1569,1185,673,1697,3745,3489,1953,4001,3681,3297,1761,3809,1505,3553,993,2017,5,1541,1157,645,1669,3717,3461,1925,3973,1093,3653,197,1221,3269,1733,3781,1477,3525,965,1989,1061,549,1573,3621,165,1189,3237,677,1701,3749,1445,3493,933,1957,3173,1637,3685,1253,3301,741,1765,485,1509,997]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 9 (extend rw5 14 1665) 15 (.M 0x7cae38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3969) 15 (.M 0x7cae38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1217) 15 (.M 0x7cae38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3777) 15 (.M 0x7cae38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3521) 15 (.M 0x7cae38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1985) 15 (.M 0x7cae38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 4033) 15 (.M 0x7cae38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1569) 15 (.M 0x7cce48c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1185) 15 (.M 0x7cce38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 673) 15 (.M 0x7cce38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1697) 15 (.M 0x7cce38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3745) 15 (.M 0x7cce38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3489) 15 (.M 0x7cce38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1953) 15 (.M 0x7cce38c80) = true),(by decide +kernel : VD 9 (extend rw5 14 4001) 15 (.M 0x7cce38c80) = true),st27,(by decide +kernel : VD 9 (extend rw5 14 3297) 15 (.M 0x7d2e2b480) = true),st28,st29,(by decide +kernel : VD 9 (extend rw5 14 1505) 15 (.M 0x7d2e2b480) = true),(by decide +kernel : VD 9 (extend rw5 14 3553) 15 (.M 0x7d2e2b480) = true),st30,st31,(by decide +kernel : VD 9 (extend rw5 14 5) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1541) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1157) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 645) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1669) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3717) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3461) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1925) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3973) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1093) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3653) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 197) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1221) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3269) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1733) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3781) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1477) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3525) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 965) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1989) 15 (.M 0x7cae10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1061) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 549) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1573) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3621) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 165) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1189) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3237) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 677) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1701) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3749) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1445) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3493) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 933) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 1957) 15 (.M 0x7cce10c80) = true),(by decide +kernel : VD 9 (extend rw5 14 3173) 15 (.M 0x7d2e13480) = true),st32,st33,(by decide +kernel : VD 9 (extend rw5 14 1253) 15 (.M 0x7d2e13480) = true),(by decide +kernel : VD 9 (extend rw5 14 3301) 15 (.M 0x7d2e13480) = true),st34,st35,(by decide +kernel : VD 9 (extend rw5 14 485) 15 (.M 0x7d2e13480) = true),(by decide +kernel : VD 9 (extend rw5 14 1509) 15 (.M 0x7d2e13480) = true),st36⟩
private def bigBc23 : Cert := .A 4 [11,482,12,84,85,483,87,88,33,484,485,5,39,23,91,9,32,10,92] [.M 0x7d0469420,sc17,.M 0x7d0469420,.M 0x7d6c2b480,sc18,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7d0468820,.M 0x7d0468820,.M 0x7d0468820,.M 0x7d0468820,sc19,.M 0x7d6c13480,sc20,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7d0468820,.M 0x7d0468820,.M 0x7d0468820,.M 0x7d0468820,.M 0x7d0468820,.M 0x7d0468820,.M 0x7d6c13480,sc26,.M 0x7d4c13480,.M 0x7d6c13480,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7d0468820,.M 0x7d0468820,.M 0x7d0468820,.M 0x7d0468820,.M 0x7d4c13480,.M 0x7d6c13480,.M 0x7d4c13480]
set_option maxHeartbeats 16000000 in
private theorem bigBt23 : VD 11 rw3 13 bigBc23 = true := by
  refine verify_ask_split (surv := [1200,3504,3312,1520,3568,20,532,1556,1172,660,1684,3732,3476,1940,3988,1076,564,1588,3636,180,1204,3252,692,1716,3764,1460,3508,948,1972,3188,1652,3700,1268,3316,756,1780,500,1524,1012]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 10 (extend rw3 13 1200) 14 (.M 0x7d0469420) = true),st17,(by decide +kernel : VD 10 (extend rw3 13 3312) 14 (.M 0x7d0469420) = true),(by decide +kernel : VD 10 (extend rw3 13 1520) 14 (.M 0x7d6c2b480) = true),st18,(by decide +kernel : VD 10 (extend rw3 13 20) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 532) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1556) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1172) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 660) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1684) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 3732) 14 (.M 0x7d0468820) = true),st19,(by decide +kernel : VD 10 (extend rw3 13 1940) 14 (.M 0x7d6c13480) = true),st20,(by decide +kernel : VD 10 (extend rw3 13 1076) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 564) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1588) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 3636) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 180) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1204) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 3252) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 692) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1716) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 3764) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1460) 14 (.M 0x7d6c13480) = true),st26,(by decide +kernel : VD 10 (extend rw3 13 948) 14 (.M 0x7d4c13480) = true),(by decide +kernel : VD 10 (extend rw3 13 1972) 14 (.M 0x7d6c13480) = true),(by decide +kernel : VD 10 (extend rw3 13 3188) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1652) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 3700) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1268) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 3316) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 756) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1780) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 500) 14 (.M 0x7d4c13480) = true),(by decide +kernel : VD 10 (extend rw3 13 1524) 14 (.M 0x7d6c13480) = true),(by decide +kernel : VD 10 (extend rw3 13 1012) 14 (.M 0x7d4c13480) = true)⟩
set_option maxHeartbeats 16000000 in
private theorem bigRoot_head_ok : (Nat.ble (bigRootU + 1) 12 && Nat.ble ((neighbours (seedRowsDom7 [2,2,8,8,10,10,10]) 12 bigRootU).length + 1) 7 && (bigRootForests.map fun idx => unpackForest9 (fTab.get idx)).all (validForest (seedRowsDom7 [2,2,8,8,10,10,10]) 12)) = true := by decide +kernel
set_option maxHeartbeats 16000000 in
private theorem bigRoot_surv_ok : ((validCanonMasks true (seedRowsDom7 [2,2,8,8,10,10,10]) 12 bigRootU).filter fun m => !((bigRootForests.map fun idx => unpackForest9 (fTab.get idx)).map (·.map compMask)).any fun fm => forestKillsMask fm m) = [5,517,1541,3589,645,1669,3717,1925,3973,549,1573,3621,165,677,1701,3749,933,1957,1637,3685,741,1765,485,997] := by decide +kernel

private theorem solve_target : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro V _ _ G _ hdeg ht htf hdom v w hv hw ha hwind hwout hwc hno1765
  let r0 := seedRowsDom7 [2,2,8,8,10,10,10]
  let f : ℕ → V := fun k => if h : k < 5 then v ⟨k, h⟩ else if h2 : k < 12 then w ⟨k - 5, by omega⟩ else v 0
  have hl := labelled_big_seed v w hv hw ha hwind hwout hwc
  have hhead := bigRoot_head_ok
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hhead
  obtain ⟨⟨hu', hsmall'⟩, hfvalid⟩ := hhead
  have hu : bigRootU < 12 := by omega
  have hsmall : (neighbours r0 12 bigRootU).length < 7 := by dsimp only [r0]; omega
  obtain ⟨y, ho, huy⟩ := new_neighbour hdeg hl hu hsmall
  let P : (ℕ → V) → Prop := fun g =>
    (g 0 = v 0 ∧ g 1 = v 1 ∧ g 3 = v 3 ∧ g 4 = v 4) ∧
    ({g 5, g 6} : Finset V) = {w 0, w 1} ∧
    ({g 7, g 8} : Finset V) = {w 2, w 3} ∧
    ({g 2, g 9, g 10, g 11} : Finset V) = {v 2, w 4, w 5, w 6}
  have hPf : P f := by
    refine ⟨⟨by simp [f], by simp [f], by simp [f], by simp [f]⟩, ?_, ?_, ?_⟩ <;> simp [f]
  have htwin_cls : ∀ i : Fin 12, ∀ j : Fin 12, nbMask r0 12 i.val = nbMask r0 12 j.val →
      i.val = j.val ∨
      ((i.val = 5 ∨ i.val = 6) ∧ (j.val = 5 ∨ j.val = 6)) ∨
      ((i.val = 7 ∨ i.val = 8) ∧ (j.val = 7 ∨ j.val = 8)) ∨
      ((i.val = 2 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11) ∧
       (j.val = 2 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11)) := by
    decide +kernel
  have hP_swap : ∀ g i j, i < 12 → j < 12 → nbMask r0 12 i = nbMask r0 12 j → P g → P (swapFn g i j) := by
    intro g i j hi hj hnb ⟨⟨h0, h1, h3, h4⟩, h56, h78, h2911⟩
    have hswap_img : ∀ (S : Finset ℕ), i ∈ S → j ∈ S → S.image (swapFn g i j) = S.image g := by
      intro S hiS hjS; ext z; simp only [mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        by_cases hki : k = i
        · subst hki; exact ⟨j, hjS, by simp [swapFn]⟩
        · by_cases hkj : k = j
          · subst hkj; exact ⟨i, hiS, by simp [swapFn, hki]⟩
          · exact ⟨k, hk, by simp [swapFn, hki, hkj]⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases hki : k = i
        · rw [hki]; exact ⟨j, hjS, by by_cases h : j = i <;> simp [swapFn, h]⟩
        · by_cases hkj : k = j
          · rw [hkj]; exact ⟨i, hiS, by simp [swapFn]⟩
          · exact ⟨k, hk, by simp [swapFn, hki, hkj]⟩
    rcases htwin_cls ⟨i, hi⟩ ⟨j, hj⟩ hnb with h | ⟨hi56, hj56⟩ | ⟨hi78, hj78⟩ | ⟨hi2911, hj2911⟩
    · dsimp at h; subst h
      have hfn : swapFn g i i = g := by funext k; by_cases hk : k = i <;> simp [swapFn, hk]
      rw [hfn]; exact ⟨⟨h0, h1, h3, h4⟩, h56, h78, h2911⟩
    · dsimp at hi56 hj56
      refine ⟨⟨by simp [swapFn, show (0 : ℕ) ≠ i by omega, show (0 : ℕ) ≠ j by omega, h0],
               by simp [swapFn, show (1 : ℕ) ≠ i by omega, show (1 : ℕ) ≠ j by omega, h1],
               by simp [swapFn, show (3 : ℕ) ≠ i by omega, show (3 : ℕ) ≠ j by omega, h3],
               by simp [swapFn, show (4 : ℕ) ≠ i by omega, show (4 : ℕ) ≠ j by omega, h4]⟩, ?_, ?_, ?_⟩
      · have heq := hswap_img {5, 6} (by simp [hi56]) (by simp [hj56])
        simpa [image_insert, image_singleton, h56] using heq
      · simp [swapFn, show (7 : ℕ) ≠ i by omega, show (7 : ℕ) ≠ j by omega,
          show (8 : ℕ) ≠ i by omega, show (8 : ℕ) ≠ j by omega, h78]
      · simp [swapFn, show (2 : ℕ) ≠ i by omega, show (2 : ℕ) ≠ j by omega,
          show (9 : ℕ) ≠ i by omega, show (9 : ℕ) ≠ j by omega,
          show (10 : ℕ) ≠ i by omega, show (10 : ℕ) ≠ j by omega,
          show (11 : ℕ) ≠ i by omega, show (11 : ℕ) ≠ j by omega, h2911]
    · dsimp at hi78 hj78
      refine ⟨⟨by simp [swapFn, show (0 : ℕ) ≠ i by omega, show (0 : ℕ) ≠ j by omega, h0],
               by simp [swapFn, show (1 : ℕ) ≠ i by omega, show (1 : ℕ) ≠ j by omega, h1],
               by simp [swapFn, show (3 : ℕ) ≠ i by omega, show (3 : ℕ) ≠ j by omega, h3],
               by simp [swapFn, show (4 : ℕ) ≠ i by omega, show (4 : ℕ) ≠ j by omega, h4]⟩, ?_, ?_, ?_⟩
      · simp [swapFn, show (5 : ℕ) ≠ i by omega, show (5 : ℕ) ≠ j by omega,
          show (6 : ℕ) ≠ i by omega, show (6 : ℕ) ≠ j by omega, h56]
      · have heq := hswap_img {7, 8} (by simp [hi78]) (by simp [hj78])
        simpa [image_insert, image_singleton, h78] using heq
      · simp [swapFn, show (2 : ℕ) ≠ i by omega, show (2 : ℕ) ≠ j by omega,
          show (9 : ℕ) ≠ i by omega, show (9 : ℕ) ≠ j by omega,
          show (10 : ℕ) ≠ i by omega, show (10 : ℕ) ≠ j by omega,
          show (11 : ℕ) ≠ i by omega, show (11 : ℕ) ≠ j by omega, h2911]
    · dsimp at hi2911 hj2911
      refine ⟨⟨by simp [swapFn, show (0 : ℕ) ≠ i by omega, show (0 : ℕ) ≠ j by omega, h0],
               by simp [swapFn, show (1 : ℕ) ≠ i by omega, show (1 : ℕ) ≠ j by omega, h1],
               by simp [swapFn, show (3 : ℕ) ≠ i by omega, show (3 : ℕ) ≠ j by omega, h3],
               by simp [swapFn, show (4 : ℕ) ≠ i by omega, show (4 : ℕ) ≠ j by omega, h4]⟩, ?_, ?_, ?_⟩
      · simp [swapFn, show (5 : ℕ) ≠ i by omega, show (5 : ℕ) ≠ j by omega,
          show (6 : ℕ) ≠ i by omega, show (6 : ℕ) ≠ j by omega, h56]
      · simp [swapFn, show (7 : ℕ) ≠ i by omega, show (7 : ℕ) ≠ j by omega,
          show (8 : ℕ) ≠ i by omega, show (8 : ℕ) ≠ j by omega, h78]
      · have heq := hswap_img {2, 9, 10, 11} (by simp [hi2911]) (by simp [hj2911])
        simpa [image_insert, image_singleton, h2911] using heq
  obtain ⟨f', ⟨⟨hf0, hf1, hf3, hf4⟩, hf56, hf78, hf2911⟩, hl', ho', huy', htc⟩ := make_twin_canon_inv P hP_swap hPf hl ho hu huy
  set m := observe G f' y 12
  have hdeg_hi : ∀ x : V, (G.neighborFinset x).card ≤ 8 := deg_le_eight htf ht
  have hdom_nz : true = true → m % 32 ≠ 0 := fun _ => observe_five_nonzero_of_dom hdom (by omega) hl' (seedRowsDom7_c5 _) y
  have hm_cand : m ∈ validCanonMasks true r0 12 bigRootU := by
    unfold validCanonMasks; rw [List.mem_map]
    exact ⟨(m, ((List.range 12).filter fun i => G.Adj y (f' i)).length),
      masksFast_cover htf hdeg_hi (by omega) hl' ho' hu huy' htc hdom_nz 12 le_rfl, rfl⟩
  by_cases hkill : ((bigRootForests.map fun idx => unpackForest9 (fTab.get idx)).map (·.map compMask)).any (fun fm => forestKillsMask fm m) = true
  · rw [List.any_eq_true] at hkill
    obtain ⟨fm, hfm_mem, hfm_kill⟩ := hkill
    obtain ⟨fc, hfc_mem, rfl⟩ := List.mem_map.mp hfm_mem
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hfc_mem
    obtain ⟨hcard, htree⟩ := forestKills_tree hl' ho' (unpackForest9 (fTab.get idx)) (hfvalid _ hfc_mem) hfm_kill
    have h := (card_le_largestInducedTreeSize htree).trans ht
    rw [hcard, length_flatten_unpackForest9] at h; omega
  · have hsurv : m ∈ (validCanonMasks true r0 12 bigRootU).filter
        (fun m => !((bigRootForests.map fun idx => unpackForest9 (fTab.get idx)).map (·.map compMask)).any fun fm => forestKillsMask fm m) := by
      rw [List.mem_filter]; exact ⟨hm_cand, by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact hkill⟩
    rw [bigRoot_surv_ok] at hsurv
    have hm_ne1765 : m ≠ 1765 := by
      intro hm1765
      have hb : ∀ k < 12, G.Adj y (f' k) ↔ (1765 : ℕ).testBit k = true := by
        intro k hk
        rw [← hm1765]
        have h := observe_bit (G := G) f' y 12 k
        dsimp only [m]
        simpa [hk] using h.symm
      have hne_of_mem2911 : ∀ z ∈ ({v 2, w 4, w 5, w 6} : Finset V), y ≠ z := fun z hz => by
        rw [← hf2911] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (ho' 2 (by omega)).symm
        · exact (ho' 9 (by omega)).symm
        · exact (ho' 10 (by omega)).symm
        · exact (ho' 11 (by omega)).symm
      have hyv : ∀ i : Fin 5, y ≠ v i := fun i => by
        fin_cases i
        · exact (hf0 ▸ ho' 0 (by omega)).symm
        · exact (hf1 ▸ ho' 1 (by omega)).symm
        · exact hne_of_mem2911 (v 2) (by simp)
        · exact (hf3 ▸ ho' 3 (by omega)).symm
        · exact (hf4 ▸ ho' 4 (by omega)).symm
      have hyw : ∀ a : Fin 7, y ≠ w a := fun a => by
        fin_cases a
        · have : w 0 ∈ ({f' 5, f' 6} : Finset V) := by rw [hf56]; simp
          rcases mem_insert.mp this with h | h
          · exact (h ▸ ho' 5 (by omega)).symm
          · exact ((mem_singleton.mp h) ▸ ho' 6 (by omega)).symm
        · have : w 1 ∈ ({f' 5, f' 6} : Finset V) := by rw [hf56]; simp
          rcases mem_insert.mp this with h | h
          · exact (h ▸ ho' 5 (by omega)).symm
          · exact ((mem_singleton.mp h) ▸ ho' 6 (by omega)).symm
        · have : w 2 ∈ ({f' 7, f' 8} : Finset V) := by rw [hf78]; simp
          rcases mem_insert.mp this with h | h
          · exact (h ▸ ho' 7 (by omega)).symm
          · exact ((mem_singleton.mp h) ▸ ho' 8 (by omega)).symm
        · have : w 3 ∈ ({f' 7, f' 8} : Finset V) := by rw [hf78]; simp
          rcases mem_insert.mp this with h | h
          · exact (h ▸ ho' 7 (by omega)).symm
          · exact ((mem_singleton.mp h) ▸ ho' 8 (by omega)).symm
        · exact hne_of_mem2911 (w 4) (by simp)
        · exact hne_of_mem2911 (w 5) (by simp)
        · exact hne_of_mem2911 (w 6) (by simp)
      have hv0_adj : G.Adj y (v 0) := hf0 ▸ (hb 0 (by omega)).mpr (by decide)
      have hnv1 : ¬ G.Adj y (v 1) := by rw [← hf1, hb 1 (by omega)]; decide
      have hnv3 : ¬ G.Adj y (v 3) := by rw [← hf3, hb 3 (by omega)]; decide
      have hnv4 : ¬ G.Adj y (v 4) := by rw [← hf4, hb 4 (by omega)]; decide
      have ha2 : G.Adj y (f' 2) := (hb 2 (by omega)).mpr (by decide)
      have ha5 : G.Adj y (f' 5) := (hb 5 (by omega)).mpr (by decide)
      have ha6 : G.Adj y (f' 6) := (hb 6 (by omega)).mpr (by decide)
      have ha7 : G.Adj y (f' 7) := (hb 7 (by omega)).mpr (by decide)
      have ha8 : ¬ G.Adj y (f' 8) := by rw [hb 8 (by omega)]; decide
      have ha9 : G.Adj y (f' 9) := (hb 9 (by omega)).mpr (by decide)
      have ha10 : G.Adj y (f' 10) := (hb 10 (by omega)).mpr (by decide)
      have ha11 : ¬ G.Adj y (f' 11) := by rw [hb 11 (by omega)]; decide
      have hw0_adj : G.Adj y (w 0) := by
        have : w 0 ∈ ({f' 5, f' 6} : Finset V) := by rw [hf56]; simp
        rcases mem_insert.mp this with h | h
        · exact h ▸ ha5
        · exact (mem_singleton.mp h) ▸ ha6
      have hw1_adj : G.Adj y (w 1) := by
        have : w 1 ∈ ({f' 5, f' 6} : Finset V) := by rw [hf56]; simp
        rcases mem_insert.mp this with h | h
        · exact h ▸ ha5
        · exact (mem_singleton.mp h) ▸ ha6
      have hne78 : f' 7 ≠ f' 8 := fun h => by have := hl'.inj 7 (by omega) 8 (by omega) h; omega
      have hw23 : (G.Adj y (w 2) ∧ ¬ G.Adj y (w 3)) ∨ (¬ G.Adj y (w 2) ∧ G.Adj y (w 3)) := by
        have hmem7 : f' 7 ∈ ({w 2, w 3} : Finset V) := by rw [← hf78]; simp
        have hmem8 : f' 8 ∈ ({w 2, w 3} : Finset V) := by rw [← hf78]; simp
        simp only [mem_insert, mem_singleton] at hmem7 hmem8
        rcases hmem7 with h7 | h7 <;> rcases hmem8 with h8 | h8
        · exact (hne78 (h7.trans h8.symm)).elim
        · left; exact ⟨h7 ▸ ha7, h8 ▸ ha8⟩
        · right; exact ⟨h8 ▸ ha8, h7 ▸ ha7⟩
        · exact (hne78 (h7.trans h8.symm)).elim
      have hall_other : ∀ z ∈ ({v 2, w 4, w 5, w 6} : Finset V), z ≠ f' 11 → G.Adj y z := by
        intro z hz hne
        rw [← hf2911] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ha2
        · exact ha9
        · exact ha10
        · exact (hne rfl).elim
      have h11 : f' 11 ∈ ({v 2, w 4, w 5, w 6} : Finset V) := by rw [← hf2911]; simp
      simp only [mem_insert, mem_singleton] at h11
      have h2456 : (G.Adj y (v 2) ∧
            ((G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ ¬ G.Adj y (w 6)) ∨
             (G.Adj y (w 4) ∧ ¬ G.Adj y (w 5) ∧ G.Adj y (w 6)) ∨
             (¬ G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ G.Adj y (w 6)))) ∨
          (¬ G.Adj y (v 2) ∧ G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ G.Adj y (w 6)) := by
        rcases h11 with h11 | h11 | h11 | h11
        · right
          refine ⟨h11 ▸ ha11,
            hall_other (w 4) (by simp) (by rw [h11]; exact hwout 4 2),
            hall_other (w 5) (by simp) (by rw [h11]; exact hwout 5 2),
            hall_other (w 6) (by simp) (by rw [h11]; exact hwout 6 2)⟩
        · left
          refine ⟨hall_other (v 2) (by simp) (by rw [h11]; exact (hwout 4 2).symm),
            Or.inr (Or.inr ⟨h11 ▸ ha11,
              hall_other (w 5) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this),
              hall_other (w 6) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this)⟩)⟩
        · left
          refine ⟨hall_other (v 2) (by simp) (by rw [h11]; exact (hwout 5 2).symm),
            Or.inr (Or.inl ⟨hall_other (w 4) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this),
              h11 ▸ ha11,
              hall_other (w 6) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this)⟩)⟩
        · left
          refine ⟨hall_other (v 2) (by simp) (by rw [h11]; exact (hwout 6 2).symm),
            Or.inl ⟨hall_other (w 4) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this),
              hall_other (w 5) (by simp) (by rw [h11]; exact fun h => by have := hw h; simp at this),
              h11 ▸ ha11⟩⟩
      exact hno1765 y hyv hyw hv0_adj hnv1 hnv3 hnv4 ⟨hw0_adj, hw1_adj, hw23, h2456⟩
    have hl13 : Labelled G (extend r0 12 m) 13 (more f' 12 y) := labelled_more hl' ho'
    have hc5' : ∀ i j : Fin 5, edge (extend r0 12 m) i.val j.val = true ↔ j = i + 1 ∨ i = j + 1 := by
      intro i j; rw [edge_extend_lt r0 (by omega) (by omega)]; exact seedRowsDom7_c5 _ i j
    have hm_cases : m = 5 ∨ m = 517 ∨ m = 1541 ∨ m = 3589 ∨ m = 645 ∨ m = 1669 ∨ m = 3717 ∨ m = 1925 ∨ m = 3973 ∨ m = 549 ∨ m = 1573 ∨ m = 3621 ∨ m = 165 ∨ m = 677 ∨ m = 1701 ∨ m = 3749 ∨ m = 933 ∨ m = 1957 ∨ m = 1637 ∨ m = 3685 ∨ m = 741 ∨ m = 1765 ∨ m = 485 ∨ m = 997 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsurv; exact hsurv
    rcases hm_cases with hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt0
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt1
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt2
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt3
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt4
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt5
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt6
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt7
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt8
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt9
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt10
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt11
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt12
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt13
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt14
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt15
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt16
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt17
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt18
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt19
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt20
    · exact (hm_ne1765 hm_eq).elim
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt22
    · rw [hm_eq] at hl13 hc5'
      exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) hc5' hl13 bigBt23

end

end OMA

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  exact OMA.solve_target
