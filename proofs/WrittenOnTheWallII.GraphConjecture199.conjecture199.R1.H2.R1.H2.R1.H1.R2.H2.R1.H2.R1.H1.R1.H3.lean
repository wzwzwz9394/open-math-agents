import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-!
Conjecture 199 k = 7 dominating pentagons, intersection size 2 non-extremal seeds.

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

private def fTab_0 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1806288644254b) (.L 0x958d40df0)) (.N (.L 0x1008005823a56a) (.L 0x88cb1a1d0))) (.N (.N (.L 0x180b4808d114c8) (.L 0x180a401a231d2b)) (.N (.L 0x182b515c63a120) (.L 0x18062808352ce9)))) (.N (.N (.N (.L 0x1335cf8112c) (.L 0x6386532d0a)) (.N (.L 0x18094002532d87) (.L 0x180a3808c81509))) (.N (.N (.L 0x94ea1a5cf) (.L 0x992b19dd0)) (.L 0x180b309a74254c)))) (.N (.N (.N (.N (.L 0x32256c2b8c7) (.L 0x2690c74bd4b)) (.N (.L 0x1e094184071d4b) (.L 0x18062818359d0a))) (.N (.N (.L 0x180b4808c688ca) (.L 0x18083802c1154b)) (.L 0x7196c189af))) (.N (.N (.N (.L 0x1135e87112c) (.L 0x1f0a49cc50118b)) (.N (.L 0x18094002252d87) (.L 0x10050106b11d2a))) (.N (.N (.L 0x688a71a9d0) (.L 0x91af8446e)) (.L 0x7996c3b44a))))) (.N (.N (.N (.N (.N (.L 0x714c750d2b) (.L 0x1806280833a14b)) (.N (.L 0x18072808a688c8) (.L 0x110dae2218f))) (.N (.N (.L 0x1336081912c) (.L 0x180a401a531d2b)) (.L 0x12994321d09))) (.N (.N (.N (.L 0x180b5008c708c9) (.L 0xb0a658df0)) (.N (.L 0x18094044653087) (.L 0x180628183588e8))) (.N (.N (.L 0x150de44b1b0) (.L 0x698e95b90a)) (.L 0x1c0a49c04708c8)))) (.N (.N (.N (.N (.L 0x1f0a4a0e201185) (.L 0x918f4a8e8)) (.N (.L 0x1e09418406154b) (.L 0x956e40df0))) (.N (.N (.L 0x94c75386f) (.L 0x1807101e53214b)) (.L 0x23c6531d2a))) (.N (.N (.N (.L 0x94ef48dd0) (.L 0x1806288644254c)) (.N (.L 0x133e1148dae) (.L 0x1e0839840230ad))) (.N (.N (.L 0x1114c74a964) (.L 0x635c232d2a)) (.L 0x91cf8446d)))))) (.N (.N (.N (.N (.N (.N (.L 0x1826288684a960) (.L 0x182b309e53a540)) (.N (.L 0x40343401298eb) (.L 0xb0465bce8))) (.N (.N (.L 0x21b4895b0c7) (.L 0x14b5e77110c)) (.N (.L 0x180b5008c714c9) (.L 0x1033b1ae004cb)))) (.N (.N (.N (.L 0x1807301832892b) (.L 0x14b5c78110c)) (.N (.L 0x956c78dae) (.L 0x2790e84a96c))) (.N (.N (.L 0x918d52d09) (.L 0x688a658d0a)) (.L 0x94cb63470)))) (.N (.N (.N (.N (.L 0x2035be00714c7) (.L 0x180628c874298b)) (.N (.L 0x1c094180453ca7) (.L 0x89633b9f0))) (.N (.N (.L 0x13adb01912c) (.L 0x1809309c42a98b)) (.L 0x1339f040c87))) (.N (.N (.N (.L 0x152daf7112c) (.L 0x94c958ce8)) (.N (.L 0x1fcb5250730804) (.L 0x90453212a))) (.N (.N (.L 0x132daf80c8c) (.L 0x1007005822994b)) (.L 0x150de43a12e))))) (.N (.N (.N (.N (.N (.L 0x1807301832a12a) (.L 0x110e043a12e)) (.N (.L 0x94c74ada3) (.L 0x1f8a49cc51018b))) (.N (.N (.L 0x180b4008c818e9) (.L 0x996f40dd0)) (.L 0x1c0941c01114ca))) (.N (.N (.N (.L 0x180b481a2298e8) (.L 0x1335c71be11)) (.N (.L 0x1806280836092a) (.L 0x18092818b818e8))) (.N (.N (.L 0x1807101857192b) (.L 0x12b5f040c8c)) (.L 0x180a481c22ad87)))) (.N (.N (.N (.N (.L 0x1f0b520e601185) (.L 0x1f8a4a0e51008b)) (.N (.L 0x100800482298ea) (.L 0x1f2a4a0e622d82))) (.N (.N (.L 0x180a30185788e9) (.L 0x794cb70870)) (.L 0x180a489c85b087))) (.N (.N (.N (.L 0x180b4808d1150a) (.L 0x148db02218e)) (.N (.L 0x994c1b5d0) (.L 0x10872298d704c9))) (.N (.N (.L 0x100710c884b1a6) (.L 0x88ca5b8e8)) (.L 0x180b5008d118e9)))))))
private def fTab_1 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1f0a41cc201185) (.L 0x102c1a96f2b4c0)) (.N (.L 0x1f09418a20114b) (.L 0x148e04431af))) (.N (.N (.L 0x131d4e2212c) (.L 0x180628c874254c)) (.N (.L 0x1806288674256c) (.L 0x1007004453214b)))) (.N (.N (.N (.L 0x714c740d4b) (.L 0x32212a638a6)) (.N (.L 0x94cc38dae) (.L 0x180a4116c694c7))) (.N (.N (.L 0x180b5008d114e9) (.L 0x180a401a2298eb)) (.L 0x180b3008c6950a)))) (.N (.N (.N (.N (.L 0x15b6044258e) (.L 0x182b2886742540)) (.N (.L 0x10020394b81909) (.L 0x10050306b11d2a))) (.N (.N (.L 0x1809404453296c) (.L 0x6997050dcf)) (.L 0x102a230ef29922))) (.N (.N (.N (.L 0x1c07314041894b) (.L 0x1335d038c8c)) (.N (.L 0xbe1140dae) (.L 0x18061018b71d09))) (.N (.N (.L 0x694c772c70) (.L 0x100610c884a98b)) (.L 0x180a101e642587))))) (.N (.N (.N (.N (.N (.L 0x1f0b51cc201185) (.L 0x11186e810e9)) (.N (.L 0x1e2b51cc21a120) (.L 0x148da43a18f))) (.N (.N (.L 0x918d82d09) (.L 0x18091008b7990a)) (.L 0x18094002532987))) (.N (.N (.N (.L 0x20353e00714c7) (.L 0x1f8a4a0e61008b)) (.N (.L 0x1eeb5250761440) (.L 0x1807101e64254b))) (.N (.N (.L 0x180b4808f2990a) (.L 0x794c758c4a)) (.L 0x714cb60d2a)))) (.N (.N (.N (.N (.L 0x1335d08a46f) (.L 0x6384531d2b)) (.N (.L 0x10070306552dae) (.L 0x10080118d298e9))) (.N (.N (.L 0x694ca7406f) (.L 0x18071018f2a12b)) (.L 0x88cb69d09))) (.N (.N (.N (.L 0x94d040dcf) (.L 0x1806288643a98b)) (.N (.L 0x1806280836092b) (.L 0x100a0044532c67))) (.N (.N (.L 0x140a1a001298eb) (.L 0x180a401e531d2b)) (.L 0x2190ea5c0a6)))))) (.N (.N (.N (.N (.N (.N (.L 0x1032212c099ae) (.L 0x1029230ee2a162)) (.N (.L 0x10050114f31d09) (.L 0x635622992a))) (.N (.N (.L 0x1c2a3944e32160) (.L 0x186b495c63a040)) (.N (.L 0x7998e10db0) (.L 0x1c2b5204d29d20)))) (.N (.N (.N (.L 0x918e52d09) (.L 0x20353e00714cb)) (.N (.L 0x18094044553087) (.L 0x26b8c92214c))) (.N (.N (.L 0x15b9f02218d) (.L 0x992b1a1d0)) (.L 0x94cb63603)))) (.N (.N (.N (.N (.L 0x714c782c6f) (.L 0x1f0a4a0e20118b)) (.N (.L 0x1007134864258e) (.L 0xa563439f0))) (.N (.N (.L 0x102a23cc74b0a2) (.L 0x180a4008c688c7)) (.L 0x110dcf21d09))) (.N (.N (.N (.L 0x88a71b9f0) (.L 0x180a481c22990b)) (.N (.L 0x12b9f089c6d) (.L 0x1114c84b144))) (.N (.N (.L 0x688a638dcf) (.L 0x180a4808c698e8)) (.L 0x11196d21d09))))) (.N (.N (.N (.N (.N (.L 0x2386531d2b) (.L 0x72d83135f0)) (.N (.L 0x203435e0094eb) (.L 0x180a489c742c8c))) (.N (.N (.L 0x2694ec7912b) (.L 0x957038dcf)) (.L 0x94cb635e3))) (.N (.N (.N (.L 0x102a238e95b0a2) (.L 0x1591ae1a191)) (.N (.L 0x1f8b525051008c) (.L 0x180a4008c688a9))) (.N (.N (.L 0x180b5008d29d09) (.L 0x180a389e532164)) (.L 0x94cc6a470)))) (.N (.N (.N (.N (.L 0x110dae22590) (.L 0x1806280835a12a)) (.N (.L 0x88a619d09) (.L 0x153c87431b0))) (.N (.N (.L 0x956373e11) (.L 0x18071018f2a14b)) (.L 0x180a491877150b))) (.N (.N (.N (.L 0x694f058dcf) (.L 0x2034be00714cb)) (.N (.L 0x12a96e21d09) (.L 0x110dcf21d8d))) (.N (.N (.L 0x1f2b51cc510d00) (.L 0x180a481a229d0b)) (.L 0x20d8d52ca6)))))))
private def fTab_2 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x100610c8952d85) (.L 0x998d48df0)) (.N (.L 0x90a638d48) (.L 0x788a658e0e))) (.N (.N (.L 0x180a38185708c9) (.L 0x180628c874258b)) (.N (.L 0xa96c3b909) (.L 0x10070048229909)))) (.N (.N (.N (.L 0x13b5d048c8c) (.L 0x180838024608c9)) (.N (.L 0x1c0941c012094b) (.L 0x180a409a532c8c))) (.N (.N (.L 0x694ca73c70) (.L 0x1f0a4a0c20118b)) (.L 0x1808101e54a987)))) (.N (.N (.N (.N (.L 0x1f0b4a0c201185) (.L 0x1007004822992a)) (.N (.L 0x129d6c1a9b0) (.L 0x60d623a12a))) (.N (.N (.L 0x111d4e2212c) (.L 0x698eb1b9f0)) (.L 0x2690a753ccb))) (.N (.N (.N (.L 0x918d7ad09) (.L 0x1f0a4a0e50118b)) (.N (.L 0x10471d090adf0) (.L 0x18051018b8190a))) (.N (.N (.L 0x18071008e3254b) (.L 0x12a9af1910c)) (.L 0x180a481c642d87))))) (.N (.N (.N (.N (.N (.L 0x1009011c229d0a) (.L 0x1028230f02a562)) (.N (.L 0x18072808b688c8) (.L 0x150daf21d8e))) (.N (.N (.L 0x102623cea5b0a2) (.L 0x180a4018d11d2b)) (.L 0x90cb69d09))) (.N (.N (.N (.L 0x1135d04bc8c) (.L 0x714cb8286f)) (.N (.L 0x1deb4a0ec31440) (.L 0x18093018b7150a))) (.N (.N (.L 0x180b4808f298e8) (.L 0x180a1018f3a12b)) (.L 0x996c1a1b0)))) (.N (.N (.N (.N (.L 0x13b5c81be11) (.L 0x714c958d0a)) (.N (.L 0x1e08398406154b) (.L 0x102b10de92b8c0))) (.N (.N (.L 0x90a753909) (.L 0x1807101e54254b)) (.L 0x1809404455b087))) (.N (.N (.N (.L 0x90a638dcf) (.L 0x1806288643a18b)) (.N (.L 0x1f0b5250501187) (.L 0x90453212d))) (.N (.N (.L 0x18062808358909) (.L 0x788a658d0a)) (.L 0x12a9cf80c87)))))) (.N (.N (.N (.N (.N (.N (.L 0x1f0b520c201185) (.L 0x1029230ee32142)) (.N (.L 0x1114c74ad84) (.L 0x1808384a652c8c))) (.N (.N (.L 0x1f0b524e601185) (.L 0x918d7a8e8)) (.N (.L 0x180b5008c71909) (.L 0x1007088a642564)))) (.N (.N (.N (.L 0x1807308644ad85) (.L 0x1005010623a12a)) (.N (.L 0x180628c874254b) (.L 0x1f8a4a0e61018b))) (.N (.N (.L 0x180b5008c688c9) (.L 0x1809281901190a)) (.L 0x794cc68870)))) (.N (.N (.N (.N (.L 0x1335d120df0) (.L 0x1f8941cc51008c)) (.N (.L 0x10071348642585) (.L 0x6952b73c70))) (.N (.N (.L 0x180a391c64ad85) (.L 0x1c2b498ae3a140)) (.L 0x15b9f04b487))) (.N (.N (.N (.L 0x180a1018579d2b) (.L 0x18083802c1194b)) (.N (.L 0x1f0a498a201187) (.L 0x1c2b514433a120))) (.N (.N (.L 0x150c89635f0) (.L 0x1026238a742982)) (.L 0x15308773d09))))) (.N (.N (.N (.N (.N (.L 0x1f8b520e610185) (.L 0x7156c6bc70)) (.N (.L 0x129d2b229a8) (.L 0x14a964638e8))) (.N (.N (.L 0x152db07112c) (.L 0x688a658dcf)) (.L 0x714cb6346f))) (.N (.N (.N (.L 0x102a238c742582) (.L 0x148dae8910c)) (.N (.L 0x180a101e84ad87) (.L 0x180a389e84ac8c))) (.N (.N (.L 0x60cae808c7) (.L 0x203221812b5f0)) (.L 0x10090044532987)))) (.N (.N (.N (.N (.L 0x180940024608c7) (.L 0x18062808359d0a)) (.N (.L 0x18072808352c48) (.L 0x1136077110c))) (.N (.N (.L 0x694ce58df0) (.L 0x94c95ba03)) (.L 0x180b3008d114e8))) (.N (.N (.N (.L 0x90a71b9f0) (.L 0x708c85c12a)) (.N (.L 0x7956c7406d) (.L 0x100610c874b0ae))) (.N (.N (.L 0x1c0938804634ae) (.L 0x18061018e29d09)) (.L 0x7194b63449)))))))
private def fTab_3 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x180940024618eb) (.L 0x18262886742960)) (.N (.L 0x94c74ac6d) (.L 0x918d7c12a))) (.N (.N (.L 0x1807308644254c) (.L 0x100510c874a98b)) (.N (.L 0x180b509c63a12c) (.L 0x88ca58d8d)))) (.N (.N (.N (.L 0x714c748d4b) (.L 0x1806288643a58b)) (.N (.L 0x1f09418a201187) (.L 0x60d6f124a6))) (.N (.N (.L 0x269d2e2296c) (.L 0x1808380222a54b)) (.L 0x10080044532d87)))) (.N (.N (.N (.N (.L 0x102a240c75b0a2) (.L 0x180628c884a98b)) (.N (.L 0x100610c884b1c7) (.L 0x18091018b7190a))) (.N (.N (.L 0x180b4008c81d2a) (.L 0x18093116e29d0c)) (.L 0x1129843bd09))) (.N (.N (.N (.L 0x112daf7112c) (.L 0x12b5cf8110c)) (.N (.L 0x15be08710e9) (.L 0x688c75bd2a))) (.N (.N (.L 0x1807300831212a) (.L 0x180a481a231d0b)) (.L 0x714cb63603))))) (.N (.N (.N (.N (.N (.L 0x10090044531d4b) (.L 0x1029230ee2a142)) (.N (.L 0x204531c1118e9) (.L 0x150da43b1cf))) (.N (.N (.L 0x180b4159031d2a) (.L 0x6952b78dd0)) (.L 0x1809400253296c))) (.N (.N (.N (.L 0x1009011a229d0a) (.L 0x1f8a4a0e61008c)) (.N (.L 0x182b309c53a120) (.L 0x18093018b708aa))) (.N (.N (.L 0x88a75b909) (.L 0x110daf22190)) (.L 0x1009004453296c)))) (.N (.N (.N (.N (.L 0x13b5d148df0) (.L 0x714c758d0a)) (.N (.L 0x10070306552c48) (.L 0x1f2a41cc522d82))) (.N (.N (.L 0x180a3008f3a12b) (.L 0x94c95b870)) (.L 0x18262886742540))) (.N (.N (.N (.L 0x694c77ac6e) (.L 0x1f0a4a0e60118b)) (.N (.L 0x958e40db0) (.L 0x1c294188a5b0a2))) (.N (.N (.L 0x40453022298e9) (.L 0x18061008b71509)) (.L 0x180a489c533087)))))) (.N (.N (.N (.N (.N (.N (.L 0x13b5cf40c8c) (.L 0x110c87425d0)) (.N (.L 0x90463a550) (.L 0x1808384c952c8c))) (.N (.N (.L 0x180b4808c698e8) (.L 0x1806288643a12c)) (.L 0x150df021d09))) (.N (.N (.N (.L 0x10e733d2a59440) (.L 0x1f0a418a20118b)) (.N (.L 0x1826288674a960) (.L 0x7992a5b847))) (.N (.N (.L 0x1335f048c8c) (.L 0x180a101e53a12b)) (.L 0x180a481c22a187)))) (.N (.N (.N (.N (.L 0x1fcb5250728804) (.L 0x1806280835892a)) (.N (.L 0x1807308644258e) (.L 0x6952b7406f))) (.N (.N (.L 0x15b8884b1b0) (.L 0x180c2044a6bce8)) (.L 0x150dc43a12f))) (.N (.N (.N (.L 0x694ca78dd0) (.L 0x180a4818e1190b)) (.N (.L 0x102619d8d71620) (.L 0x2190e84b165))) (.N (.N (.L 0x688a638d4b) (.L 0x148df02218d)) (.L 0x180a411877992b))))) (.N (.N (.N (.N (.N (.L 0x1135c87912c) (.L 0xa983435f0)) (.N (.L 0x1114c96288e) (.L 0x62de23a12a))) (.N (.N (.L 0x102723cc8530a2) (.L 0x694cb7a86e)) (.L 0x18094002232987))) (.N (.N (.N (.L 0x180b4808c69d0a) (.L 0x18083844532564)) (.N (.L 0x8192b6384a) (.L 0x180a489a542c8c))) (.N (.N (.L 0x18061018581d2a) (.L 0x180a4008c688a7)) (.L 0x1809101e642987)))) (.N (.N (.N (.N (.L 0x1335d048c8c) (.L 0x18083802c1152b)) (.N (.L 0x18094002652d87) (.L 0x180a4116c698e9))) (.N (.N (.L 0x95434b9f0) (.L 0x18092808b818ea)) (.L 0x18072044a73d09))) (.N (.N (.N (.L 0x180940022298ea) (.L 0x6344531d2b)) (.N (.L 0x18062808311d09) (.L 0x94c952c67))) (.N (.N (.L 0x918d788e9) (.L 0x18051008b818ea)) (.L 0x180b5008c688c8)))))))
private def fTab_4 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x88a638d09) (.L 0x7156c6c06f)) (.N (.L 0xb0463a56a) (.L 0x788cb1a9d0))) (.N (.N (.L 0x180a3808e3212b) (.L 0x26992e2214c)) (.N (.L 0x1eeb52507618a0) (.L 0x88a652c6c)))) (.N (.N (.N (.L 0x20322581335d0) (.L 0x1535e43a18e)) (.N (.L 0x1f0b520a201187) (.L 0x12a9b01910c))) (.N (.N (.L 0x94ea1a1cf) (.L 0x18093018e114e8)) (.L 0x1c0a49c0e1190b)))) (.N (.N (.N (.N (.L 0x1535c87912c) (.L 0x10469d090a9cf)) (.N (.L 0x100610d2f29d4b) (.L 0x62e023a12a))) (.N (.N (.L 0x1c07314041892a) (.L 0x22df0114c9)) (.L 0x1f0b520c201187))) (.N (.N (.N (.L 0x1535e87112c) (.L 0x180838024608a9)) (.N (.L 0x91f019d09) (.L 0x18051018b818e9))) (.N (.N (.L 0x18071008e3214b) (.L 0x12a9af80c8c)) (.L 0x18094002552d87))))) (.N (.N (.N (.N (.N (.L 0x18094002531d4b) (.L 0x1808100902992b)) (.N (.L 0x1807308644258b) (.L 0x12b5cf38c8c))) (.N (.N (.L 0x1136087912c) (.L 0x180a4018d31d2b)) (.L 0x12996d21d09))) (.N (.N (.N (.L 0x180b5008c718e9) (.L 0x94c95c06f)) (.N (.L 0x1809404a653087) (.L 0x18093018b708a7))) (.N (.N (.L 0x180b481e2298e8) (.L 0x694c95b870)) (.L 0x180b2808c8190a)))) (.N (.N (.N (.N (.L 0x1f8b5250710185) (.L 0x1f8a4a0e62808c)) (.N (.L 0x1807301832a96d) (.L 0x996e40df0))) (.N (.N (.L 0x694c772c6f) (.L 0x88c95b8e8)) (.L 0x18094044a5b087))) (.N (.N (.N (.L 0x94c75406e) (.L 0x102623ca742982)) (.N (.L 0x1806288674254c) (.L 0x1e09418402316d))) (.N (.N (.L 0x100610c884a985) (.L 0xb0465b8e8)) (.L 0x24065308e9)))))) (.N (.N (.N (.N (.N (.N (.L 0x1f0941cc201185) (.L 0x182b509a531d20)) (.N (.L 0x94eb7206d) (.L 0x2034b9e0694cb))) (.N (.N (.L 0x1e77a54b31440) (.L 0x102922dc532982)) (.N (.L 0x1f0b524c501187) (.L 0x1c2b51867635c0)))) (.N (.N (.N (.L 0x271d2f2296c) (.L 0x32214c5b8a6)) (.N (.L 0x13296e21d09) (.L 0x1f8a41cc51018b))) (.N (.N (.L 0x180b5008c69d09) (.L 0x94cb72070)) (.L 0x94cc6a070)))) (.N (.N (.N (.N (.L 0x1f0b49cc201185) (.L 0x1f8a49cc51008c)) (.N (.L 0x1807289a43212a) (.L 0x952b73e03))) (.N (.N (.L 0x180730c8852d85) (.L 0x100510c874298b)) (.L 0x12b9f048c87))) (.N (.N (.N (.L 0x688a853d2b) (.L 0x14b5d043c8c)) (.N (.L 0x180a491902990b) (.L 0x1806288643a12b))) (.N (.N (.L 0x112daf8388c) (.L 0x32254c5b4a6)) (.L 0x1535e43a1d0))))) (.N (.N (.N (.N (.N (.L 0x1f8b4a0e610185) (.L 0x180b3008f114ea)) (.N (.L 0x94c75b503) (.L 0x18083844552c8c))) (.N (.N (.L 0x13adb07112c) (.L 0x94c95c06e)) (.L 0x180a101c84ad87))) (.N (.N (.N (.L 0x269d4e2256c) (.L 0x10322191099ae)) (.N (.L 0x1809400222a987) (.L 0x799095b84a))) (.N (.N (.L 0x23c6531d2b) (.L 0x148daf8110c)) (.L 0x2386531d2a)))) (.N (.N (.N (.N (.L 0x180a389e432185) (.L 0x1f8941cc51008b)) (.N (.L 0x18062808352dae) (.L 0x153e043a18d))) (.N (.N (.L 0x180a3018579d0b) (.L 0x18071018f4254b)) (.L 0x180a4808e2990b))) (.N (.N (.N (.L 0x94f040dcf) (.L 0x150da43a190)) (.N (.L 0x99871b5d0) (.L 0x918e11909))) (.N (.N (.L 0x104531ae088e9) (.L 0x788a658dd0)) (.L 0x180b5008d114c7)))))))
private def fTab_5 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1c27314434a960) (.L 0x12a96d21d09)) (.N (.L 0x1e094184023165) (.L 0x32212a635f0))) (.N (.N (.L 0x102510dca33ce0) (.L 0x180a4008c698e9)) (.N (.L 0x1f0b524a201187) (.L 0x1f09398a20114b)))) (.N (.N (.N (.L 0x180940024114eb) (.L 0x180838024614c9)) (.N (.L 0x1806280836094b) (.L 0x2710e84a96c))) (.N (.N (.L 0x180b501a531d09) (.L 0x18081018f29d4b)) (.L 0x180a481c242d87)))) (.N (.N (.N (.N (.L 0x1535c88112c) (.L 0x100510c874254c)) (.N (.L 0x1114c95b1c4) (.L 0x60d6e124a6))) (.N (.N (.L 0x102723cca5b0a2) (.L 0x100610c874254c)) (.L 0x110dc43a5f0))) (.N (.N (.N (.L 0x13adaf1912c) (.L 0x231d011d0a)) (.N (.L 0x150de43a130) (.L 0x18061018b714e9))) (.N (.N (.L 0x694c772870) (.L 0x9190128e8)) (.L 0x714cb63470))))) (.N (.N (.N (.N (.N (.L 0x180940024298eb) (.L 0x11146e810e9)) (.N (.L 0x100a004474ada8) (.L 0xb1ae7c068))) (.N (.N (.L 0x102623ce9530a2) (.L 0x6952b7c06e)) (.L 0x10080044552d87))) (.N (.N (.N (.L 0x694c750d2b) (.L 0x18093009029d0a)) (.N (.L 0x1eeb5250761840) (.L 0x18093018b7090a))) (.N (.N (.L 0x180b5008d298e9) (.L 0x150de43a18d)) (.L 0x1809101e53296c)))) (.N (.N (.N (.N (.L 0x1335d08b06f) (.L 0x1f08398a20118b)) (.N (.L 0x203435c0094eb) (.L 0x1c2b314433a120))) (.N (.N (.L 0x60cae7a8c7) (.L 0x18093008b714e8)) (.L 0x180b311a53a12a))) (.N (.N (.N (.L 0x94c753c6e) (.L 0x100610c874298b)) (.N (.L 0x88cc1b5d0) (.L 0x180b30183288e9))) (.N (.N (.L 0x9182298e9) (.L 0x180a4818d29d0b)) (.L 0x152dae790e9)))))) (.N (.N (.N (.N (.N (.N (.L 0x18073086452d85) (.L 0x90cb79d09)) (.N (.L 0x18073086442590) (.L 0x639622992a))) (.N (.N (.L 0x100610c884ad85) (.L 0x153887431af)) (.N (.L 0x994c7406d) (.L 0x186b515c742440)))) (.N (.N (.N (.L 0x180b509c531d2c) (.L 0x1806281831212a)) (.N (.L 0x1114c321d09) (.L 0x1c2b314433a140))) (.N (.N (.L 0x13b5f040c8c) (.L 0x180c2044a69de8)) (.L 0x180b309a53a12c)))) (.N (.N (.N (.N (.L 0x94c78246f) (.L 0x10321d0c095ae)) (.N (.L 0x1c2b5144d31d00) (.L 0x88c95c1cf))) (.N (.N (.L 0x15ba044258d) (.L 0x13254e21d0c)) (.L 0x110dcf21d30))) (.N (.N (.N (.L 0x60caf128c7) (.L 0x1808380223254b)) (.N (.L 0x994c1b5d1) (.L 0x1806288643a12a))) (.N (.N (.L 0x94c750dcf) (.L 0x180a4808c688c8)) (.L 0x180a41187794c9))))) (.N (.N (.N (.N (.N (.L 0x13b5c81912c) (.L 0x994c6be03)) (.N (.L 0x1114c95b08e) (.L 0x18083844532c8c))) (.N (.N (.L 0x180a389c43212c) (.L 0x94c95bc6e)) (.L 0x180a101c542587))) (.N (.N (.N (.L 0x2694ea7112b) (.L 0x10343e110adae)) (.N (.L 0x180838024114ca) (.L 0x180a489a642c8c))) (.N (.N (.L 0x180b481e22990a) (.L 0x1809309c42a18b)) (.L 0x1f0b4a0c501187)))) (.N (.N (.N (.N (.L 0x1335d040c8c) (.L 0x1f09398a20118b)) (.N (.L 0x1008004453296c) (.L 0x180a409a53ac8c))) (.N (.N (.L 0x88a75c109) (.L 0x18071018f3214b)) (.L 0x714c860d2a))) (.N (.N (.N (.L 0x180b481a531d0a) (.L 0x694c958d0a)) (.N (.L 0x18062808311d2b) (.L 0x10321d8d099cf))) (.N (.N (.L 0x10482298d73c22) (.L 0x180a401e231d2b)) (.L 0x1809101c852d87)))))))
private def fTab_6 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1298ec19109) (.L 0x94cb6406f)) (.N (.L 0x1f08398a20114b) (.L 0x63dc232d0a))) (.N (.N (.L 0x180a381857190b) (.L 0x180a4008c688c9)) (.N (.L 0x794c860c49) (.L 0x94c952d83)))) (.N (.N (.N (.L 0x1114c719109) (.L 0x1806288643a54c)) (.N (.L 0x10080044652d87) (.L 0x180a409a74ac8c))) (.N (.N (.L 0x694ca73e03) (.L 0x63dc64ac48)) (.L 0x23c65308e8)))) (.N (.N (.N (.N (.L 0x1fcb4a0e628804) (.L 0x140722c222992a)) (.N (.L 0x20343600094eb) (.L 0x180628183588e9))) (.N (.N (.L 0x111d6f2212c) (.L 0x1033b9f0004cb)) (.L 0x102a230ef32562))) (.N (.N (.N (.L 0x180b4008c79d2a) (.L 0x1535f021d8e)) (.N (.L 0x1f0b4a0c201187) (.L 0x18061018b714e8))) (.N (.N (.L 0x94c772070) (.L 0x1809309c429d8b)) (.L 0x7190b6352a))))) (.N (.N (.N (.N (.N (.L 0x180b4808e29d0a) (.L 0x112dae810e9)) (.N (.L 0x180b38185688c8) (.L 0x110dae7910c))) (.N (.N (.L 0x18094002429d4b) (.L 0x18091008b798ea)) (.L 0x94ca60d09))) (.N (.N (.N (.L 0x150da44b1d0) (.L 0x94cb8206f)) (.N (.L 0x1deb520ec31440) (.L 0x18093018b708a8))) (.N (.N (.L 0x180b501a2298e9) (.L 0x180a1018f29d0b)) (.L 0x7996c189b0)))) (.N (.N (.N (.N (.L 0xb5c81be11) (.L 0x1806281833a12a)) (.N (.L 0x60caa5b526) (.L 0x26952e2214c))) (.N (.N (.L 0x94ce40df0) (.L 0x18093008b708a8)) (.L 0x91cf80ce9))) (.N (.N (.N (.L 0x2035b9e0694c7) (.L 0x102622de54a982)) (.N (.L 0x18062808360909) (.L 0x1e0941c40229a5))) (.N (.N (.L 0x1e2a398a21a120) (.L 0x180a4018f1192b)) (.L 0x152dae7c087)))))) (.N (.N (.N (.N (.N (.N (.L 0x110dae2212c) (.L 0x182b509a63a120)) (.N (.L 0x1c2b5144e31d00) (.L 0x1007094c952c8c))) (.N (.N (.L 0x180b4808c688e8) (.L 0x180a3808c79909)) (.N (.L 0x998e40db0) (.L 0x1c2b5244c29d00)))) (.N (.N (.N (.L 0x102723cc84ad82) (.L 0x94ca58df0)) (.N (.L 0x12996e21d09) (.L 0x22e053a12a))) (.N (.N (.L 0x180b5008c698e9) (.L 0x180928090118ea)) (.L 0x20d824254b)))) (.N (.N (.N (.N (.L 0x94c75406f) (.L 0x1f0a49ca20118b)) (.N (.L 0x18072808d11909) (.L 0x6952b73e03))) (.N (.N (.L 0x47192b634ea) (.L 0x100610c874a98b)) (.L 0x158dcf21d09))) (.N (.N (.N (.L 0x180a10185798e9) (.L 0x180a481c231d0b)) (.N (.L 0x1deb524ec31440) (.L 0x4045302229909))) (.N (.N (.L 0x1329af80c8c) (.L 0x180a489a532164)) (.L 0x180a4008f2992b))))) (.N (.N (.N (.N (.N (.L 0x1f8b524e610185) (.L 0xad83435f0)) (.N (.L 0xb0eb1a9af) (.L 0x180a489c542c8c))) (.N (.N (.L 0x1f0b524e201185) (.L 0x6952b80dcf)) (.L 0x996c3b509))) (.N (.N (.N (.L 0x102a238e85b0a2) (.L 0x180c405646b8f1)) (.N (.L 0x1c0941c011154b) (.L 0x180a389e542c8c))) (.N (.N (.L 0x1806100903a12a) (.L 0x14b5f04388c)) (.L 0x708a660d2a)))) (.N (.N (.N (.N (.L 0x180940024608eb) (.L 0x18062808359d2a)) (.N (.L 0x1808380222994b) (.L 0x14b6077110c))) (.N (.N (.L 0x88a65c109) (.L 0x180a4018d118eb)) (.L 0x180a489c643087))) (.N (.N (.N (.L 0x688a638d2b) (.L 0xb0465c0e8)) (.N (.L 0x7999050dae) (.L 0x1006011c311d2d))) (.N (.N (.L 0x18293914b694c2) (.L 0x18051019031d0a)) (.L 0x714c860c49)))))))
private def fTab_7 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1fca4a0e628804) (.L 0x18091008e2990b)) (.N (.L 0x90a638d4d) (.L 0x1325af80c8c))) (.N (.N (.L 0x102623ce85b0a2) (.L 0x1539e43a18d)) (.N (.L 0x1c0941c011194b) (.L 0x992a58cec)))) (.N (.N (.N (.L 0x180b5008e11509) (.L 0x1536043a18e)) (.N (.L 0x958f48dae) (.L 0x18091018b7990a))) (.N (.N (.L 0x1118ee2212c) (.L 0x18093008b708ea)) (.L 0x180b3008c69509)))) (.N (.N (.N (.N (.L 0x90a638df0) (.L 0x1f0941ca20118b)) (.N (.L 0x10080048229d2a) (.L 0x18091008b718e8))) (.N (.N (.L 0x10e733d0a59440) (.L 0x11192e21d0c)) (.L 0x1535d021d0f))) (.N (.N (.N (.L 0x180b4808c698ea) (.L 0x203221812b5d0)) (.N (.L 0x133e08190e9) (.L 0x120a19d00094cb))) (.N (.N (.L 0x15ba04431af) (.L 0x180a4818d1190b)) (.L 0x794c860c4a))))) (.N (.N (.N (.N (.N (.L 0x1f0a49cc201185) (.L 0x133a08790e9)) (.N (.L 0x1118e95914c) (.L 0x1f8941cc51018b))) (.N (.N (.L 0x180b4008c808e9) (.L 0x956f40dd0)) (.L 0x180b3008c6892a))) (.N (.N (.N (.L 0x180b4808d29d0a) (.L 0x1f0a41cc20118b)) (.N (.L 0x794cb6386d) (.L 0x794ca58c48))) (.N (.N (.L 0x180b501a229d09) (.L 0x12b5f038c8c)) (.L 0x1809101e542987)))) (.N (.N (.N (.N (.L 0x18094044531d4c) (.L 0x18062808359d09)) (.N (.L 0x1008004822992a) (.L 0x1f2a4a0c522d82))) (.N (.N (.L 0x180940024114cb) (.L 0x94cb71c70)) (.L 0x1006010623a14b))) (.N (.N (.N (.L 0x90a753d09) (.L 0x180a4808c708c8)) (.N (.L 0x231d0114cb) (.L 0x1e0941c402316d))) (.N (.N (.L 0x1118e96a88c) (.L 0x18061008b714ea)) (.L 0x1006010623a54b)))))) (.N (.N (.N (.N (.N (.N (.L 0x158dae2218f) (.L 0x18091008e2994b)) (.N (.L 0x18062808a68909) (.L 0x1808384464ac8c))) (.N (.N (.L 0x158e044258d) (.L 0x14a9af7110c)) (.L 0x914b71d09))) (.N (.N (.N (.L 0x100710c884ad85) (.L 0x12b5d120df0)) (.N (.L 0x102610ce84a960) (.L 0x18062808311d0a))) (.N (.N (.L 0x1135f04b88c) (.L 0x180a101e53212b)) (.L 0x1c083880f2a54b)))) (.N (.N (.N (.N (.L 0x180a381903212b) (.L 0x148dae2218f)) (.N (.L 0x1807301832a969) (.L 0x6952b70df0))) (.N (.N (.L 0x11194f2212c) (.L 0x1808380222992b)) (.L 0x15b9e8690e9))) (.N (.N (.N (.L 0x94cf48dd0) (.L 0x27190f2254c)) (.N (.L 0x12b9f08906d) (.L 0x11072298d09909))) (.N (.N (.L 0x1c2b3144342540) (.L 0x150de43a190)) (.L 0x24065308e8))))) (.N (.N (.N (.N (.N (.L 0x18073086442985) (.L 0x956c6be03)) (.N (.L 0x100610c884b1c5) (.L 0x714cb8246f))) (.N (.N (.L 0x102723cc9530a2) (.L 0x18062818311d09)) (.L 0x996c1a5af))) (.N (.N (.N (.L 0x13b5e81912c) (.L 0x1808380246092a)) (.N (.L 0x1806288674a96c) (.L 0x788c75b90a))) (.N (.N (.L 0x18061018581d2b) (.L 0x180a3808c794c8)) (.L 0x180b3008c688a8)))) (.N (.N (.N (.N (.L 0x1f8b4a0e61008c) (.L 0x1008005823254b)) (.N (.L 0x1f0a418a201187) (.L 0x180a409a63ac8c))) (.N (.N (.L 0x904554109) (.L 0x18092808b818e8)) (.L 0x180a481c532187))) (.N (.N (.N (.L 0x1009004822994b) (.L 0x694c758d0a)) (.N (.L 0x1f2b520c5230e2) (.L 0x88a652c67))) (.N (.N (.L 0x94c74ac68) (.L 0x88cb19dd0)) (.L 0x994c68df0)))))))
private def fTab_8 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x904531d4b) (.L 0x958d48df0)) (.N (.L 0x1f0941cc20114b) (.L 0x794c958d0a))) (.N (.N (.L 0x180b4808d114e8) (.L 0x6346532d0a)) (.N (.L 0x1809404465b087) (.L 0x1f0941ca20114b)))) (.N (.N (.N (.L 0x12b1ae80c89) (.L 0x1335c71910c)) (.N (.L 0x1806280836212b) (.L 0x180a3808c81909))) (.N (.N (.L 0x694ea1adcf) (.L 0x6992b1a9d0)) (.L 0x88cb63509)))) (.N (.N (.N (.N (.L 0x102a23cc75b0a2) (.L 0x150dcf21d09)) (.N (.L 0x70cea5b526) (.L 0x1806281835892a))) (.N (.N (.L 0x88a753909) (.L 0x997038dcf)) (.L 0x1809400222994c))) (.N (.N (.N (.L 0x32256c2b4c7) (.L 0x180838024608a6)) (.N (.L 0x158df021d09) (.L 0x18061018b7152a))) (.N (.N (.L 0x88a71a5d0) (.L 0x12b5cf84483)) (.L 0x18072044a721e9))))) (.N (.N (.N (.N (.N (.L 0x694c750d09) (.L 0x180b309e429d0a)) (.N (.L 0x100a004453a5a8) (.L 0x1335cf40c8c))) (.N (.N (.L 0x1536087112c) (.L 0x892a5bce8)) (.L 0x1006011a229d2a))) (.N (.N (.N (.L 0x180b5008c708e9) (.L 0x12b5c71910c)) (.N (.L 0x1dea4a0ec31440) (.L 0x180628183588ea))) (.N (.N (.L 0x180c2054b7a1a9) (.L 0x180a1018f2a12b)) (.L 0x180b2808c81909)))) (.N (.N (.N (.N (.L 0x1f0b4a0e201185) (.L 0x150dae21d8f)) (.N (.L 0x88a63ac6d) (.L 0x996e38df0))) (.N (.N (.L 0x94c77246f) (.L 0x18093018e11d0a)) (.L 0x18094044533087))) (.N (.N (.N (.L 0x694ef58dd0) (.L 0x1114cf21d0c)) (.N (.L 0x12be1148c87) (.L 0x100610c874258d))) (.N (.N (.L 0x918231d2a) (.L 0x180c2052a79da8)) (.L 0x158dcf84487)))))) (.N (.N (.N (.N (.N (.N (.L 0x1fcb5250628804) (.L 0x180b5008d298e8)) (.N (.L 0x94e95b86d) (.L 0x94c958dcf))) (.N (.N (.L 0x1c2a3944e32560) (.L 0x32212a634a6)) (.N (.L 0x1808380241194b) (.L 0x10060106a5b1ae)))) (.N (.N (.N (.L 0x1f8b5250730185) (.L 0x1808384464a964)) (.N (.L 0x1f8b525062808c) (.L 0x182b289e742540))) (.N (.N (.L 0x180b509a531d2c) (.L 0x794c958c48)) (.L 0x714cc6a470)))) (.N (.N (.N (.N (.L 0x1809400241154b) (.L 0x180838024614ca)) (.N (.L 0xb0eb1a9b0) (.L 0x8963439f0))) (.N (.N (.L 0x26954c7912b) (.L 0x1c2b3146742540)) (.L 0x1f2a4a0c5230e2))) (.N (.N (.N (.L 0x1f8b520e61008c) (.L 0x1535e43b1d0)) (.N (.L 0x180b3118e2a12a) (.L 0x1114c84ac8a))) (.N (.N (.L 0x13adaf80c8c) (.L 0x26990e2254c)) (.L 0x1535f021d0e))))) (.N (.N (.N (.N (.N (.L 0x1f0b41cc201185) (.L 0x153a08690e9)) (.N (.L 0x1298eb60d48) (.L 0x1f8a4a0e51018b))) (.N (.N (.L 0x180b4008c8192a) (.L 0x6996f50dd0)) (.L 0x180b3008c6952a))) (.N (.N (.N (.L 0x131d432212c) (.L 0x15b5c71be11)) (.N (.L 0x1806280836212a) (.L 0x180a101e531d0b))) (.N (.N (.L 0x788a638d2b) (.L 0x231b011d0a)) (.L 0x1c093880f3214b)))) (.N (.N (.N (.N (.L 0x1f8b524e61008c) (.L 0x18083802c2994b)) (.N (.L 0x90a61a9ae) (.L 0x1029238a642982))) (.N (.N (.L 0x180a3018579d09) (.L 0x18062818311d0a)) (.L 0x180b3008d114e9))) (.N (.N (.N (.L 0x1807301832890b) (.L 0x1135d043c8c)) (.N (.L 0x7990c1b5d0) (.L 0x1c294188a635c2))) (.N (.N (.L 0x13a464431ae) (.L 0x63c6532d0a)) (.L 0x100510c874254b)))))))
private def fTab_9 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x90a638d09) (.L 0x182b309e53a120)) (.N (.L 0x18073008352d09) (.L 0x1129af8388c))) (.N (.N (.L 0x2694cc7912b) (.L 0x1f0a4a0a20118b)) (.N (.L 0x10090044652d87) (.L 0x18062808352ce8)))) (.N (.N (.N (.L 0x94c758d09) (.L 0x102922de532982)) (.N (.L 0x203435c0094cc) (.L 0x231a2298e9))) (.N (.N (.L 0x180b5008d11509) (.L 0xb0c95b8e8)) (.L 0x1c0a49c0e1150b)))) (.N (.N (.N (.N (.L 0x271d502256c) (.L 0x12994321d0c)) (.N (.L 0x918e118e9) (.L 0x688c95b90a))) (.N (.N (.L 0x1f0b4a0e601185) (.L 0x45b9a8530c9)) (.L 0x102a230ef32122))) (.N (.N (.N (.L 0x1c0a28804718e9) (.L 0x12b5d040c8c)) (.N (.L 0x94cc7206d) (.L 0x22dc53a12a))) (.N (.N (.L 0x88a638e0e) (.L 0x153887635f0)) (.L 0x1c0941c01208ab))))) (.N (.N (.N (.N (.N (.L 0x1807301832a54b) (.L 0x18091008e2a14b)) (.N (.L 0x1c2b514436a4c0) (.L 0x403220256b9f0))) (.N (.N (.L 0x180b489a531d0c) (.L 0x88cb1b9f0)) (.L 0x180a101c53212c))) (.N (.N (.N (.L 0x708a638d4b) (.L 0x180a4008e298e9)) (.N (.L 0x1809404aa5b087) (.L 0x18092818b808c8))) (.N (.N (.L 0x180b481e229d0a) (.L 0x1f0a4a0c50118b)) (.L 0x7996c3b449)))) (.N (.N (.N (.N (.L 0x150dae8912c) (.L 0x180a4018e31d2b)) (.N (.L 0x90a71a9ae) (.L 0x1029238a63a982))) (.N (.N (.L 0x94c7539e3) (.L 0x1008005822a54b)) (.L 0x239a659d2a))) (.N (.N (.N (.L 0x94d048dcf) (.L 0x180a4808c718e8)) (.N (.L 0x1f0b520c501187) (.L 0x1e2b518a219d20))) (.N (.N (.L 0x1e2b518a21a120) (.L 0x21b489530a6)) (.L 0x1329cf190e9)))))) (.N (.N (.N (.N (.N (.N (.L 0x1807301832894b) (.L 0x1029230ee32162)) (.N (.L 0x1118e322190) (.L 0x140722c4d2992a))) (.N (.N (.L 0x1e77a12b31440) (.L 0x1329af1910c)) (.N (.L 0x94cb6406d) (.L 0x186a315c742440)))) (.N (.N (.N (.L 0x1f0b520e201185) (.L 0x180628083588e9)) (.N (.L 0x1809404ca5b087) (.L 0x1809311c53a14c))) (.N (.N (.L 0x1335f040c8c) (.L 0x63dc64ac4a)) (.L 0x20d8d82ca6)))) (.N (.N (.N (.N (.L 0x94c78206f) (.L 0x110dae21d0c)) (.N (.L 0x1005134864254b) (.L 0x6a563539f0))) (.N (.N (.L 0x1c07314041890b) (.L 0x180a4008c694c7)) (.L 0x10469d090adcf))) (.N (.N (.N (.L 0x694ca7c06e) (.L 0x1007005823254b)) (.N (.L 0xbe081b5d1) (.L 0x1c2a314433a120))) (.N (.N (.L 0x688a74bd4b) (.L 0x180a4808c688a8)) (.L 0x180a409e64b087))))) (.N (.N (.N (.N (.N (.L 0x180b481c2298e8) (.L 0x994b635f0)) (.N (.L 0x18073008352c48) (.L 0x1007088a652c8c))) (.N (.N (.L 0x102723d0952d82) (.L 0x957040dcf)) (.L 0x20d8d7aca6))) (.N (.N (.N (.L 0x180b4808c688ea) (.L 0x997138df0)) (.N (.L 0x1f8b525061008c) (.L 0x180a481a531d0b))) (.N (.N (.L 0x180b5008d29909) (.L 0x180a3808c79509)) (.L 0x1806288674296c)))) (.N (.N (.N (.N (.L 0x15b5f02218e) (.L 0x1007005822992b)) (.N (.L 0x94cb60d09) (.L 0x918d828e8))) (.N (.N (.L 0x90453c109) (.L 0x180928190118e8)) (.L 0x180a491877190b))) (.N (.N (.N (.L 0x688a75392b) (.L 0x180628083588e8)) (.N (.L 0x12996321d09) (.L 0x148dcf21d8d))) (.N (.N (.L 0x84531ae78447) (.L 0x180a4818d1150b)) (.L 0x180b509a63a12c)))))))
private def fTab_10 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x18094002461d4b) (.L 0x7198d10df0)) (.N (.L 0x140822822298e9) (.L 0x694cb72470))) (.N (.N (.L 0x180a3818571909) (.L 0x32214c5b4a6)) (.N (.L 0x18094002232d87) (.L 0x94ca5b0e3)))) (.N (.N (.N (.L 0x1535d04bc8c) (.L 0x1808384a64a964)) (.N (.L 0x1f0b518a201187) (.L 0x1329b01910c))) (.N (.N (.L 0x10090048229d4b) (.L 0x18093008b7150a)) (.L 0x1f0b5250601187)))) (.N (.N (.N (.N (.L 0x1806280831212a) (.L 0x20d623a12a)) (.N (.L 0x18072808352db0) (.L 0x18062818359d2a))) (.N (.N (.L 0x129d4c71109) (.L 0xb0cb1b9f0)) (.L 0x102a230ef2a562))) (.N (.N (.N (.L 0x102a238c7430a2) (.L 0x110dae22190)) (.N (.L 0x18062808311d4b) (.L 0x18051018b818e8))) (.N (.N (.L 0x1807101857190a) (.L 0x1114cb19d0c)) (.L 0x1c0a3880f2992b))))) (.N (.N (.N (.N (.N (.L 0x714c740d2b) (.L 0x1028230f032562)) (.N (.L 0x1807288644254b) (.L 0x231cf3a50a))) (.N (.N (.L 0x918231d4b) (.L 0x18091008b798e8)) (.L 0x182b309a53a120))) (.N (.N (.N (.L 0x158da442590) (.L 0x94cb81c6f)) (.N (.L 0x1809404a65b087) (.L 0x18092818b808c7))) (.N (.N (.L 0x1809400222994b) (.L 0x694c95ba03)) (.L 0x7196c1a9b0)))) (.N (.N (.N (.N (.L 0x12b5c81be11) (.L 0x1808380253254b)) (.N (.L 0x10070306552da6) (.L 0x13254f21d0c))) (.N (.N (.L 0x694ca70df0) (.L 0x2190e963ca6)) (.L 0x158dcf810e9))) (.N (.N (.N (.L 0x88a638dcf) (.L 0x180a489c532164)) (.N (.L 0x180a481e22a187) (.L 0x1e0839840229a5))) (.N (.N (.L 0x1114c71910a) (.L 0x18061018e29d0a)) (.L 0x1329cf80c87)))))) (.N (.N (.N (.N (.N (.N (.L 0x1f0b5250201185) (.L 0x18062808311d2a)) (.N (.L 0x1114c74b144) (.L 0x1806288643a14c))) (.N (.N (.L 0x904533d09) (.L 0x102922dc531d82)) (.N (.L 0x994c70db0) (.L 0x1c2a4984c29d00)))) (.N (.N (.N (.L 0x1118ef2212c) (.L 0x88a658ce8)) (.N (.L 0x1006011c229d2a) (.L 0x992a5bce8))) (.N (.N (.L 0x180b5008c688e9) (.L 0x18093018e29d0a)) (.L 0x1808101e952d87)))) (.N (.N (.N (.N (.L 0x1335c81912c) (.L 0x1f8a4a0e51008c)) (.N (.L 0x2690c84b165) (.L 0x20d6e124a6))) (.N (.N (.L 0x10ea3bd0959440) (.L 0x100610c874258b)) (.L 0x150dc43a130))) (.N (.N (.N (.L 0x88a753d09) (.L 0x1806280835890a)) (.N (.L 0x1f0b498a201187) (.L 0x918229909))) (.N (.N (.L 0x918d7c14b) (.L 0x918d4a8e8)) (.L 0x180a489c543087))))) (.N (.N (.N (.N (.N (.L 0x1807301832a14b) (.L 0x7156c6be03)) (.N (.L 0x1008088a63ad8a) (.L 0x1114c952c8c))) (.N (.N (.L 0x112db07912c) (.L 0x203539e0694cb)) (.L 0x714cc6886f))) (.N (.N (.N (.L 0x100610c8852d85) (.L 0x12b5d08906f)) (.N (.L 0x794cc7286d) (.L 0x180a3916c794c8))) (.N (.N (.L 0x18071008e4254b) (.L 0x1539e43b1b0)) (.L 0x180b3008d1150a)))) (.N (.N (.N (.N (.L 0x180940024608ca) (.L 0x1f8a49cc51008b)) (.N (.L 0x18072808352d09) (.L 0x1336071910c))) (.N (.N (.L 0x904534109) (.L 0x20d6e824a6)) (.L 0x321d2a5b8a6))) (.N (.N (.N (.L 0x1035b9f0034a7) (.L 0x180a4818e11d0b)) (.N (.L 0x999048dae) (.L 0x100610c874b16e))) (.N (.N (.L 0x18293916c715a2) (.L 0x180a4018f29d2b)) (.L 0xa96c3b509)))))))
private def fTab_11 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1006030651254b) (.L 0x182b509a531d00)) (.N (.L 0xb0c758d4d) (.L 0x12a5af80c8c))) (.N (.N (.L 0x180a391c642585) (.L 0x1335e71910c)) (.N (.L 0x1809101e852d87) (.L 0x2033b1a00994b)))) (.N (.N (.N (.L 0x180940024114c7) (.L 0x1f0a41ca20118b)) (.N (.L 0x994c78dae) (.L 0x18091018b798ea))) (.N (.N (.L 0x32296c2b4c7) (.L 0x1808101e63a54b)) (.L 0x10090044552d87)))) (.N (.N (.N (.N (.L 0x94c758df0) (.L 0x12996419d0c)) (.N (.L 0x1e0941840714ea) (.L 0x18091018b714c8))) (.N (.N (.L 0x180b4808c688c8) (.L 0x180a409a63a564)) (.L 0x110dd021d2f))) (.N (.N (.N (.L 0x1f0b524c201185) (.L 0x1591ae80d0c)) (.N (.L 0x12be08190e9) (.L 0x20d4b11d09))) (.N (.N (.L 0x150e044b1af) (.L 0x180a481a22990b)) (.L 0x1c0a3880f2a12b))))) (.N (.N (.N (.N (.N (.L 0x1807301832892a) (.L 0x12ba08190e9)) (.N (.L 0x90463a54e) (.L 0x180a481c531d0b))) (.N (.N (.L 0x1e77a14b31440) (.L 0x956f38dd0)) (.L 0x180a101c64ad87))) (.N (.N (.N (.L 0x694c740d2b) (.L 0x1f0941cc20118b)) (.N (.L 0x94cc7246d) (.L 0x1808101e531d4b))) (.N (.N (.L 0x1807101857192a) (.L 0x1539f021d8d)) (.L 0x180b309a53a54c)))) (.N (.N (.N (.N (.L 0x94f140df0) (.L 0x180a401c231d2b)) (.N (.L 0x10020314b71909) (.L 0x1f2a49cc522d82))) (.N (.N (.L 0x180a30185788e8) (.L 0x694cb72070)) (.L 0x1806280833a12a))) (.N (.N (.N (.L 0x94c77a06e) (.L 0x180a4808c708a8)) (.N (.L 0x999040dae) (.L 0x1e08398402316d))) (.N (.N (.L 0x1118e95b48c) (.L 0x18083802c114cb)) (.L 0x1536043a1cf)))))) (.N (.N (.N (.N (.N (.N (.L 0x918f52d09) (.L 0x11308774109)) (.N (.L 0x2271d102a960) (.L 0x1808384a64ac8c))) (.N (.N (.L 0x32254b634c7) (.L 0x180a4116d298e9)) (.L 0x10471d090a9f0))) (.N (.N (.N (.L 0x1806280831254b) (.L 0x1591ae1be11)) (.N (.L 0x1f0a4a0c201187) (.L 0x799095b847))) (.N (.N (.L 0x13b5f048c8c) (.L 0x180a4018d1192b)) (.L 0x102b340e84a985)))) (.N (.N (.N (.N (.L 0x180b4818e31d0a) (.L 0x91822992a)) (.N (.L 0x18062808350909) (.L 0x88cb1be0e))) (.N (.N (.L 0x10ea33ce859440) (.L 0x635c64ad0a)) (.L 0x1339e8190e9))) (.N (.N (.N (.L 0x94cf40dd0) (.L 0x714c858d2a)) (.N (.L 0x12b9f08a46d) (.L 0x204531a111909))) (.N (.N (.L 0x904531d2a) (.L 0x1135f04388c)) (.L 0x15b9f043487))))) (.N (.N (.N (.N (.N (.L 0x180940024608ea) (.L 0xa9834b5f0)) (.N (.L 0x111d2b6a18a) (.L 0x1806281835890a))) (.N (.N (.L 0x180b489a53a14c) (.L 0x94cb79c6e)) (.L 0x1c0a3880471909))) (.N (.N (.N (.L 0x102a238c75b0a2) (.L 0x18083844532964)) (.N (.L 0x814cc7286d) (.L 0x180a489a742c8c))) (.N (.N (.L 0x18061018581d0b) (.L 0x180a3808c788c8)) (.L 0x180b2808c8192a)))) (.N (.N (.N (.N (.L 0x231d01212b) (.L 0x1f0a398a20118b)) (.N (.L 0x94cc38d09) (.L 0x180a38a0542c8c))) (.N (.N (.L 0x695435b9f0) (.L 0x18092808b808c8)) (.L 0x7196c3b52a))) (.N (.N (.N (.L 0x180940024298ea) (.L 0x18083802c1192b)) (.N (.L 0x182628ce84a960) (.L 0x18062808352d09))) (.N (.N (.L 0xb0c758d48) (.L 0x18051008b8190a)) (.L 0x180b5008c69909)))))))
private def fTab_12 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x131d632212c) (.L 0x998d40df0)) (.N (.L 0x18073008352c49) (.L 0x18061018e3a12a))) (.N (.N (.L 0x94ea5b909) (.L 0x1029238a63a182)) (.N (.L 0x7994b63849) (.L 0x94c952c6c)))) (.N (.N (.N (.L 0x15b5e4431d0) (.L 0x1135c77910c)) (.N (.L 0x180940024114ca) (.L 0x1129b07110c))) (.N (.N (.L 0x180a381857092b) (.L 0x7992b189d0)) (.L 0x1c083880f3254b)))) (.N (.N (.N (.N (.L 0x1c273144342960) (.L 0x914b69d09)) (.N (.L 0x90a71a9b0) (.L 0x18062818359d09))) (.N (.N (.L 0x100710c884a985) (.L 0x994b1b9f0)) (.L 0x7196c1a9af))) (.N (.N (.N (.L 0x158c884b1af) (.L 0x180838024608ca)) (.N (.L 0x110df021d09) (.L 0x18061018b714ea))) (.N (.N (.L 0x88a71a1d0) (.L 0x14a9af8388c)) (.L 0x180a101e54256c))))) (.N (.N (.N (.N (.N (.L 0x1807300834254b) (.L 0x1028230f032542)) (.N (.L 0x1e2b51ca21a120) (.L 0x12b5cf40c8c))) (.N (.N (.L 0x180a389c432d85) (.L 0x20d6f124a6)) (.L 0x180b3008d29d2a))) (.N (.N (.N (.L 0x150db02258e) (.L 0x150da43a18e)) (.N (.L 0x1f0b4a0a201187) (.L 0x18092818b808ca))) (.N (.N (.L 0x694c740d4b) (.L 0x798e95b84a)) (.L 0x7196c1a5b0)))) (.N (.N (.N (.N (.L 0x1335d08906f) (.L 0x694c958ce8)) (.N (.L 0x1807301832a968) (.L 0x6996e50df0))) (.N (.N (.L 0x94c77206f) (.L 0x18071018f3212b)) (.L 0x180b3008d114ea))) (.N (.N (.N (.L 0x94c758dcf) (.L 0x918e4a8e8)) (.N (.L 0x1806280836090b) (.L 0x1e0941c40230ad))) (.N (.N (.L 0x1114c74ac8a) (.L 0x180a401e2298eb)) (.L 0x2190e95c0a6)))))) (.N (.N (.N (.N (.N (.N (.L 0x18073086442585) (.L 0x2190e95b8a6)) (.N (.L 0x1807301832a848) (.L 0x694c758d2a))) (.N (.N (.L 0x102623ce8530a2) (.L 0x150c87431af)) (.N (.L 0x180b5008c708c8) (.L 0x88ca58cee)))) (.N (.N (.N (.L 0x32296c2b8c7) (.L 0x102922e0532982)) (.N (.L 0x12994d21d09) (.L 0x1f8a4a0c51018b))) (.N (.N (.L 0x10e73392a59440) (.L 0x18093018e114ea)) (.L 0x714cc6a870)))) (.N (.N (.N (.N (.L 0x91ae1be11) (.L 0x1c2b314433a540)) (.N (.L 0x1c2a3944d32120) (.L 0x88cb1c1cf))) (.N (.N (.L 0x102a23cc742d82) (.L 0x1c2b4984e29d00)) (.L 0x1339f048c87))) (.N (.N (.N (.L 0x180a1018579d0b) (.L 0x714c758d2a)) (.N (.L 0x94ca19d09) (.L 0x100a004453212b))) (.N (.N (.L 0x32254b635f0) (.L 0x1114ce21d0c)) (.L 0x150c87425cf))))) (.N (.N (.N (.N (.N (.L 0x1807301832a12b) (.L 0x994c6bc70)) (.N (.L 0x1c29418ae3a962) (.L 0x180a489c642c8c))) (.N (.N (.L 0x132db01912c) (.L 0x94ca58dcf)) (.L 0x94cc6a46f))) (.N (.N (.N (.L 0x180730c884a985) (.L 0x12b5d08a06f)) (.N (.L 0x996c3b909) (.L 0x2320531d2a))) (.N (.N (.L 0x88a638dd0) (.L 0x1591af80d0c)) (.L 0x714cc38d2a)))) (.N (.N (.N (.N (.L 0x1fcb5250731404) (.L 0x1f8a41cc51008b)) (.N (.L 0x203435c0094cb) (.L 0x12b6071910c))) (.N (.N (.L 0x180a3018579d2b) (.L 0x1f0941cc50118b)) (.L 0x18062808311d0b))) (.N (.N (.N (.L 0x94eb1b9f0) (.L 0x148da4431d0)) (.N (.L 0x103435d0004cc) (.L 0x90464254d))) (.N (.N (.L 0x10882298d704e9) (.L 0x20d6e808a6)) (.L 0x182b515a63a120)))))))
private def fTab_13 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1f0a4a0c201185) (.L 0x180b3008f29d09)) (.N (.L 0x1118eb1a18a) (.L 0x148c88635f0))) (.N (.N (.L 0x47256c2b4ea) (.L 0x186b495c63a840)) (.N (.L 0x20d8e52ca6) (.L 0x18093008a5b0a8)))) (.N (.N (.N (.L 0x180b5008e114e9) (.L 0x1f8a41cc51008c)) (.N (.L 0x1114ca5b087) (.L 0x182b289c742540))) (.N (.N (.L 0x10080044531d4b) (.L 0x18081018f29d2b)) (.L 0x1c083880f2992b)))) (.N (.N (.N (.N (.L 0x1809404453a96c) (.L 0x1808380246192a)) (.N (.L 0x11192b2298e) (.L 0x18091018b718ea))) (.N (.N (.L 0x180b4008c808c9) (.L 0x1809309c43a14c)) (.L 0x1535c43a1f0))) (.N (.N (.N (.L 0x15b8884b1af) (.L 0x148dae8110c)) (.N (.L 0x94cb6386d) (.L 0x62dc23a12a))) (.N (.N (.L 0x180b4808f1150a) (.L 0x694c858d2a)) (.L 0x7990b6344a))))) (.N (.N (.N (.N (.N (.L 0x18094002229d4b) (.L 0x18091008e3214b)) (.N (.L 0x111d2d2218e) (.L 0x1c0c410256b9f0))) (.N (.N (.L 0x180a389c432185) (.L 0x88cb1ba0f)) (.L 0x180a101c54ad87))) (.N (.N (.N (.L 0x94c750d09) (.L 0x1114c321d0c)) (.N (.L 0x90cb71d09) (.L 0x18093018b714e8))) (.N (.N (.L 0x180b501a229909) (.L 0x12b5e71910c)) (.L 0x180a481c22990c)))) (.N (.N (.N (.N (.L 0x1809204ac6b911) (.L 0x1f0a498a20118b)) (.N (.L 0x88a758d0e) (.L 0x1f2941cc522d82))) (.N (.N (.L 0x180a38185708c8) (.L 0x992a5b8e8)) (.L 0x26b8874a8cb))) (.N (.N (.N (.L 0x94c77a46e) (.L 0x1f0a49cc20118b)) (.N (.L 0x7956c70db0) (.L 0x100610c874b165))) (.N (.N (.L 0x1c07314432212c) (.L 0x180a4818d31d0b)) (.L 0x12a9cf190e9)))))) (.N (.N (.N (.N (.N (.N (.L 0x150dae2258f) (.L 0x11196f21d09)) (.N (.L 0x20453201118e9) (.L 0x140722c4e2992a))) (.N (.N (.L 0x100710c8852d85) (.L 0x1129af7110c)) (.L 0x110de43a130))) (.N (.N (.N (.L 0x180b5008c71d09) (.L 0x18083802c1254b)) (.N (.L 0x1806280833a12b) (.L 0x1807101e53212b))) (.N (.N (.L 0x15b9e4431b0) (.L 0x18083802c2a54b)) (.L 0x1808101e64a987)))) (.N (.N (.N (.N (.L 0x1809400246194b) (.L 0x1806288644a98b)) (.N (.L 0x100a004463ac68) (.L 0x88cb1bdd0))) (.N (.N (.L 0x26994f2256c) (.L 0x63dc64ac47)) (.L 0x1535cf21d10))) (.N (.N (.N (.L 0x88a71ba0f) (.L 0x1f8a4a0e62808b)) (.N (.L 0x163e081b5d1) (.L 0x100610c8742585))) (.N (.N (.L 0x203539e0694c7) (.L 0x180a4808c694c8)) (.L 0x180a411877952b))))) (.N (.N (.N (.N (.N (.L 0x15b5e44258e) (.L 0x20d8d7c14b)) (.N (.L 0x1118e97288c) (.L 0x231ae4a8e8))) (.N (.N (.L 0x100710c884a96c) (.L 0x94cb7a06e)) (.L 0x180b2808c7992a))) (.N (.N (.N (.L 0x1c273144342540) (.L 0x1335d140c8c)) (.N (.L 0x814cb6386d) (.L 0x14a964634e8))) (.N (.N (.L 0x1806100903a12b) (.L 0x180a389e642564)) (.L 0x180b2808c808c8)))) (.N (.N (.N (.N (.L 0x13b5d040c8c) (.L 0x1f09418a20118b)) (.N (.L 0x1806280836254b) (.L 0x180a38a084ac8c))) (.N (.N (.L 0x9543439f0) (.L 0x180a4018d114eb)) (.L 0x7996c3b448))) (.N (.N (.N (.L 0x235c53a92b) (.L 0x1008031a231d2b)) (.N (.L 0x180b5008e118e9) (.L 0x20c47425a5))) (.N (.N (.L 0x18293914c6b9e2) (.L 0x18051008b81909)) (.L 0x180b5008c694c9)))))))
private def fTab_14 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1807308644256c) (.L 0x994c6c06f)) (.N (.L 0x1c07314041a968) (.L 0x180a4018f11d2b))) (.N (.N (.L 0x180a381857192b) (.L 0x102922dc642982)) (.N (.L 0x1809101e53216c) (.L 0x18062808352c48)))) (.N (.N (.N (.L 0x1118e32212c) (.L 0x14b5c77910c)) (.N (.L 0x88a660dae) (.L 0x14a9b07110c))) (.N (.N (.L 0x694c748d4b) (.L 0x1808101e53254b)) (.L 0x180b3008c688a9)))) (.N (.N (.N (.N (.L 0x1fcb524e628804) (.L 0x90a61ace8)) (.N (.L 0x88a758d10) (.L 0x10050306b11d09))) (.N (.N (.L 0x13b6081912c) (.L 0x997040dcf)) (.L 0x2190e953ca6))) (.N (.N (.N (.L 0x1807308644a985) (.L 0x12b5d038c8c)) (.N (.L 0x91f088dae) (.L 0x688cb1a9d0))) (.N (.N (.L 0x794c772470) (.L 0x153a043b1af)) (.L 0x180a101e542587))))) (.N (.N (.N (.N (.N (.L 0x1807301832890a) (.L 0x1129ae810e9)) (.N (.L 0x1c073140418909) (.L 0x203221812b5cf))) (.N (.N (.L 0x158c884b1b0) (.L 0x18091008b794c8)) (.L 0x7192b6344a))) (.N (.N (.N (.L 0x94c750df0) (.L 0x1808380246152a)) (.N (.L 0x1f0b5250201187) (.L 0x794ca58c47))) (.N (.N (.L 0x18071008e3212b) (.L 0x180a101e63a12b)) (.L 0x1f8a4a0c51008c)))) (.N (.N (.N (.N (.L 0x1335d148c8c) (.L 0xb0a658ce8)) (.N (.L 0x1807301832a962) (.L 0x1809309e42a14c))) (.N (.N (.L 0x94ce48df0) (.L 0x18093008b714ea)) (.L 0x20469d215b9f0))) (.N (.N (.N (.L 0x694ca80dcf) (.L 0x180838024608aa)) (.N (.L 0x1806280836090a) (.L 0x1e0941840230ad))) (.N (.N (.L 0x1c07314432212a) (.L 0x180a4818d11d0b)) (.L 0x24065308ea)))))) (.N (.N (.N (.N (.N (.N (.L 0x12b1ae19109) (.L 0x2190e9538a6)) (.N (.L 0x100a004463ada8) (.L 0x18083844952c8c))) (.N (.N (.L 0x180b4808c6990a) (.L 0x1806288644258b)) (.N (.L 0x998e48db0) (.L 0x1c2a4184d29d20)))) (.N (.N (.N (.L 0x18094044531d6c) (.L 0x708a658df0)) (.N (.L 0x180b3008e29d2a) (.L 0x12992e21d0c))) (.N (.N (.L 0x150df02258d) (.L 0x18092808b8190a)) (.L 0x1806280833a54b)))) (.N (.N (.N (.N (.L 0x158da44258e) (.L 0x100510c884a98b)) (.N (.L 0x1c2b5144d32120) (.L 0xa5633b9f0))) (.N (.N (.L 0x102a23cc7430a2) (.L 0x21b488530a6)) (.L 0x91cf19d09))) (.N (.N (.N (.L 0x180a1018579d09) (.L 0xb0453254b)) (.N (.L 0x133e081b5d1) (.L 0x1114c84ad84))) (.N (.N (.L 0x13a9af80c8c) (.L 0x102622dc54a982)) (.L 0x180a409e54b087))))) (.N (.N (.N (.N (.N (.L 0x1f8b5250610185) (.L 0xad834b5f0)) (.N (.L 0x90a71a9af) (.L 0x1808384a952c8c))) (.N (.N (.L 0x13a96e2212c) (.L 0x20d70124a6)) (.L 0x714cc6a86f))) (.N (.N (.N (.L 0x180730c884a96c) (.L 0x1335d140df0)) (.N (.L 0x1f0b418a201187) (.L 0x12b5cf8448c))) (.N (.N (.L 0x1809400242994b) (.L 0x180a409a531d64)) (.L 0x794cb60c49)))) (.N (.N (.N (.N (.L 0x1f0b5250601185) (.L 0x1f8a4a0c51008b)) (.N (.L 0x20c474254b) (.L 0x18083844652c8c))) (.N (.N (.L 0x91a373e11) (.L 0x18093018e1150a)) (.L 0x180a49187714c8))) (.N (.N (.N (.L 0x94f048dcf) (.L 0x94c958df0)) (.N (.L 0x88a660d09) (.L 0x2719095118d))) (.N (.N (.L 0x1929395a622d82) (.L 0x18083802c3254b)) (.L 0x1809101c53216c)))))))
private def fTab_15 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1fcb520e628804) (.L 0x180b3008f29d0a)) (.N (.L 0x1c07314041a96d) (.L 0x694cb7a46e))) (.N (.N (.L 0x180b489a531d4c) (.L 0x1135e77110c)) (.N (.L 0x18094002229987) (.L 0x990a58ced)))) (.N (.N (.N (.L 0x180b501c531d09) (.L 0x2719302214c)) (.N (.L 0x20d8f52ca6) (.L 0x18091018b794c8))) (.N (.N (.L 0x1027238c84ad82) (.L 0x1008005822994b)) (.L 0x994b63509)))) (.N (.N (.N (.N (.L 0x88a638df0) (.L 0x94ca58ce8)) (.N (.L 0x10080058231d6a) (.L 0x20d6e7c049))) (.N (.N (.L 0x102723cc84b0a2) (.L 0x180a4008c694e9)) (.L 0x12b9f040c87))) (.N (.N (.N (.L 0x11154c71109) (.L 0x12992321d0c)) (.N (.L 0x1806280836214b) (.L 0x90a61a8e8))) (.N (.N (.L 0x15b888635f0) (.L 0x1007004453254b)) (.L 0x1f0a4a0c501187))))) (.N (.N (.N (.N (.N (.L 0x1f8a4a0e610185) (.L 0x15ba08690e9)) (.N (.L 0x1118e32218e) (.L 0x708a658d2a))) (.N (.N (.L 0x1c0a39404708c9) (.L 0x996f38dd0)) (.L 0x7192b688ea))) (.N (.N (.N (.L 0x2346531d2b) (.L 0x12b5d08b06f)) (.N (.L 0x794cc7086d) (.L 0x18062818358909))) (.N (.N (.L 0x1807101857190b) (.L 0x1335f038c8c)) (.L 0x180b315a74254c)))) (.N (.N (.N (.N (.L 0x180940024608cb) (.L 0x1008004453254b)) (.N (.L 0x1e0941c40614ca) (.L 0x1f2a4a0e522d82))) (.N (.N (.L 0x180b4808d298e8) (.L 0x694cb72870)) (.L 0x1f0b524c201187))) (.N (.N (.N (.L 0x18073018328909) (.L 0x180a4808c714c8)) (.N (.L 0x958e48db0) (.L 0x104531ae088c9))) (.N (.N (.L 0x219109634a6) (.L 0x18061008b7150a)) (.L 0x153487439f0)))))) (.N (.N (.N (.N (.N (.N (.L 0x1f8b525073008c) (.L 0x1808100902992a)) (.N (.L 0x1114e96910a) (.L 0x180a409c74ac8c))) (.N (.N (.L 0x13b6087112c) (.L 0x688c95bd0a)) (.L 0x13296d21d09))) (.N (.N (.N (.L 0x1f0b5250701185) (.L 0x88a658df0)) (.N (.L 0x1f0a4a0a201187) (.L 0x10060106b11d2a))) (.N (.N (.L 0x158de442590) (.L 0x180a1018f31d0b)) (.L 0x180b2808c808c9)))) (.N (.N (.N (.N (.L 0x1298ea19109) (.L 0x1335cf38c8c)) (.N (.L 0x1e09398406154b) (.L 0x956e38df0))) (.N (.N (.L 0x1f0a4a0e601185) (.L 0x180a401a229d2b)) (.L 0x12b9e8190e9))) (.N (.N (.N (.L 0x94ef40dd0) (.L 0x32254c5b8a6)) (.N (.L 0x999140dae) (.L 0x100a004a64ac67))) (.N (.N (.L 0x88a63ac68) (.L 0x148de4431b0)) (.L 0x2190e85c0a6))))) (.N (.N (.N (.N (.N (.L 0x180940024618ea) (.L 0x1135c43a12f)) (.N (.L 0x180628864425c7) (.L 0x708c75c12a))) (.N (.N (.L 0x180a391c642d85) (.L 0x180628083588ea)) (.L 0x714cb635e3))) (.N (.N (.N (.L 0x15b9e44258d) (.L 0x1809309e42a98b)) (.N (.L 0x180a102084ad87) (.L 0x18061008b714e9))) (.N (.N (.L 0x688a71add0) (.L 0x14b5f03b88c)) (.L 0x996c1a5b0)))) (.N (.N (.N (.N (.L 0x150dae8112c) (.L 0x180a401c2298eb)) (.N (.L 0x90a619d09) (.L 0x180a38a0642c8c))) (.N (.N (.L 0x88aa5c109) (.L 0x6992b1a1d0)) (.L 0x1808101e54ad87))) (.N (.N (.N (.L 0x180a38185708cb) (.L 0x180a4018d298eb)) (.N (.L 0x180b5008e114c7) (.L 0x1007004a64254b))) (.N (.N (.L 0x1807301832a909) (.L 0x688cb1a5d0)) (.L 0x7156c68df0)))))))
private def fTab : FTree := (.N (.N (.N (.N fTab_0 fTab_1) (.N fTab_2 fTab_3)) (.N (.N fTab_4 fTab_5) (.N fTab_6 fTab_7))) (.N (.N (.N fTab_8 fTab_9) (.N fTab_10 fTab_11)) (.N (.N fTab_12 fTab_13) (.N fTab_14 fTab_15))))

private def dom2AllSurv : List (List ℕ) := [[2,2,2,8,8,10,10],[2,2,2,8,10,10,18],[2,2,2,8,10,16,18],[2,2,2,10,16,18,18],[2,2,2,16,16,18,18],[2,2,8,8,8,10,10],[2,2,8,8,10,10,10],[2,2,8,8,10,10,16],[2,2,8,8,10,10,18],[2,2,8,8,10,16,18],[2,2,8,10,10,10,18],[2,2,8,10,10,16,18],[2,2,8,10,10,18,18],[2,2,8,10,16,16,18],[2,2,8,10,16,18,18],[2,2,8,16,16,18,18],[2,2,10,10,16,18,18],[2,2,10,16,16,18,18],[2,2,10,16,18,18,18],[2,2,16,16,16,18,18],[2,2,16,16,18,18,18]]
private def dom2SmallUniq : List (List ℕ) := [[2,2,2,8,8,10,10],[2,2,2,8,10,10,18],[2,2,2,8,10,16,18],[2,2,8,8,8,10,10],[2,2,8,8,10,10,16],[2,2,8,8,10,10,18],[2,2,8,8,10,16,18],[2,2,8,10,10,10,18],[2,2,8,10,10,16,18],[2,2,8,10,10,18,18]]
private def initDom2Cert : InitCert := .B [.B [.B [.B [.B [.B [.T 0x1114c742543,.T 0x1114c74246a,.T 0x1208a63a12a,.T 0x1208a63a12a,.T 0x1114c742543],.B [.T 0x1114c740d2a,.B [.T 0x1208a63a14b,.T 0x1214c740d69,.T 0x1114c742c69],.T 0x1214c740d49,.T 0x1114c742869],.B [.T 0x1208a63a12a,.T 0x1208a63a12a,.B [.T 0x1114c742963]],.B [.T 0x1208a63a12a,.B [.T 0x1114c742963]],.B [.T 0x1114c742543]],.B [.B [.T 0x1114c71a12a,.B [.S,.T 0x1214c71ad09,.T 0x1114c758d09],.T 0x1214c71a909,.T 0x1114c750d09],.B [.B [.T 0x1208a63a54b,.T 0x1208a63a54b,.S],.B [.T 0x1214c71a968,.S],.B [.T 0x1114c752c68]],.B [.T 0x1214c71a548,.B [.T 0x1114c752c68]],.B [.T 0x1114c74a868]],.B [.B [.T 0x1208a63a12a,.T 0x1208a63a12a,.B [.T 0x1114c74254b]],.B [.T 0x1208a63a12a,.B [.S]],.B [.B [.T 0x1114c74a963]]],.B [.B [.T 0x1208a63a12a,.B [.S]],.B [.B [.T 0x1114c74a963]]],.B [.B [.T 0x1114c742543]]],.B [.B [.B [.T 0x1114c33a12a,.B [.S,.T 0x1214c359d09,.T 0x1114cb19d09],.T 0x1214c351d09,.T 0x1114ca19d09],.B [.B [.S,.S,.S],.B [.T 0x1214c352ce8,.S],.B [.T 0x1114ca58ce8]],.B [.T 0x1214c34a8e8,.B [.T 0x1114ca58ce8]],.B [.T 0x1114c950ce8]],.B [.B [.B [.T 0x1208a64254b,.T 0x1208a64254b,.S],.B [.T 0x1208a64254b,.S],.B [.S]],.B [.B [.T 0x1214c34a967,.S],.B [.S]],.B [.B [.T 0x1114c952c67]]],.B [.B [.T 0x1214c342547,.B [.S]],.B [.B [.T 0x1114c952c67]]],.B [.B [.T 0x1114c84a867]]],.B [.B [.B [.T 0x1208a63a12a,.T 0x1208a63a12a,.B [.T 0x1114c74254b]],.B [.T 0x1208a63a12a,.B [.S]],.B [.B [.T 0x1114c74254b]]],.B [.B [.T 0x1208a63a12a,.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x1114c84a963]]]],.B [.B [.B [.T 0x1208a63a12a,.B [.S]],.B [.B [.S]]],.B [.B [.B [.T 0x1114c84a963]]]],.B [.B [.B [.T 0x1114c742543]]]],.B [.B [.B [.B [.T 0x1114663a12a,.B [.T 0x4188c74254b,.T 0x12146b31d09,.T 0x11156331d09],.T 0x12146a31d09,.T 0x11154331d09],.B [.B [.T 0x4188c74254b,.T 0x41ac463a12a,.T 0x41ac463a12a],.B [.T 0x12146a598e8,.T 0x41a96231d09],.B [.T 0x11154b198e8]],.B [.T 0x121469518e8,.B [.T 0x11154b198e8]],.B [.T 0x11152a198e8]],.B [.B [.B [.T 0x4188c74254b,.T 0x41ac463a12a,.T 0x41ac463a12a],.B [.T 0x41a96231d09,.T 0x41a96231d09],.B [.T 0x41a96231d09]],.B [.B [.T 0x12146952cc7,.T 0x41a54b118e8],.B [.T 0x41a54b118e8]],.B [.B [.T 0x11152a58cc7]]],.B [.B [.T 0x1214684a8c7,.B [.T 0x41a12a588c7]],.B [.B [.T 0x11152a58cc7]]],.B [.B [.T 0x11150950cc7]]],.B [.B [.B [.B [.T 0x1208a74254b,.T 0x1208a74254b,.T 0x41ac463a12a],.B [.T 0x1208a74254b,.T 0x41a96231d09],.B [.T 0x41a96231d09]],.B [.B [.T 0x1208a74254b,.T 0x41a54b118e8],.B [.T 0x41a54b118e8]],.B [.B [.T 0x41a54b118e8]]],.B [.B [.B [.T 0x1214684a966,.T 0x41a12a588c7],.B [.T 0x41a12a588c7]],.B [.B [.T 0x41a12a588c7]]],.B [.B [.B [.T 0x11150952c66]]]],.B [.B [.B [.T 0x12146742546,.B [.T 0x419d0952c46]],.B [.B [.T 0x419d0952c46]]],.B [.B [.B [.T 0x11150952c66]]]],.B [.B [.B [.T 0x1114e84a866]]]],.B [.B [.B [.B [.T 0x1208a63a12a,.T 0x1208a63a12a,.B [.T 0x41a96231d09]],.B [.T 0x1208a63a12a,.B [.T 0x41a54b118e8]],.B [.B [.T 0x41a54b118e8]]],.B [.B [.T 0x1208a63a12a,.B [.T 0x41a12a588c7]],.B [.B [.T 0x41a12a588c7]]],.B [.B [.B [.T 0x41a12a588c7]]]],.B [.B [.B [.T 0x1208a63a12a,.B [.T 0x419d0952c46]],.B [.B [.T 0x419d0952c46]]],.B [.B [.B [.T 0x419d0952c46]]]],.B [.B [.B [.B [.T 0x1114e84a963]]]]],.B [.B [.B [.B [.T 0x1208a63a12a,.B [.T 0x4198e84a962]],.B [.B [.T 0x4198e84a962]]],.B [.B [.B [.T 0x4198e84a962]]]],.B [.B [.B [.B [.T 0x1114e84a963]]]]],.B [.B [.B [.B [.T 0x1114c742543]]]]],.B [.B [.B [.B [.B [.T 0x110ca63a12a,.T 0x4188a63a12a,.T 0x120d4531d09,.T 0x11286531d09],.B [.T 0x4188a63a12a,.T 0x41a84531d09,.T 0x41a84531d09],.B [.T 0x120d2a298e8,.T 0x41a542298e8],.B [.T 0x112543298e8]],.B [.B [.T 0x4188a63a12a,.T 0x41a84531d09,.T 0x41a84531d09],.B [.T 0x41a542298e8,.T 0x41a542298e8],.B [.T 0x41a542298e8]],.B [.B [.T 0x120d09514c7,.T 0x41a12a114c7],.B [.T 0x41a12a114c7]],.B [.B [.T 0x11212a194c7]]],.B [.B [.B [.T 0x4188a63a12a,.T 0x41a84531d09,.T 0x41a84531d09],.B [.T 0x41a542298e8,.T 0x41a542298e8],.B [.T 0x41a542298e8]],.B [.B [.T 0x41a12a114c7,.T 0x41a12a114c7],.B [.T 0x41a12a114c7]],.B [.B [.T 0x41a12a114c7]]],.B [.B [.B [.T 0x120ce84a8a6,.T 0x419d09508a6],.B [.T 0x419d09508a6]],.B [.B [.T 0x419d09508a6]]],.B [.B [.B [.T 0x111d0950ca6]]]],.B [.B [.B [.B [.T 0x4188a63a12a,.T 0x41a84531d09,.T 0x41a84531d09],.B [.T 0x41a542298e8,.T 0x41a542298e8],.B [.T 0x41a542298e8]],.B [.B [.T 0x41a12a114c7,.T 0x41a12a114c7],.B [.T 0x41a12a114c7]],.B [.B [.T 0x41a12a114c7]]],.B [.B [.B [.T 0x419d09508a6,.T 0x419d09508a6],.B [.T 0x419d09508a6]],.B [.B [.T 0x419d09508a6]]],.B [.B [.B [.T 0x419d09508a6]]]],.B [.B [.B [.B [.T 0x120cc742545,.T 0x4198e84a845],.B [.T 0x4198e84a845]],.B [.B [.T 0x4198e84a845]]],.B [.B [.B [.T 0x4198e84a845]]]],.B [.B [.B [.B [.T 0x1118e84a865]]]]],.B [.B [.B [.B [.B [.T 0x1208a63a12a,.T 0x1208a63a12a,.T 0x41a84531d09],.B [.T 0x1208a63a12a,.T 0x41a542298e8],.B [.T 0x41a542298e8]],.B [.B [.T 0x1208a63a12a,.T 0x41a12a114c7],.B [.T 0x41a12a114c7]],.B [.B [.T 0x41a12a114c7]]],.B [.B [.B [.T 0x1208a63a12a,.T 0x419d09508a6],.B [.T 0x419d09508a6]],.B [.B [.T 0x419d09508a6]]],.B [.B [.B [.T 0x419d09508a6]]]],.B [.B [.B [.B [.T 0x1208a63a12a,.T 0x4198e84a845],.B [.T 0x4198e84a845]],.B [.B [.T 0x4198e84a845]]],.B [.B [.B [.T 0x4198e84a845]]]],.B [.B [.B [.B [.T 0x4198e84a845]]]]],.B [.B [.B [.B [.B [.T 0x1208a63a12a,.T 0x4194c742542],.B [.T 0x4194c742542]],.B [.B [.T 0x4194c742542]]],.B [.B [.B [.T 0x4194c742542]]]],.B [.B [.B [.B [.T 0x4194c742542]]]]],.B [.B [.B [.B [.B [.T 0x1114c742543]]]]]]
set_option maxHeartbeats 16000000 in
private theorem initDom2_ok : verifyInitDom dom2AllSurv 7 baseRows 5 [] dom2Masks initDom2Cert = true := by decide +kernel

private abbrev VD := verify fTab true []
private def rw0 : Rows := seedRowsDom7 (dom2SmallUniq.getD 0 [])
private def rw1 : Rows := extend rw0 12 41
private def sc1 : Cert := .A 0 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [.M 0x7cae10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cee10c80,.M 0x7cee10c80,.M 0x7cee10c80,.M 0x7cee10c80,.M 0x7cee10c80,.A 0 [22,23,5,24,11,3,12,25,26,2,14,17,21] [.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7cef10c80,.A 0 [27,28,29,30,31] []],.A 12 [32,33,9,34,35,36,18,37,38,39,40,41,2,42,43,20,44,8,45,46,47,48,49,50,51,52,53,54,55,56,57] [.M 0x7d2479820,.A 0 [58,59,60,61,18,62,63,64,65,66,67,68,40,5,2,69,14,70,15,71,17] [.M 0x7c5033c80,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7d5033c80],.M 0x7de41ac20,.M 0x7de41a820,.M 0x7d2478820,.A 12 [32,33,9,34,35,36,18,37,38,39,40,41,2,42,43,20,44,8,45,46,47,48,49,50,51,52,53,54,55,56,57] [.M 0x7d2481820,.A 0 [58,72,73,74,63,18,75,64,76,68,40,26,2,69,14,70,15,71,17,61,5] [.M 0x7c5134080,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5134080],.M 0x7e041ac20,.M 0x7e041a820,.M 0x7d2480820,.A 12 [77,78,79,80,35,18,39,40,41,81,8,45,46,47,48,49,82,50,51,52,53,54] [.A 2 [83,84,79,78] [],.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d6e14480],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d2480820,.A 2 [85,86,87,88,58,18,89,74,40,21,90,53,91,41,5,2,14,70,15,71,17,92,93,94,95,8,46,11,96,63,47,48,49,82,68,97,12,50,51,52,54,55,98] [.M 0x7e2481820,.A 10 [99,100,101,89,102,85,86,103] [],.M 0x7e2e40c80,.A 10 [104,99,101,105,106,107] [],.M 0x7e241a820,.M 0x7e241ac20,.A 10 [99,108,101,102,89,109,85,103,2] [],.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d6e14480,.M 0x7e2c81820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7e2c81820,.M 0x7e2c81820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7e2c1a820,.M 0x7e2c1ac20,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7e2c1a820,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5114080],.M 0x7d6e14080,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d6e14080],.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d2478820,.M 0x7d2478820,.M 0x7d2478820,.A 0 [87,58,66,85,110,111,75,18,64,9,26,112,21,91,113,114,14,70,15,17,92,115,116,117,11,61,96,63,68,118,97,12,119,5] [.M 0x7cd040c80,.M 0x7cf040c80,.A 0 [120,121,122,123,124,125,126] [],.A 0 [127,128,129,130,95,9,85] [],.M 0x7d5033c80,.A 0 [120,131,124,132,133,134,46,2,135,87] [],.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7d5013c80],.M 0x7d6e13c80,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d2478820,.M 0x7d2478820,.M 0x7d6e13c80],.A 12 [136,137,138,51,139,8,9,41,140,141,81,34,55,142,143,2,47,144,52,145] [.M 0x7d2479820,.A 0 [3,146,147,148,149,150,151,11,26,152,153,154,19,111,119,155,156,14,15,157,17,92,115,116,96,118,158,12,20,21,5,159,160,161,162] [.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cf040c80,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.A 0 [163,121,152,122,119,123,115] [],.A 0 [163,131,124,132,164,134,46,2,135,165] [],.A 0 [166,131,152,21,116,119,17,92,115,159] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7cd110c80]],.M 0x7d2479820,.M 0x7d6e33c80,.M 0x7de41ac20,.A 12 [136,137,138,51,139,8,9,41,140,141,81,34,55,142,143,2,47,144,52,145] [.M 0x7d2481820,.A 12 [90,79,88,51,8,9,41,2,81,21,142,47,144,52,55,98,145] [.M 0x7d2489820,.M 0x7d6e34480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480],.M 0x7d2481820,.M 0x7d6e34080,.M 0x7e041ac20,.A 12 [167,168,1,51,8,41,169,81,142,47,144,52,145] [.M 0x7d2489820,.M 0x7d6e34480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480],.M 0x7d2480820,.M 0x7d2480820,.M 0x7d6e14080,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d4e14080],.M 0x7d2478820,.M 0x7d2478820,.M 0x7d6e13c80,.M 0x7d0478820,.M 0x7d2478820,.M 0x7d4e13c80]]
set_option maxHeartbeats 16000000 in
private theorem st1 : VD 10 (extend rw1 13 3301) 14 sc1 = true := by decide +kernel
private def sc2 : Cert := .A 12 [170,171,9,34,35,172,18,173,174,39,40,41,42,43,20,2,44,8,45,46,47,48,49,50,51,52,53,54,55,175,176] [.M 0x7d2471820,.A 0 [177,178,179,180,181,63,182,135,18,183,184,185,186,187,68,40,26,5,188,189,2,14,70,15,71,17] [.M 0x7c4f33880,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7cef10c80,.M 0x7cef10c80,.M 0x7cef10c80,.M 0x7cef10c80,.M 0x7cef10c80,.M 0x7cef10c80,.A 0 [190,191,192,61,18,62,63,193,189,194,67,68,40,5,2,69,14,70,15,71,17] [.M 0x7c5033880,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7d5033880],.M 0x7d4f33880,.A 0 [195,196,61,177,62,197,18,63,188,198,199,20,189,113,5,14,70,200,15,17,68,201] [.M 0x7c5033880,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7d5033880,.M 0x7d5033880,.M 0x7d5033880],.M 0x7d4f33880,.A 0 [202,203,204,185,18,6,62,205,206,207,208,209,188,197,2,14,70,71,17,68] [.M 0x7c5033880,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7d5033880],.M 0x7d4f33880],.M 0x7dc41ac20,.M 0x7dc41a820,.M 0x7d2470820,.A 12 [170,171,9,34,35,172,18,173,174,39,40,41,42,43,20,2,44,8,45,46,47,48,49,50,51,52,53,54,55,175,176] [.M 0x7d2479820,.A 12 [170,171,210,34,9,35,174,18,211,40,172,42,43,20,212,44,39,8,45,46,47,48,49,50,51,52,53,54,41,55,176,213,214,215] [.A 12 [216,217,218,8,46,51,47,40,52,54] [.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820],.M 0x7e0479c20,.A 12 [219,220,221,222,47,9] [],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.A 12 [219,217,223,224,225,97,2,9,226] [],.M 0x7d6d14080,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d6d14080],.M 0x7de41ac20,.M 0x7de41a820,.M 0x7d2478820,.A 12 [227,228,229,230,35,18,39,40,41,81,8,45,46,47,48,49,82,50,51,52,53,54] [.A 12 [216,231,232,233,47,9] [],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d6d14080],.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d2478820,.M 0x7d2478820,.M 0x7d2478820,.A 12 [234,235,236,237,35,18,238,239,25,40,21,240,2,8,45,46,47,48,241,49,144,50,51,52,53,54,41,55,98,145] [.A 12 [216,220,221,242,222,47,9] [],.A 12 [243,244,245,175,246,236] [],.M 0x7d0481820,.M 0x7d2481820,.A 12 [216,217,242,247,248,97,2,9,234] [],.M 0x7d6d34080,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d6d14080],.M 0x7d6d13c80,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d2478820,.M 0x7d2478820,.M 0x7d6d13c80],.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d2470820,.M 0x7d2470820,.M 0x7d2470820,.A 12 [173,171,34,249,250,251,9,252,35,18,2,253,254,239,40,255,138,39,96,20,256,257,258,44,81,8,45,46,47,48,241,49,144,82,50,51,153,52,53,54,41,55,98,145,170,259,260,261,262,263] [.M 0x7d2479c20,.A 0 [264,265,266,267,268,6,269,270,148,271,272,67,18,273,274,275,151,20,276,277,199,96,91,278,279,280,281,14,70,15,71,17,92,115,135,282,118,97,12,3,283,21,119,159,284,285] [.M 0x7cb040c80,.M 0x7cd040c80,.M 0x7cf048c80,.M 0x7cf040c80,.M 0x7cf040c80,.M 0x7c503bc80,.M 0x7c503bc80,.M 0x7d5033880,.M 0x7c503bc80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.A 0 [286,287,288,272,289,110,266,290,18,151,291,21,292,62,293,40,91,119,14,70,200,15,71,17,294,92,115,118,97,12] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7d5133880,.M 0x7c513bc80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5113880],.M 0x7d5013880,.A 0 [295,296,266,110,6,62,297,298,299,300,18,199,118,153,205,291,12,91,119,279,301,302,14,70,200,15,71,17,92,115,11,97,21,278,284,303,304,305] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7c513bc80,.M 0x7c513bc80,.M 0x7d5133880,.M 0x7c513bc80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5113880,.M 0x7d5113880,.M 0x7d5113880],.M 0x7d5013880,.A 0 [295,306,307,135,308,297,266,309,62,110,68,310,8,293,119,279,188,299,14,70,15,71,17,92,115,19,97,205,21,278,284] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7c513bc80,.M 0x7d5133880,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5113880],.M 0x7d5013880],.M 0x7d0479820,.M 0x7d2479820,.A 0 [135,311,312,313,148,314,193,315,271,316,111,177,317,18,5,318,67,40,21,319,6,62,119,320,321,156,322,14,70,15,71,17,92,115,116,11,61,323,63,68,118,12,3,20,205,159,278,284,188,324,325,326] [.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cf040c80,.M 0x7cf040c80,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7d5033880,.M 0x7c5033c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.A 0 [327,286,289,290,110,272,328,18,5,291,288,21,193,2,118,329,40,330,14,70,200,15,71,17,92,115,116,117,11,61,63,68,12,119] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7d5133880,.M 0x7c5133c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5113880],.M 0x7d5013880,.A 0 [295,296,110,297,331,62,318,332,111,188,18,5,199,20,310,333,291,118,12,119,334,302,304,14,70,200,15,71,17,92,115,116,117,11,61,63,68,205,21,278,284,335] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7c5133c80,.M 0x7c5133c80,.M 0x7d5133880,.M 0x7c5133c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5113880,.M 0x7d5113880,.M 0x7d5113880],.M 0x7d5013880,.A 0 [336,295,308,309,297,134,307,62,110,68,279,310,188,2,8,119,299,14,95,70,15,71,17,92,115,116,19,117,61,63,97,205,21,278,284] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7c5133c80,.M 0x7d5133880,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5113880],.M 0x7d5013880],.M 0x7d0479820,.M 0x7d2479820,.A 0 [177,337,266,193,314,338,325,339,135,110,10,340,62,11,341,179,97,283,112,75,291,342,343,113,91,278,279,344,2,14,345,70,15,17,92,115,68,282,118,119,5,272,188,311] [.M 0x7cb040c80,.M 0x7cd040c80,.M 0x7cf048c80,.M 0x7cf040c80,.M 0x7cf040c80,.M 0x7c5033c80,.M 0x7c5033c80,.M 0x7d5033880,.M 0x7c5033c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.A 0 [346,288,289,347,327,110,266,18,151,291,290,21,267,9,62,40,91,119,65,14,70,200,15,71,17,92,115,68,118,97,5] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7d5133880,.M 0x7c5133c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5113880],.M 0x7d5013880,.A 0 [348,296,266,110,6,62,297,299,344,300,18,199,118,205,291,97,209,91,119,5,279,188,349,302,14,70,200,71,17,92,115,11,68,278,303,305,332] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7c5133c80,.M 0x7c5133c80,.M 0x7d5133880,.M 0x7c5133c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5113880,.M 0x7d5113880,.M 0x7d5113880],.M 0x7d5013880,.A 0 [348,307,308,350,336,297,266,271,62,351,343,68,325,309,9,97,40,279,299,14,70,15,71,17,92,115,19,119,278,188] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7c5133c80,.M 0x7d5133880,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cf110c80,.M 0x7cf110c80,.M 0x7d5113880],.M 0x7d5013880],.M 0x7d6d33c80,.M 0x7de471820,.M 0x7de41ac20,.M 0x7d2478820,.A 12 [352,353,354,355,35,18,356,239,25,40,21,240,2,8,45,46,47,48,241,49,144,50,51,52,53,54,41,55,98,145] [.A 12 [216,357,358,242,359,47,9] [],.A 12 [243,244,245,175,246,354] [],.M 0x7d0481820,.M 0x7d2481820,.A 12 [216,360,242,247,248,97,2,9,352] [],.M 0x7d6d34080,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d6d14080],.M 0x7d0478820,.M 0x7d0478820,.M 0x7d2478820,.M 0x7d2478820,.A 12 [361,362,137,35,18,239,25,40,258,363,364,365,366,138,48,20,153,246,367,240,8,45,46,47,241,49,144,50,51,52,53,54,41,55,98,145,260,261,262,263,368,369,370,371] [.A 12 [358,359,372,361,373,68,374,50,55,145] [.A 4 [375,376,1] [],.A 4 [375,376,1] []],.A 12 [223,224,225,361,377,97,378,50,98,145] [.A 4 [375,376,1] [],.A 4 [375,376,1] []],.M 0x7d0481820,.M 0x7d2481820,.A 12 [379,380,381,361,382,21,383,55,98,145] [.A 4 [375,376,1] [],.A 4 [375,376,1] []],.M 0x7d6d34080,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d6d14080,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d6d14080,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d6d14080],.M 0x7d6d13c80,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d2478820,.M 0x7d2478820,.M 0x7d2478820,.A 12 [361,384,385,386,258,9,8,310,363,387,366,68,2,239,46,47,241,50,51,40,153,52,54,55,98,145,260,261,262,263] [.A 12 [216,388,242,247,248,97,2,9,361] [],.A 12 [243,244,245,175,246,138,389,386] [],.M 0x7d0481820,.M 0x7d2481820,.A 12 [216,390,242,247,379,47,9] [],.M 0x7d6d34080,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d6d14080,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820],.M 0x7d6d13c80,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d2478820,.M 0x7d2478820,.M 0x7d6d13c80],.M 0x7d6d13880,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d2470820,.M 0x7d2470820,.M 0x7d6d13880]
set_option maxHeartbeats 16000000 in
private theorem st2 : VD 10 (extend rw1 13 1509) 14 sc2 = true := by decide +kernel
private def sc3 : Cert := .A 12 [137,391,138,51,392,8,9,41,141,1,81,34,55,393,394,395,47,144,52,145] [.M 0x7d2471820,.A 0 [3,396,397,148,398,399,151,11,26,400,153,401,19,111,119,402,403,14,15,157,17,92,115,116,96,118,158,12,20,21,5,159,404,405,406] [.M 0x7ccf40c80,.M 0x7ccf40c80,.M 0x7cef40c80,.M 0x7c4f33880,.M 0x7c4f33880,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7cef10c80,.M 0x7cef10c80,.M 0x7cef10c80,.A 0 [3,396,397,148,398,399,151,11,26,400,153,401,19,111,119,402,403,14,15,157,17,92,115,116,96,118,158,12,20,21,5,159,404,405,406] [.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cf040c80,.M 0x7c5033880,.M 0x7c5033880,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.A 0 [407,408,400,409,119,410,115] [],.A 0 [407,411,412,413,414,134,46,2,135,415] [],.A 0 [416,411,400,21,116,119,17,92,115,159] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7cd110c80]],.A 12 [391,417,9,34,2,418,35,419,420,18,421,40,422,423,424,425,138,96,68,426,427,428,429,8,45,46,47,241,49,144,50,52,54,55,98,145,430,321,431,432,433,434] [.M 0x7d0481c20,.M 0x7d2481c20,.A 12 [435,436,417,437,438,439,440,294,8,434,82,441,442,239,21,429,431,443,81,45,46,47,241,49,144,50,52,54,55,98,145,432,425,444,445,446] [.M 0x7d0489820,.M 0x7d2489820,.M 0x7d4d34480,.M 0x7d6d34480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4d14480,.M 0x7d6d14480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4d14480,.M 0x7d6d14480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d4d14480],.A 12 [435,447,448,417,437,449,9,439,8,441,450,82,451,21,452,46,47,49,50,52,54,55,98,145,453,429,431,432] [.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4d14480,.M 0x7d6d14480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d4d14480],.M 0x7d0481820,.M 0x7d2481820,.M 0x7d4d34080,.M 0x7d6d34080,.M 0x7e041ac20,.M 0x7e041a820,.A 12 [454,455,456,417,457,35,458,18,40,9,21,459,2,460,81,239,8,45,46,47,241,49,144,50,52,54,55,98,145] [.M 0x7d0489820,.M 0x7d2489820,.M 0x7d4d34480,.M 0x7d6d34480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d4d14480],.M 0x7d0480820,.M 0x7d2480820,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4d14080,.M 0x7d6d14080,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4d14080],.A 0 [3,396,397,148,398,399,151,11,26,400,153,401,19,111,119,402,403,14,15,157,17,92,115,116,96,118,158,12,20,21,5,159,404,405,406] [.M 0x7cd040c80,.M 0x7cd040c80,.M 0x7cf040c80,.M 0x7c5033880,.M 0x7c5033880,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cf010c80,.M 0x7cf010c80,.M 0x7cf010c80,.A 0 [461,462,400,21,116,119,17,92,115,159] [.M 0x7cd140c80,.M 0x7cf140c80,.M 0x7cd110c80],.A 0 [461,463,464,465,466,134,49,2,135,467] [],.A 0 [468,469,470,471,351,464,115] []]],.M 0x7d2471820,.M 0x7d6d33880,.M 0x7dc41ac20,.A 12 [137,391,138,51,392,8,9,41,141,1,81,34,55,393,394,395,47,144,52,145] [.M 0x7d2479820,.A 12 [235,472,236,51,473,8,1,81,41,21,393,47,144,52,55,98,145] [.M 0x7d2481820,.M 0x7d6d34080,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d4d14080],.M 0x7d2479820,.M 0x7d6d33c80,.M 0x7de41ac20,.A 12 [474,475,1,51,8,41,476,81,393,47,144,52,145] [.M 0x7d2481820,.M 0x7d6d34080,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d4d14080],.M 0x7d2478820,.M 0x7d2478820,.M 0x7d6d13c80,.M 0x7d0478820,.M 0x7d2478820,.M 0x7d4d13c80],.M 0x7d2470820,.M 0x7d2470820,.M 0x7d6d13880,.M 0x7d0470820,.M 0x7d2470820,.M 0x7d4d13880]
set_option maxHeartbeats 16000000 in
private theorem st3 : VD 10 (extend rw1 13 997) 14 sc3 = true := by decide +kernel
private def sc0 : Cert := .A 0 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [.M 0x7cad10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ced10c80,.M 0x7ced10c80,.M 0x7ced10c80,.M 0x7ced10c80,.M 0x7ced10c80,sc1,sc2,sc3]
set_option maxHeartbeats 16000000 in
private theorem st0 : VD 11 rw1 13 sc0 = true := by
  refine verify_ask_split (surv := [1349,3365,3877,3173,357,1381,3429,1893,3301,1509,997]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 10 (extend rw1 13 1349) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw1 13 3365) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw1 13 3877) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw1 13 3173) 14 (.M 0x7ced10c80) = true),(by decide +kernel : VD 10 (extend rw1 13 357) 14 (.M 0x7ced10c80) = true),(by decide +kernel : VD 10 (extend rw1 13 1381) 14 (.M 0x7ced10c80) = true),(by decide +kernel : VD 10 (extend rw1 13 3429) 14 (.M 0x7ced10c80) = true),(by decide +kernel : VD 10 (extend rw1 13 1893) 14 (.M 0x7ced10c80) = true),st1,st2,st3⟩
private def dom2sCert0 : Cert := .A 3 [0,1,2] [sc0]
set_option maxHeartbeats 16000000 in
private theorem dom2s_0_ok : VD 12 rw0 12 dom2sCert0 = true := by
  refine verify_ask_split (surv := [41]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  exact st0
private def dom2sCert1 : Cert := .A 3 [0,477,478,479,480] [.A 3 [481,268,480,479,478,0,482] []]
private theorem dom2s_1_ok : VD 12 (seedRowsDom7 (dom2SmallUniq.getD 1 [])) 12 dom2sCert1 = true := by decide +kernel
private def dom2sCert2 : Cert := .A 3 [483,484,485,486,487,488,489,0] [.A 3 [490,491,479,484,492,483,489,0] [.M 0x7d4d18820,.M 0x7d4d18820,.A 3 [493,494,491,495,483,496,489] [.A 10 [497,498,499,500,501,494,502,503,484,504] [.A 10 [505,497,506,507,508] []]]],.M 0x7d4c18820,.A 4 [509,510,511,512,513,514,515,516,517,518,519,520,521,522,523] [.A 4 [524,525,511,526,527,515,513,528,521,523] [.M 0x7d0470820,.M 0x7d0470820,.A 4 [529,530,527,509,516,510,513,525,531] [.A 14 [532,533,485,534,535,516,536] [.A 3 [537,538,532,539,540,541,542] [.M 0x7d5118820]]]],.M 0x7d0468820,.A 3 [532,543,533,544,545,546,547,548,485,549,550,551,487,489,552,553,554] [.A 3 [555,532,556,557,533,558,559,543] [.M 0x7d4f18820],.A 14 [560,561,562,563,564,565,485] [.A 4 [566,567,568,562,509,569,521] [.M 0x7d0480820]],.A 3 [570,571,572,573,574,551,547,485,575,486,487,544] [.A 14 [560,509,562,576,577,512,578] [.A 4 [579,580,581,560,582,583,584] [.M 0x7d0488820]]],.A 3 [555,585,533,556,558,559,543] [.M 0x7d4f18820],.M 0x7d4e18820,.A 3 [586,571,587,543,588,551,547,485,19,486,487,544] [.A 14 [560,562,516,589,485,590,591,592] [.A 4 [579,593,582,562,509,569,521] [.M 0x7d0488820]]]],.A 13 [532,533,594,595,596,597,598,599] [.A 3 [597,600,559,556,557,533,601] [.M 0x7d4f18820]],.M 0x7d0468820,.A 13 [532,485,533,602,516,603] [.A 3 [559,604,556,533,605,0] [.M 0x7d4f18820]]],.A 12 [510,606,516,607,590,608,485,517] [.A 12 [609,610,526,528,510] [.M 0x7d0470820],.M 0x7d0468820,.A 12 [560,562,611,612,613,614,615,608] [.A 4 [614,616,617,618,619,620,621] [.M 0x7d0478820]]],.M 0x7d4c18820,.A 12 [516,510,622,623,485,517] [.A 12 [526,524,624,485,623] [.M 0x7d0470820],.M 0x7d0468820,.A 12 [560,516,562,623,485,622] [.A 4 [625,626,627,562,628,629] [.M 0x7d0478820]]]]
set_option maxHeartbeats 16000000 in
private theorem dom2s_2_ok : VD 12 (seedRowsDom7 (dom2SmallUniq.getD 2 [])) 12 dom2sCert2 = true := by decide +kernel
private def rw2 : Rows := seedRowsDom7 (dom2SmallUniq.getD 3 [])
private def rw3 : Rows := extend rw2 12 146
private def sc5 : Cert := .A 4 [633,634,635,636,637,638,639,640,641,642,643,14,15,644,92,645,646] [.M 0x7d2470820,.A 4 [647,648,635,649,638,633,641,650,651,14,15,652,645] [.M 0x7d0478820,.M 0x7d0478820,.M 0x7d2478820,.A 4 [653,654,655,656,657] []],.M 0x7ce470820,.M 0x7d0470820,.M 0x7d2470820,.M 0x7d2470820,.M 0x7d2470820,.A 12 [658,659,639,660,439,661,652,662,663,664,642,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684] [.M 0x7de471420,.M 0x7de41a820,.M 0x7ccf40c80,.A 4 [685,686,687,688,652,689,690,691,692,693,694,695,635,696,697,639,698,14,70,15] [.M 0x7c4f2c080,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4f2c080],.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 12 [658,659,639,660,439,661,652,662,663,664,642,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684] [.M 0x7e0471420,.M 0x7e041a820,.M 0x7cd040c80,.A 4 [685,699,700,701,689,652,702,691,703,695,696,697,704,639,698,14,70,15,688,635] [.M 0x7c502c480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d502c480],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 12 [705,706,707,708,439,652,664,679,665,709,671,669,672,673,674,675,710,676,677,680,681,682] [.A 2 [711,712,707,706] [],.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d7113880],.A 2 [713,714,715,716,685,652,717,701,645,679,718,719,681,635,665,666,14,70,15,71,92,720,721,722,723,638,724,689,671,669,673,674,695,725,641,675,710,676,677,678,726,680,682] [.M 0x7e2471420,.A 10 [727,728,729,730,731,732] [],.M 0x7e3040c80,.A 10 [729,733,728,717,734,713,714,735] [],.M 0x7e241a820,.M 0x7e241ac20,.A 10 [729,736,728,734,717,737,713,735,632] [],.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d5014480,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7d113b020,.M 0x7d113b020,.M 0x7d313b020,.M 0x7d313b020,.M 0x7d313b020,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d113b020,.M 0x7d113b020,.M 0x7d113b020,.M 0x7d313b020,.M 0x7d313b020,.M 0x7d313b020,.M 0x7d313b020,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d7113880,.M 0x7d113b020,.M 0x7d113b020,.M 0x7d113b020,.M 0x7d313b020,.M 0x7d313b020,.M 0x7d513b080],.M 0x7d7013880,.M 0x7d7013880],.A 4 [715,685,693,713,738,739,702,652,691,639,645,719,704,740,697,741,14,70,15,71,92,115,742,743,638,688,724,689,695,744,725,641,745,635] [.A 4 [746,747,748,749,750,695,751,70] [],.A 4 [752,753,754,755,723,639,713] [],.M 0x7d0481420,.M 0x7d2481420,.M 0x7d4f2c080,.A 4 [746,756,749,757,758,632,669,639,759,715] [],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4f14080],.M 0x7d6f13880,.M 0x7d6f13880],.M 0x7d0470820,.M 0x7d2470820,.A 12 [760,761,762,677,763,671,632,665,658,764,709,765,766,767,768,639,673,769,680,770] [.M 0x7de471820,.M 0x7ccf40c80,.M 0x7ccf40c80,.A 4 [633,771,772,773,774,775,776,638,777,778,779,780,781,782,783,739,745,784,14,785,15,71,92,115,742,744,641,645,642,635,786,787,160,788] [.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d0481420,.M 0x7d2481420,.M 0x7c4f2c080,.A 4 [789,747,779,748,745,751,115] [],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.A 4 [789,756,790,791,792,632,669,639,759,793] [],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.A 4 [794,756,779,645,742,745,15,71,115,786] [.M 0x7d0489420,.M 0x7d2489420,.M 0x7d0488820]],.M 0x7d6f2b880,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 12 [760,761,762,677,763,671,632,665,658,764,709,765,766,767,768,639,673,769,680,770] [.M 0x7e0471820,.M 0x7cd040c80,.M 0x7cd040c80,.A 12 [718,795,716,677,671,632,665,666,709,645,767,673,769,678,726,680,770] [.M 0x7cd140c80,.M 0x7d712b880,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7d5113880],.M 0x7d702b880,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 12 [796,797,631,677,671,665,798,709,767,673,769,680,770] [.M 0x7cd140c80,.M 0x7d712b880,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7d5113880],.M 0x7d7013880,.M 0x7d5013880],.M 0x7d6f13880,.M 0x7d4f13880]]
set_option maxHeartbeats 16000000 in
private theorem st5 : VD 10 (extend rw3 13 3988) 14 sc5 = true := by decide +kernel
private def sc6 : Cert := .A 12 [799,800,639,660,439,801,652,802,803,664,642,665,667,668,669,632,670,671,672,673,674,675,676,677,678,679,680,681,682,804,805] [.M 0x7dc469420,.M 0x7dc41a820,.M 0x7cce40c80,.A 4 [806,807,808,809,810,689,811,759,652,812,813,814,815,816,695,635,696,697,704,817,818,639,14,70,15] [.M 0x7c4e2bc80,.A 4 [819,820,821,688,652,689,690,822,818,823,694,695,635,696,697,639,698,14,70,15] [.M 0x7c4e2c080,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4e2c080],.M 0x7d2478820,.M 0x7d2478820,.M 0x7d4e33c80,.A 4 [824,825,688,806,690,826,652,689,817,827,828,642,818,635,697,14,70,15,644,92,695,829] [.M 0x7c4e2c080,.M 0x7d2480820,.M 0x7d4e34080,.M 0x7d2480820,.M 0x7d4e2c080,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4e2c080],.M 0x7ce478820,.M 0x7d2478820,.M 0x7d2478820,.M 0x7d4e2bc80,.A 4 [830,831,832,814,637,652,833,834,817,835,689,690,696,826,639,698,14,70,15,720,695] [.M 0x7c4e2c080,.M 0x7d2480820,.M 0x7d4e34080,.M 0x7d0480820,.M 0x7d2480820],.M 0x7d0478820,.M 0x7d2478820,.M 0x7d2478820,.M 0x7d4e2bc80],.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.A 12 [799,800,639,660,439,801,652,802,803,664,642,665,667,668,669,632,670,671,672,673,674,675,676,677,678,679,680,681,682,804,805] [.M 0x7de469420,.M 0x7de41a820,.M 0x7ccf40c80,.A 12 [799,800,836,660,639,439,803,652,837,642,801,667,668,669,838,670,671,664,672,673,674,675,676,677,678,679,680,681,682,665,805,839,840,841] [.M 0x7e041a820,.A 12 [842,843,844,671,669,677,673,679,680,682] [.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 12 [845,846,847,848,849,632] [],.A 12 [845,843,850,851,852,725,632,666,853] [],.M 0x7d7013480,.M 0x7d7013480],.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 12 [854,855,856,857,439,652,664,679,665,709,671,669,672,673,674,675,710,676,677,680,681,682] [.A 12 [858,859,847,848,849,632] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d7013480],.A 12 [860,861,862,863,439,652,864,865,679,866,645,867,632,671,669,672,673,674,675,868,769,676,677,678,726,680,681,682,665,770] [.M 0x7cb040c80,.M 0x7cd040c80,.A 12 [858,846,847,848,850,849,632] [],.A 12 [869,870,871,804,872,862] [],.A 12 [858,843,850,851,852,725,632,666,860] [],.M 0x7d702b480,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d7013480],.M 0x7d6f13480,.M 0x7d6f13480],.A 12 [802,800,660,873,874,875,639,876,439,652,666,877,878,865,642,879,880,762,664,881,882,883,709,670,671,669,672,673,674,675,868,710,769,676,677,678,778,726,679,680,681,682,665,770,884,799,885,886,887,888,889] [.M 0x7de469420,.M 0x7de41a820,.M 0x7caf40c80,.M 0x7caf40c80,.M 0x7ccf48c80,.M 0x7ccf40c80,.M 0x7ccf40c80,.A 4 [890,891,892,893,833,637,894,895,773,896,897,694,652,898,899,900,776,645,901,902,828,719,642,903,904,905,906,907,14,70,15,71,92,720,115,759,908,744,725,633,641,745,909,910,911] [.M 0x7d2481820,.M 0x7c4f34080,.M 0x7ce481420,.M 0x7d2481420,.M 0x7c4f2c080,.M 0x7d0481420,.M 0x7d2481420,.M 0x7d4e2c080,.M 0x7c4f2c080,.A 4 [912,913,914,897,915,738,892,916,652,776,906,645,917,690,719,745,918,696,697,14,70,15,71,919,644,115,744,725,641] [.M 0x7d0489420,.M 0x7d2489420,.M 0x7d4e2c480,.M 0x7c4f2c480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d4e14480],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d4e14080,.A 4 [920,921,892,738,637,690,922,923,924,925,652,828,744,645,906,641,719,834,745,778,904,926,927,14,70,15,71,644,92,720,115,638,725,903,910,928,929,930] [.M 0x7c4f34480,.M 0x7c4f2c480,.M 0x7d0489420,.M 0x7d2489420,.M 0x7d4e2c480,.M 0x7c4f2c480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d4e14480],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d4e14080,.A 4 [920,931,932,759,933,922,892,934,690,738,695,879,935,745,918,696,904,817,924,70,15,71,720,115,783,725,645,834,903,910] [.M 0x7c4f34480,.M 0x7d0489420,.M 0x7d2489420,.M 0x7d4e2c480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4e14080],.A 4 [759,936,937,938,773,939,822,940,941,942,743,806,652,635,943,944,742,828,645,679,906,945,694,745,946,947,14,70,15,71,92,720,115,638,688,948,689,695,744,633,641,642,834,778,949,903,910,817,905,950,951] [.M 0x7c4f34080,.M 0x7d0481420,.M 0x7d2481420,.M 0x7c4f2c080,.M 0x7d0481420,.M 0x7d2481420,.M 0x7d4e2c080,.M 0x7c4f2c080,.M 0x7d2480820,.A 4 [952,912,915,916,738,897,953,652,635,906,914,645,822,639,744,954,696,697,781,14,70,15,71,644,115,742,743,638,688,689,695,641,745] [.M 0x7d0489420,.M 0x7d2489420,.M 0x7d4e2c480,.M 0x7c4f2c480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d4e14480],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4e14080,.A 4 [920,921,738,922,955,690,956,957,739,817,652,635,828,645,958,906,942,744,641,642,834,745,927,929,14,70,15,71,644,92,720,115,742,743,638,688,689,695,719,903,910] [.M 0x7c4f34480,.M 0x7c4f2c480,.M 0x7d0489420,.M 0x7d2489420,.M 0x7d4e2c480,.M 0x7c4f2c480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d4e14480],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4e14080,.A 4 [920,959,933,934,922,632,932,690,738,695,904,879,817,639,935,745,696,924,723,70,15,71,720,115,742,783,743,688,689,725,645,834,903,910] [.M 0x7c4f34480,.M 0x7d0489420,.M 0x7d2489420,.M 0x7d4e2c480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4e14080],.A 4 [806,960,961,822,939,962,947,963,759,738,782,964,638,690,965,808,725,909,702,740,906,966,967,719,697,903,904,968,639,14,969,70,15,71,92,115,908,695,744,745,635,897,817,936] [.M 0x7d2481820,.M 0x7c4f34080,.M 0x7ce481420,.M 0x7d2481420,.M 0x7c4f2c080,.M 0x7d0481420,.M 0x7d2481420,.M 0x7d4e2c080,.M 0x7c4f2c080,.A 4 [970,914,915,971,952,738,961,652,776,906,916,645,893,639,690,719,745,696,697,692,14,70,15,71,644,115,695,744,725,635] [.M 0x7d0489420,.M 0x7d2489420,.M 0x7d4e2c480,.M 0x7c4f2c480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d4e14480],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d4e14080,.A 4 [972,921,961,738,637,690,922,924,968,925,652,828,744,834,906,725,719,745,635,696,904,817,973,927,14,70,15,71,644,720,115,638,695,903,928,930,957] [.M 0x7c4f34480,.M 0x7c4f2c480,.M 0x7d0489420,.M 0x7d2489420,.M 0x7d4e2c480,.M 0x7c4f2c480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d2488820,.M 0x7d4e14480],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4e14080,.A 4 [972,932,933,974,959,922,961,896,690,975,967,695,947,934,639,725,696,697,904,924,14,70,15,71,115,783,745,903,817] [.M 0x7c4f34480,.M 0x7d0489420,.M 0x7d2489420,.M 0x7d4e2c480,.M 0x7d0488820,.M 0x7d2488820,.M 0x7d4e14480,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2488820],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.M 0x7d4e14080],.M 0x7d6f2b480,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 12 [976,861,862,863,439,652,946,865,679,866,645,867,632,671,669,672,673,674,675,868,769,676,677,678,726,680,681,682,665,770] [.M 0x7cb040c80,.M 0x7cd040c80,.A 12 [858,977,847,848,850,849,632] [],.A 12 [869,870,871,804,872,862] [],.A 12 [858,978,850,851,852,725,632,666,976] [],.M 0x7d702b480,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d7013480],.A 12 [979,980,761,439,652,865,642,879,866,882,981,982,983,883,762,674,984,867,671,669,672,673,675,868,769,676,677,834,678,778,726,679,680,681,682,665,770,886,887,888,889,985,986,987,988] [.M 0x7cb040c80,.M 0x7cd040c80,.A 12 [847,848,989,979,990,695,991,676,678,770] [.A 0 [992,993,631] [],.A 0 [992,993,631] []],.A 12 [850,851,852,979,994,725,995,676,726,770] [.A 0 [992,993,631] [],.A 0 [992,993,631] []],.A 12 [996,997,998,979,999,645,1000,678,726,770] [.A 0 [992,993,631] [],.A 0 [992,993,631] []],.M 0x7d702b480,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d7013480,.M 0x7d7013480,.M 0x7d7013480],.M 0x7d6f13480,.A 12 [979,1001,1002,1003,882,639,724,679,1004,880,695,884,632,671,669,673,868,769,676,677,678,778,726,680,682,770,886,887,888,889] [.M 0x7cb040c80,.M 0x7cd040c80,.A 12 [858,1005,850,851,852,725,632,666,979] [],.A 12 [869,870,871,804,872,762,1006,1003] [],.A 12 [858,1007,850,851,996,849,632] [],.M 0x7d702b480,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d7013480],.M 0x7d6f13480,.M 0x7d6f13480],.M 0x7d6e13480,.M 0x7d6e13480]
set_option maxHeartbeats 16000000 in
private theorem st6 : VD 10 (extend rw3 13 1972) 14 sc6 = true := by decide +kernel
private def sc7 : Cert := .A 12 [761,799,762,677,1008,671,632,665,764,709,1009,765,766,1010,1011,639,673,769,680,770] [.M 0x7dc469820,.M 0x7cce40c80,.M 0x7cce40c80,.A 4 [633,1012,1013,773,1014,1015,776,638,777,778,1016,1017,1018,782,783,739,745,1019,14,785,15,71,92,115,742,744,641,645,642,635,786,1020,404,1021] [.M 0x7d0479420,.M 0x7c4e2bc80,.M 0x7d0479420,.M 0x7d2479420,.M 0x7c4e2bc80,.A 4 [633,1012,1013,773,1014,1015,776,638,777,778,1016,1017,1018,782,783,739,745,1019,14,785,15,71,92,115,742,744,641,645,642,635,786,1020,404,1021] [.M 0x7d0481420,.M 0x7c4e2c080,.M 0x7d0481420,.M 0x7d2481420,.M 0x7c4e2c080,.A 4 [1022,1023,1016,1024,745,1025,115] [],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.A 4 [1022,1026,1027,1028,1029,632,669,639,759,1030] [],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.A 4 [1031,1026,1016,645,742,745,15,71,115,786] [.M 0x7d0489420,.M 0x7d2489420,.M 0x7d0488820]],.M 0x7ce478820,.M 0x7d0478820,.M 0x7d2478820,.M 0x7d2478820,.A 12 [799,1032,639,660,666,1033,439,1034,1035,652,1036,642,1037,1038,1039,1040,762,724,669,1041,1042,1043,1044,1045,671,672,673,675,868,769,676,678,726,680,682,770,1046,1047,1048,1049,1050,1051] [.M 0x7e0469420,.M 0x7e0469820,.M 0x7cb048c80,.M 0x7cb040c80,.M 0x7cd048c80,.M 0x7cd040c80,.A 12 [1052,1053,1032,1054,1055,1056,426,919,671,1050,710,1041,1057,865,645,1044,1048,1058,709,669,672,673,675,868,769,676,678,726,680,682,770,1049,1040,1059,1060,1061] [.M 0x7cb140c80,.M 0x7cd140c80,.M 0x7d512b480,.M 0x7d712b480,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d5113480,.M 0x7d7113480,.M 0x7d5113480,.M 0x7d7113480,.M 0x7d5113480],.A 12 [1052,1062,1063,1032,1054,1064,639,1056,671,1041,1065,710,1066,645,1067,669,673,675,676,678,726,680,682,770,1068,1044,1048,1049] [.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d5113480,.M 0x7d7113480,.M 0x7d5113480],.M 0x7d502b480,.M 0x7d702b480,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 12 [1069,1070,1071,1032,1072,439,1073,652,679,632,645,1074,666,643,709,865,671,669,672,673,675,868,769,676,678,726,680,682,770] [.M 0x7cb140c80,.M 0x7cd140c80,.M 0x7d512b480,.M 0x7d712b480,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d5113480],.M 0x7d5013480,.M 0x7d7013480,.M 0x7d5013480,.M 0x7d7013480,.M 0x7d5013480],.M 0x7d0478820,.M 0x7d0478820,.M 0x7d2478820,.A 4 [633,1012,1013,773,1014,1015,776,638,777,778,1016,1017,1018,782,783,739,745,1019,14,785,15,71,92,115,742,744,641,645,642,635,786,1020,404,1021] [.M 0x7d0481420,.M 0x7c4e2c080,.M 0x7d0481420,.M 0x7d2481420,.M 0x7c4e2c080,.A 4 [1075,1076,1016,645,742,745,15,71,115,786] [.M 0x7d0489420,.M 0x7d2489420,.M 0x7d0488820],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2480820,.M 0x7d2480820,.A 4 [1075,1077,1078,1079,1080,632,675,639,759,1081] [],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2480820,.A 4 [1082,1083,1084,1085,975,1086,115] []]],.M 0x7d6e2b480,.M 0x7cae10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.A 12 [761,799,762,677,1008,671,632,665,764,709,1009,765,766,1010,1011,639,673,769,680,770] [.M 0x7de469820,.M 0x7ccf40c80,.M 0x7ccf40c80,.A 12 [861,1087,862,677,1088,671,709,631,645,665,1010,673,769,678,726,680,770] [.M 0x7cd040c80,.M 0x7d702b480,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7d5013480],.M 0x7d6f2b480,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 12 [1089,1090,631,677,671,665,1091,709,1010,673,769,680,770] [.M 0x7cd040c80,.M 0x7d702b480,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7d5013480],.M 0x7d6f13480,.M 0x7d4f13480],.M 0x7d6e13480,.M 0x7d4e13480]
set_option maxHeartbeats 16000000 in
private theorem st7 : VD 10 (extend rw3 13 1012) 14 sc7 = true := by decide +kernel
private def sc4 : Cert := .A 4 [633,634,635,636,637,638,639,640,641,642,643,14,15,644,92,645,646] [.M 0x7d2468820,sc5,.M 0x7ce468820,.M 0x7d0468820,.M 0x7d2468820,.M 0x7d2468820,.M 0x7d2468820,sc6,.M 0x7d0468820,.M 0x7d2468820,sc7]
set_option maxHeartbeats 16000000 in
private theorem st4 : VD 11 rw3 13 sc4 = true := by
  refine verify_ask_split (surv := [3476,3988,1332,3252,436,1460,3508,1972,3316,1524,1012]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 10 (extend rw3 13 3476) 14 (.M 0x7d2468820) = true),st5,(by decide +kernel : VD 10 (extend rw3 13 1332) 14 (.M 0x7ce468820) = true),(by decide +kernel : VD 10 (extend rw3 13 3252) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 436) 14 (.M 0x7d2468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1460) 14 (.M 0x7d2468820) = true),(by decide +kernel : VD 10 (extend rw3 13 3508) 14 (.M 0x7d2468820) = true),st6,(by decide +kernel : VD 10 (extend rw3 13 3316) 14 (.M 0x7d0468820) = true),(by decide +kernel : VD 10 (extend rw3 13 1524) 14 (.M 0x7d2468820) = true),st7⟩
private def dom2sCert3 : Cert := .A 1 [630,631,632] [sc4]
set_option maxHeartbeats 16000000 in
private theorem dom2s_3_ok : VD 12 rw2 12 dom2sCert3 = true := by
  refine verify_ask_split (surv := [146]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  exact st4
private def dom2sCert4 : Cert := .A 1 [1092,1093,1094,1095] [.M 0x7ce45b020]
private theorem dom2s_4_ok : VD 12 (seedRowsDom7 (dom2SmallUniq.getD 4 [])) 12 dom2sCert4 = true := by decide +kernel
private def rw4 : Rows := seedRowsDom7 (dom2SmallUniq.getD 5 [])
private def rw5 : Rows := extend rw4 12 9
private def sc9 : Cert := .A 0 [1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,764,1107,1108,1109,1110,1111,1112] [.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.A 0 [1113,1114,1099,1097,1102,1115,1116,1105,1117,1108,1109,1101,1112] [.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.A 0 [1118,1119,1120,1121,1122] []],.A 4 [1123,1124,1125,1126,1127,1128,1129,484,1130,1116,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1093,1145,1146,1147,1148,1149,1110,1150,1151,1152] [.M 0x7d0479420,.A 0 [1153,1154,1155,1156,1157,1158,1130,1159,1160,1161,1117,1106,935,1109,1162,1108,1163,1099,1164,1165] [.M 0x7c502bc80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302bc80],.M 0x7d0478820,.A 4 [1123,1124,1125,1126,1127,1128,1129,484,1130,1116,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1093,1145,1146,1147,1148,1149,1110,1150,1151,1152] [.M 0x7d0481420,.A 0 [1153,1166,1167,1168,1162,1130,1169,1170,1171,1106,935,1109,1115,1172,1173,1156,1108,1163,1099,1165] [.M 0x7c512c080,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d312c080],.M 0x7d0480820,.A 4 [1174,1175,1176,1126,1177,1092,1178,1130,1131,622,1093,1179,484,1138,1134,1139,1140,1141,1142,1143,1144,1146,1147,1149,1180] [.A 2 [1181,1182,1183,1184] [],.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4e14480],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 2 [1185,1186,1187,1188,1153,1130,1189,1168,1131,1112,1190,1142,1191,1144,1099,1173,1138,1139,1141,1143,1136,1192,1193,1194,1134,1140,1195,1162,1108,1105,1163,1106,935,1109,1196,1146,1147,1102,1197,1149,1180,1165,1198] [.M 0x7e2481420,.M 0x7e2481420,.M 0x7e2481420,.M 0x7e2481420,.M 0x7e2481420,.M 0x7e2481420,.M 0x7e2481420,.M 0x7e2481420,.M 0x7e2481420,.M 0x7e241a420,.M 0x7e241a820,.M 0x7cec88820,.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a820,.M 0x7d0c88820,.M 0x7e241a420,.M 0x7e241a820,.A 9 [1199,1200,1201,1189,1185,1202,1186,1138] [],.M 0x7cec88820,.M 0x7e241a420,.M 0x7e241a820,.M 0x7e2e38c80,.M 0x7e241a420,.M 0x7e241a820,.A 9 [1203,1201,1199,1204,1205,1206] [],.M 0x7e241a420,.M 0x7e241a420,.M 0x7e241a820,.A 9 [1199,1207,1201,1208,1209,1210,1173,1189,1211] [],.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4e14480,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d3114080],.M 0x7d4e14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4e14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 0 [1187,1153,1159,1185,1212,1213,1214,1130,1215,1103,1157,1101,1216,1112,935,1164,1217,1218,1156,1162,1108,1219,1105,1163,1106,1191,1109,1099,1196,1122,1102,1165,1198,1220] [.M 0x7cb038c80,.M 0x7cd038c80,.A 0 [1221,1222,1223,1224,1225,1226,1163] [],.A 0 [1227,1228,1229,1230,1231,1232,1185] [],.M 0x7d302bc80,.A 0 [1221,1233,1225,122,1234,1195,1117,1147,1187] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013c80],.M 0x7d4e13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4e13c80],.A 4 [1103,1235,1236,1237,1238,1239,1240,1140,1146,1241,1144,1136,1242,1243,1127,1137,1244,1138,1141,1093,1130,1131,1245] [.M 0x7d0479420,.A 0 [1097,1246,1247,1248,1249,1250,1213,1146,1251,1252,1112,1253,1254,1255,1122,1256,1257,1096,1217,1108,1219,1105,1106,1109,1099,1196,1102,1258,1110,1259,1220,1260,1261,1262,1263] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd038c80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [1264,1222,1251,1223,1220,1224,1122] [],.A 0 [1264,1233,1225,122,1265,1195,1117,1147,1266] [],.A 0 [1267,1233,1251,1112,1217,1122,1109,1196,1220,1260] [.M 0x7cb138c80,.M 0x7cd138c80,.M 0x7cb110c80]],.M 0x7d0479420,.M 0x7d4e2bc80,.A 4 [1103,1235,1236,1237,1238,1239,1240,1140,1146,1241,1144,1136,1242,1243,1127,1137,1244,1138,1141,1093,1130,1131,1245] [.M 0x7d0481420,.A 4 [1190,1175,1268,1188,1140,1146,1178,1179,1269,1270,1136,1192,1243,1092,1138,1237,1141,1144,1093] [.M 0x7d0489420,.M 0x7d4e2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d2e14480],.M 0x7d0481420,.M 0x7d4e2c080,.A 4 [1271,1272,1235,1237,1140,1146,1179,1269,1173,1144,1093,1243,1273,1138,1116,1141] [.M 0x7d0489420,.M 0x7d4e2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d2e14480],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4e14080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2e14080],.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4e13c80,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d2e13c80]]
set_option maxHeartbeats 16000000 in
private theorem st9 : VD 10 (extend rw5 13 3685) 14 sc9 = true := by decide +kernel
private def sc10 : Cert := .A 4 [1232,1274,1125,1126,1127,1275,484,1276,1130,1277,1142,1131,1278,1279,1136,1280,1138,1134,1139,1140,1116,1141,1135,1143,1144,1093,1145,1146,1147,1102,1149,1180,1110,1281] [.M 0x7d0471420,.A 0 [1231,1282,1248,1283,1284,1285,1286,1287,1130,1157,1098,1288,1289,1232,1106,1164,1290,1291,1195,1162,1108,1163,935,1109,1099,1147,1165,1292,1112] [.M 0x7c4f2b880,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 0 [1293,1294,1295,1156,1157,1158,1130,1296,1297,1298,1117,1106,935,1109,1162,1108,1163,1099,1164,1165] [.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b880],.M 0x7d2f2b880,.A 0 [1299,1300,1156,1231,1164,1301,1162,1130,1290,1302,1303,1110,1298,935,1099,1107,1108,1163,1106,1109,1165,1304] [.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b880,.M 0x7d302b880,.M 0x7d302b880],.M 0x7d2f2b880,.A 0 [1305,1306,1307,1286,1231,1308,1130,1289,1309,1310,1117,1106,1164,1301,1162,1108,1163,935,1109,1165,1290] [.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d302b880],.M 0x7d2f2b880],.M 0x7d0470820,.A 4 [1232,1274,1125,1126,1127,1275,484,1276,1130,1277,1142,1131,1278,1279,1136,1280,1138,1134,1139,1140,1116,1141,1135,1143,1144,1093,1145,1146,1147,1102,1149,1180,1110,1281] [.M 0x7d0479420,.A 4 [1232,1311,1281,1312,1313,1242,1278,1126,1130,1314,1137,1131,1315,484,1136,1316,1317,1318,1138,1134,1139,1140,1141,1142,1143,1144,1146,1147,1149,1110,1150,1319,1320] [.A 4 [1321,1322,1315,1146,1140,1143,1138,1141,1147,1131] [.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820],.A 4 [1323,1324,1315,1325,1146,1326,1138] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 4 [1323,1322,1327,1328,1329,1173,1093,1198,1330] [],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7d0478820,.A 4 [1331,1332,1333,1126,1177,1092,1178,1130,1131,622,1093,1179,484,1138,1134,1139,1140,1141,1142,1143,1144,1146,1147,1149,1180] [.A 4 [1321,1334,1335,1336,1146,1337,1138] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.A 4 [1338,1339,1340,1341,1342,1343,1178,1130,1316,1140,1231,1127,1131,1220,1142,1192,1344,1273,484,1138,1134,1237,1139,1116,1141,1143,1144,1136,1243,1146,1147,1149,1216] [.A 4 [1321,1324,1325,1345,1346,1146,1326,1138] [],.A 4 [1347,1348,1349,1350,1103,1097,1341] [],.M 0x7ce481420,.M 0x7d0481420,.A 4 [1321,1322,1345,1351,1352,1173,1093,1198,1338] [],.M 0x7d4d2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7d4d13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4d13c80],.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.A 0 [1195,1353,1354,1101,1355,1164,1297,1356,1212,1357,1358,1213,1130,1359,1360,478,1191,1110,1361,1156,1097,935,1196,1122,1303,1362,1104,1363,1364,1173,1217,1218,1162,1108,1231,1219,1105,1163,1106,1109,1099,1102,1365,1165,1198,1366,1289,1112,1220,1367,1368,1369,1290,1370] [.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7ccf40c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.A 4 [1278,1371,1372,1373,1374,1127,1344,1375,1376,1377,1378,1379,1130,1236,1279,1316,1342,1131,1380,1381,1142,1136,1242,1192,1243,1280,1382,1383,1384,1173,484,1232,1138,1134,1139,1141,1143,1145,1146,1147,1216,1385,1386,1387] [.M 0x7d0481820,.M 0x7c4f34080,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d4d2c080,.A 4 [1388,1389,1390,1378,1391,1342,1372,1392,1393,1130,1316,1131,1394,1116,1142,1093,1136,1192,1243,484,1138,1134,1139,1141,1143,1144,1147,1395,1216] [.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.A 4 [1396,1397,1372,1393,1127,1344,1398,1399,1400,1401,1130,484,1131,1316,1402,1134,1142,1136,1242,1192,1243,1403,1382,1383,1394,1404,1138,1139,1141,1143,1147,1216,1386,1405,1406] [.M 0x7c4f34480,.M 0x7c4f2c480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.A 4 [1396,1407,1408,1173,1409,1410,1372,1411,1393,1146,1344,1412,1139,1093,1136,1243,1403,1383,1413,1138,630,1141,1143,1192,1147,1131,1259,1216,1382,1386] [.M 0x7c4f34480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.A 4 [1173,1274,1414,1415,1135,1416,1417,1399,1277,1418,1177,1103,1377,1144,1130,1419,1420,1236,1131,1112,1421,1243,1127,1367,1403,1422,1273,484,1232,1138,1134,1237,1139,1140,1141,1143,1136,1192,1146,1149,1423,1110,1259,1216,1289,1424,1281,1382,1386,1413,1425] [.M 0x7c4f34080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d4d2c080,.M 0x7d0480820,.A 4 [1426,1388,1391,1392,1342,1378,1343,1144,1130,1316,1390,1131,1237,1103,1140,1116,1142,1093,1136,1192,1243,1273,484,1138,1134,1139,1141,1143,1146,1147,1395,1149,1216] [.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 4 [1396,1397,1342,1427,1428,1418,1140,1236,1316,1382,1406,1130,1429,484,1131,1260,1343,1144,1420,1136,1416,1421,1405,1273,1138,1134,1237,1139,1141,1143,1192,1243,1146,1149,1110,1259,1216,1289,1386,1413,1430,1431] [.M 0x7c4f34480,.M 0x7c4f2c480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 4 [1396,1432,1409,1411,1410,1173,1393,1146,1344,1383,1408,1412,1413,1103,1139,1093,1136,1243,1403,1273,1138,1343,1237,630,1140,1141,1143,1192,1147,1131,1259,1216,1382,1386] [.M 0x7c4f34480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7d2f2b880,.A 4 [1103,1433,1434,1417,1416,1435,1281,1436,1173,1393,1420,1437,1146,1438,1439,1178,1180,1236,1385,1112,1403,1440,1142,1125,1243,1280,1382,1383,1441,484,1138,1139,1141,1143,1144,1093,1136,1192,1145,1147,1216,1274,1378,1413] [.M 0x7d0481820,.M 0x7c4f34080,.M 0x7d0481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d4d2c080,.A 4 [1442,1390,1391,1443,1426,1342,1434,1393,1130,1316,1392,1131,1373,1116,1142,1136,1192,1243,1231,1444,484,1138,1139,1141,1143,1144,1146,1147,1395,1216] [.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.A 4 [1445,1397,1434,1393,1127,1344,1398,1399,1446,1401,1130,484,1110,1316,1142,1143,1144,1242,1192,1243,1281,1383,1447,1404,1138,1139,1141,1136,1146,1147,1102,1149,1216,1416,1382,1413,1405,1431] [.M 0x7c4f34480,.M 0x7c4f2c480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.A 4 [1445,1408,1409,1448,1432,1410,1434,1377,1146,1344,1446,1411,1449,1281,1139,1136,1192,1231,1383,1138,630,1141,1143,1243,1147,1216,1416,1382,1413] [.M 0x7c4f34480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 0 [1450,1293,1296,1451,1212,1213,1214,1130,1360,1103,1157,1101,1216,1112,935,1164,1217,1218,1156,1162,1108,1219,1105,1163,1106,1191,1109,1099,1196,1122,1102,1165,1198,1220] [.M 0x7cb038c80,.M 0x7cd038c80,.A 0 [1452,1453,1454,1455,1456,1457,1163] [],.A 0 [1458,1228,1459,1460,1231,1232,1451] [],.M 0x7d302b880,.A 0 [1452,1461,1456,409,1462,1195,1117,1147,1450] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880],.M 0x7d2f13880,.A 0 [1299,1300,1212,1463,1464,1164,1255,1359,1465,1157,1130,1303,1219,1110,1412,1357,1466,1467,1122,1115,1217,1218,1156,1162,1108,1105,1163,1106,935,1191,1109,1099,1196,1102,1197,1165,1198,1289,1112,1220,1468,1368,1369,1290,1469,1470,1302] [.M 0x7cb038c80,.M 0x7cd038c80,.A 0 [1455,1454,1471,1299,1231,1395,1300,1106,1108,1122,1252] [.A 5 [1472,1473,1098] [],.A 5 [1472,1473,1098] []],.A 0 [409,1456,1462,1299,1231,1395,1300,935,1108,1122,1252] [.A 5 [1472,1473,1098] [],.A 5 [1472,1473,1098] []],.M 0x7d302b880,.A 0 [470,1474,1475,1299,1297,1216,1300,935,1106,1122,1252] [.A 5 [1472,1473,1098] [],.A 5 [1472,1473,1098] []],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880,.M 0x7d3013880,.M 0x7d3013880],.M 0x7d2f13880,.A 0 [1299,1305,1310,1476,1463,1477,1212,1164,1395,1359,1165,1412,1357,1173,1106,1478,1217,1195,1218,1156,1162,1108,1163,935,1109,1196,1122,1252,1198,1289,1112,1220,1368,1369,1290] [.M 0x7cb038c80,.M 0x7cd038c80,.A 0 [1452,1479,1456,409,1462,1195,1117,1147,1299] [],.A 0 [1458,1228,1459,1460,1231,1232,1365,1480,1476] [],.M 0x7d302b880,.A 0 [1452,1481,1456,409,1474,1482,1163] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880],.M 0x7d2f13880],.M 0x7d4d13880,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d4d13880]
set_option maxHeartbeats 16000000 in
private theorem st10 : VD 10 (extend rw5 13 2789) 14 sc10 = true := by decide +kernel
private def sc11 : Cert := .A 4 [1103,1483,1236,1237,1484,1239,1485,1140,1146,1242,1144,1136,1243,1127,1137,1486,1138,1487,1141,1093,1130,1488,1131] [.M 0x7d0471420,.A 0 [1097,1489,1490,1248,1491,1492,1213,1146,1493,1252,1112,1494,1495,1255,1122,1256,1496,1096,1217,1108,1219,1105,1106,1109,1099,1196,1102,1258,1110,1259,1220,1260,1497,1498,1499] [.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7ccf38c80,.M 0x7c4f2b880,.M 0x7c4f2b880,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 0 [1097,1489,1490,1248,1491,1492,1213,1146,1493,1252,1112,1494,1495,1255,1122,1256,1496,1096,1217,1108,1219,1105,1106,1109,1099,1196,1102,1258,1110,1259,1220,1260,1497,1498,1499] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd038c80,.M 0x7c502b880,.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [1500,1453,1493,1454,1220,1455,1122] [],.A 0 [1500,1461,1456,409,1501,1195,1117,1147,1502] [],.A 0 [1503,1461,1493,1112,1217,1122,1109,1196,1220,1260] [.M 0x7cb138c80,.M 0x7cd138c80,.M 0x7cb110c80]],.A 4 [1103,1504,1505,1506,1507,1435,1508,1485,1509,1510,1126,1420,1146,1511,1512,1232,1180,1236,1112,1513,1514,1515,484,1343,1237,1125,1243,1516,1177,1138,1139,1141,1143,1136,1192,1517,1145,1147,1149,1423,1378,1518,1519,1520,1521] [.M 0x7ce481820,.M 0x7d0481820,.A 4 [1522,1523,1505,1126,1127,1179,1524,1525,1515,1526,1146,1527,484,1449,1343,1237,1139,1136,1192,1435,1528,1529,1518,1519,1530,1531,1138,1141,1143,1243,1147,1149,1516,1532,1533] [.M 0x7ce489420,.M 0x7d0489420,.M 0x7d2d2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d2d14480,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d2d14480,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2d14480],.A 4 [1522,1534,1535,1536,1524,1537,1505,1538,1539,1130,1514,1435,1141,1143,1093,1136,1192,1243,1518,1519,1525,1138,1139,1420,1146,1147,1149,1516] [.M 0x7ce488820,.M 0x7d0488820,.M 0x7d2d14480,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2d14480],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d2d2c080,.M 0x7d4d2c080,.A 4 [1540,1390,1541,1426,1342,1505,1542,1126,1391,1130,1511,1420,1543,1343,1141,1143,1136,1192,1243,484,1232,1138,1237,1139,1093,1146,1147,1395,1149] [.M 0x7ce489420,.M 0x7d0489420,.M 0x7d2d2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2d14480],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2d14080,.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2d14080,.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2d14080],.A 0 [1097,1489,1490,1248,1491,1492,1213,1146,1493,1252,1112,1494,1495,1255,1122,1256,1496,1096,1217,1108,1219,1105,1106,1109,1099,1196,1102,1258,1110,1259,1220,1260,1497,1498,1499] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd038c80,.M 0x7c502b880,.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [1544,1479,1493,1112,1217,1122,1109,1196,1220,1260] [.M 0x7cb138c80,.M 0x7cd138c80,.M 0x7cb110c80],.A 0 [1544,1481,1474,470,1545,1195,1117,1149,1546] [],.A 0 [1547,1548,1549,1550,1395,1474,1122] []]],.M 0x7d0471420,.M 0x7d4d2b880,.A 4 [1103,1483,1236,1237,1484,1239,1485,1140,1146,1242,1144,1136,1243,1127,1137,1486,1138,1487,1141,1093,1130,1488,1131] [.M 0x7d0479420,.A 4 [1339,1332,1551,1237,1140,1420,1146,1340,1511,1552,1144,1136,1192,1243,1179,1092,1138,1141,1093] [.M 0x7d0481420,.M 0x7d4d2c080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2d14080],.M 0x7d0479420,.M 0x7d4d2bc80,.A 4 [1553,1554,1555,1237,1140,1146,1179,1511,1173,1144,1093,1243,1273,1138,1116,1141] [.M 0x7d0481420,.M 0x7d4d2c080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2d14080],.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4d13c80,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d2d13c80],.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d4d13880,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d2d13880]
set_option maxHeartbeats 16000000 in
private theorem st11 : VD 10 (extend rw5 13 2533) 14 sc11 = true := by decide +kernel
private def sc8 : Cert := .A 0 [1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,764,1107,1108,1109,1110,1111,1112] [.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,sc9,sc10,sc11]
set_option maxHeartbeats 16000000 in
private theorem st8 : VD 11 rw5 13 sc8 = true := by
  refine verify_ask_split (surv := [3717,3973,3621,2213,677,2725,3749,2981,3685,2789,2533]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 10 (extend rw5 13 3717) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw5 13 3973) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw5 13 3621) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw5 13 2213) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw5 13 677) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw5 13 2725) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw5 13 3749) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw5 13 2981) 14 (.M 0x7ccd10c80) = true),st9,st10,st11⟩
private def rw6 : Rows := extend rw4 12 2057
private def sc13 : Cert := .A 13 [1560,1561,1093,1195] []
private theorem st13 : VD 10 (extend rw6 13 1637) 14 sc13 = true := by decide +kernel
private def sc14 : Cert := .A 0 [1097,1098,1099,1195,1248,1108,1556,764,1557,1117,1106,1109,1558,1559] [.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.A 14 [1562,1563,1093,1195] [],.A 0 [1113,1114,1099,1097,1564,1108,764,1117,1109,1556,1107] [.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.A 0 [1118,1119,1120,1121,1122] []],.M 0x7dcb20d41,.A 0 [1153,1187,1564,1160,1565,1308,1108,1232,1163,1097,1106,935,1109,1566,1107,1195,1105,1117,1567] [.A 0 [1568,1569,1187,1118,1195,1108,1117,935,1153] [],.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 0 [1118,1570,1571,1572,1573,1119,1122] [],.M 0x7deb20d21,.A 11 [1574,1575,1185,1187,1217,1576,1162,1105,1117,1153] [.A 5 [1577,1578,1579,1574] [],.M 0x7cb010c80],.A 0 [1118,1571,1580,1153,1187,1120,1569,1122] []],.A 12 [1235,1103,1237,1125,1581,1140,1582,1583,630,1116,1584,1585,1245,1238,1232,1144,1093,1243] [.M 0x7d0479420,.A 0 [1097,1246,1586,1587,1588,1556,1250,1195,1248,1108,1589,1590,1106,1109,1196,1122,1591,1592,1173,1096,1217,1219,1099,1593,1263,1257] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd038c80,.M 0x7c502bc80,.M 0x7c502bc80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [1264,1222,1251,1223,1224,1122] [],.M 0x7e0b20d41,.A 0 [1264,1233,1225,122,1265,1195,1117,1266,14] [],.A 0 [1267,1233,1251,1594,1109,1196,1122,1212] [.M 0x7cb138c80,.M 0x7cd138c80,.M 0x7cb110c80]],.M 0x7d0479420,.M 0x7d4e2bc80,.A 15 [1595,1596] [],.M 0x7de41a820,.M 0x7d0c78820,.M 0x7de41a820,.A 12 [1235,1103,1237,1125,1581,1140,1582,1583,630,1116,1584,1585,1245,1238,1232,1144,1093,1243] [.M 0x7d0481420,.A 4 [1190,1175,1597,1598,1599,1600,1188,1138,1601,1141,1093,1136,1192,1243,1273,1144] [.M 0x7d0489420,.M 0x7d4e2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d2e14480],.M 0x7d0481420,.M 0x7d4e2c080,.A 16 [1595,1602] [],.M 0x7e041a820,.M 0x7d0c80820,.M 0x7e041a820,.A 4 [1271,1272,1597,1235,1600,1273,1138,1173,1141,1093,1243,1601,1144] [.M 0x7d0489420,.M 0x7d4e2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d2e14480],.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4e14080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2e14080],.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4e13c80,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d2e13c80]]
set_option maxHeartbeats 16000000 in
private theorem st14 : VD 10 (extend rw6 13 3685) 14 sc14 = true := by decide +kernel
private def sc15 : Cert := .A 4 [1232,1274,1603,1125,1604,1605,1312,1103,484,1138,1242,1139,1141,1135,1143,1136,1606,1600,1173,1487,1144,1093,1607,1608] [.M 0x7d0471420,.A 4 [1232,1609,1603,1610,1611,1242,1612,1606,1312,1604,1138,1613,1139,1141,1143,1136,1605,1274,484,630,1140,1144,1093,1608,1614] [.A 4 [1232,1609,1603,1610,1611,1242,1612,1606,1312,1604,1138,1613,1139,1141,1143,1136,1605,1274,484,630,1140,1144,1093,1608,1614] [.A 4 [1321,1615,1616,1617,1618,1138] [],.A 4 [1619,1620,1621,1600,1138,1141,1143,1140] [.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7e0c71820,.A 4 [1619,1622,1623,1624,1625,1232,1093,1626,14] [],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.A 4 [1232,1609,1603,1610,1611,1242,1612,1606,1312,1604,1138,1613,1139,1141,1143,1136,1605,1274,484,630,1140,1144,1093,1608,1614] [.A 4 [1627,1628,1621,1600,1138,1141,1143,1140] [.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820],.A 4 [1629,1630,1621,1631,1632,1138] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7e0c71820,.A 4 [1629,1628,1633,1634,1635,1173,1093,1186,14] [],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7dec71820,.A 11 [1231,1636,1637,1283,1288,1638,1162,1639,1640,1641,1642,1195,1191,1643,1359,1282,1107,1219,1644,1645,1646,1647,1648,1368,1649,1117,1099,1122,1468,1290] [.M 0x7e0471420,.M 0x7e0471420,.M 0x7e0471820,.M 0x7e0471820,.M 0x7e0d38c80,.M 0x7e041a820,.M 0x7e041a420,.M 0x7e041a820,.M 0x7cb038c80,.M 0x7cd040c80,.M 0x7cd038c80,.M 0x7cd038c80,.M 0x7c502b880,.M 0x7c502b880,.M 0x7c502b880,.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [1650,1651,1652,1594,1653,1559,1654,1565,1637,1108,1117,1586,1163,1106,935,1109,1196,1122,1655,1636,1105,1191,1099] [.M 0x7cb138c80,.M 0x7cd138c80,.M 0x7c512b880,.M 0x7c512b880,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d312b880],.M 0x7d302b880,.A 0 [1656,1657,1594,1658,1659,1636,1591,1660,1661,1108,1586,1662,1621,1663,1107,1163,1106,935,1109,1196,1122,1655,1304,1105,1099,1359,1664,1665] [.M 0x7cb138c80,.M 0x7cd138c80,.M 0x7c512b880,.M 0x7c512b880,.M 0x7c512b880,.M 0x7c512b880,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d312b880,.M 0x7d312b880,.M 0x7d312b880],.M 0x7d302b880,.A 0 [1656,1666,1667,1668,1669,1670,1671,1672,1637,1108,1565,1673,1163,1106,935,1109,1196,1122,1658,1636,1368,1359,1290] [.M 0x7cb138c80,.M 0x7cd138c80,.M 0x7c512b880,.M 0x7c512b880,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cb110c80,.M 0x7cd110c80,.M 0x7cd110c80,.M 0x7d312b880],.M 0x7d302b880],.M 0x7d4d13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4d13c80],.M 0x7d0470820,.M 0x7d0470820,.A 14 [1674,1675,1673,1173] [],.A 4 [1232,1274,1603,1125,1604,1605,1312,1103,484,1138,1242,1139,1141,1135,1143,1136,1606,1600,1173,1487,1144,1093,1607,1608] [.M 0x7d0479420,.A 4 [1232,1311,1603,1676,1677,1242,1678,1606,1312,1604,1138,1679,1139,1141,1143,1136,1605,1274,484,630,1140,1144,1093,1608,1317] [.A 4 [1321,1322,1315,1600,1138,1141,1143,1140] [.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820],.A 4 [1323,1324,1315,1325,1326,1138] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7e0c79820,.A 4 [1323,1322,1327,1328,1329,1173,1093,1330,14] [],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7d0478820,.M 0x7d0478820,.A 15 [1680,1681,1673,1173] [],.A 4 [1331,1332,1333,1603,1601,1092,1600,1138,1093,622,1139,1141,1143,1606,484,1142,1144] [.A 4 [1321,1334,1335,1336,1337,1138] [],.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7dec1a420,.A 12 [1338,1339,1340,1134,1341,1343,1144,1582,1173,1682,1584,1683,1585,1684,1273,1177,484,1237,1103,1140,1116,1142,1093,1243] [.A 4 [1321,1324,1325,1345,1346,1326,1138] [],.A 4 [1347,1348,1350,1103,1685,1341,1686] [],.M 0x7ce481420,.M 0x7d0481420,.A 4 [1321,1322,1345,1351,1352,1173,1093,1338,14] [],.M 0x7d4d2c080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7dec1a820,.M 0x7d4d13c80,.M 0x7ce478820,.M 0x7ce478820,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4d13c80],.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7dcc1a420,.A 11 [1687,1097,1288,1688,1162,1689,1640,1308,1255,1468,1297,1290,1099,1354,1643,1690,1195,1644,1645,1646,1647,1648,1107,1217,1218,1156,1219,1105,1117,1191,1122,1368,1369,1359,1363,1370] [.M 0x7de471420,.M 0x7de471420,.M 0x7de471420,.M 0x7ded38c80,.M 0x7de41a820,.M 0x7de41a420,.M 0x7de41a820,.M 0x7ccf59062,.M 0x7ded38c80,.M 0x7de41a820,.M 0x7de41a420,.M 0x7de41a820,.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7ccf40c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.A 12 [1278,1372,1232,1125,1691,1312,1134,1383,1093,1144,1692,1374,1582,1386,1376,1173,630,1682,1584,1683,1585,1684,1416,1693,1694,1177,484,1116,1695,1142,1243,1382] [.M 0x7d0481820,.M 0x7c4f34080,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d4d2c080,.M 0x7e0471420,.M 0x7e0471420,.M 0x7cec80820,.M 0x7e041a820,.M 0x7cec80820,.M 0x7d0c80820,.M 0x7e041a420,.M 0x7e041a820,.A 4 [1388,1389,1390,1696,1391,1601,1392,1603,1378,1138,1697,1139,1141,1143,1093,1136,1192,1243,1597,1177,484,1140,1142,1144] [.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.A 4 [1396,1397,1696,1698,1699,1372,1605,1700,1701,1138,1606,1702,1703,484,1139,1141,1143,1420,1136,1192,1243,1603,1704,1705,1386,1383,1406,1404] [.M 0x7c4f34480,.M 0x7c4f2c480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.A 4 [1396,1407,1408,1698,1409,1706,1411,1173,1707,1138,1697,1139,1141,1143,1093,1136,1192,1243,1708,1372,1382,1383,1413] [.M 0x7c4f34480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.A 12 [1278,1378,1709,1710,1140,1125,1280,1274,1386,1116,1375,1232,1134,630,1135,1582,1383,1682,1584,1683,1585,1684,1273,484,1343,1237,1142,1144,1093,1243,1382,1413,1425] [.M 0x7c4f34080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d4d2c080,.M 0x7e0471420,.M 0x7e0471420,.M 0x7e0471420,.M 0x7e0471420,.M 0x7cec80820,.M 0x7cec80820,.M 0x7e041a420,.M 0x7e041a820,.M 0x7d0c80820,.M 0x7e041a420,.M 0x7e041a820,.M 0x7d0480820,.A 4 [1426,1388,1391,1696,1392,1601,1387,1606,1390,1138,1600,1173,1139,1141,1143,1093,1136,1192,1243,1711,1134,1343,1237,1142,1144] [.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.A 4 [1396,1397,1696,1698,1699,1605,1700,1712,1711,1138,1702,1701,1173,1177,1139,1141,1143,1420,1136,1192,1243,1603,1709,1343,1237,1140,1144,1386,1405,1431] [.M 0x7c4f34480,.M 0x7c4f2c480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.A 4 [1396,1432,1409,1698,1411,1706,1103,1600,1408,1138,1702,1173,1139,1141,1143,1093,1136,1192,1243,1708,1273,1343,1386,1383,1413] [.M 0x7c4f34480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7d2f2b880,.A 12 [1103,1434,1274,1713,1125,1443,1134,1280,1383,1436,1093,1413,630,1582,1173,1116,1682,1584,1683,1585,1684,1375,1438,1714,1694,484,1695,1142,1144,1243,1382] [.M 0x7d0481820,.M 0x7c4f34080,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7ce481420,.M 0x7d0481420,.M 0x7c4f2c080,.M 0x7d4d2c080,.M 0x7e0471420,.M 0x7e0471420,.M 0x7e041a820,.M 0x7cec80820,.M 0x7e041a820,.M 0x7d0c80820,.M 0x7e041a420,.M 0x7e041a820,.A 4 [1442,1390,1391,1696,1426,1601,1392,1603,1609,1138,1697,1139,1141,1143,1093,1136,1192,1243,1597,1177,484,1140,1142,1144] [.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.A 4 [1445,1397,1696,1698,1699,1434,1605,1700,1701,1138,1606,1702,1448,484,1139,1141,1143,1420,1136,1192,1243,1603,1713,1705,1144,1383,1404,1431] [.M 0x7c4f34480,.M 0x7c4f2c480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7c4f2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d4d14480],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.A 4 [1445,1408,1409,1698,1432,1706,1411,1424,1707,1138,1697,1139,1141,1143,1093,1136,1192,1243,1708,1434,1382,1383,1413] [.M 0x7c4f34480,.M 0x7ce489420,.M 0x7d0489420,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820],.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d4d14080],.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 11 [1450,1293,1296,1162,1451,1255,1099,1643,1195,1644,1645,1646,1647,1648,1107,1217,1218,1156,1231,1219,1105,1117,1191,1122] [.M 0x7cb038c80,.M 0x7cd038c80,.A 0 [1452,1453,1454,1455,1456,1457,1163] [],.A 0 [1458,1228,1460,1231,1297,1451,1715] [],.M 0x7d302b880,.A 0 [1452,1461,1456,409,1462,1195,1117,1450,14] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880],.M 0x7d2f13880,.A 0 [1299,1300,1594,1658,1716,1591,1660,1717,1655,1108,1662,1718,1107,1195,1218,1163,1106,935,1109,1196,1122,1565,1156,1255,1105,1099,1369,1359,1469,1465,1302] [.M 0x7cb038c80,.M 0x7cd038c80,.A 0 [1455,1454,1471,1299,1231,1300,1108,1106,1122,1586,1718] [.A 5 [1472,1719] [],.A 5 [1472,1719] []],.A 0 [409,1456,1462,1299,1231,1300,1108,935,1122,1586,1658] [.A 5 [1472,1719] [],.A 5 [1472,1719] []],.M 0x7d302b880,.A 0 [470,1474,1475,1299,1297,1300,1106,935,1122,1658,1718] [.A 5 [1472,1719] [],.A 5 [1472,1719] []],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880,.M 0x7d3013880,.M 0x7d3013880],.M 0x7d2f13880,.A 11 [1299,1305,1310,1369,1476,1720,1290,1643,1195,1644,1645,1646,1647,1648,1642,1217,1156,1162,1231,1117,1122,1468,1368,1359] [.M 0x7cb038c80,.M 0x7cd038c80,.A 0 [1452,1479,1456,409,1462,1195,1117,1299,14] [],.A 0 [1458,1228,1460,1231,1297,1476,1715] [],.M 0x7d302b880,.A 0 [1452,1481,1456,409,1474,1482,1163] [],.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7d3013880],.M 0x7d2f13880],.M 0x7dcc1a820,.M 0x7d4d13880,.M 0x7ce470820,.M 0x7ce470820,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d0470820,.M 0x7d4d13880]
set_option maxHeartbeats 16000000 in
private theorem st15 : VD 10 (extend rw6 13 2789) 14 sc15 = true := by decide +kernel
private def sc16 : Cert := .A 12 [1103,1483,1237,1125,1721,1140,1093,1582,630,1116,1584,1585,1484,1173,1232,1487,1144,1243] [.M 0x7d0471420,.A 0 [1097,1489,1586,1722,1723,1556,1492,1195,1248,1108,1589,1724,1106,1109,1196,1122,1591,1725,1173,1096,1217,1219,1099,1593,1499,1496] [.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7ccf38c80,.M 0x7c4f2b880,.M 0x7c4f2b880,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.A 0 [1097,1489,1586,1722,1723,1556,1492,1195,1248,1108,1589,1724,1106,1109,1196,1122,1591,1725,1173,1096,1217,1219,1099,1593,1499,1496] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd038c80,.M 0x7c502b880,.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [1500,1453,1493,1454,1455,1122] [],.M 0x7e0b20d41,.A 0 [1500,1461,1456,409,1501,1195,1117,1502,14] [],.A 0 [1503,1461,1493,1594,1109,1196,1122,1212] [.M 0x7cb138c80,.M 0x7cd138c80,.M 0x7cb110c80]],.M 0x7deb20d41,.A 12 [1483,1505,1232,1516,1125,1721,1726,1727,1530,1140,630,1103,1582,1528,1518,1116,1682,1584,1683,1585,1684,1378,484,1374,1343,1237,1728,1093,1243,1485,1519,1508] [.M 0x7ce481820,.M 0x7d0481820,.A 4 [1522,1523,1696,1729,1730,1505,1711,1731,1732,1177,1138,1555,1733,1139,1141,1143,1136,1242,1192,1243,1697,1734,877,1237,1727,1516,1519,1531,1532] [.M 0x7ce489420,.M 0x7d0489420,.M 0x7d2d2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d2d14480,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d2d14480,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2d14480],.A 4 [1522,1534,1535,1734,1536,1729,1735,1736,1508,1138,1600,1737,1139,1141,1143,1136,1192,1243,1738,1505,1516,1518,1519] [.M 0x7ce488820,.M 0x7d0488820,.M 0x7d2d14480,.M 0x7d4d14480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2d14480],.M 0x7ce481420,.M 0x7d0481420,.M 0x7d2d2c080,.M 0x7d4d2c080,.M 0x7e0471420,.M 0x7e041a820,.M 0x7cec80820,.M 0x7e041a420,.M 0x7e041a820,.M 0x7d0c80820,.M 0x7e041a420,.M 0x7e041a820,.A 4 [1540,1390,1541,1696,1426,1601,1391,1603,1508,1138,1093,1697,1505,1139,1141,1143,1136,1192,1243,1597,1177,484] [.M 0x7ce489420,.M 0x7d0489420,.M 0x7d2d2c480,.M 0x7d4d2c480,.M 0x7ce488820,.M 0x7ce488820,.M 0x7ce488820,.M 0x7d0488820,.M 0x7d0488820,.M 0x7d2d14480],.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2d14080,.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2d14080,.M 0x7d4d14080,.M 0x7ce480820,.M 0x7ce480820,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d0480820,.M 0x7d2d14080],.A 0 [1097,1489,1586,1722,1723,1556,1492,1195,1248,1108,1589,1724,1106,1109,1196,1122,1591,1725,1173,1096,1217,1219,1099,1593,1499,1496] [.M 0x7cb038c80,.M 0x7cb038c80,.M 0x7cd038c80,.M 0x7c502b880,.M 0x7c502b880,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cb010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.M 0x7cd010c80,.A 0 [1544,1479,1493,1594,1109,1196,1122,1212] [.M 0x7cb138c80,.M 0x7cd138c80,.M 0x7cb110c80],.M 0x7e0b20d41,.A 0 [1544,1481,1474,470,1545,1195,1117,1546,14] [],.A 0 [1547,1548,1549,1550,1474,1122] []]],.M 0x7d0471420,.M 0x7d4d2b880,.A 14 [1493,1739] [],.M 0x7dc41a820,.M 0x7d0c70820,.M 0x7dc41a820,.A 12 [1103,1483,1237,1125,1721,1140,1093,1582,630,1116,1584,1585,1484,1173,1232,1487,1144,1243] [.M 0x7d0479420,.A 4 [1339,1332,1597,1551,1600,1740,1340,1138,1601,1141,1093,1136,1192,1243,1273,1144] [.M 0x7d0481420,.M 0x7d4d2c080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2d14080],.M 0x7d0479420,.M 0x7d4d2bc80,.A 15 [1493,1596] [],.M 0x7de41a820,.M 0x7d0c78820,.M 0x7de41a820,.A 4 [1553,1554,1597,1555,1600,1273,1138,1173,1141,1093,1243,1601,1144] [.M 0x7d0481420,.M 0x7d4d2c080,.M 0x7ce480820,.M 0x7d0480820,.M 0x7d2d14080],.M 0x7d0478820,.M 0x7d0478820,.M 0x7d4d13c80,.M 0x7ce478820,.M 0x7d0478820,.M 0x7d2d13c80],.M 0x7d0470820,.M 0x7d0470820,.M 0x7d4d13880,.M 0x7ce470820,.M 0x7d0470820,.M 0x7d2d13880]
set_option maxHeartbeats 16000000 in
private theorem st16 : VD 10 (extend rw6 13 2533) 14 sc16 = true := by decide +kernel
private def sc12 : Cert := .A 0 [1097,1098,1099,1195,1248,1108,1556,764,1557,1117,1106,1109,1558,1559] [.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7cad10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,.M 0x7ccd10c80,sc13,sc14,.M 0x7dab20d41,sc15,sc16]
set_option maxHeartbeats 16000000 in
private theorem st12 : VD 11 rw6 13 sc12 = true := by
  refine verify_ask_split (surv := [1669,3717,3973,1573,3621,2213,677,2725,1701,3749,2981,1637,3685,741,2789,2533]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : VD 10 (extend rw6 13 1669) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw6 13 3717) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw6 13 3973) 14 (.M 0x7cad10c80) = true),(by decide +kernel : VD 10 (extend rw6 13 1573) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw6 13 3621) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw6 13 2213) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw6 13 677) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw6 13 2725) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw6 13 1701) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw6 13 3749) 14 (.M 0x7ccd10c80) = true),(by decide +kernel : VD 10 (extend rw6 13 2981) 14 (.M 0x7ccd10c80) = true),st13,st14,(by decide +kernel : VD 10 (extend rw6 13 741) 14 (.M 0x7dab20d41) = true),st15,st16⟩
private def dom2sCert5 : Cert := .A 3 [1093,876,1096,1009] [sc8,sc12]
set_option maxHeartbeats 16000000 in
private theorem dom2s_5_ok : VD 12 rw4 12 dom2sCert5 = true := by
  refine verify_ask_split (surv := [9,2057]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st8,st12⟩
private def dom2sCert6 : Cert := .A 1 [1741,1374,1742,1743] [.M 0x7d4c38c41]
private theorem dom2s_6_ok : VD 12 (seedRowsDom7 (dom2SmallUniq.getD 6 [])) 12 dom2sCert6 = true := by decide +kernel
private def dom2sCert7 : Cert := .A 3 [1009,1744,1096,1093] []
private theorem dom2s_7_ok : VD 12 (seedRowsDom7 (dom2SmallUniq.getD 7 [])) 12 dom2sCert7 = true := by decide +kernel
private def dom2sCert8 : Cert := .A 3 [1745,1746,1642,1747,1744,1741,1748] [.A 3 [1749,1308,1745,1750,1741] [.M 0x7d4d18820],.M 0x7d4c18820,.A 3 [1751,1752,764,1753,1754,1755,1756,1748] [.A 10 [1757,1758,1759,1751,1760,1761,1762,1763,1764,1765,1748,1766,1767,1177,1768,1769,1770,1771,1772,1773,1774] [.M 0x7cae51062,.M 0x7dc41a420,.M 0x7cce51062,.M 0x7cce51062,.M 0x7dc41a420,.A 10 [1775,1776,1777,1778,1761,1779,1780,1781,1768,1769,1782] [.M 0x7caf51062,.M 0x7ccf51062,.M 0x7ccf51062,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80],.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cae10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7cce10c80,.M 0x7d6e10d80,.A 10 [1757,1758,1783,1760,1761,1762,1759,1763,1765,1766,1767,1177,1768,1769,1770,1771,1772,1773,1774] [.M 0x7caf51062,.M 0x7de41a420,.M 0x7ccf51062,.M 0x7ccf51062,.M 0x7de41a420,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7d6f10d80,.A 10 [1784,1785,1786,1756,1763,1787,1766,764,1774,1783] [.M 0x7cd010c80],.M 0x7c277a883],.M 0x7c2772883]]]
private theorem dom2s_8_ok : VD 12 (seedRowsDom7 (dom2SmallUniq.getD 8 [])) 12 dom2sCert8 = true := by decide +kernel
private def dom2sCert9 : Cert := .A 4 [1788,1789,1790,518,1791,1792,520,1741,1793] [.A 4 [1794,1789,1795,518,1796,1792,520,1741,1793] [.M 0x7ce468820],.M 0x7ce460820,.A 4 [1797,1798,1799,1790,1800,518,1801,1802,1792,520,1789,1741,1793,513,1803] [.A 4 [1804,1797,1805,1806,1807,520,1741] [.A 7 [1808,1804,1809,1810,1811,1812,1753,1138,1748,1813,1814,1815,1816,1817,1818] [.M 0x7caf38c80,.M 0x7caf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7ccf38c80,.M 0x7d0f2b480,.M 0x7d2f2b080,.M 0x7c4f2b880,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7caf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7ccf10c80,.M 0x7d2f13080,.M 0x7d0f13480,.M 0x7d2f13080]]]]
private theorem dom2s_9_ok : VD 12 (seedRowsDom7 (dom2SmallUniq.getD 9 [])) 12 dom2sCert9 = true := by decide +kernel

private lemma extendSeqDom_eq_seedRowsDom7 {s : List ℕ} (hs : s.length = 7) :
    ∀ i < 12, extendSeqDom baseRows 5 s i = seedRowsDom7 s i := by
  rcases s with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hs
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Fintype V] in
private lemma labelled_dom7_seed (htf : G.CliqueFree 3) (hdom : AllPentagonsDom G)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (w : Fin 7 → V) (hw : Function.Injective w)
    (hwind : ∀ a b : Fin 7, ¬ G.Adj (w a) (w b))
    (hwout : ∀ a : Fin 7, ∀ i : Fin 5, w a ≠ v i)
    (hwn02 : ∀ a : Fin 7, ¬ G.Adj (w a) (v 0) ∧ ¬ G.Adj (w a) (v 2)) :
    let obs (u : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5
    let W := (List.finRange 7).map w
    let s := sortList (W.map obs)
    (∀ m ∈ s, m ∈ dom2Masks) ∧ ∃ f : ℕ → V, Labelled G (seedRowsDom7 s) 12 f := by
  intro obs W s
  have hobs_dom2 : ∀ a : Fin 7, obs (w a) ∈ dom2Masks := by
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
      exact (hwn02 a).1 hadj
    have hb2 : (obs (w a)).testBit 2 = false := by
      rw [Bool.eq_false_iff]; intro hb
      obtain ⟨_, hadj⟩ := (observe_bit (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) (w a) 5 2).mp hb
      exact (hwn02 a).2 hadj
    have hdec : ∀ m ∈ validMasks, m ≠ 0 → m.testBit 0 = false → m.testBit 2 = false → m ∈ dom2Masks := by
      decide +kernel
    exact hdec (obs (w a)) hvm hnz hb0 hb2
  have hs_mem : ∀ m ∈ s, m ∈ dom2Masks := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (mem_sortList.mp hm)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    exact hobs_dom2 a
  refine ⟨hs_mem, ?_⟩
  have hW_nd : W.Nodup := (List.nodup_finRange 7).map hw
  have hW_len : W.length = 7 := by simp [W]
  let W' := sortByKey obs W
  have hpermW : W'.Perm W := perm_sortByKey obs W
  have hW'_nd : W'.Nodup := hpermW.nodup_iff.mpr hW_nd
  have hW'_len : W'.length = 7 := by rw [hpermW.length_eq, hW_len]
  have hW'_map : W'.map obs = s := map_sortByKey obs W
  let f : ℕ → V := fun i => if h : i < 5 then v ⟨i, h⟩ else W'.getD (i - 5) (v 0)
  have hf_lt5 (i : ℕ) (hi : i < 5) : f i = v ⟨i, hi⟩ := dif_pos hi
  have hf_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi12 : i < 12) : f i = W'[i - 5]'(by omega) := by
    simp [f, show ¬ i < 5 by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i - 5 < W'.length by omega)]
  have hW'_inW : ∀ u ∈ W', ∃ a : Fin 7, w a = u := fun u hu => by
    obtain ⟨a, _, ha'⟩ := List.mem_map.mp (hpermW.subset hu); exact ⟨a, ha'⟩
  have hs_get (j : ℕ) (hj : j < 7) : s.getD j 0 = obs (W'[j]'(by omega)) := by
    rw [← hW'_map]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < W'.length by omega)]
  have hrow_ge5 (i : ℕ) (hi5 : 5 ≤ i) (hi12 : i < 12) : seedRowsDom7 s i = s.getD (i - 5) 0 := by
    have : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨f, ⟨?_, ?_⟩⟩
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
    · rw [hf_lt5 i (by omega), hf_lt5 j hj5, ha]; exact seedRowsDom7_c5 s ⟨i, by omega⟩ ⟨j, hj5⟩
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

private theorem solve_target : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H3 := by
  intro V _ _ G _ hdeg ht htf hdom v w hv hw ha hwind hwout hwn02 he1 he2
  let obs (u : V) : ℕ := observe G (fun i => v ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5
  let W := (List.finRange 7).map w
  set s := sortList (W.map obs)
  obtain ⟨hs_mem, f, hl⟩ := labelled_dom7_seed htf hdom v hv ha w hw hwind hwout hwn02
  change Labelled G (seedRowsDom7 s) 12 f at hl
  have hs_len : s.length = 7 := by simp [s, W, length_sortList]
  have hs_sorted : s.Pairwise (· ≤ ·) := sorted_sortList _
  have hl_ext : Labelled G (extendSeqDom baseRows 5 s) (5 + 7) f := by
    have heq := extendSeqDom_eq_seedRowsDom7 hs_len
    exact ⟨hl.inj, fun i hi j hj => by simpa [edge, heq i hi, heq j hj] using hl.adj i hi j hj⟩
  have hsurv : s ∈ dom2AllSurv := by
    have hd2 : dom2Masks.Pairwise (· ≤ ·) := by decide +kernel
    simpa using verifyInitDom_sound ht 7 baseRows 5 [] dom2Masks s initDom2Cert f
      initDom2_ok hd2 hs_len hs_sorted hs_mem hl_ext
  have hperm_of_sort : ∀ (tgt : List ℕ), s = tgt →
      ∃ σ : Equiv.Perm (Fin 7), ∀ a : Fin 7, obs (w (σ a)) = tgt.getD a.val 0 := by
    intro tgt hs_eq
    let L := sortByKey (fun a : Fin 7 => obs (w a)) (List.finRange 7)
    have hLp : L.Perm (List.finRange 7) := perm_sortByKey _ _
    have hL_len : L.length = 7 := by rw [hLp.length_eq]; simp
    have hL_nd : L.Nodup := hLp.nodup_iff.mpr (List.nodup_finRange 7)
    let g : Fin 7 → Fin 7 := fun a => L[a.val]'(by omega)
    have hg_inj : Function.Injective g := fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hab)
    let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective g ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
    have hL_map : L.map (fun a => obs (w a)) = tgt := by
      rw [← hs_eq]
      dsimp only [L, s, W]
      rw [map_sortByKey, List.map_map]; rfl
    refine ⟨σ, fun a => ?_⟩
    have h1 : (L.map (fun k => obs (w k))).getD a.val 0 = obs (w (σ a)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show a.val < L.length by omega)]
      simp only [Option.map_some, Option.getD_some]
      rfl
    rw [← h1, hL_map]
  have hno_ext1 : s = [2,2,8,8,10,10,10] → False := by
    intro hs_eq
    obtain ⟨σ, hσ⟩ := hperm_of_sort [2,2,8,8,10,10,10] hs_eq
    refine he1 ⟨σ, fun a i => ?_⟩
    have hbit := observe_bit (G := G) (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) (w (σ a)) 5 i.val
    have hm : (⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hm] at hbit
    have h1 : G.Adj (w (σ a)) (v i) ↔ (obs (w (σ a))).testBit i.val = true := by
      simpa [obs, i.isLt] using hbit.symm
    rw [h1, hσ a]
    fin_cases a <;> fin_cases i <;> decide
  have hno_ext2 : s = [2,2,16,16,18,18,18] → False := by
    intro hs_eq
    obtain ⟨σ, hσ⟩ := hperm_of_sort [2,2,16,16,18,18,18] hs_eq
    refine he2 ⟨σ, fun a i => ?_⟩
    have hbit := observe_bit (G := G) (fun j => v ⟨j % 5, Nat.mod_lt _ (by decide)⟩) (w (σ a)) 5 i.val
    have hm : (⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hm] at hbit
    have h1 : G.Adj (w (σ a)) (v i) ↔ (obs (w (σ a))).testBit i.val = true := by
      simpa [obs, i.isLt] using hbit.symm
    rw [h1, hσ a]
    fin_cases a <;> fin_cases i <;> decide
  have hreflect : ∀ (target : List ℕ), sortList (s.map (pullMask 2 true)) = target →
      ∃ f' : ℕ → V, Labelled G (seedRowsDom7 target) 12 f' := by
    intro target htgt
    let v' : Fin 5 → V := fun i => v (dih 2 true i)
    have hv' : Function.Injective v' := hv.comp (dih_inj 2 true)
    have ha' : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := fun i j =>
      (ha _ _).trans (dih_adj 2 true i j)
    have hwout' : ∀ a : Fin 7, ∀ i : Fin 5, w a ≠ v' i := fun a i => hwout a (dih 2 true i)
    have hwn02' : ∀ a : Fin 7, ¬ G.Adj (w a) (v' 0) ∧ ¬ G.Adj (w a) (v' 2) := fun a =>
      ⟨by simpa [v', dih] using (hwn02 a).2, by simpa [v', dih] using (hwn02 a).1⟩
    obtain ⟨_, f', hl'⟩ := labelled_dom7_seed htf hdom v' hv' ha' w hw hwind hwout' hwn02'
    have hs'_eq : sortList (W.map fun u => observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5) = target := by
      have hmap : (W.map fun u => observe G (fun i => v' ⟨i % 5, Nat.mod_lt _ (by decide)⟩) u 5) =
          (W.map obs).map (pullMask 2 true) := by
        symm
        rw [List.map_map]
        exact List.map_congr_left fun u _ => (observe_dih v 2 true u (valid_c5_mask htf v ha u)).symm
      rw [hmap, ← htgt]
      have hperm : (W.map obs).Perm s := List.perm_iff_count.mpr fun k => (count_sortList k _).symm
      exact sortList_perm_eq (hperm.map (pullMask 2 true))
    rw [hs'_eq] at hl'
    exact ⟨f', hl'⟩
  have hcases : s = dom2AllSurv.getD 0 [] ∨ s = dom2AllSurv.getD 1 [] ∨ s = dom2AllSurv.getD 2 [] ∨ s = dom2AllSurv.getD 3 [] ∨ s = dom2AllSurv.getD 4 [] ∨ s = dom2AllSurv.getD 5 [] ∨ s = dom2AllSurv.getD 6 [] ∨ s = dom2AllSurv.getD 7 [] ∨ s = dom2AllSurv.getD 8 [] ∨ s = dom2AllSurv.getD 9 [] ∨ s = dom2AllSurv.getD 10 [] ∨ s = dom2AllSurv.getD 11 [] ∨ s = dom2AllSurv.getD 12 [] ∨ s = dom2AllSurv.getD 13 [] ∨ s = dom2AllSurv.getD 14 [] ∨ s = dom2AllSurv.getD 15 [] ∨ s = dom2AllSurv.getD 16 [] ∨ s = dom2AllSurv.getD 17 [] ∨ s = dom2AllSurv.getD 18 [] ∨ s = dom2AllSurv.getD 19 [] ∨ s = dom2AllSurv.getD 20 [] := by
    simp only [dom2AllSurv, List.mem_cons, List.not_mem_nil, or_false] at hsurv ⊢; exact hsurv
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_0_ok
  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_1_ok
  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_2_ok
  · obtain ⟨f', hl'⟩ := hreflect (dom2SmallUniq.getD 1 []) (by rw [h]; decide +kernel)
    exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl' dom2s_1_ok
  · obtain ⟨f', hl'⟩ := hreflect (dom2SmallUniq.getD 0 []) (by rw [h]; decide +kernel)
    exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl' dom2s_0_ok
  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_3_ok
  · exact hno_ext1 h
  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_4_ok
  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_5_ok
  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_6_ok
  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_7_ok
  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_8_ok
  · rw [h] at hl; exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl dom2s_9_ok
  · obtain ⟨f', hl'⟩ := hreflect (dom2SmallUniq.getD 6 []) (by rw [h]; decide +kernel)
    exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl' dom2s_6_ok
  · obtain ⟨f', hl'⟩ := hreflect (dom2SmallUniq.getD 8 []) (by rw [h]; decide +kernel)
    exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl' dom2s_8_ok
  · obtain ⟨f', hl'⟩ := hreflect (dom2SmallUniq.getD 4 []) (by rw [h]; decide +kernel)
    exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl' dom2s_4_ok
  · obtain ⟨f', hl'⟩ := hreflect (dom2SmallUniq.getD 9 []) (by rw [h]; decide +kernel)
    exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl' dom2s_9_ok
  · obtain ⟨f', hl'⟩ := hreflect (dom2SmallUniq.getD 5 []) (by rw [h]; decide +kernel)
    exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl' dom2s_5_ok
  · obtain ⟨f', hl'⟩ := hreflect (dom2SmallUniq.getD 7 []) (by rw [h]; decide +kernel)
    exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl' dom2s_7_ok
  · obtain ⟨f', hl'⟩ := hreflect (dom2SmallUniq.getD 3 []) (by rw [h]; decide +kernel)
    exact verify_sound hdeg htf ht (dom := true) (live := []) hdom (by omega) (seedRowsDom7_c5 _) hl' dom2s_3_ok
  · exact hno_ext2 h

end

end OMA

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H3 := by
  exact OMA.solve_target
