import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Conjecture 199 k = 7 missed pentagons: round 17 (4 -> 1 live seed).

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

private def fTab_0 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x110d64298e8) (.L 0x1e0d4a0617994b)) (.N (.L 0xa53214b68c81) (.L 0x323d2531d4b))) (.N (.N (.L 0x20de2818ae) (.L 0x1c0d6206e31d2a)) (.L 0x1c0c4182f19d24))) (.N (.N (.N (.L 0x21d0e7c142) (.L 0x4304e80d2d)) (.N (.L 0x1c2a418704b1a1) (.L 0x100c0b4664254b))) (.N (.N (.L 0x18091802743cca) (.L 0x180c585c43a12a)) (.L 0x182d30c9042d81)))) (.N (.N (.N (.N (.L 0xa531d2a68c81) (.L 0x1c0940c2f3a96d)) (.N (.L 0x446740434a808) (.L 0x178d04718ec))) (.N (.N (.L 0x1c0d51c3021923) (.L 0x394cf189ae)) (.L 0x182940c8f3b1a1))) (.N (.N (.N (.L 0x21d0e7a850) (.L 0x170cc952d84)) (.L 0x10ea43d8d81861)) (.N (.N (.L 0x221c913d50) (.L 0x1c2c5986e42541)) (.L 0x180d300275c069))))) (.N (.N (.N (.N (.N (.L 0x1fac5a92830c81) (.L 0x10ed4412b61861)) (.N (.L 0x1c0a4980442da3) (.L 0x1faf6292830c81))) (.N (.N (.L 0x10071298d790c8) (.L 0x10060048760da8)) (.L 0x91432992d))) (.N (.N (.N (.L 0x4160673c62) (.L 0x186d41e095b0c1)) (.N (.L 0x89e349606) (.L 0x1e0f4186009d2b))) (.N (.N (.L 0x1c2d4a0cf3a983) (.L 0x906d338a8)) (.L 0x180d180274296c)))) (.N (.N (.N (.N (.L 0x182a40dc63b1a1) (.L 0x10090050c80ccd)) (.N (.L 0x10080b88663d4d) (.L 0x1c0b40c2e3254c))) (.N (.N (.L 0x1c0a41c2f1998d) (.L 0x10040898531dae)) (.L 0x1c0d41c647992c))) (.N (.N (.N (.L 0x10060894d810e8) (.L 0x180d3002458e09)) (.L 0x180a305e43a5a3)) (.N (.N (.L 0x140d1902e31d2c) (.L 0x180b305e43a143)) (.L 0x1c0d6202f198e9)))))) (.N (.N (.N (.N (.N (.N (.L 0x1fcd62d4939864) (.L 0x1791832a16d)) (.N (.L 0x1c0a41c2f1a58d) (.L 0x6531d0a5b861))) (.N (.N (.L 0x182a38de6431a1) (.L 0x186d59de84b0c3)) (.L 0x18082044b6b8c7))) (.N (.N (.N (.L 0x1004089ca31de8) (.L 0x182830e095b1a1)) (.N (.L 0x1c0a41c647198d) (.L 0x1808300244a96c))) (.N (.N (.L 0x1e0d498618214c) (.L 0x1710cb1bd0c)) (.L 0x1e0d6186181d2b)))) (.N (.N (.N (.N (.L 0x180730443531a4) (.L 0x1c0941c6f3296c)) (.N (.L 0x1808305e33920d) (.L 0x1c0b30c2e3a14c))) (.N (.N (.L 0x1c2a41864825a1) (.L 0x1fce62d4941864)) (.L 0x184d419c74ac64))) (.N (.N (.N (.L 0x904e7a8b0) (.L 0x1c0d6203019d2b)) (.L 0x1c0d5202e198eb)) (.N (.N (.L 0x803205c64258d) (.L 0x1135e4395c6)) (.L 0x1c2d4186482561))))) (.N (.N (.N (.N (.N (.L 0x1c0d4183019d2a) (.L 0x1c0d5a06479d2c)) (.N (.L 0x1c0940c2e31d8d) (.L 0x100300565321cf))) (.N (.N (.L 0xa04e79603) (.L 0x100b191e63a12a)) (.L 0x182830de74ada1))) (.N (.N (.N (.L 0x1004089cf39608) (.L 0x1c0b4182f19d2d)) (.L 0x186c51e084b4c3)) (.N (.N (.L 0x1c2c4186481da1) (.L 0x89cf1a1a5)) (.L 0x3a1cf83443)))) (.N (.N (.N (.N (.L 0x184a419c763464) (.L 0x182d312074ad81)) (.N (.L 0x1006010e88244f) (.L 0x10070b4664a964))) (.N (.N (.L 0x10483b92b63464) (.L 0x1c0e398434296c)) (.L 0x10060898d810e8))) (.N (.N (.N (.L 0x184a419c75b064) (.L 0x3077c1060886d)) (.L 0x10080892d710c7)) (.N (.N (.L 0x803205c63a16c) (.L 0x180b411e63a54c)) (.L 0x140c1902e3a56d))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1c0a4980121d03) (.L 0x1e0d4986009d0a)) (.N (.L 0x1c0b418303a98d) (.L 0x1808300274a96c))) (.N (.N (.L 0x9d0278d46) (.L 0x1e0d598617a12c)) (.L 0x182d40dc63a581))) (.N (.N (.N (.L 0xa04e8146f) (.L 0x182830e075b1a1)) (.N (.L 0x21d0313946) (.L 0x10af298e858c81))) (.N (.N (.L 0x10080894d790c7) (.L 0x1c0830c013a56c)) (.L 0x1c0c398301a1a4)))) (.N (.N (.N (.N (.L 0x1c0d4182f19d2a) (.L 0x1006010e86404d)) (.N (.L 0x1c2a418703a5a1) (.L 0x10060b8874a983))) (.N (.N (.L 0x14081902e32d8d) (.L 0x2369ca642d81)) (.L 0x100d0048863cc9))) (.N (.N (.N (.L 0x180a48024431a3) (.L 0x82696067008f)) (.L 0x1c0d5202e19d24)) (.N (.N (.L 0x18082092c6bcc7) (.L 0x100608868611c7)) (.L 0x180d3002440e09))))) (.N (.N (.N (.N (.N (.L 0x1fcd62d4941c64) (.L 0x1c0d498043a143)) (.N (.L 0x1e0b5186181d2d) (.L 0x102a191c742581))) (.N (.N (.L 0x182730c9042981) (.L 0x1fae5a92838c81)) (.L 0x182830c8f3b1a1))) (.N (.N (.N (.L 0x1e0d518618216c) (.L 0x178da42990b)) (.N (.L 0x1c0a41c6e3258d) (.L 0x168cc823d6c))) (.N (.N (.L 0x1808185e63a96c) (.L 0x236990952d81)) (.L 0x20df0134ae)))) (.N (.N (.N (.N (.L 0x186d51de84b0c3) (.L 0x10e93c10b69861)) (.N (.L 0x1139a42be08) (.L 0x1710cc1bd0b))) (.N (.N (.L 0x1c0d5186481d2c) (.L 0x1808180274a96c)) (.L 0x1004131ae31de8))) (.N (.N (.N (.L 0x10090218d78cca) (.L 0x180d300243a14c)) (.L 0x1006010e81892d)) (.N (.N (.L 0x180d40de63a56c) (.L 0x180c585c33a12a)) (.L 0x104c338e85b464)))))) (.N (.N (.N (.N (.N (.N (.L 0x10080894d710c7) (.L 0x1c0a4186481d8d)) (.N (.L 0x1c0c5202f198e9) (.L 0x10af2a14b60c81))) (.N (.N (.L 0x1c0d5183021d23) (.L 0x1006088684a984)) (.L 0x1e0d6186179d09))) (.N (.N (.N (.L 0x10ca4b96c6a064) (.L 0x1710c74a963)) (.N (.L 0x182a30c8f3a5a1) (.L 0x11ea4bd6c39861))) (.N (.N (.L 0xb9e92c143) (.L 0x182b38c8d32541)) (.L 0x90e81c12d)))) (.N (.N (.N (.N (.L 0x1e0d5186181d09) (.L 0x415cd10df0)) (.N (.L 0x1008089ca690c7) (.L 0x237990952d81))) (.N (.N (.L 0x10060050c80d2a) (.L 0x1006004874ad83)) (.L 0x1c0b4a03019d8d))) (.N (.N (.N (.L 0x18072044f534c8) (.L 0x20479d02635c6)) (.L 0x18eb5260c69861)) (.N (.N (.L 0x1808304434ad8d) (.L 0x90ec1b8c8)) (.L 0x10ed3c10b61861))))) (.N (.N (.N (.N (.N (.L 0x180a18028638c9) (.L 0x221e573450)) (.N (.L 0x1c0a4a02e218e3) (.L 0x239022b5e6))) (.N (.N (.L 0x3a1cf82843) (.L 0x1fae6250730c81)) (.L 0x20e0f495cd))) (.N (.N (.N (.L 0x453a54b63464) (.L 0x180830c903a56c)) (.L 0x170cc74ad84)) (.N (.N (.L 0x182940c905b1a1) (.L 0x1808300243a983)) (.L 0x1e0d61c618190b)))) (.N (.N (.N (.N (.L 0x100810d2a238c7) (.L 0x3a1cf30d2d)) (.N (.L 0x1c0c4182f19d44) (.L 0x100f010e5321a2))) (.N (.N (.L 0x1c2a4186481da1) (.L 0x102415a6011cf)) (.L 0x1e0d498604296c))) (.N (.N (.N (.L 0x1807304435b1a4) (.L 0x180d30c8f3a56c)) (.L 0x1006010e85892d)) (.N (.N (.L 0x10081296c790c7) (.L 0x21c6f289ae)) (.L 0x91832992d))))))))
private def fTab_1 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1c0839843531a4) (.L 0x91032c0cd)) (.N (.L 0x140d1902e31d4b) (.L 0x170ccb23cec))) (.N (.N (.L 0x1c08398221ad84) (.L 0x180d3002442a09)) (.L 0x1c0b4183019d8d))) (.N (.N (.N (.L 0x405338041c04f) (.L 0x429d030d2d)) (.N (.L 0x10060110c125f0) (.L 0x90ea58dc8))) (.N (.N (.L 0x1c0d4186481d4c) (.L 0x100c0b88742543)) (.L 0x186d399e95b061)))) (.N (.N (.N (.N (.L 0x1fad5a92730c81) (.L 0x1e0c4a06179d4d)) (.N (.L 0x238c5489f0) (.L 0x3238c74254c))) (.N (.N (.L 0x1c0d5206481d2c) (.L 0x182730da852dc1)) (.L 0x3ba064886d))) (.N (.N (.N (.L 0x221a2729f0) (.L 0x1c0d41c647196c)) (.L 0x18ec51e0849861)) (.N (.N (.L 0x1c0d4a030198e4) (.L 0x110d84714c7)) (.L 0x1c0d4980121d6c))))) (.N (.N (.N (.N (.N (.L 0x1fad62d2838c81) (.L 0x1c0d5a02f198ea)) (.N (.L 0x1c0c5202f19d2d) (.L 0x805300837404d))) (.N (.N (.L 0x186d521e95b0e3) (.L 0x9c45199ae)) (.L 0x100810d2d238c7))) (.N (.N (.N (.L 0x100a004e878cc9) (.L 0x1206135e021d10)) (.N (.L 0x252dcf310e8) (.L 0x1c2a4186479d81))) (.N (.N (.L 0x1809405e43a983) (.L 0x89e3699c5)) (.L 0x1c0b398301a584)))) (.N (.N (.N (.N (.L 0xa531d4b60c81) (.L 0x1808205f04b0ed)) (.N (.L 0x90e22be06) (.L 0x1710c950deb))) (.N (.N (.L 0x1c2d5186482581) (.L 0x18062044b634ee)) (.L 0x826c0ce78088))) (.N (.N (.N (.L 0x1fad6290730c81) (.L 0x18073044352da4)) (.L 0x1006010e86092d)) (.N (.N (.L 0x186a41deb63461) (.L 0x90e26b9e6)) (.L 0x1c0d6202f19d2a)))))) (.N (.N (.N (.N (.N (.N (.L 0x1008088695b1a4) (.L 0x182830c903a561)) (.N (.L 0x10ea4c16c69861) (.L 0x168ce84a964))) (.N (.N (.L 0x10483392a63464) (.L 0x182c38c8d4a961)) (.L 0x182d40dc63a961))) (.N (.N (.N (.L 0x89d01a9e5) (.L 0x1e0d62061718e9)) (.N (.L 0x415e653850) (.L 0x168ccb23cec))) (.N (.N (.L 0x10081254d790c7) (.L 0x1710c742543)) (.L 0x182d40de752d81)))) (.N (.N (.N (.N (.L 0x89f01b8c5) (.L 0x182940e063ad81)) (.N (.L 0x18083044361207) (.L 0x110d2a611e7))) (.N (.N (.L 0x182830e074a9a1) (.L 0x1c0e4180121d63)) (.L 0x1c2b4a06481d81))) (.N (.N (.N (.L 0x180a300243a1a3) (.L 0x18ed41e0961861)) (.L 0x1c0c518647a12d)) (.N (.N (.L 0x1908312070894c) (.L 0x1c0c59c647192a)) (.L 0x221837192d))))) (.N (.N (.N (.N (.N (.L 0x1fad5a50730c81) (.L 0x104d3390a5b064)) (.N (.L 0x1710c75b1a3) (.L 0x1faf62d2838c81))) (.N (.N (.L 0x1c0a4a0647998d) (.L 0x10ae2994b60c81)) (.L 0x1004089cd31de8))) (.N (.N (.N (.L 0x910273e05) (.L 0x180d3002452e09)) (.L 0x180d505c331d84)) (.N (.N (.L 0x110d2a240e8) (.L 0x1711836990b)) (.L 0x1e0d61c6181909)))) (.N (.N (.N (.N (.L 0xa531d2a58c81) (.L 0x1e0d4a061718ec)) (.N (.L 0x10080b9e43314d) (.L 0x18eb41dc951861))) (.N (.N (.L 0x803205c63a96c) (.L 0x1fae62d2838c81)) (.L 0x1c0c4a06f31d6d))) (.N (.N (.N (.L 0x1c2c5186481d21) (.L 0x1c0d6202e19d2b)) (.L 0x1c0c418301a56d)) (.N (.N (.L 0x180a300276c069) (.L 0x170cc429d0c)) (.L 0x1c0c4183019da4))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1fac5a50730c81) (.L 0x140c1902e3214d)) (.N (.L 0x1c0b4186481d4c) (.L 0x180c585a33a12a))) (.N (.N (.L 0x221e5509d0) (.L 0x110d4d240e8)) (.L 0x1c0d30c013a16c))) (.N (.N (.N (.L 0x906f494ca) (.L 0x17083c0c40896d)) (.N (.L 0x170cc95b1a4) (.L 0x182730c8e4a961))) (.N (.N (.L 0x140a1902e31d0d) (.L 0x1710c76a18f)) (.L 0x186d41de95b061)))) (.N (.N (.N (.N (.L 0x453212a63464) (.L 0x1808384434ada4)) (.N (.L 0x1108238c7125f0) (.L 0x1c0b5246479d0c))) (.N (.N (.L 0x20de2828ae) (.L 0x180620448634ee)) (.L 0x182940c903b1a1))) (.N (.N (.N (.L 0x100a0110d1b8c9) (.L 0x415e66ba02)) (.L 0x102514ce011f0)) (.N (.N (.L 0x1e0c4986181d0b) (.L 0x1c0c5986e3a12a)) (.L 0x10060050c80d2d))))) (.N (.N (.N (.N (.N (.L 0x1c08398434b1a4) (.L 0x1c0d5a02f19d2c)) (.N (.L 0x803205c84a96c) (.L 0x1006191c74254c))) (.N (.N (.L 0x1c0c398301a5a4) (.L 0x40d73c0121c45)) (.L 0x182d38c9042581))) (.N (.N (.N (.L 0x910273cb0) (.L 0x1c0b4182f19da4)) (.N (.L 0x1c2a418904b1a1) (.L 0x1710e84ad83))) (.N (.N (.L 0x803205c64256c) (.L 0x1790e36990b)) (.L 0x1c0d4a02f21983)))) (.N (.N (.N (.N (.L 0x1c0930c013a18d) (.L 0x1e0b4986181d8d)) (.N (.L 0x1008089c3534c7) (.L 0x1710cc1bd4b))) (.N (.N (.L 0x106a3c1095b0c3) (.L 0x20ded438a6)) (.L 0x1c0d61c2f19909))) (.N (.N (.N (.L 0x21d0d788c9) (.L 0x10060886c6bce8)) (.L 0x102d238c74a961)) (.N (.N (.L 0x182a40de63ad81) (.L 0x18ea41de961861)) (.L 0x140c1902e3212d)))))) (.N (.N (.N (.N (.N (.N (.L 0x1e0a498603a18d) (.L 0x1c0d41c2f1a56c)) (.N (.L 0x1c0c5206f3256d) (.L 0x182830c8e4a961))) (.N (.N (.L 0x3ac4f1a546) (.L 0x1c2c5986d42541)) (.L 0x1a0d40c817296c))) (.N (.N (.N (.L 0x1807304434a98d) (.L 0x182830c8f82da1)) (.N (.L 0x5067404a010e8) (.L 0x180c585a331d2a))) (.N (.N (.L 0x10070886952d8d) (.L 0x180c38da64a96e)) (.L 0x180d180e863cc9)))) (.N (.N (.N (.N (.L 0x182a40dc63a581) (.L 0x395cd10df0)) (.N (.L 0x434434a9c6) (.L 0x23798e84a961))) (.N (.N (.L 0x14081902e3a56d) (.L 0x102b1b4e84a9c1)) (.L 0x1c0941c2f1998d))) (.N (.N (.N (.L 0x91832992a) (.L 0x1006021e91406d)) (.L 0x1e0c5186179d09)) (.N (.N (.L 0x10080894c790c7) (.L 0x18083002452d83)) (.L 0x1c0d30c013a14b))))) (.N (.N (.N (.N (.N (.L 0xa531d0a68c81) (.L 0x1e0c4986181d0d)) (.N (.L 0x8867086950110) (.L 0x180c30da74254b))) (.N (.N (.L 0x10483392b63464) (.L 0x80530083135ee)) (.L 0xa1c64bc6d))) (.N (.N (.N (.L 0x11081920a0b92c) (.L 0x21d03139a6)) (.L 0x100a0b8663bd0d)) (.N (.N (.L 0x220a653e02) (.L 0x10060b4684a964)) (.L 0x1c2d620cf3a563)))) (.N (.N (.N (.N (.L 0x1a0a40c81718ed) (.L 0x23a062b44f)) (.N (.L 0x1c0c4182f19d2a) (.L 0x1c0830c013ad8f))) (.N (.N (.L 0x1c0c5186481d2d) (.L 0x239e8115a6)) (.L 0x178cc74a964))) (.N (.N (.N (.L 0x1048338ea63464) (.L 0x1e0d5986181d0c)) (.L 0x10060048863d2d)) (.N (.N (.L 0xa53212a58c81) (.L 0x1c2b398647a981)) (.L 0x140c1902e3a12b))))))))
private def fTab_2 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1e0a4986009d0b) (.L 0x140c1902e31d09)) (.N (.L 0x1807304434ada4) (.L 0x1e0b51cc323d0c))) (.N (.N (.L 0x454254b63464) (.L 0x1c0d5982f22123)) (.L 0x1c0c4182f1a56d))) (.N (.N (.N (.L 0x1004089c72bd10) (.L 0x1e0d6206181d2b)) (.N (.L 0x1c083102f5360c) (.L 0x1c2b41c8e4a981))) (.N (.N (.L 0x140a1902e31d09) (.L 0x180c305c43a163)) (.L 0x1809300243a16c)))) (.N (.N (.N (.N (.L 0x1c08398221a984) (.L 0x1c2c4a0cf3a963)) (.N (.L 0x1c0a4a064718ec) (.L 0x110d4b238c7))) (.N (.N (.L 0xa04e7c0a3) (.L 0x180730da852d8e)) (.L 0x100d0050c78cc9))) (.N (.N (.N (.L 0x1c0d51c301a124) (.L 0x90e8139a6)) (.L 0x1c0a30c0143d30)) (.N (.N (.L 0x1c0d4a06481d4c) (.L 0x323d853212a)) (.L 0x160d4c0c00910b))))) (.N (.N (.N (.N (.N (.L 0xa53212c68c81) (.L 0x1c0d30c304254b)) (.N (.L 0x1c0c5202f19d24) (.L 0x1faf62d4930c81))) (.N (.N (.L 0x1c0a38c2f4256c) (.L 0x90482b4ce)) (.L 0x100601d0a10d2d))) (.N (.N (.N (.L 0x910d1bcc9) (.L 0x1008089c3634c7)) (.N (.L 0x18ea41e0961861) (.L 0x18083002452c6f))) (.N (.N (.L 0x1c2d4a0cf52d83) (.L 0x236992a5b1c1)) (.L 0x1c0b398304258d)))) (.N (.N (.N (.N (.L 0x1c083984352d8d) (.L 0x1c0d41c647994b)) (.N (.L 0x1809300243ad83) (.L 0x90e32bcc8))) (.N (.N (.L 0x1c2a4186482581) (.L 0x182c30da74a961)) (.L 0x180d405e34ad84))) (.N (.N (.N (.L 0x1c08398224a96c) (.L 0x1c0d6202e198eb)) (.L 0xa531d0958c81)) (.N (.N (.L 0x140d1902e3a54c) (.L 0x90e26b8a6)) (.L 0x1c0d30c0143209)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c0a49804431a3) (.L 0x140c1902e31d4d)) (.N (.L 0x1c6d520f04b0c3) (.L 0x2323d053a581))) (.N (.N (.L 0x1e0d5186181d2c) (.L 0x18073044342d84)) (.L 0x1006089e3634e8))) (.N (.N (.N (.L 0x182a38de64b1a1) (.L 0x1008089cc690c7)) (.N (.L 0x1c0a41c2e199a4) (.L 0x1807308684ad84))) (.N (.N (.L 0x182a40de64b1a1) (.L 0x1808300244a983)) (.L 0x182d40de63a581)))) (.N (.N (.N (.N (.L 0x1c08398221ad8d) (.L 0x10e93c10b61861)) (.N (.L 0x10060110d1414f) (.L 0x1c0a49c647a16c))) (.N (.N (.L 0x1c2a41864831a1) (.L 0x89e3334ae)) (.L 0x1807304434a964))) (.N (.N (.N (.L 0x21c657404f) (.L 0x170d4c0c30050c)) (.L 0xa531d2b68c81)) (.N (.N (.L 0x220702b84f) (.L 0x20de26b8c5)) (.L 0x21d0313da6))))) (.N (.N (.N (.N (.N (.L 0x1fad5a92830c81) (.L 0x1c0d6206f3254b)) (.N (.L 0x1e0a4a0617198d) (.L 0x1faf5a92838c81))) (.N (.N (.L 0x1c0a498012218d) (.L 0x90d714cf00482)) (.L 0x20c4f694ce))) (.N (.N (.N (.L 0x182940c903a9a1) (.L 0xa1cf30db0)) (.L 0x18082092a6b8c7)) (.N (.N (.L 0x1c0941c2f1a98d) (.L 0x1808300243a963)) (.L 0x180d386043212b)))) (.N (.N (.N (.N (.L 0x184a41dc963464) (.L 0x2206e1192d)) (.N (.L 0x1c0d5202e21d83) (.L 0x18073086952d84))) (.N (.N (.L 0x1048338e953064) (.L 0x1fae5a50730c81)) (.L 0x1c08398224a96d))) (.N (.N (.N (.L 0x18061802742d8d) (.L 0xb1c57c06d)) (.L 0x91032992d)) (.N (.N (.L 0x1e0a4a0617996c) (.L 0x6679d0953061)) (.L 0x1c0b4186481d8d))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1c0a498045b1a3) (.L 0x1e0d5a061798e9)) (.N (.L 0x1e0c520617a56d) (.L 0x170cca23d6c))) (.N (.N (.L 0x186a419e963461) (.L 0x1e0d5986179d09)) (.L 0x89f01b5c5))) (.N (.N (.N (.L 0x4021bc08299d0) (.L 0x1c2d4a0ce52d83)) (.N (.L 0x1c0a41c2e1998d) (.L 0x1e87296f39861))) (.N (.N (.L 0x10ea4bd6c6a061) (.L 0x100f011c62a04d)) (.L 0x186d419e95b061)))) (.N (.N (.N (.N (.L 0x1c0c4183019d4d) (.L 0x2206f1192d)) (.N (.L 0x182830e07531a1) (.L 0x608ae78ccd))) (.N (.N (.L 0x1790c32a14d) (.L 0x100608868611a7)) (.L 0x1008191ea6b8c7))) (.N (.N (.N (.L 0x1006088695b1a4) (.L 0x182d311e74ad81)) (.L 0x2207013946)) (.N (.N (.L 0x10e94414b61861) (.L 0x182b50c8e3a121)) (.L 0x182830e074ad81))))) (.N (.N (.N (.N (.N (.L 0x904f838c5) (.L 0x10ed3c12a61861)) (.N (.L 0x1e0d518618256c) (.L 0x110d4b238ef))) (.N (.N (.L 0x1c0c398648214b) (.L 0x1fae62d4930c81)) (.L 0x21d0e7c1a2))) (.N (.N (.N (.L 0x40253c043a1c6) (.L 0x1e0d620617194b)) (.N (.L 0x170a4c0c30050c) (.L 0x180c58da63a12a))) (.N (.N (.L 0x104a338e84b064) (.L 0x89cf1b4c5)) (.L 0x1c0d498012216c)))) (.N (.N (.N (.N (.L 0x803205c63a56c) (.L 0x1e0b498618298d)) (.N (.L 0x90e2815e6) (.L 0x1c0b50c2e3212c))) (.N (.N (.L 0x1c0d51c6f3212c) (.L 0x8053002278dae)) (.L 0x1c0d61c6f3214b))) (.N (.N (.N (.L 0x140a1902e3256c) (.L 0x2635e43a1c6)) (.L 0x4671d2a5b064)) (.N (.N (.L 0x803205c63a14c) (.L 0x180c305c33a164)) (.L 0x186d419e74ac61)))))) (.N (.N (.N (.N (.N (.N (.L 0x186a419c963461) (.L 0x1008089ec690c7)) (.N (.L 0x1c0c5206f3a56d) (.L 0x10af298ea58c81))) (.N (.N (.L 0xa531d6c68c81) (.L 0x236a0a63ad81)) (.L 0x1e0d598618212c))) (.N (.N (.N (.L 0x100810d4b238c7) (.L 0x1006004885bd2d)) (.N (.L 0x904e83d45) (.L 0x180b305c44254c))) (.N (.N (.L 0x1c2d4186481d81) (.L 0x23698a742d81)) (.L 0x100712d8d790c8)))) (.N (.N (.N (.N (.L 0x100601d0c10d2a) (.L 0x221c913e0d)) (.N (.L 0x1710c32a14d) (.L 0x180c50de63a12b))) (.N (.N (.L 0x10060050d80d2a) (.L 0x102b191a742541)) (.L 0x100901d0c78ccd))) (.N (.N (.N (.L 0x1c0a4980442d83) (.L 0x100d0b9e3330e8)) (.L 0x1c0a30c0163e09)) (.N (.N (.L 0x1809300885b1a3) (.L 0x395e670c4d)) (.L 0x1c0d61c2f1a124))))) (.N (.N (.N (.N (.N (.L 0x10060110c6bd2a) (.L 0x182940de75b1a1)) (.N (.L 0x20dd013cc5) (.L 0x178ce42994b))) (.N (.N (.L 0x1c0a4a02f218e3) (.L 0x178ce42996c)) (.L 0x10cd4b94b62064))) (.N (.N (.N (.L 0x1e0a498603a16c) (.L 0x1c2d620ee4a963)) (.L 0x2531c63bc88)) (.N (.N (.L 0x182940c9031da1) (.L 0x1791836992a)) (.L 0x180d1810b63cc9)))) (.N (.N (.N (.N (.L 0x1809300243b1a3) (.L 0x1c0d4a02e218e3)) (.N (.L 0x1c08310227b0f0) (.L 0x100710d0952d84))) (.N (.N (.L 0x1c0d5202f19d2c) (.L 0x8053002273c6d)) (.L 0x184d419c752c64))) (.N (.N (.N (.L 0x1c08398221ada4) (.L 0x1c0d30c013ae09)) (.L 0x186d419c74ac61)) (.N (.N (.L 0xa53a54b68c81) (.L 0x323d2531d0b)) (.L 0x140c1902e3216d))))))))
private def fTab_3 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x10060048742d8d) (.L 0x182830c903ada1)) (.N (.L 0x1e0c5206179d2b) (.L 0x180c405c33a54b))) (.N (.N (.L 0x1c0d398648212a) (.L 0x16083c0c110d4d)) (.L 0x10281b8c74a961))) (.N (.N (.N (.L 0x182830c8f3a581) (.L 0x1c2d418703a561)) (.N (.L 0x1c0b418703a54c) (.L 0x110d642b8c7))) (.N (.N (.L 0x1c0d4183019d44) (.L 0x1c0c30c2e3a14b)) (.L 0x180d1802743cc9)))) (.N (.N (.N (.N (.L 0x1c0d4182f19d44) (.L 0x20df0495cd)) (.N (.L 0x17083c0c40894d) (.L 0x180a485e33a16c))) (.N (.N (.L 0x180a180e86bcc9) (.L 0x182c58c8d3a541)) (.L 0x1c0d30c014296c))) (.N (.N (.N (.L 0x100901d0d78cca) (.L 0x1c0d41c2e19984)) (.L 0x8a03495e6)) (.N (.N (.L 0x140a1902e3a12c) (.L 0x21cae3204d)) (.L 0x1c2b418703b1a1))))) (.N (.N (.N (.N (.N (.L 0x1fcd62d4839864) (.L 0x1c0d5a06f3a54c)) (.N (.L 0x1e0a498603a16d) (.L 0x1e0b524c471d0c))) (.N (.N (.L 0x3b4434a9e6) (.L 0x40531c22191ae)) (.L 0x1a0d40c8171d6c))) (.N (.N (.N (.L 0x184a41dcb63464) (.L 0x1c0d6202e21d63)) (.N (.L 0x10060344f80d2a) (.L 0x180c585a331d0a))) (.N (.N (.L 0x1c08398221a564) (.L 0x182838da65b1c1)) (.L 0x1c0b398301a1a4)))) (.N (.N (.N (.N (.L 0x1c0d5186479d09) (.L 0x1809405e33a96d)) (.N (.L 0x3097c14600488) (.L 0x102a191e74ad81))) (.N (.N (.L 0x10ea3c12c69861) (.L 0x232356e29981)) (.L 0x426960673c04))) (.N (.N (.N (.L 0x1c083984352da4) (.L 0x1c0d6206e31d4b)) (.L 0x1e0d498600a16c)) (.N (.N (.L 0x803205c63a12a) (.L 0x80530083135cf)) (.L 0x140c1902e3a16d)))))) (.N (.N (.N (.N (.N (.N (.L 0x102a238c74ad81) (.L 0x1c0a4186481d2b)) (.N (.L 0x453212a5b464) (.L 0x395ae30de2))) (.N (.N (.L 0x14081902e31d2a) (.L 0x1c283986d4a961)) (.L 0x1c0d6182f22123))) (.N (.N (.N (.L 0x14081902e31d8d) (.L 0x431e34b5c6)) (.N (.L 0x21d0d13a06) (.L 0x13eb4bd4839861))) (.N (.N (.L 0x1008089e9510c7) (.L 0x18073044342584)) (.L 0x1007089e9690c8)))) (.N (.N (.N (.N (.L 0x20df0138c5) (.L 0x180d480243ad83)) (.N (.L 0x180a1810c6b8c9) (.L 0x90ea1bcc8))) (.N (.N (.L 0x1c2c418703a9a1) (.L 0x1808300243a543)) (.L 0x2304e699f0))) (.N (.N (.N (.L 0x1004129ae31de8) (.L 0x18ed6220959861)) (.L 0x1e0b520c48258d)) (.N (.N (.L 0x607820c110d4c) (.L 0x102c191c64a961)) (.L 0x18072092c6bcc8))))) (.N (.N (.N (.N (.N (.L 0x10080886a6b8c7) (.L 0x1869419e763461)) (.N (.L 0x3a1cf30d2a) (.L 0x677212a5b061))) (.N (.N (.L 0x221f02a84e) (.L 0x182730da85b1c1)) (.L 0x184d41dc953064))) (.N (.N (.N (.L 0x140a1902e3a58d) (.L 0x432034b5c6)) (.L 0x1c0d5202e1996c)) (.N (.N (.L 0x22065709f0) (.L 0x1807308684a96c)) (.L 0x1c0d4a02f21963)))) (.N (.N (.N (.N (.L 0x414ca7086f) (.L 0xa04e1a5a6)) (.N (.L 0xa54254b68c81) (.L 0x2414c76b88f))) (.N (.N (.L 0x178cc42a14d) (.L 0x10060b8874a963)) (.L 0x1c0c4a02f198ed))) (.N (.N (.N (.L 0x803205c64ad8d) (.L 0x395f033443)) (.L 0x1c0d498043ad83)) (.N (.N (.L 0x182830c90531a1) (.L 0x1c2b4188f3a541)) (.L 0x104c339095b464))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1fad62d0730c81) (.L 0x1c0d48c014296c)) (.N (.L 0x803205c74296c) (.L 0x180c305a33a164))) (.N (.N (.L 0x1c0a498043ad83) (.L 0x1e0d5986179d0c)) (.L 0x186d61e084acc3))) (.N (.N (.N (.L 0x182a30de7425a1) (.L 0x1006010e87c1a2)) (.N (.L 0x21d0d13946) (.L 0x1fcf62d4939864))) (.N (.N (.L 0x1c0a4980121d0d) (.L 0x1e2b520c379d21)) (.L 0x182d38de642d81)))) (.N (.N (.N (.N (.L 0x182a40dc74b1a1) (.L 0x1c2b4186481d81)) (.N (.L 0x180a4802442d83) (.L 0x1006088684a96c))) (.N (.N (.L 0x180a300243b209) (.L 0x1c0e4180121d83)) (.L 0x1c0c4a03019d6d))) (.N (.N (.N (.L 0x104a3392b63464) (.L 0x21d0c13a0d)) (.L 0x1006089e3530e8)) (.N (.N (.L 0xa53a14b60c81) (.L 0x2371d0952d81)) (.L 0x100d01d0c78cc9))))) (.N (.N (.N (.N (.N (.L 0x1c0d418301a54c) (.L 0x1c0d30c013a14c)) (.N (.L 0x1c0d5202f19d24) (.L 0x1135857188f))) (.N (.N (.L 0x1c0c398648212a) (.L 0x4cd73ca639022)) (.L 0x182830c8f52d81))) (.N (.N (.N (.L 0x90e814126) (.L 0x1c0b4186479d8d)) (.L 0x18ea4a20c69861)) (.N (.N (.L 0x1c083102253607) (.L 0x23698e952d81)) (.L 0x221f02b44e)))) (.N (.N (.N (.N (.L 0x140a1902e3258d) (.L 0x16083c0c110d6d)) (.N (.L 0x18083044353090) (.L 0x180c385a33254b))) (.N (.N (.L 0x1c0a4980742d8d) (.L 0x110c8d3b8a6)) (.L 0x10ed3c10959861))) (.N (.N (.N (.L 0x18082094c6bcc7) (.L 0x100d0b8663bd0c)) (.L 0x1e0d4986009d0c)) (.N (.N (.L 0x140d1902e3a12c) (.L 0x225e22b5c6)) (.L 0x140c1902e31d4b)))))) (.N (.N (.N (.N (.N (.N (.L 0x1808304434b1a4) (.L 0x1c6d620f04acc3)) (.N (.L 0x180c405e33ada4) (.L 0x1fcf5a92839864))) (.N (.N (.L 0x10071254d790c8) (.L 0x1807304434254b)) (.L 0x180d480243a183))) (.N (.N (.N (.L 0x182940de63a9a1) (.L 0x10e83be0b69881)) (.N (.L 0x1c0a41c647192c) (.L 0x168cc74a964))) (.N (.N (.L 0x18091810c6bcca) (.L 0x1008004ec68cce)) (.L 0x14081902e31d2b)))) (.N (.N (.N (.N (.L 0xa53212a68c81) (.L 0x1809406033ada4)) (.N (.L 0x1808304434a96d) (.L 0x10070886852d84))) (.N (.N (.L 0x100a01d0d78cc9) (.L 0x1006010e952d83)) (.L 0x24a9f0310e8))) (.N (.N (.N (.L 0x182a312084b1a1) (.L 0x1c0d30c0163e09)) (.L 0x2536043a1c6)) (.N (.N (.L 0x180a300243ad83) (.L 0x23718e84a961)) (.L 0x186d59e084a8c3))))) (.N (.N (.N (.N (.N (.L 0x1808305e33a584) (.L 0x415d06886f)) (.N (.L 0x2206e8144f) (.L 0x180b505e33a124))) (.N (.N (.L 0x1c0a4a0647996c) (.L 0x10ae298ea58c81)) (.L 0x1009004e878ccd))) (.N (.N (.N (.L 0x824b9e680088) (.L 0x1c0d41c2e1996c)) (.L 0x904e7c0c5)) (.N (.N (.L 0x42514ce7c004) (.L 0x21c65135c6)) (.L 0x1790c32a18d)))) (.N (.N (.N (.N (.L 0x10080b8cd78d44) (.L 0x182830de74ad81)) (.N (.L 0xa1cf30d50) (.L 0x1c2b4186479d41))) (.N (.N (.L 0x104a3390b63464) (.L 0x1c0830c013a54c)) (.L 0x10ed3c10961861))) (.N (.N (.N (.L 0x186a399e84b461) (.L 0x182d59de84a986)) (.L 0x18093002442963)) (.N (.N (.L 0x140d1902e3212c) (.L 0x170cc84a964)) (.L 0x182d40c8f3a581))))))))
private def fTab_4 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x110d24298e8) (.L 0x1c0940c2f31d6c)) (.N (.L 0x1791a32a14c) (.L 0x18073044352d8f))) (.N (.N (.L 0x22065140ce) (.L 0x1c0d5986479d2c)) (.L 0x1c0c4182f19da4))) (.N (.N (.N (.L 0x40253c04440ce) (.L 0x1c0d4a06471d6c)) (.N (.L 0x180a300245b609) (.L 0x1807308684a984))) (.N (.N (.L 0x10080892a790c7) (.L 0x1710e32996c)) (.L 0x1e0d598618212a)))) (.N (.N (.N (.N (.L 0x1e0a498603ad8d) (.L 0x1809180e863ccd)) (.N (.L 0x421a55033808) (.L 0x178d047194b))) (.N (.N (.L 0x1e0d51c618190c) (.L 0x21c65134ce)) (.L 0x910e195ed))) (.N (.N (.N (.L 0x60682082535e7) (.L 0x20479d01139a6)) (.L 0x3077c1060886a)) (.N (.N (.L 0x1c0d4a0301a96c) (.L 0x23720a63ad81)) (.L 0x1e2d5a0c3240e1))))) (.N (.N (.N (.N (.N (.L 0x1c08398221a5a4) (.L 0x182d30c903a121)) (.N (.L 0x10ea3c10b61861) (.L 0x1fcf6292839864))) (.N (.N (.L 0x1e0d51c617990c) (.L 0x21ca6409ae)) (.L 0x90e81bd2d))) (.N (.N (.N (.L 0xba092a9e3) (.L 0x1139842be08)) (.N (.L 0x170a4c0c30050d) (.L 0x182830c8e52de1))) (.N (.N (.L 0x140a1902e32d8d) (.L 0x232358e29d01)) (.L 0x182730c9042da1)))) (.N (.N (.N (.N (.L 0x1c0d518647a16c) (.L 0x1c0c4a064818eb)) (.N (.L 0x1c0a40c2e3a56c) (.L 0x1c2a4186f4ad81))) (.N (.N (.L 0x1139e72c104) (.L 0x1c0e4180122963)) (.L 0x100d0048742d83))) (.N (.N (.N (.L 0x21d0f3244a) (.L 0x186d59e084b0c3)) (.L 0x1c0d5206e3a56c)) (.N (.N (.L 0x104d3b92a5b064) (.L 0x10060b8684a964)) (.L 0x180d3002742e09)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c0a49801221a3) (.L 0x1e0d5a06179d2c)) (.N (.L 0x1c0a41c6f32d8d) (.L 0x323d6531d2c))) (.N (.N (.L 0x182a38c8f425a1) (.L 0x110d0952d84)) (.L 0x100d0050b70cc9))) (.N (.N (.N (.L 0x100a0b8cd78d04) (.L 0x100812d8d710c7)) (.N (.L 0x10ea43d2c69861) (.L 0x100f004e22b866))) (.N (.N (.L 0x1e0d4986181d0a) (.L 0x20dc26bcc5)) (.L 0x10281bcc74a961)))) (.N (.N (.N (.N (.L 0x182a40dc63a5a1) (.L 0x1809312074296c)) (.N (.L 0x18083044353207) (.L 0x90e952de8))) (.N (.N (.L 0x180a3002440e09) (.L 0x2369d2a5b1c1)) (.L 0x1a0d40c817254b))) (.N (.N (.N (.L 0x1024a9e6010e8) (.L 0x180c406033a564)) (.L 0x1c0d5206e31d2b)) (.N (.N (.L 0x140a1902e31d0c) (.L 0x231e22b5c6)) (.L 0x1c2d6186482561))))) (.N (.N (.N (.N (.N (.L 0x1808304434a984) (.L 0x140c1902e31d0b)) (.N (.L 0x1008089c9510c7) (.L 0x10af2a54b60c81))) (.N (.N (.L 0x182a392064b1a1) (.L 0x20c4d7b8c5)) (.L 0x1048338e95b064))) (.N (.N (.N (.L 0x8253e0670088) (.L 0x1c28398704ada1)) (.L 0x100a0218d70cc9)) (.N (.N (.L 0x140a1902e3a56d) (.L 0x916c1b4c8)) (.L 0x1c0d4a02f218e3)))) (.N (.N (.N (.N (.L 0x1008089c3518e4) (.L 0x1c0d6202f1a54b)) (.N (.L 0x1139f0218a8) (.L 0x3e97296839861))) (.N (.N (.L 0x1c0d51c647a12c) (.L 0x182c30da84a961)) (.L 0x21d0f3244d))) (.N (.N (.N (.L 0x21d0d788ca) (.L 0x1808304435b207)) (.L 0x1e0d498603a16c)) (.N (.N (.L 0x1e0a4a06179d8d) (.L 0x110d4b23cc7)) (.L 0x186d41dea5b061))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x110da4298e8) (.L 0x140c1902e4254b)) (.N (.L 0x1c0b4186481d2d) (.L 0x170cc742544))) (.N (.N (.L 0x14081902e3a54d) (.L 0x180d305e448e0b)) (.L 0x182d40dc63ad81))) (.N (.N (.N (.L 0x414ca74043) (.L 0x1e0d4a061718eb)) (.N (.L 0x1024a9c6010e8) (.L 0x90e3715e6))) (.N (.N (.L 0x23cc572850) (.L 0x180b505e43a123)) (.L 0x102d23cc74a961)))) (.N (.N (.N (.N (.L 0x1c0c4183019d2a) (.L 0x1790c752d83)) (.N (.L 0x18083044369207) (.L 0x100f0044e1a0a6))) (.N (.N (.L 0x1c0d50c2f3256c) (.L 0x1808300874a963)) (.L 0x184d419c95b064))) (.N (.N (.N (.L 0x18091802742d8d) (.L 0x906709b0010e8)) (.L 0x180a30c8f3a58d)) (.N (.N (.L 0x10e93c10a61861) (.L 0x90e2695c6)) (.L 0x1c2d4186482d81))))) (.N (.N (.N (.N (.N (.L 0x6671d2b63461) (.L 0x9103814cd)) (.N (.L 0x1c0a30c013a16d) (.L 0x180b50c8e3a12c))) (.N (.N (.L 0x1e0d51c617a16c) (.L 0x10ae298e860c81)) (.L 0x10080b8cc78da4))) (.N (.N (.N (.L 0x1e0d518618212c) (.L 0x1008238c95bd8d)) (.N (.L 0x100a0b9e3334e8) (.L 0x9c4573c66))) (.N (.N (.L 0x1c0c4186481d2a) (.L 0x1710e36990c)) (.L 0x182d392064ad81)))) (.N (.N (.N (.N (.L 0x1e0c5186181d2d) (.L 0x1e0b4986181d0a)) (.N (.L 0x1c083102263cf0) (.L 0x1c0b50c2e31d09))) (.N (.N (.L 0x14081902e31d4c) (.L 0x1790e32990b)) (.L 0x1c0d61c6f3212b))) (.N (.N (.N (.L 0xa53a12b60c81) (.L 0x100d191c63a54b)) (.L 0x1c0d4980122183)) (.N (.N (.L 0x18082044a63cc7) (.L 0x170ce42996c)) (.L 0x180d180285bcc9)))))) (.N (.N (.N (.N (.N (.N (.L 0x1e0a4986009d0d) (.L 0x803205c64254b)) (.N (.L 0x1c0c5202f198eb) (.L 0x1c0f4180122963))) (.N (.N (.L 0x1e0a49c617a18d) (.L 0x1007088684a984)) (.L 0x1e0d5986181d09))) (.N (.N (.N (.L 0x1e0a4986009d6c) (.L 0x10080b8865bd8d)) (.N (.L 0x20de274145) (.L 0x168cc9511ec))) (.N (.N (.L 0x180a300243b609) (.L 0x1e0c5a0e36992a)) (.L 0x182730c90431a1)))) (.N (.N (.N (.N (.L 0x186d51e084b0c3) (.L 0x10070bc664a96c)) (.N (.L 0x1e0d5206171d6c) (.L 0x1009191e63a16c))) (.N (.N (.L 0x182830c903a5a1) (.L 0x2369ca652d81)) (.L 0x21b08f815c8))) (.N (.N (.N (.L 0x14081902e31d6c) (.L 0x1c0d41c6e3296c)) (.L 0x1808304434aa07)) (.N (.N (.L 0x18093002442d8d) (.L 0x237190952d81)) (.L 0x323cc871d8d))))) (.N (.N (.N (.N (.N (.L 0x186a419c74b061) (.L 0x104d339095b064)) (.N (.L 0x1c0a4a064718ed) (.L 0x395ae30c4f))) (.N (.N (.L 0x440ce7a443) (.L 0x32350952d8e)) (.L 0xba062bda3))) (.N (.N (.N (.L 0xa54254b60c81) (.L 0x1c0b4186f3a54c)) (.L 0x21d0d708ca)) (.N (.N (.L 0x1c0a41c2f199a4) (.L 0x1791836990a)) (.L 0x1c0d6206481d2b)))) (.N (.N (.N (.N (.L 0x2206513cce) (.L 0x1006004e878d2d)) (.N (.L 0x1c0c4186479d4b) (.L 0x1c283988f4a961))) (.N (.N (.L 0x1006021821a550) (.L 0x8053008373c4d)) (.L 0x18082096c6bcc7))) (.N (.N (.N (.L 0x1e0c518618212b) (.L 0x22070139a6)) (.L 0x180d180285b8c9)) (.N (.N (.L 0x1e0c52061798e9) (.L 0x1807304434296f)) (.L 0x140c1902e31d0d))))))))
private def fTab_5 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1c0a498043a1a3) (.L 0x4284f1a5a6)) (.N (.L 0x3a1e64886a) (.L 0x21a16c238c7))) (.N (.N (.L 0x10ea43d2c69c61) (.L 0x170d4c0c30050a)) (.L 0x1c0d4980121d63))) (.N (.N (.N (.L 0xba062a9e3) (.L 0x17083c0c40898d)) (.N (.L 0x1006010e863c50) (.L 0x18eb521c961cc3))) (.N (.N (.L 0x1c0d4186481d2c) (.L 0x231cf115a6)) (.L 0x186d399e84b061)))) (.N (.N (.N (.N (.L 0x1c0d4182f19d24) (.L 0x104d338ea5b064)) (.N (.L 0x90e279606) (.L 0x178d64718ec))) (.N (.N (.L 0x180a1810c6bcc9) (.L 0x1fce6292839864)) (.L 0x416066b9e2))) (.N (.N (.N (.L 0x453214b63464) (.L 0x10ed43d2b61861)) (.L 0x10ea3bd0961861)) (.N (.N (.L 0x1c0d4a0301994c) (.L 0x110d0b611c7)) (.L 0x1c2b4186481d21))))) (.N (.N (.N (.N (.N (.L 0x1fad62d4830c81) (.L 0x180d585e33254c)) (.N (.L 0x1e0b5186181d0c) (.L 0x110d2a591c7))) (.N (.N (.L 0x14081902e31d2c) (.L 0x100e0886c214c7)) (.L 0x100d010e852d83))) (.N (.N (.N (.L 0x82514ce78090) (.L 0x1106135f0010e8)) (.N (.L 0x180a3002468e09) (.L 0x1e0b520c323cec))) (.N (.N (.L 0x182830c903a581) (.L 0x1c0e4180452d83)) (.L 0x186d621e952ce3)))) (.N (.N (.N (.N (.L 0x1c0d5182f21d23) (.L 0x1c0c4a02f198eb)) (.N (.L 0x90492be06) (.L 0x1808300243a563))) (.N (.N (.L 0x110c90394c8) (.L 0x100e0048b194c8)) (.L 0x824b5cf80088))) (.N (.N (.N (.L 0x1c08398221a964) (.L 0x170cc42a18d)) (.L 0x1006004874296c)) (.N (.N (.L 0x1c0a48c013a16c) (.L 0x180b305e33a12a)) (.L 0x1c0d5986481d2c)))))) (.N (.N (.N (.N (.N (.N (.L 0x531d0952d8d) (.L 0x1c0a418303ad8d)) (.N (.L 0x1806186074256d) (.L 0x9163714c8))) (.N (.N (.L 0x182a40de63a5a1) (.L 0x2531d0952d81)) (.L 0x1c0d498043a163))) (.N (.N (.N (.L 0x20e0f495ca) (.L 0x1710c32a18d)) (.N (.L 0x415e670c50) (.L 0x89e3415c6))) (.N (.N (.L 0x803205c642d8d) (.L 0x1710ca1bd6c)) (.L 0x1c0d48c013a16c)))) (.N (.N (.N (.N (.L 0x110a1b8c9005f0) (.L 0x182940c9052d81)) (.N (.L 0x1c0c418301a54d) (.L 0x1c0c5246479d0b))) (.N (.N (.L 0x1c2c4186481d21) (.L 0x20c4d438a6)) (.L 0x1c0b4a06481d8d))) (.N (.N (.N (.L 0x1a0a40c817192c) (.L 0x2535d0310e8)) (.L 0x10060218f1406a)) (.N (.N (.L 0x18083044353607) (.L 0x23718a742d81)) (.L 0x1c0d61c2f1990b))))) (.N (.N (.N (.N (.N (.L 0x1c08398221a98d) (.L 0x186941deb63461)) (.N (.L 0xa04e1a546) (.L 0x1fcf62d4941c64))) (.N (.N (.L 0x102a240c74ad81) (.L 0x182730c8d52dc1)) (.L 0x18072044c6bcc8))) (.N (.N (.N (.L 0x1c0d4a03019d44) (.L 0x18ed5260b620c1)) (.L 0x1c0d5202e198e9)) (.N (.N (.L 0x10e94414c69861) (.L 0x395cf32043)) (.L 0x1c0d4a0647994b)))) (.N (.N (.N (.N (.L 0x100601d0b10d2a) (.L 0x2037a5a00a1c6)) (.N (.L 0x1e0d52061718eb) (.L 0x9183714c8))) (.N (.N (.L 0x180d505e331d6c) (.L 0x2369d0952d81)) (.L 0x1a0d40c817194b))) (.N (.N (.N (.L 0x1c0a30c0143209) (.L 0x182d30c8f3a561)) (.L 0x1c0c4183019d2b)) (.N (.N (.L 0x42c4f1a546) (.L 0x395e64384d)) (.L 0x21a584718e8))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1fcc5a92839864) (.L 0xa53a12a60c81)) (.N (.L 0x1c0d4186481d4b) (.L 0x168ce42996c))) (.N (.N (.L 0x21d0e32450) (.L 0x100601d6f8086d)) (.L 0x182d40dc74ad81))) (.N (.N (.N (.L 0x803205c74ad8d) (.L 0x1c08310224ae07)) (.N (.L 0x20479d0113946) (.L 0x10af298eb60c81))) (.N (.N (.L 0x182940de65b1a1) (.L 0x1808300874ad83)) (.L 0x1809300243a963)))) (.N (.N (.N (.N (.L 0x18082044a6b8c7) (.L 0x18083844352da4)) (.N (.L 0x1c2a4a0ce3b1a3) (.L 0x102b23cc74a981))) (.N (.N (.L 0x9070494ca) (.L 0x104e298ea5b064)) (.L 0x180c3860342564))) (.N (.N (.N (.L 0x220a6539e2) (.L 0x415ed10dd0)) (.L 0x1e0c5186181d0d)) (.N (.N (.L 0x10060886a5b1a4) (.L 0x1006191c74254b)) (.L 0x1e0d4986009d4c))))) (.N (.N (.N (.N (.N (.L 0x2206e289f0) (.L 0x1c0d5a02f1a544)) (.N (.L 0x140d1902e3212a) (.L 0x1134e57188f))) (.N (.N (.L 0x1c08398434ada4) (.L 0x50d73ca600482)) (.L 0xba062b5e3))) (.N (.N (.N (.L 0x21d0373cca) (.L 0x1c0b4186479d2d)) (.L 0x1c0a30c016be09)) (.N (.N (.L 0x1e0d520617996c) (.L 0x110d0c234c7)) (.L 0x102d240c74a961)))) (.N (.N (.N (.N (.L 0xa54296c68c81) (.L 0x180c405e331d4b)) (.N (.L 0x1808306033a5a4) (.L 0x180b505c43a123))) (.N (.N (.L 0x10ea4412b61861) (.L 0x100e0044f1a0a6)) (.L 0x416066b843))) (.N (.N (.N (.L 0x1a0a40c8171d6c) (.L 0x182d30c8f42561)) (.L 0x10080898d710c7)) (.N (.N (.L 0x104d3b9095b064) (.L 0x1808300874a96c)) (.L 0x17190d79183)))))) (.N (.N (.N (.N (.N (.N (.L 0x186a419c74b461) (.L 0x1c0d41c2f1992b)) (.N (.L 0x140d1902e31d0c) (.L 0x1faf5a92730c81))) (.N (.N (.L 0x90e81c12a) (.L 0x110d64694c7)) (.L 0x1a0d40c81718e9))) (.N (.N (.N (.L 0x180830443531a4) (.L 0x3097c1a600488)) (.N (.L 0x80250087440ce) (.L 0x180c405a331d4b))) (.N (.N (.L 0x1c0d4183019d2c) (.L 0x1008010e952d83)) (.L 0x1e0d61c6179909)))) (.N (.N (.N (.N (.L 0x100610d4c6bce8) (.L 0x18094060331d4b)) (.N (.L 0x100810d2a6b8c7) (.L 0x178ce42992a))) (.N (.N (.L 0x1e0d5206179d2b) (.L 0x180b30da74254e)) (.L 0x21d0a13d26))) (.N (.N (.N (.L 0x904e7c145) (.L 0x1c2d418904ad81)) (.L 0x1e0c5186179d2d)) (.N (.N (.L 0x186a419e74b061) (.L 0x100b191c63a12a)) (.L 0x1e0d598618254c))))) (.N (.N (.N (.N (.N (.L 0x1006004886bd2a) (.L 0x1c0d4980121d0c)) (.N (.L 0x182830de74b1a1) (.L 0x180c305a33a54b))) (.N (.N (.L 0x1e0d51c6181909) (.L 0x90e32b4ce)) (.L 0x1808304435b1a4))) (.N (.N (.N (.L 0x2218273cd0) (.L 0x1024b5c6010e8)) (.L 0x182a30c8f42581)) (.N (.N (.L 0x80250088719f0) (.L 0x100e010e53204d)) (.L 0x1c0d60c2f3254b)))) (.N (.N (.N (.N (.L 0x182830c8f3a9a1) (.L 0x8867086968110)) (.N (.L 0x1c28398704a981) (.L 0x323d253216c))) (.N (.N (.L 0x140a1902e3212d) (.L 0x20dcf134c5)) (.L 0x2636043a1e6))) (.N (.N (.N (.L 0x180a180276bcc9) (.L 0x100610d4b6bce8)) (.L 0x1808305e33a564)) (.N (.N (.L 0xa53a12b68c81) (.L 0x8047844d718a7)) (.L 0x182d40c8f3a561))))))))
private def fTab_6 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x100601d0d10d2a) (.L 0x180d3002764069)) (.N (.L 0x140d1902e31d09) (.L 0x100f01ca670c4d))) (.N (.N (.L 0x10ea43d2b61c61) (.L 0x1c0d598647a12a)) (.L 0x1c0c4182f19d6d))) (.N (.N (.N (.L 0x90e22bcd0) (.L 0x180c406043a563)) (.N (.L 0x910b1c12a) (.L 0x6531d095b861))) (.N (.N (.L 0x2206f2b850) (.L 0x180b505e43a12c)) (.L 0x10070898d790c8)))) (.N (.N (.N (.N (.L 0xa53212b60c81) (.L 0x1e0c4a06179d6d)) (.N (.L 0x42dcf30d2a) (.L 0x180c305a33a144))) (.N (.N (.L 0x1c08398434ad8d) (.L 0x1004089ec2b4ee)) (.L 0x220627b4ce))) (.N (.N (.N (.L 0x1c0c4a03019d44) (.L 0x24b5cf310e8)) (.L 0x1c2c518903a5a1)) (.N (.N (.L 0x1c0d4a064818ec) (.L 0x110d64714c7)) (.L 0x190d30e090050b))))) (.N (.N (.N (.N (.N (.L 0x1c08398435b1a4) (.L 0x1c0d5a02f198e9)) (.N (.L 0x1c0c5202f1a56d) (.L 0x102415a6011d0))) (.N (.N (.L 0x1007089ea690c8) (.L 0x10ae29d4b60c81)) (.L 0x414cd7086f))) (.N (.N (.N (.L 0x18082044a6bcc7) (.L 0x1808304435b490)) (.N (.L 0x18ea41e0969861) (.L 0x1c0830c013a96f))) (.N (.N (.L 0x3240e952d8d) (.L 0x182838c8d5b1c1)) (.L 0x1e0d498600a14c)))) (.N (.N (.N (.N (.L 0x1c0a4980122183) (.L 0x1c0c4a0301996d)) (.N (.L 0x10080b8864bd4d) (.L 0x11390b218ef))) (.N (.N (.L 0x1808304434b607) (.L 0x90e22b4ce)) (.L 0x90e813da6))) (.N (.N (.N (.L 0x1c083984952d8d) (.L 0x1c0d6206e31d2b)) (.L 0x10060886952d84)) (.N (.N (.L 0x1c0930c013ad8d) (.L 0x230456b8cf)) (.L 0x1c2d5986482581)))))) (.N (.N (.N (.N (.N (.N (.L 0x90e85b1a3) (.L 0x3a1e64886d)) (.N (.L 0x106a4412b634c3) (.L 0x1c2b5188e3a581))) (.N (.N (.L 0x4531d0b63464) (.L 0x1006088684a964)) (.L 0x1c0d618647a14b))) (.N (.N (.N (.L 0x182a38de6425a1) (.L 0x1c0c40c2e31d4b)) (.N (.L 0x182a30c8f3a121) (.L 0x110c8e79ca6))) (.N (.N (.L 0x415d05086f) (.L 0x1c0c58c2e31d2a)) (.L 0x4160d1386f)))) (.N (.N (.N (.N (.L 0x23718e95b1a1) (.L 0x182930c903a1a1)) (.N (.L 0x1c083102f5320d) (.L 0x1c0c51c647a12b))) (.N (.N (.L 0x180a3002443609) (.L 0x182830da752d81)) (.L 0x1808304434ada4))) (.N (.N (.N (.L 0x425160673c04) (.L 0x18ed41e0959861)) (.L 0x1c0c5186479d09)) (.N (.N (.L 0x18083044954087) (.L 0x21ca64384d)) (.L 0x182d30c903a581))))) (.N (.N (.N (.N (.N (.L 0x1c0d418703a54c) (.L 0x1c0d6202f19d24)) (.N (.L 0x2037a5400a1c6) (.L 0x1faf62d2730c81))) (.N (.N (.L 0x186a39a084b461) (.L 0x23045699cf)) (.L 0x182d30de742581))) (.N (.N (.N (.L 0x1c0d51c301a12c) (.L 0x10060110b141af)) (.L 0x1c0d5206e31d2c)) (.N (.N (.L 0x1718e84ad8d) (.L 0x23698e84a961)) (.L 0x10483392a5b064)))) (.N (.N (.N (.N (.L 0x10060886952d8d) (.L 0x1008089c9690c7)) (.N (.L 0x1008238cb63d4d) (.L 0x21dc5321a2))) (.N (.N (.L 0x1c0d5202f198ec) (.L 0x1fae62d2730c81)) (.L 0x1a0d40c817192b))) (.N (.N (.N (.L 0x1139ea2a204) (.L 0x1c0d30c015bd30)) (.L 0x6671d2a5b061)) (.N (.N (.L 0x1c2a4a0cf3b1a3) (.L 0x18073044342564)) (.L 0x1c0b4183019d24))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1006010e81892a) (.L 0x1c2d5a0cf4a983)) (.N (.L 0x1c0b4186481d2a) (.L 0x100b0b86742544))) (.N (.N (.L 0x9102741e5) (.L 0x1e0d5986179d2c)) (.L 0x110d1b8c9005f0))) (.N (.N (.N (.L 0x1a0a40c8171d2c) (.L 0x1c28398705b1a1)) (.N (.L 0x180a300243ad8d) (.L 0x10af298e860c81))) (.N (.N (.L 0x453a14b63464) (.L 0x89c3335e5)) (.L 0x186d419e74b061)))) (.N (.N (.N (.N (.L 0x10281b8c74ad81) (.L 0x1e0d62061798eb)) (.N (.L 0x90e27c0a6) (.L 0x912a58de8))) (.N (.N (.L 0x453a12a5b064) (.L 0x8868695c6)) (.L 0x826be0670088))) (.N (.N (.N (.L 0x100a0048742d8d) (.L 0x1808306033a564)) (.L 0x1c0a30c013b209)) (.N (.N (.L 0x1c0a4980121d0c) (.L 0x2371ca652d81)) (.L 0x182830e074ada1))))) (.N (.N (.N (.N (.N (.L 0x1108238c7089f0) (.L 0x1c0d5a02f1a54c)) (.N (.L 0x1c0c5206479d2d) (.L 0x180a311c74258f))) (.N (.N (.L 0x180a1802742d8d) (.L 0x1fce62d4939864)) (.L 0x4026bc04440ce))) (.N (.N (.N (.L 0x803205c63ad8d) (.L 0x10080b9e432d8d)) (.N (.L 0x1006021e91406a) (.L 0x180a305c43a183))) (.N (.N (.L 0x1008089ea690c7) (.L 0x1790e36996c)) (.L 0x186d39a084b061)))) (.N (.N (.N (.N (.L 0x803205c63a58d) (.L 0x186b49e08534c3)) (.N (.L 0x1006010e87a450) (.L 0x1710c71bd4b))) (.N (.N (.L 0x1c0d51c6f3216c) (.L 0x608af199ae)) (.L 0x1a0d40c8171d4b))) (.N (.N (.N (.L 0x1c0d4a02f1a96c) (.L 0x100d0b8665bd0c)) (.L 0x4531d0952c64)) (.N (.N (.L 0x182a40de63a581) (.L 0x1135c72bcc4)) (.L 0x140c1902e31d2d)))))) (.N (.N (.N (.N (.N (.N (.L 0x110d44298e8) (.L 0x1c2d620ef4a963)) (.N (.L 0x1807304434a96d) (.L 0x100f0048b194c8))) (.N (.N (.L 0x1e0a49c617998d) (.L 0x110d09531c7)) (.L 0x21d0e3244d))) (.N (.N (.N (.L 0x10090050d78cca) (.L 0x180d405c43a563)) (.N (.L 0x82514ce8008f) (.L 0x102a191e84ad81))) (.N (.N (.L 0x1006004875b1a3) (.L 0x102c191a64a961)) (.L 0x1007089ec690c8)))) (.N (.N (.N (.N (.L 0x18082044a638c7) (.L 0x21dc67c1a2)) (.N (.L 0x1e0d5206171d2c) (.L 0x180c305a33a12b))) (.N (.N (.L 0x1c0a30c013ad8d) (.L 0x180c58c8d3a12a)) (.L 0x10483b92a5b064))) (.N (.N (.N (.L 0x1c0d51c2f19909) (.L 0x170d4c0c30050b)) (.L 0x1c2a498903b1a1)) (.N (.N (.L 0x180d511e63a56c) (.L 0x110d0c238c7)) (.L 0x14081902e3a54b))))) (.N (.N (.N (.N (.N (.L 0x1e0a4986009d8d) (.L 0x1e0c498618216d)) (.N (.L 0x23a062a84f) (.L 0x1135ec2b8c4))) (.N (.N (.L 0x180a386043212c) (.L 0x395e6189ae)) (.L 0x1e0d4986009d4b))) (.N (.N (.N (.L 0xa53a96c68c81) (.L 0x1c0b4182f19d4d)) (.L 0x10060886a63ce8)) (.N (.N (.L 0x90e814146) (.L 0x100b0b88742583)) (.L 0x1e0d620617992b)))) (.N (.N (.N (.N (.L 0x4531d4b63464) (.L 0x1c0d4a064718ec)) (.N (.L 0x1c28398704b1a1) (.L 0x1808300245b06f))) (.N (.N (.L 0x1c0d5202f19d2b) (.L 0x395ae79862)) (.L 0x180d4802442963))) (.N (.N (.N (.L 0x1809300243a18d) (.L 0x102694ce011f0)) (.L 0x10060110b63d2d)) (.N (.N (.L 0x1e0c520617992b) (.L 0x18073044342d8f)) (.L 0x104c3b90952c64))))))))
private def fTab_7 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x18073044352d8d) (.L 0x10081296d790c7)) (.N (.L 0x182830c903a961) (.L 0x6531d0a5bc61))) (.N (.N (.L 0x21d037192a) (.L 0x18ed5260b61861)) (.L 0x100d0050c70cc9))) (.N (.N (.N (.L 0x182830c8f531a1) (.L 0x1c2d418703a581)) (.N (.L 0x1c0c4186f3a54d) (.L 0x1e87296c39861))) (.N (.N (.L 0x21a544718e8) (.L 0x1c0830c014a96c)) (.L 0x1c0c398301a124)))) (.N (.N (.N (.N (.L 0x1c0d4186479d4c) (.L 0xb9e92c1a3)) (.N (.L 0x1c2a418703a581) (.L 0x100c0b46742564))) (.N (.N (.L 0xa531d0a60c81) (.L 0x1008004874a983)) (.L 0x18073044352d84))) (.N (.N (.N (.L 0x184a419c95b464) (.L 0x182d30c8f3a121)) (.L 0x395f032843)) (.N (.N (.L 0x1c0d4a02f198ec) (.L 0x102c191c74a961)) (.L 0x1c0d6206479d2b))))) (.N (.N (.N (.N (.N (.L 0x1fad62d4940c81) (.L 0x1809300243a983)) (.N (.L 0x1c0c5202f1a564) (.L 0x1c0b5246471d0c))) (.N (.N (.L 0x180a185e64256c) (.L 0x1fae5a92730c81)) (.L 0x1a0d40c81718ec))) (.N (.N (.N (.L 0x821a9e670110) (.L 0x1008238ca5bd8d)) (.N (.L 0xb9f01a4aa) (.L 0x168cc82396c))) (.N (.N (.L 0x1c0c4183019d24) (.L 0x90ec1b4c8)) (.L 0x1c0b398648218d)))) (.N (.N (.N (.N (.L 0x1e0d5186179d0c) (.L 0x1c0c4a06f3a96d)) (.N (.L 0x186a41e09634c1) (.L 0x91832bcc8))) (.N (.N (.L 0x10090048742d8d) (.L 0x180e3844352d84)) (.L 0x180d300243a183))) (.N (.N (.N (.L 0x1fad6292830c81) (.L 0x100d010e8638c9)) (.L 0x1c0d4980452d83)) (.N (.N (.L 0x1c0c4186481d4b) (.L 0x80530024135cf)) (.L 0x21d837192d)))))) (.N (.N (.N (.N (.N (.N (.L 0x4531d0a63464) (.L 0x1c0a4186481d2d)) (.N (.L 0x104d3390952c64) (.L 0x80e780221a0a6))) (.N (.N (.L 0x182a40de74b1a1) (.L 0x1807304434254c)) (.L 0x1c0d618647a12b))) (.N (.N (.N (.L 0x14081902e3a58d) (.L 0x182d30de74a981)) (.N (.L 0x8067008744142) (.L 0x102b191e84a981))) (.N (.N (.L 0x20df0495ca) (.L 0x100b0b88742543)) (.L 0x1e0d49c617996c)))) (.N (.N (.N (.N (.L 0x1c0a30c013a18d) (.L 0x1c0d41c647996c)) (.N (.L 0x180a180e86b8c9) (.L 0x90ec1bcc8))) (.N (.N (.L 0x1c083102253207) (.L 0x914b60da8)) (.L 0x1a0d40c817196c))) (.N (.N (.N (.L 0x1c0a498013a18d) (.L 0x89f01b4a6)) (.L 0x1c2b51864825a1)) (.N (.N (.L 0x182a312074b1a1) (.L 0x90e2694ce)) (.L 0x180d385e342564))))) (.N (.N (.N (.N (.N (.L 0x1006010e86092a) (.L 0x104d338e85b064)) (.N (.L 0x1006004e878d2a) (.L 0x178d04298eb))) (.N (.N (.L 0x10090bc863ad8d) (.L 0x182730c8d4a961)) (.L 0x89d01b5e5))) (.N (.N (.N (.L 0x14081902e4ad8d) (.L 0x1c083102f6360b)) (.L 0x1828311e74ada1)) (.N (.N (.L 0x182940e063b1a1) (.L 0x1711836994b)) (.L 0x1c0d61c3021923)))) (.N (.N (.N (.N (.L 0x21d03708ca) (.L 0x1008191c63a96c)) (.N (.L 0x1808305e33a964) (.L 0x10e83b94b61861))) (.N (.N (.L 0x1808304434b207) (.L 0x1036a0a6005cf)) (.L 0x21d0c788c9))) (.N (.N (.N (.L 0x1e0c518618216d) (.L 0x1c0d6202e19d24)) (.L 0x182d40c8e3a581)) (.N (.N (.L 0x140d1902e3a96c) (.L 0x100c0b8664254b)) (.L 0x100d0050b78cc9))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1fcd62d2839864) (.L 0x1c0d5a02f21943)) (.N (.L 0x1e0d520617a56c) (.L 0x182b50c8e3a581))) (.N (.N (.L 0x4531d2a63464) (.L 0x186d59de84a8c3)) (.L 0x100601d0b10d2d))) (.N (.N (.N (.L 0x18083044352d8d) (.L 0x18083044359207)) (.N (.L 0x180838443531a4) (.L 0x168ccb238ec))) (.N (.N (.L 0x803205c63a18d) (.L 0x91632bcc8)) (.L 0x182d38c8f42581)))) (.N (.N (.N (.N (.L 0x180820449538c7) (.L 0x1c08310225b207)) (.N (.L 0x10080b9e43352a) (.L 0x1710e32994b))) (.N (.N (.L 0x180a3002744069) (.L 0x182830da75b1c1)) (.L 0x1a0d40c81718eb))) (.N (.N (.N (.L 0x1c0a41c2f19924) (.L 0x1c0d41c647256c)) (.L 0x1791032994c)) (.N (.N (.L 0x1c0d4a06479d4c) (.L 0x82415ae3008f)) (.L 0x1c0d41c2f1996c))))) (.N (.N (.N (.N (.N (.L 0x1c08398221a54d) (.L 0x1e0d618618254b)) (.N (.L 0x140d1902e4256c) (.L 0x10af2992a58c81))) (.N (.N (.L 0x2021a5403a1e6) (.L 0x9ca64346e)) (.L 0x414cd74043))) (.N (.N (.N (.L 0x414ce80c4f) (.L 0x1808305e33920b)) (.L 0x180a3002460e09)) (.N (.N (.L 0x1006010e88244a) (.L 0x103698a8005cf)) (.L 0x10090bc863a96c)))) (.N (.N (.N (.N (.L 0x180a480243a1a3) (.L 0x607820c110d6d)) (.N (.L 0x1c08310224b207) (.L 0x1808385a332d84))) (.N (.N (.L 0x1c0a30c013a16c) (.L 0xbd056986e)) (.L 0x180c385e342564))) (.N (.N (.N (.L 0x18082044f534c7) (.L 0x10ed43d6c81861)) (.L 0x180d18027438c9)) (.N (.N (.L 0x182a40c8f4b1a1) (.L 0x18ea49de861861)) (.L 0x104c3b92a5b464)))))) (.N (.N (.N (.N (.N (.N (.L 0x91032992a) (.L 0x106d4412a5b0c3)) (.N (.L 0x1c0a498043a163) (.L 0x1faf6250730c81))) (.N (.N (.L 0x182730c9042541) (.L 0x18073044342544)) (.L 0x1008089c3698e4))) (.N (.N (.N (.L 0x184a419c74b464) (.L 0x1c08310225bcf0)) (.N (.L 0x395f033862) (.L 0x10e83b92a59861))) (.N (.N (.L 0x140a1902e3212c) (.L 0x182838c8d52d81)) (.L 0x3b0434b5e6)))) (.N (.N (.N (.N (.L 0x1006089e3534e8) (.L 0x178d4429d0d)) (.N (.L 0x1008191c63a56c) (.L 0x1c0b40c2e31d4c))) (.N (.N (.L 0x803205c652d8d) (.L 0xb0a64346e)) (.L 0x80268087438cf))) (.N (.N (.N (.L 0x10060894c810e8) (.L 0x18ed4a20b61861)) (.L 0x1c0c5182f21d2d)) (.N (.N (.L 0x186a419e95b061) (.L 0x1791837190b)) (.L 0x1c0d6202f198eb))))) (.N (.N (.N (.N (.N (.L 0xa53214b60c81) (.L 0x1e0c4a0617996d)) (.N (.L 0x221d02a84f) (.L 0x102b238c74a981))) (.N (.N (.L 0x1c0a4a02f21983) (.L 0x1fae6292830c81)) (.L 0xba092b5e3))) (.N (.N (.N (.L 0x1c0d4182f19d4c) (.L 0x180d300243a96c)) (.L 0x88692be06)) (.N (.N (.L 0x21dc913d50) (.L 0x90e32b8c8)) (.L 0x20de2834ae)))) (.N (.N (.N (.N (.L 0x1138647c105) (.L 0x414cd7404f)) (.N (.L 0x414ca70870) (.L 0x395cf321a2))) (.N (.N (.L 0x1809180286bcca) (.L 0x18073044342984)) (.L 0x18ed59e0861861))) (.N (.N (.N (.L 0x186a399e963461) (.L 0x1808384434a96d)) (.L 0x1e0d498603a96c)) (.N (.N (.L 0x1e0c520617992d) (.L 0x18073044852de4)) (.L 0x140c1902e3296d))))))))
private def fTab_8 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x4531d0a5b064) (.L 0x1e0d4a061798ec)) (.N (.L 0x1c0a48c0142d8d) (.L 0x1c2a398647a181))) (.N (.N (.L 0x21c6f2b850) (.L 0x180d305e442543)) (.L 0x178da42990c))) (.N (.N (.N (.L 0x42515e674004) (.L 0x446740434b408)) (.N (.L 0x180a300245b209) (.L 0x180c385a33214b))) (.N (.N (.L 0x140a1902e3a12d) (.L 0x10060b88742543)) (.L 0x1e0d598618214c)))) (.N (.N (.N (.N (.L 0xa531d0c68c81) (.L 0x1c2c4a0cf3ada3)) (.N (.L 0x1c0a4a06471d8d) (.L 0x904d7b8c5))) (.N (.N (.L 0x1c0d51c3022123) (.L 0xc0d71022798a7)) (.L 0x910c1bcc9))) (.N (.N (.N (.L 0x2344e519f0) (.L 0x100d191c64a96c)) (.L 0x1c2c5186481da1)) (.N (.N (.L 0x18094060331d4c) (.L 0x182b38c8e42541)) (.L 0x180d300243ae09))))) (.N (.N (.N (.N (.N (.L 0x1fac5a92838c81) (.L 0x10ed4c14b61861)) (.N (.L 0x9103814ca) (.L 0x1faf6292838c81))) (.N (.N (.L 0x14081902e3a54c) (.L 0x1006191a84a96c)) (.L 0x220624b5c6))) (.N (.N (.N (.L 0x416091386f) (.L 0x1c08310226bcf0)) (.N (.L 0x1c0a30c0163609) (.L 0x677254b63c61))) (.N (.N (.L 0x1809180e86bcca) (.L 0x180e3044342d84)) (.L 0x1e0d61c617a12b)))) (.N (.N (.N (.N (.L 0x180a305e43a583) (.L 0x1c0c4a030198ed)) (.N (.L 0x10060048863d2a) (.L 0x1808300244ad83))) (.N (.N (.L 0x22070288ce) (.L 0x180c30da74296e)) (.L 0x220a66b9e2))) (.N (.N (.N (.L 0x182a30c90425a1) (.L 0x1c0d30c0163d30)) (.L 0x186c51de84acc3)) (.N (.N (.L 0x140d1902e31d6c) (.L 0x180b305e43a183)) (.L 0x1c0d6206f31d4b)))))) (.N (.N (.N (.N (.N (.N (.L 0x91632992a) (.L 0x1e0d5a061798ec)) (.N (.L 0x1c0a41c2f1992c) (.L 0x1ceb520ee49861))) (.N (.N (.L 0x20e027a8ae) (.L 0x1c0830c074a96c)) (.L 0x182d40dc63a561))) (.N (.N (.N (.L 0x1807304434b1a4) (.L 0x1c0b418301a58d)) (.N (.L 0x10060892a790e8) (.L 0x11eb4bd4c39861))) (.N (.N (.L 0x1009004886bcca) (.L 0x238c5409af)) (.L 0x10060048742963)))) (.N (.N (.N (.N (.L 0x100a004e870cc9) (.L 0x1718e84a96c)) (.N (.L 0x1c2839870531a1) (.L 0x1c0b30c2e4254c))) (.N (.N (.L 0x190a30e090050c) (.L 0x1fce62d4941c64)) (.L 0x1c0c4182f1ada4))) (.N (.N (.N (.L 0x82540ce78088) (.L 0x1c0d41c647192b)) (.L 0x1c0c5186479d2d)) (.N (.N (.L 0x18082092a6bcc7) (.L 0x23d022b5c6)) (.L 0x1006021821a5b0))))) (.N (.N (.N (.N (.N (.L 0x1c0a4980121d83) (.L 0x803205c64256d)) (.N (.L 0x2021a5403a1c6) (.L 0x10eb3b90951861))) (.N (.N (.L 0x440ce7a843) (.L 0x236a12a5b1c1)) (.L 0x1a0d40c8171d2b))) (.N (.N (.N (.L 0x21d0e8284f) (.L 0x1c0b4182f19d8d)) (.L 0x18082094c6b8c7)) (.N (.N (.L 0x1790c74ad83) (.L 0x102414cd011cf)) (.L 0x1c0d4a0647996c)))) (.N (.N (.N (.N (.L 0xa53a14c68c81) (.L 0x803205c74256c)) (.N (.L 0x1106129f0010e8) (.L 0x21c6e13506))) (.N (.N (.L 0x1e0c518618256d) (.L 0x10ae29d2a60c81)) (.L 0x182d30c9042581))) (.N (.N (.N (.L 0x173da32910a) (.L 0x10ed3be0859861)) (.L 0x180d300243ad83)) (.N (.N (.L 0x182a40c8f3a5a1) (.L 0x904d73cc5)) (.L 0x140c1902e3a54d))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1c08398221a544) (.L 0x1c0b40c2f3254c)) (.N (.L 0xa53a54b60c81) (.L 0x180c585c331d0a))) (.N (.N (.L 0x180a180286bcc9) (.L 0x1c0d30c015be09)) (.L 0x100d004e870cc9))) (.N (.N (.N (.L 0x240c57284f) (.L 0x221c5689f0)) (.N (.L 0x180a385c33258d) (.L 0x18073086852d84))) (.N (.N (.L 0x140a1902e31d2d) (.L 0x1c0b50c2f3a12c)) (.L 0x21d037192d)))) (.N (.N (.N (.N (.L 0x1c0d4186f3a54c) (.L 0x1c2c4186481d61)) (.N (.L 0x21cb03284f) (.L 0x168ce852dec))) (.N (.N (.L 0x1e0d52061798e9) (.L 0x102c191a74a961)) (.L 0x4026bc043a1c6))) (.N (.N (.N (.L 0x21d0b13d26) (.L 0x21d0c13a06)) (.L 0x1c0c5183021d2d)) (.N (.N (.L 0x1c0d4a02f1996c) (.L 0x1006191c74a96c)) (.L 0x1c2d4186481d21))))) (.N (.N (.N (.N (.N (.L 0x3a1c64886a) (.L 0x1c0d4980442983)) (.N (.L 0x1c0c5206479d2b) (.L 0x10060886a591c7))) (.N (.N (.L 0x182730c90425a1) (.L 0x1fce5a92839864)) (.L 0x10060050c78d2d))) (.N (.N (.N (.L 0x180a3002442d83) (.L 0x1c0b4186479d2c)) (.N (.L 0x1c0a41c2e1996c) (.L 0x168cca23d6c))) (.N (.N (.L 0x140a1902e31d2c) (.L 0x3234c84a96c)) (.L 0x440ce7b443)))) (.N (.N (.N (.N (.L 0x1e0c5186181d09) (.L 0x1c0c4a02f19da4)) (.N (.L 0x1c2c418703a5a1) (.L 0x182b519c742583))) (.N (.N (.L 0x803205c63a54c) (.L 0x3234e84a96e)) (.L 0x18072096c6bcc8))) (.N (.N (.N (.L 0x1c0d4a06f31d4c) (.L 0x170cc74a964)) (.L 0x10060048752d83)) (.N (.N (.L 0x104d3390953064) (.L 0x10060b86742544)) (.L 0x10080896d790c7)))))) (.N (.N (.N (.N (.N (.N (.L 0x180a180286b8c9) (.L 0x100812d8d790c7)) (.N (.L 0x1c0a498013a16c) (.L 0x9c4570ccf))) (.N (.N (.L 0x1c0a48c013a18d) (.L 0x90eb60da8)) (.L 0x186d61de84acc3))) (.N (.N (.N (.L 0xa54a96c68c81) (.L 0x1008191c63a54b)) (.N (.L 0x1808306033a584) (.L 0x9d8d78cc8))) (.N (.N (.L 0x180a3002463609) (.L 0x1c0c5a0646992a)) (.L 0x10071258d790c8)))) (.N (.N (.N (.N (.L 0x180a300243a183) (.L 0x220a66be02)) (.N (.L 0x10081254d710c7) (.L 0x912a1bcc8))) (.N (.N (.L 0x182830e074a981) (.L 0x1e0c5a8c369d09)) (.L 0x1c0b4a03019d84))) (.N (.N (.N (.L 0x1c0d51c2f1a12c) (.L 0x1808385c33254b)) (.L 0x1c0a30c2f4360c)) (.N (.N (.L 0x1c0d5202f1a56c) (.L 0x23238c84a961)) (.L 0x106d3c10952cc3))))) (.N (.N (.N (.N (.N (.L 0x1e0a4986009d0c) (.L 0x10ed4bd4b62061)) (.N (.L 0x1c0a4a02e219a3) (.L 0x1135e72b8c4))) (.N (.N (.L 0x80218105339f0) (.L 0x1fae6292730c81)) (.L 0x1a0d40c817256c))) (.N (.N (.N (.L 0x1c0d4182f1a984) (.L 0x1006010e85bc50)) (.L 0x100a191c63a56c)) (.N (.N (.L 0x182940e063a9a1) (.L 0x180b305c43a183)) (.L 0x180d185f03b109)))) (.N (.N (.N (.N (.L 0x910d1bd2a) (.L 0x1c0d4a0647196c)) (.N (.L 0x1c0c4186479d2a) (.L 0x10e83b96c79861))) (.N (.N (.L 0x100601d104886a) (.L 0x20dcf120a6)) (.L 0x100d0216c78cc9))) (.N (.N (.N (.L 0xa54256c68c81) (.L 0x180d3002442c70)) (.L 0x10080bd6d710cc)) (.N (.N (.L 0x104d338e852c64) (.L 0x21de5409ae)) (.L 0x182d40de63a561))))))))
private def fTab_9 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1006010e86892a) (.L 0x1e0d620c381d2b)) (.N (.L 0x91032c0ca) (.L 0x180c585c331d2a))) (.N (.N (.L 0x1c0d398301a124) (.L 0x10060216f1406d)) (.L 0x1c0c4186f3a56d))) (.N (.N (.N (.L 0x20e02514ce) (.L 0xb8c54b603)) (.N (.L 0x180830c903a58d) (.L 0x182b50c8e42581))) (.N (.N (.L 0x186941dea5b061) (.L 0xb1cf2b4c3)) (.L 0x10070892d790c8)))) (.N (.N (.N (.N (.L 0x1fad5a92838c81) (.L 0x140d1902e31d2b)) (.N (.L 0xb8c54aa03) (.L 0x178d64718ea))) (.N (.N (.L 0x803205c63a98d) (.L 0x1c0e398221a54b)) (.L 0x184d41dca5b064))) (.N (.N (.N (.L 0x178d642990d) (.L 0x10060892d790e8)) (.L 0x1c0d5202e19d2c)) (.N (.N (.L 0x10090050d80cca) (.L 0x182c58c8e3a541)) (.L 0x1c0d498013a16c))))) (.N (.N (.N (.N (.N (.L 0x1fad62d4730c81) (.L 0x1c0d5a02f198ec)) (.N (.L 0xa53212b68c81) (.L 0x4053200120dd0))) (.N (.N (.L 0x1e0d51c6179909) (.L 0x182730c8d5b1c1)) (.L 0x910c1bd2d))) (.N (.N (.N (.L 0x220627a8ce) (.L 0x1006010e85c04f)) (.N (.L 0x252dd0310e8) (.L 0x10060886a5b1e7))) (.N (.N (.L 0x182830c903a541) (.L 0x395e810dae)) (.L 0x180d3002442963)))) (.N (.N (.N (.N (.L 0x1791032994d) (.L 0x140d1902e3a12b)) (.N (.L 0x182830c8f82981) (.L 0x1e2a4a0c379d61))) (.N (.N (.L 0x178cc95b1a4) (.L 0x182c30da742dc1)) (.L 0x1024b5e6010e8))) (.N (.N (.N (.L 0x1fcd6292839864) (.L 0x180c405c332564)) (.L 0x1c0d498043a183)) (.N (.N (.L 0x1c0c418301a5a4) (.L 0x40533c01209ae)) (.L 0x1c0d498043a983)))))) (.N (.N (.N (.N (.N (.N (.L 0x90e81b8c9) (.L 0x180d300243a983)) (.N (.L 0x182a30c903a121) (.L 0x102b191c74a981))) (.N (.N (.L 0x14081902e31d2d) (.L 0x1008004874a963)) (.L 0x1c0d4980122163))) (.N (.N (.N (.L 0x395d05086f) (.L 0x1c2d620ce4a963)) (.N (.L 0x904e83cc5) (.L 0x88682b9e6))) (.N (.N (.L 0x1e0a4a061798ed) (.L 0x1710c71bd6c)) (.L 0x1c0d6183021d23)))) (.N (.N (.N (.N (.L 0x20df0128a6) (.L 0x10090048752d83)) (.N (.L 0x182830e09531a1) (.L 0x1c2c524647a161))) (.N (.N (.L 0x1c0a4980121d8d) (.L 0x10ae298e858c81)) (.L 0x1c2b4a0703b1a1))) (.N (.N (.N (.L 0x100a0048743cc9) (.L 0x2535cf310e8)) (.L 0x180a3002442e09)) (.N (.N (.L 0x18083044351207) (.L 0x90eb60dc6)) (.L 0x1c0d6186481d2b))))) (.N (.N (.N (.N (.N (.L 0x1fcd5a92839864) (.L 0x18091802863ccd)) (.N (.L 0x1008191c63ad8d) (.L 0x1faf62d4940c81))) (.N (.N (.L 0x182a38c90325a1) (.L 0x10071b50952d8e)) (.L 0x100d0b8cc78d04))) (.N (.N (.N (.L 0x1c08398434a98d) (.L 0x180d3002453209)) (.L 0x1808304434a96c)) (.N (.N (.L 0x10e93c10c69861) (.L 0x1791836990b)) (.L 0x1c0d61c648212b)))) (.N (.N (.N (.N (.L 0x90e81bd2a) (.L 0x4284e1a5a6)) (.N (.L 0xa531d0b68c81) (.L 0x6531d0b63861))) (.N (.N (.L 0x1c0d5202f198e9) (.L 0x23234e84a961)) (.L 0xa53a12a58c81))) (.N (.N (.N (.L 0x18ec51e0869861) (.L 0x10ed3bd0959861)) (.L 0x182d411c74ad81)) (.N (.N (.L 0x1e0d520c381d2c) (.L 0x1808385c332d84)) (.L 0x1c0c4186481d6d))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1fac5a92730c81) (.L 0x140c1902e3256d)) (.N (.L 0x1c0b4186481d4d) (.L 0x10060b46742544))) (.N (.N (.L 0x186a41de963461) (.L 0x2636043a1c6)) (.L 0x1e0d6186181d0b))) (.N (.N (.N (.L 0x20c4f514ce) (.L 0x10060110c141af)) (.N (.L 0x100a191c64ad8d) (.L 0x1c0f398221a184))) (.N (.N (.L 0x104a338eb63464) (.L 0x1710c71bd0c)) (.L 0x1c0d498043a963)))) (.N (.N (.N (.N (.L 0x453a12b63464) (.L 0x140d1902e31d0b)) (.N (.L 0x1e0a4a061718ec) (.L 0x186b51de84b0c3))) (.N (.N (.L 0xa04e79470) (.L 0x10281b4ea5b1c1)) (.L 0x1c0d61c301a12b))) (.N (.N (.N (.L 0x1c0a41c647992d) (.L 0x904e83da5)) (.L 0x110610d2a021f0)) (.N (.N (.L 0x1e0c498618214d) (.L 0x10060886b611c7)) (.L 0x1e0d6206179d4b))))) (.N (.N (.N (.N (.N (.L 0x20dc27c0c5) (.L 0x1e0d498603a14c)) (.N (.L 0x180a405e331d2c) (.L 0x22dc22b5e6))) (.N (.N (.L 0x1c0c398648212d) (.L 0x9c45199af)) (.L 0x20e02694ce))) (.N (.N (.N (.L 0x904e798b0) (.L 0x18093002442983)) (.N (.L 0x1e0d518617a12c) (.L 0x1809305e43a983))) (.N (.N (.L 0x1c0d40c2f3256c) (.L 0x1790e36994b)) (.L 0x182d38c9032581)))) (.N (.N (.N (.N (.L 0x1a0a40c817192d) (.L 0x1c0d4980121d0b)) (.N (.L 0x220a6489f0) (.L 0x1c0b50c2e3a12c))) (.N (.N (.L 0x323cc871d4d) (.L 0x10ae29d2a58c81)) (.L 0x904e7c1a5))) (.N (.N (.N (.L 0x24b6043a1e6) (.L 0x180d405c33a564)) (.L 0x910c1b8c9)) (.N (.N (.L 0x17190a78da4) (.L 0x1253214b191e1)) (.L 0x186d419e952c61)))))) (.N (.N (.N (.N (.N (.N (.L 0x10080892a710c7) (.L 0x803205c84a96d)) (.N (.L 0x18083844352d8d) (.L 0x1faf5250730c81))) (.N (.N (.L 0x180730e0952d8d) (.L 0x1006004874a983)) (.L 0x1c0930c014296c))) (.N (.N (.N (.L 0x182940de63b1a1) (.L 0x1eb7b1b041881)) (.N (.L 0x1c0a41c647258d) (.L 0x21a16c234c7))) (.N (.N (.L 0x21a9a4718e8) (.L 0x4066b8043b048)) (.L 0x14081902e3296d)))) (.N (.N (.N (.N (.L 0x100a0050c70cc9) (.L 0x221c913db0)) (.N (.L 0x435e34a9c6) (.L 0x178d04298ea))) (.N (.N (.L 0x1e0a4986009d6d) (.L 0x916c1b50e)) (.L 0x180d4802442d83))) (.N (.N (.N (.L 0x1c0d51c2f1990c) (.L 0x1c0d30c2f42e0c)) (.L 0x18ea49e0861861)) (.N (.N (.L 0x180a1802863cc9) (.L 0x916c1b8c8)) (.L 0x1e0d5986181d0a))))) (.N (.N (.N (.N (.N (.L 0xa53296c68c81) (.L 0x1c0d498043a16c)) (.N (.L 0x806701104886a) (.L 0x180c305a33a14b))) (.N (.N (.L 0x1e0a4a0617998d) (.L 0x10ae2a14b60c81)) (.L 0x182940de63ad81))) (.N (.N (.N (.L 0x220a64c04f) (.L 0x180d385c33256c)) (.L 0x1c0d5206e31d6c)) (.N (.N (.L 0x10070bc664ad8d) (.L 0x168d04298ec)) (.L 0x1e0d62061798e9)))) (.N (.N (.N (.N (.L 0x184a419cb63464) (.L 0x609d01a5a6)) (.N (.L 0x1c0c4182f19d4d) (.L 0x1e2c5a0c323d41))) (.N (.N (.L 0x1006004885b1a3) (.L 0x239e62a04d)) (.L 0x1806180274296c))) (.N (.N (.N (.L 0x10070894d790c8) (.L 0x100d01d0c70cc9)) (.L 0x1e0d498600a14b)) (.N (.N (.L 0x1c2c520ef4ada3) (.L 0x1e0b41cc323d4c)) (.L 0x182d40c8f4ad81))))))))
private def fTab_10 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x10060048742d83) (.L 0x140c1902e31d6d)) (.N (.L 0x1fad6292838c81) (.L 0x90e26bca6))) (.N (.N (.L 0x106d4412a5b0e6) (.L 0x1c0d5986479d09)) (.L 0x1c0c4182f19d2b))) (.N (.N (.N (.L 0x182a38c90425a1) (.L 0x1c0d4a064718eb)) (.N (.L 0x180a300243a209) (.L 0x9d8d70cc8))) (.N (.N (.L 0x182940c8f331a1) (.L 0x1710e84a963)) (.L 0x1048338eb63464)))) (.N (.N (.N (.N (.L 0x1c08398434a984) (.L 0x1e0c4a061798ed)) (.N (.L 0x180a406043a583) (.L 0x100a191c63a12c))) (.N (.N (.L 0x221f02a44e) (.L 0x180c385e33254b)) (.L 0x100d004e878cc9))) (.N (.N (.N (.L 0x1c0c4a03019d4d) (.L 0x21d0c139a6)) (.L 0xb5c57c06a)) (.N (.N (.L 0x1c0a41c647996c) (.L 0x2323ce542541)) (.L 0x1c2d4186482581))))) (.N (.N (.N (.N (.N (.L 0x1808384435b1a4) (.L 0x104c3390952c64)) (.N (.L 0x1807304434ad8d) (.L 0x1fcf62d4941864))) (.N (.N (.L 0x1e0d51c617992c) (.L 0x1c0830c013a96c)) (.L 0x1c0d6206f3a54b))) (.N (.N (.N (.L 0x910e195ea) (.L 0x3a1c64c06d)) (.N (.L 0x10060344f1a550) (.L 0x2323ce532141))) (.N (.N (.L 0x1e0d4a06179d4c) (.L 0x180838c8d3296c)) (.L 0x1c0b398648214d)))) (.N (.N (.N (.N (.L 0x182a40dc63ad81) (.L 0x1c0c4a030198e4)) (.N (.L 0x182830c8f3a981) (.L 0x1c283986f4a961))) (.N (.N (.L 0x1c2a4186481d81) (.L 0x100e0886b214c7)) (.L 0x1c0d41c2f19924))) (.N (.N (.N (.L 0x184a41dc95b464) (.L 0x18082092c6b8c7)) (.L 0x90e852d83)) (.N (.N (.L 0x803205c63a12b) (.L 0x90e26b8af)) (.L 0x180d3008858e09)))))) (.N (.N (.N (.N (.N (.N (.L 0x4671d2b63464) (.L 0x1e0d5a061798ea)) (.N (.L 0x1006010e85892a) (.L 0x9143714c8))) (.N (.N (.L 0x182a38c8f42581) (.L 0x90e952d83)) (.L 0x1c0d6182f21d23))) (.N (.N (.N (.L 0x14081902e3ad8d) (.L 0x1c2d620ce3a563)) (.N (.L 0x1c0a41c647192d) (.L 0x19eb521e939861))) (.N (.N (.L 0x140a1902e3218d) (.L 0x1c0c58c2e31d0a)) (.L 0x182d40de63ad81)))) (.N (.N (.N (.N (.L 0x21d0e3244a) (.L 0x10e94416c69861)) (.N (.L 0x1006010e87c142) (.L 0x1c2c51c647a161))) (.N (.N (.L 0x1e0d5206179d2c) (.L 0x615a640dcf)) (.L 0x11081920d0b92b))) (.N (.N (.N (.L 0x40673c0444142) (.L 0x1c0d30c013a209)) (.L 0x1c0c5182f22123)) (.N (.N (.L 0x18083044964087) (.L 0x182b38c8e32541)) (.L 0x10ed3c12b61861))))) (.N (.N (.N (.N (.N (.L 0x1c08398221a58d) (.L 0x1c0d6202f19d4b)) (.N (.L 0x42c4e1a546) (.L 0x1faf62d0730c81))) (.N (.N (.L 0x182a38c905b1a1) (.L 0x886d7b8c5)) (.L 0x803205c74a96c))) (.N (.N (.N (.L 0x1c08398224a98d) (.L 0x414cd70870)) (.L 0x180a405c33a56c)) (.N (.N (.L 0x1c0941c6f32d8d) (.L 0x23234c742541)) (.L 0x1c0d61c302214b)))) (.N (.N (.N (.N (.L 0x100a0048870cc9) (.L 0x2021a5a03a1c6)) (.N (.L 0x1c0d5206471d2c) (.L 0x90e26b906))) (.N (.N (.L 0x1c0d5206f31d2c) (.L 0x1fae62d0730c81)) (.L 0x431c64bc6d))) (.N (.N (.N (.L 0x2536043a1e6) (.L 0x1c2d598903a581)) (.L 0x23238c74a961)) (.N (.N (.L 0x803205c64296c) (.L 0x1806180274a96c)) (.L 0x186d41de953061))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1006004874092a) (.L 0x140c1902e3214b)) (.N (.L 0x1c0b4183019d44) (.L 0x323ce84a96c))) (.N (.N (.L 0x14081902e3254d) (.L 0x18ed49e0859861)) (.L 0x20df0134a6))) (.N (.N (.N (.L 0x182830de74a981) (.L 0x10080b9e43312d)) (.N (.L 0x21d0b13946) (.L 0x1c0f398221a164))) (.N (.N (.L 0x104a3390963464) (.L 0x100f00482415a6)) (.L 0x803205c752d8d)))) (.N (.N (.N (.N (.L 0x4531d2a5b064) (.L 0x1c0c418703a56d)) (.N (.L 0x2021be00414ce) (.L 0x89c3415e6))) (.N (.N (.L 0x434434a9e6) (.L 0x1006191a74a96c)) (.L 0x21d0e8344f))) (.N (.N (.N (.L 0x20e027a4ae) (.L 0x182d30c8f3a581)) (.L 0x24a9c63c088)) (.N (.N (.L 0x10e93c10a69861) (.L 0x1e0c5a8c371d09)) (.L 0x10060050b80d2d))))) (.N (.N (.N (.N (.N (.L 0x2206513e06) (.L 0x1c0d5a02f19d24)) (.N (.L 0x186d51e084acc3) (.L 0x102a238e84b1e1))) (.N (.N (.L 0x1e0a498600a16d) (.L 0x1fae62d4938c81)) (.L 0x42695e674004))) (.N (.N (.N (.L 0x184a419c963464) (.L 0x1c2d620ce3a963)) (.N (.L 0x1006021af1406a) (.L 0x180c585a331d09))) (.N (.N (.L 0x10081298d790c7) (.L 0x395cf33462)) (.L 0x182d38c9032d81)))) (.N (.N (.N (.N (.L 0x910d70cc9) (.L 0xa53a14b68c81)) (.N (.L 0x2191f0394c8) (.L 0x1710c742583))) (.N (.N (.L 0x18072092a6bcc8) (.L 0x395af30dc2)) (.L 0x14081902e31d4b))) (.N (.N (.N (.L 0x184a41dc95b064) (.L 0x25b5c63bc88)) (.L 0x10080886952d84)) (.N (.N (.L 0x91a32992a) (.L 0x22de22b5c6)) (.L 0x10080898d790c7)))))) (.N (.N (.N (.N (.N (.N (.L 0x180a18027438c9) (.L 0x140c1902e3212b)) (.N (.L 0x1c08398221a96d) (.L 0x10af29d0b60c81))) (.N (.N (.L 0x1e0a49c617990d) (.L 0x3239853212a)) (.L 0x910c70cc9))) (.N (.N (.N (.L 0x90e813d26) (.L 0x10080b8864bd8d)) (.N (.L 0x415ea10dd0) (.L 0x11ea43d2c39861))) (.N (.N (.L 0x1790c75b1a3) (.L 0x182c58c8d32541)) (.L 0x1e0d61c617992b)))) (.N (.N (.N (.N (.L 0x100a0bd0c70ccd) (.L 0x42694ce7c004)) (.N (.L 0x1e0d52061718e9) (.L 0x180c305a33a12a))) (.N (.N (.L 0x803205c74a98d) (.L 0x10060886b611a7)) (.L 0x1c0941c2f1ad8d))) (.N (.N (.N (.L 0x1c08398434a96c) (.L 0x180d3002442e09)) (.L 0x180a305e448e0c)) (.N (.N (.L 0x21da37192a) (.L 0x1135e4394ce)) (.L 0x1c0d498074296c))))) (.N (.N (.N (.N (.N (.L 0xa531d2a60c81) (.L 0x1e0c4986181d6d)) (.N (.L 0x416065384f) (.L 0x100c0b46742544))) (.N (.N (.L 0x1c0a4a064798ed) (.L 0x42415af33804)) (.L 0x18083086952d84))) (.N (.N (.N (.L 0xa53a12a68c81) (.L 0x1c0a418703ad8d)) (.L 0x100a0b86663d0d)) (.N (.N (.L 0x10281c0c74ad81) (.L 0x180a485e43a16c)) (.L 0x4531d095b464)))) (.N (.N (.N (.N (.L 0x1a0a40c8171d8d) (.L 0x1c0d4a02e21983)) (.N (.L 0x1808305e33920c) (.L 0x20dcf13505))) (.N (.N (.L 0x1c08398221a56d) (.L 0x1790e32996c)) (.L 0x173d832910d))) (.N (.N (.N (.L 0x1fad6292730c81) (.L 0x100602c4f1a5b0)) (.L 0x10080896d710c7)) (.N (.N (.L 0x1008089ea610c7) (.L 0x1e2b41cc323d41)) (.L 0x17190d78d84))))))))
private def fTab_11 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1006004e810d2a) (.L 0x140c1902e3a96d)) (.N (.L 0x1e0c5206179d2d) (.L 0x1808300243a56c))) (.N (.N (.L 0x1c0d398648214c) (.L 0x1c0d598647a14c)) (.L 0x18082044c6b8c7))) (.N (.N (.N (.L 0x182830c8f3a5a1) (.L 0x1c2c418703ada1)) (.N (.L 0x1c2d520ee4ad83) (.L 0x2615c6391ed))) (.N (.N (.L 0x1c0d4186481d2a) (.L 0x1c0c30c2e4254b)) (.L 0x10ed43d2b61c61)))) (.N (.N (.N (.N (.L 0x1c0d4186479d2a) (.L 0x20c50694ce)) (.N (.L 0x1c08310224aa07) (.L 0x178d647194c))) (.N (.N (.L 0x14081902e3254c) (.L 0x110d0b611a7)) (.L 0x1e0d618618214b))) (.N (.N (.N (.L 0x1c0941c6f52d8d) (.L 0x1c0d41c647192c)) (.L 0x10ea3bd0c69861)) (.N (.N (.L 0xa53256c68c81) (.L 0x2371ca642d81)) (.L 0x1e0d6206179d2b))))) (.N (.N (.N (.N (.N (.L 0x1fad62d4938c81) (.L 0x140c1902e3212a)) (.N (.L 0x1e0b518618258d) (.L 0x6531d2a5b861))) (.N (.N (.L 0x32410952d8d) (.L 0x1fae5250730c81)) (.L 0x100810d8d238c7))) (.N (.N (.N (.L 0x41606539e2) (.L 0x1c0d6206471d2b)) (.N (.L 0x89f01a8a6) (.L 0x168cc742544))) (.N (.N (.L 0x1e0d4a06179d4b) (.L 0x102c1b4c84a961)) (.L 0x1c0b398648212d)))) (.N (.N (.N (.N (.L 0x1c0d518647a12c) (.L 0x1c0c4a02f1996d)) (.N (.L 0x10e83be0a61881) (.L 0x91432bcc8))) (.N (.N (.L 0x182a30c903a5a1) (.L 0x100e00487194c8)) (.L 0x21d0a13da6))) (.N (.N (.N (.L 0x1fad6250730c81) (.L 0x180d605c33254b)) (.L 0x1c0d4980121d03)) (.N (.N (.L 0x1c0c4183019d44) (.L 0x224456b9e6)) (.L 0x18093008852d83)))))) (.N (.N (.N (.N (.N (.N (.L 0x9d0270d46) (.L 0x1c0a4183019da4)) (.N (.L 0x100a0216c78cc9) (.L 0x608ae199ed))) (.N (.N (.L 0x4160a1386f) (.L 0x236a4a63a181)) (.L 0x1c0d6186479d09))) (.N (.N (.N (.L 0xba062bd43) (.L 0x100810d2c6b8c7)) (.N (.L 0x90670950010e8) (.L 0x395c6409e3))) (.N (.N (.L 0x89cf1aa05) (.L 0x180a305e33a184)) (.L 0x1e0d49c617990c)))) (.N (.N (.N (.N (.L 0x20df013945) (.L 0x1c0d41c2f19984)) (.N (.L 0x1e0d52061718ec) (.L 0x180a38de64256c))) (.N (.N (.L 0x1c0d5206479d2c) (.L 0x182830c8d4a961)) (.L 0x60682082635e7))) (.N (.N (.N (.L 0x180a385e33212c) (.L 0x10060304f80d2d)) (.L 0x16083c0c110d4b)) (.N (.N (.L 0x1106240e80894c) (.L 0x1c0c41c6e3254b)) (.L 0x1c0d61c2f1992b))))) (.N (.N (.N (.N (.N (.L 0x182a40c8e3a5a1) (.L 0x182940c8f32d81)) (.N (.L 0x1c0a4a0647198d) (.L 0x80530024135ee))) (.N (.N (.L 0x414ca7c043) (.L 0x1fae6292838c81)) (.L 0x1807204496bcc8))) (.N (.N (.N (.L 0x1a0a40c81718ec) (.L 0x10060110b125f0)) (.L 0x100a010e86b8c9)) (.N (.N (.L 0x221c67c142) (.L 0x180b505c43a12c)) (.L 0x100708a0c690c8)))) (.N (.N (.N (.N (.L 0x100a010e85b1a3) (.L 0x1710c752d83)) (.N (.L 0x1e0d5206171d2b) (.L 0x904d721e5))) (.N (.N (.L 0x180a3002743209) (.L 0x1710e32990c)) (.L 0x1c0d4980442963))) (.N (.N (.N (.L 0x1c08398224ad8d) (.L 0x100601df04886d)) (.L 0x10080886c6b8c7)) (.N (.N (.L 0x182830c903a981) (.L 0x1808385c34a96c)) (.L 0x18082044b6bcc7))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1fad62d2730c81) (.L 0x140c1902e4296d)) (.N (.L 0x1c0c418303a54d) (.L 0x110d0a591c7))) (.N (.N (.L 0x1c0d4183019d4c) (.L 0x180d305e43a583)) (.L 0x100d00488638c9))) (.N (.N (.N (.L 0x18062044a6bce8) (.L 0x1c083102f5b60c)) (.N (.L 0x24a9cf310e8) (.L 0x168cc8238ec))) (.N (.N (.L 0x1e0d4986181d0c) (.L 0x1808300874a983)) (.L 0x20e027b4ae)))) (.N (.N (.N (.N (.L 0x1c0a49801231a3) (.L 0x18083086b69207)) (.N (.L 0x1e0a4a0617196c) (.L 0x1c0b40c2f3a54c))) (.N (.N (.L 0x1e2c520c3240e1) (.L 0x100e088684a96c)) (.L 0x140d1902e3a56c))) (.N (.N (.N (.L 0x180a405e34b1a4) (.L 0x5067404d010e8)) (.L 0x100a1b8cb63d0d)) (.N (.N (.L 0x186c49e0852cc3) (.L 0x3238e84a96c)) (.L 0x1c0d41c2f1992c))))) (.N (.N (.N (.N (.N (.L 0x182a411c74b1a1) (.L 0x1e0d6186181d0a)) (.N (.L 0x1808384434a96c) (.L 0x10af29d0a58c81))) (.N (.N (.L 0x1c0c398648214d) (.L 0x104e299095b064)) (.L 0x240c57344f))) (.N (.N (.N (.L 0x2191f0395c8) (.L 0x1c08310227acf0)) (.L 0x18ec5220969861)) (.N (.N (.L 0x1008089e3534c7) (.L 0x3234c74a96c)) (.L 0x414cd7c043)))) (.N (.N (.N (.N (.L 0x1a0a40c8172d8d) (.L 0x1908312070896d)) (.N (.L 0x2206e140ca) (.L 0x168cc429d0c))) (.N (.N (.L 0x14081902e3a56c) (.L 0x180e300243a54c)) (.L 0x1c0d61c2f1a12b))) (.N (.N (.N (.L 0x100a0218d78cc9) (.L 0x182d30c8f82161)) (.L 0x186d419c95b061)) (.N (.N (.L 0x803205c63a54b) (.L 0x323d053254b)) (.L 0x1c0930c013a96c)))))) (.N (.N (.N (.N (.N (.N (.L 0xa531d4c68c81) (.L 0x1006010e85092d)) (.N (.L 0x1c0a4980122163) (.L 0x1c0f4180121d83))) (.N (.N (.L 0x182730c90429a1) (.L 0x102c191a84a961)) (.L 0x184d41dc95b064))) (.N (.N (.N (.L 0xa54254c68c81) (.L 0x1e0d6206171d2b)) (.N (.L 0x180a406033a584) (.L 0x10af298e850c81))) (.N (.N (.L 0x1e0d4a0617994c) (.L 0x180720448634ce)) (.L 0x1e0d61c617994b)))) (.N (.N (.N (.N (.L 0xa53216c68c81) (.L 0x1c0c4a0301994b)) (.N (.L 0x1710c74ad83) (.L 0x180a485e33a164))) (.N (.N (.L 0x1c0a41c2f1992d) (.L 0x1006191a74254b)) (.L 0x100d004874296c))) (.N (.N (.N (.L 0x10ea3c10961861) (.L 0x180d305e448e0c)) (.L 0x100601d8f8086a)) (.N (.N (.L 0x140d1902e3214c) (.L 0x3238c74254b)) (.L 0x1c0d6206f31d2b))))) (.N (.N (.N (.N (.N (.L 0x1c0d418647a96c) (.L 0x18091810b63ccd)) (.N (.L 0x414ca7404f) (.L 0x110d0b238c7))) (.N (.N (.L 0x1c0d51c648192c) (.L 0x10ae29d0b60c81)) (.L 0x14081902e3a96c))) (.N (.N (.N (.L 0x1c2c4a0703a9a1) (.L 0x21d0a139a6)) (.L 0x9c457c066)) (.N (.N (.L 0x21dc67c142) (.L 0x182838c8e4a961)) (.L 0x430434b5e6)))) (.N (.N (.N (.N (.L 0x20c4f818ae) (.L 0x180c306043a563)) (.N (.L 0x17083c0c40894b) (.L 0x1e0c5a0c323cea))) (.N (.N (.L 0x803205c63a12d) (.L 0x1c0c58c2f3a12a)) (.L 0x1c2d5986481d21))) (.N (.N (.N (.L 0x10070892a790c8) (.L 0x1006089e35b4e8)) (.L 0xa531d0b60c81)) (.N (.N (.L 0x1c0930c013a16d) (.L 0x110d442bcc7)) (.L 0x1e0d4a06179d6c))))))))
private def fTab_12 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x90e32992a) (.L 0x1c2d4a0cf3a963)) (.N (.L 0x180c405e432da3) (.L 0x18073044a5b1e4))) (.N (.N (.L 0x10080886952d8d) (.L 0x1791032996d)) (.L 0x1c0c4186479d6d))) (.N (.N (.N (.L 0x1a0a40c8171d2d) (.L 0x421a5b033808)) (.N (.L 0x18eb5260c6a0c1) (.L 0x168cc84a964))) (.N (.N (.L 0x1869419e753461) (.L 0x180c305c43a963)) (.L 0x10060048852d83)))) (.N (.N (.N (.N (.L 0x186a419c95b061) (.L 0x91632992d)) (.N (.L 0x1e0d5206181d2c) (.L 0x178d047196c))) (.N (.N (.L 0x180a185f03b509) (.L 0x1807304434296c)) (.L 0x18082044c6bcc7))) (.N (.N (.N (.L 0x1a0a40c817198d) (.L 0x110d2d23ce8)) (.L 0x10ea3be0861861)) (.N (.N (.L 0x1c0d4a030198ea) (.L 0x110d09531e7)) (.L 0x180d3002744069))))) (.N (.N (.N (.N (.N (.L 0xa531d0968c81) (.L 0x1806186074254c)) (.N (.L 0x10ea3c12b69861) (.L 0x1c0f398221ad84))) (.N (.N (.L 0x14081902e3298d) (.L 0x80d70024388a6)) (.L 0x3a1c64886d))) (.N (.N (.N (.L 0x182940de7531a1) (.L 0x1c0d6202e21d23)) (.N (.L 0x1c0a30c013a209) (.L 0x9143794c8))) (.N (.N (.L 0x1e0d4a061798ea) (.L 0x182838c8d331c1)) (.L 0x182730c9042581)))) (.N (.N (.N (.N (.L 0x1c08398434ad84) (.L 0x1c0d41c2f19964)) (.N (.L 0x1c2d520ce4ad83) (.L 0x1710c74a983))) (.N (.N (.L 0x18083044363607) (.L 0x104e2990952c64)) (.L 0x104d3392a5b064))) (.N (.N (.N (.L 0x184a419c95b064) (.L 0x18082096c6b8c7)) (.L 0x186c51de84b4c3)) (.N (.N (.L 0x186a41de95b061) (.L 0x170d04298ec)) (.L 0x1808304434ae07)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c08398221b1a4) (.L 0x1807304434a984)) (.N (.L 0x1808304496c087) (.L 0x90e95b1e8))) (.N (.N (.L 0x1e0a498600ad8d) (.L 0x1808300243ad83)) (.L 0x100610d6c6bce8))) (.N (.N (.N (.L 0x18072044a6bcc8) (.L 0x1e0d620617192b)) (.N (.L 0x1c0a41c2e19924) (.L 0x168cc871d8f))) (.N (.N (.L 0x803205c742d8d) (.L 0x90e2795a6)) (.L 0x1c0d4980122d83)))) (.N (.N (.N (.N (.L 0x182a40c8e331a1) (.L 0x110d2d240e8)) (.N (.L 0x17083c0c40894c) (.L 0x1c2a49c647a161))) (.N (.N (.L 0x1c2a4186481d21) (.L 0x89e3434ae)) (.L 0x1e0d498603a14b))) (.N (.N (.N (.L 0x824a9cf80088) (.L 0x1c0d30c015b209)) (.L 0x180a305e442563)) (.N (.N (.L 0x180d405e331d6c) (.L 0x23cc5409ae)) (.L 0x178cc952d84))))) (.N (.N (.N (.N (.N (.L 0x1fad5a90730c81) (.L 0x180d40de63a54b)) (.N (.L 0x1e0a4a061718ed) (.L 0x1faf5a50730c81))) (.N (.N (.L 0x1007088695b1a4) (.L 0x90482b5ee)) (.L 0x906f494cd))) (.N (.N (.N (.L 0x180830869531a4) (.L 0x1c0b4182f19d2c)) (.L 0x1c0d5202e198ec)) (.N (.N (.L 0x1808384434a98d) (.L 0x100b191a63a12a)) (.L 0x1c0d4a064798ec)))) (.N (.N (.N (.N (.L 0x14081902e3258d) (.L 0x1c0940c2e31d6c)) (.N (.L 0x91027c0a6) (.L 0x6531d0963861))) (.N (.N (.L 0x186c51e084acc3) (.L 0x10ae298e950c81)) (.L 0x184d419c952c64))) (.N (.N (.N (.L 0x178cc74ad84) (.L 0x1c0d30c0143d30)) (.L 0x186d419c74b061)) (.N (.N (.L 0x140d1902e3296c) (.L 0x100a191e63a12c)) (.L 0x1c0b418301a584))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0xa53214c68c81) (.L 0x1008089eb690c7)) (.N (.L 0x180a300243ada3) (.L 0x170cc823d6c))) (.N (.N (.L 0x186a419e74b461) (.L 0x1c2d498903ad81)) (.L 0x23718e952d81))) (.N (.N (.N (.L 0xa1d02a9e3) (.L 0x1c2d4a0ce3ad83)) (.N (.L 0x1c0a41c2e1992d) (.L 0x1e0f4186009d6c))) (.N (.N (.L 0x221e572850) (.L 0x180c185c63a54b)) (.L 0x180d1802863cc9)))) (.N (.N (.N (.N (.L 0x1c0c4183019d2d) (.L 0x21b1a4718e8)) (.N (.L 0x1c2d418703a981) (.L 0x9163794c8))) (.N (.N (.L 0x1c2d520cf4ad83) (.L 0x91832b4c8)) (.L 0x21d0373ccd))) (.N (.N (.N (.L 0x24adf0310e8) (.L 0x80670087441a2)) (.L 0x180a3002443070)) (.N (.N (.L 0x1c0d4a02f19d44) (.L 0x914b60dc8)) (.L 0x180d3002443209))))) (.N (.N (.N (.N (.N (.L 0x91027c1c5) (.L 0x10ed3c10a59861)) (.N (.L 0x1e0d5186181d0b) (.L 0x186b51dc84b0c3))) (.N (.N (.L 0x1c0c398304254d) (.L 0x1c0e398221ad84)) (.L 0x91c37c1a5))) (.N (.N (.N (.L 0x100a004886bcc9) (.L 0x1c0d40c2e31d2b)) (.N (.L 0x180a3002443209) (.L 0x100b0b46742544))) (.N (.N (.L 0x1c0c4186481d2b) (.L 0x1790e36990c)) (.L 0x10070886952d84)))) (.N (.N (.N (.N (.L 0x1e0c518618212d) (.L 0x1e0b498618218d)) (.N (.L 0x1c2c418703a541) (.L 0x1c0b50c2e31d0c))) (.N (.N (.L 0x180a385e34256c) (.L 0x82415a67008f)) (.L 0x18072044f634c8))) (.N (.N (.N (.L 0xa53212a60c81) (.L 0x21d0c708cd)) (.L 0x1c0d4980442d83)) (.N (.N (.L 0x100a0050c78cc9) (.L 0x180c305c34254b)) (.L 0x21ad84718e8)))))) (.N (.N (.N (.N (.N (.N (.L 0x4531d0953464) (.L 0x803205c74296d)) (.N (.L 0xa531d0a58c81) (.L 0x110c8e3bca6))) (.N (.N (.L 0x1007089e9510c8) (.L 0x1c2b3986d42541)) (.L 0x1e0d5986181d2c))) (.N (.N (.N (.L 0x1c083984352d84) (.L 0x180d1810b638c9)) (.N (.L 0x415e653a02) (.L 0x19ea4a1eb39861))) (.N (.N (.L 0x1006010e86c04a) (.L 0x1007088684a964)) (.L 0x1c0d4980122963)))) (.N (.N (.N (.N (.L 0x100a004886b8c9) (.L 0x80268088719f0)) (.N (.L 0x1808384434a984) (.L 0x914c1bcc8))) (.N (.N (.L 0x182830c903a9a1) (.L 0x1c0c5a86469d09)) (.L 0x22182735f0))) (.N (.N (.N (.L 0x1a0a40c817196c) (.L 0x1c0d41c2e1992b)) (.L 0x1e0c518617a12d)) (.N (.N (.L 0x140d1902e3a14c) (.L 0x3238c84a96c)) (.L 0x10ed4412a59861))))) (.N (.N (.N (.N (.N (.L 0x10080894c710c7) (.L 0x18082044963cc7)) (.N (.L 0x182830c8f3a541) (.L 0x180b505e33a12c))) (.N (.N (.L 0x3a1cf82443) (.L 0x180c585e33a12a)) (.L 0x20e0f315cd))) (.N (.N (.N (.L 0x1a0a40c817256c) (.L 0x1c0a418703a56d)) (.L 0x2535e43a1c6)) (.N (.N (.L 0x1c0a41c647998d) (.L 0x1710e84a983)) (.L 0x803205c64a96c)))) (.N (.N (.N (.N (.L 0x220a65384f) (.L 0x182830de75b1a1)) (.N (.L 0x1c0c4186479d4d) (.L 0x21de5321a2))) (.N (.N (.L 0x1c2c51864825a1) (.L 0x180c585e43a12a)) (.L 0x18082044f634c7))) (.N (.N (.N (.L 0x1807304434a96c) (.L 0x24b5c63c088)) (.L 0x1e0d4986009d0b)) (.N (.N (.L 0x140d1902e3256c) (.L 0x110d642bcc7)) (.L 0x182d40de63a961))))))))
private def fTab_13 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1c08398221a9a4) (.L 0x182830c9052da1)) (.N (.L 0x1e0c5206179d6d) (.L 0x180c405c331d4b))) (.N (.N (.L 0x1c0d398301a144) (.L 0x1e0d520c48256c)) (.L 0x4531d2a5b464))) (.N (.N (.N (.L 0x4021bc082c0ce) (.L 0x1c08310224b607)) (.N (.L 0x1c0c4186f3a54b) (.L 0x102b191c84a981))) (.N (.N (.L 0x1c0d4183019d24) (.L 0x106c3b90952cc3)) (.L 0x1e0d498600a96c)))) (.N (.N (.N (.N (.L 0x178d442990d) (.L 0x89cf1b605)) (.N (.L 0x1c083102263607) (.L 0x178d647192a))) (.N (.N (.L 0x1e0d520617992c) (.L 0x1006004eb68d0e)) (.L 0x821b5e670110))) (.N (.N (.N (.L 0x1808385e33298d) (.L 0x1c0d41c2e19924)) (.L 0x182a30c8f3a581)) (.N (.N (.L 0x1808205f04b4ea) (.L 0x1e0c5a0c371d2a)) (.L 0x11061c12d0050b))))) (.N (.N (.N (.N (.N (.L 0x1fad62d4838c81) (.L 0x1c0d5a06f3254c)) (.N (.L 0x1e0b518618212d) (.L 0x182a48c8e3a181))) (.N (.N (.L 0x1e0d51c617996c) (.L 0x10ae2990b60c81)) (.L 0x220a66b84f))) (.N (.N (.N (.L 0x3ba064886a) (.L 0x1c0b4183019d2d)) (.N (.L 0x18ed5220961861) (.L 0x180c405a33a54b))) (.N (.N (.L 0x104a3b92b63464) (.L 0x90e2299ae)) (.L 0x1c0b398648212c)))) (.N (.N (.N (.N (.L 0x1c0d5182f22123) (.L 0x18082044f4b0c7)) (.N (.L 0x1ea7b1b041881) (.L 0x1c2a4186f3a561))) (.N (.N (.L 0x21d0313d46) (.L 0x2369d0952dc1)) (.L 0x40673c04441a2))) (.N (.N (.N (.L 0x1c08398434a964) (.L 0x1c0d6202e198e9)) (.L 0x1006004e810d2d)) (.N (.N (.L 0x186a41de95b461) (.L 0x22c456b9e6)) (.L 0x1809300244296c)))))) (.N (.N (.N (.N (.N (.N (.L 0x4531d095b064) (.L 0x1c0a4186481d2c)) (.N (.L 0x1c0a30c304256c) (.L 0x100608868591c7))) (.N (.N (.L 0x182a40de63b1a1) (.L 0x90e32b4c8)) (.L 0x1791032998d))) (.N (.N (.N (.L 0x1a0a40c817258d) (.L 0x430434b5c6)) (.N (.L 0x82516067008f) (.L 0x90e3794c8))) (.N (.N (.L 0x1c0940c2f31d8d) (.L 0x90482b5e6)) (.L 0x1e0d49c617a16c)))) (.N (.N (.N (.N (.L 0x415f033862) (.L 0x182940c9031d81)) (.N (.L 0x10081298d710c7) (.L 0x1c0a4986f3a16c))) (.N (.N (.L 0x11061c12a0050c) (.L 0x182830c8d52dc1)) (.L 0x21d0e7b450))) (.N (.N (.N (.L 0x18072094c6bcc8) (.L 0x180d3002460e09)) (.L 0x170a4c0c30050b)) (.N (.N (.L 0x1c0a498903a16c) (.L 0x1e0c5a0e37192a)) (.L 0x14081902e31d6d))))) (.N (.N (.N (.N (.N (.L 0x1c0a498043b1a3) (.L 0x18091802743ccd)) (.N (.L 0x4344e1a546) (.L 0x180c305a342964))) (.N (.N (.L 0x9d0280d46) (.L 0x10ae2990a58c81)) (.L 0x182d38de642581))) (.N (.N (.N (.L 0x1c0d4a03019d4c) (.L 0x910a1c12d)) (.L 0x170cc42a14d)) (.N (.N (.L 0x182930c903a141) (.L 0x1791836994b)) (.L 0x1c0d61c648192b)))) (.N (.N (.N (.N (.L 0x1c0d5206f3a56c) (.L 0x1808304434a964)) (.N (.L 0x1c0c4186479d2d) (.L 0x904d719e5))) (.N (.N (.L 0x1c0d5206f31d6c) (.L 0x3234e84a96c)) (.L 0x140d1902e3254b))) (.N (.N (.N (.L 0x182a30c90431a1) (.L 0x10ed3bd0b61861)) (.L 0x1c0d4980121d83)) (.N (.N (.L 0x4531d2b63464) (.L 0x1808300243a54b)) (.L 0x180c40de63a54b))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1c08398434a9a4) (.L 0xa53254b60c81)) (.N (.L 0x140d1902e3254c) (.L 0x180c305a34254b))) (.N (.N (.L 0x14081902e3a98d) (.L 0x1c0d5982f21d2c)) (.L 0x1e0d6186181d09))) (.N (.N (.N (.L 0x140a1902e31d8d) (.L 0x1c2b418703a581)) (.N (.L 0x110d2a23ce8) (.L 0x1faf62d4938c81))) (.N (.N (.L 0x1c0a498043a18d) (.L 0x1808300243a583)) (.L 0x100d004ec78cc9)))) (.N (.N (.N (.N (.L 0x100a0050d70cc9) (.L 0x1808304495b607)) (.N (.L 0x18083844352d84) (.L 0xb5cf1a0a6))) (.N (.N (.L 0x180a3002764069) (.L 0x182830c8d52d81)) (.L 0x1c0c4a03019da4))) (.N (.N (.N (.L 0x100a00487431a3) (.L 0x82694ce8008f)) (.L 0x453212a5b064)) (.N (.N (.L 0x1e0c498618296d) (.L 0x23238e84a961)) (.L 0x1e0d6206179d2a))))) (.N (.N (.N (.N (.N (.L 0x1808304434a98d) (.L 0x1c0d5a06479d2a)) (.N (.L 0x140d1902e4254c) (.L 0x10af29d0a60c81))) (.N (.N (.L 0x1c0c398301a144) (.L 0x40531c22191af)) (.L 0x182830c8f3a561))) (.N (.N (.N (.L 0x1008191ea5b8c7) (.L 0x1c0b4186479d4d)) (.L 0x180a305e448e0d)) (.N (.N (.L 0x18083044953207) (.L 0x23234c74a961)) (.L 0x910c1c0c9)))) (.N (.N (.N (.N (.L 0x453254b63464) (.L 0x1808304495c087)) (.N (.L 0x3a1c64c06a) (.L 0x1809305e342d84))) (.N (.N (.L 0x1c0d51c2f1a124) (.L 0x80530083789ae)) (.L 0x182d312084ad81))) (.N (.N (.N (.L 0x1e0a4986042d8d) (.L 0x182d30c8f42581)) (.L 0x180d18028638c9)) (.N (.N (.L 0x182a40de74ad81) (.L 0x170ce84a964)) (.L 0x140c1902e31d2b)))))) (.N (.N (.N (.N (.N (.N (.L 0xa531d0950c81) (.L 0x1c0d41c6f3296c)) (.N (.L 0x178da42a14c) (.L 0x1faf5a92830c81))) (.N (.N (.L 0x1c0930c0142d8d) (.L 0x9123714c8)) (.L 0x184d419c75b064))) (.N (.N (.N (.L 0x18082044953cc7) (.L 0x1c2b4186482581)) (.N (.L 0x1c0d5203019d2c) (.L 0x10080b4663a964))) (.N (.N (.L 0x803205c63a12c) (.L 0x9c43434ce)) (.L 0x1c2d61ccf42563)))) (.N (.N (.N (.N (.L 0xa531d0960c81) (.L 0x180d480243a96c)) (.N (.L 0x182a30de74ada1) (.L 0x178ce42994c))) (.N (.N (.L 0x1c0c4186481d2d) (.L 0x2369dc532d81)) (.L 0x1809180274296c))) (.N (.N (.N (.L 0x4160653843) (.L 0x1e0d618617a12b)) (.L 0x110d4b240e8)) (.N (.N (.L 0x140d1902e31d2a) (.L 0x23238c742541)) (.L 0x1c0d61c647a12b))))) (.N (.N (.N (.N (.N (.L 0x1e0a498600a16c) (.L 0x140d1902e3216c)) (.N (.L 0x180a306043a583) (.L 0x1807304434256c))) (.N (.N (.L 0x1c0d51c648212c) (.L 0xc0d7102279ca6)) (.L 0x184d419c74b064))) (.N (.N (.N (.L 0x1c2c4a06481da1) (.L 0x1c0d41c2e1992c)) (.L 0x182a30c8f425a1)) (.N (.N (.L 0x221c913e0a) (.L 0x1c283986e4a961)) (.L 0x1c2d620cf4a963)))) (.N (.N (.N (.N (.L 0x10060050d78d2a) (.L 0x806701104886d)) (.N (.L 0x1c0c4182f19d2d) (.L 0x1c0830c0152d8f))) (.N (.N (.L 0x10080892d790c7) (.L 0x1c0830c013a54b)) (.L 0x1139ed2a204))) (.N (.N (.N (.L 0x803205c63a54d) (.L 0x100d0b9e332d0c)) (.L 0x1c0c418647a96d)) (.N (.N (.L 0x180a300243b1a3) (.L 0x2615af31c8e)) (.L 0x803205c63a14b))))))))
private def fTab_14 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x180930024431a3) (.L 0x180d300243b209)) (.N (.L 0x140d1902e3212b) (.L 0x170cc823cec))) (.N (.N (.L 0x803205c952d8d) (.L 0x1c0d598647a12c)) (.L 0x1c0b4183019d2c))) (.N (.N (.N (.L 0x89d0199e5) (.L 0x429cf30d2d)) (.N (.L 0x436034a9c6) (.L 0x1006088684ad84))) (.N (.N (.L 0x182940c8f3a9a1) (.L 0x1790e32994b)) (.L 0x180d1802763cc9)))) (.N (.N (.N (.N (.L 0x1fad5250730c81) (.L 0x1e0c4a06179d4b)) (.N (.L 0x42dd030d2a) (.L 0x6671d0953061))) (.N (.N (.L 0xa531d2b60c81) (.L 0x1c0e398221a16c)) (.L 0x82694ce78090))) (.N (.N (.N (.L 0x21b48f815c8) (.L 0x180d3002442d83)) (.L 0x1c0a30c0163d30)) (.N (.N (.L 0x1c0a41c2f19984) (.L 0x9123794c8)) (.L 0x609834c00910b))))) (.N (.N (.N (.N (.N (.L 0x1fad62d2830c81) (.L 0x1c0d498013a14b)) (.N (.L 0x1c0c5202f19d2b) (.L 0x20dd0120a6))) (.N (.N (.L 0xa53a56c68c81) (.L 0x1c0e398221a184)) (.L 0x21d03708cd))) (.N (.N (.N (.L 0x100a0050d78cc9) (.L 0x2206e140cd)) (.N (.L 0x415e648a03) (.L 0x1e2b520c323ce1))) (.N (.N (.L 0x140a1902e3a56c) (.L 0x82414cd7008f)) (.L 0x1e0d61c617a12a)))) (.N (.N (.N (.N (.L 0x1c0a498043a183) (.L 0x1c0c4a06481d6d)) (.N (.L 0x89c333e05) (.L 0x1710c71bd0b))) (.N (.N (.L 0x1006021a21a550) (.L 0x1006004ec68d0e)) (.L 0x904e7b4b0))) (.N (.N (.N (.L 0x1fac5250730c81) (.L 0x18082044e634c7)) (.L 0x100601d0c10d2d)) (.N (.N (.L 0x140d1902e3a54b) (.L 0x20c4d73cc5)) (.L 0x1c0d6202f19d2b)))))) (.N (.N (.N (.N (.N (.N (.L 0x110d2a5b1a4) (.L 0x1e0d5a06179d4c)) (.N (.L 0x10ea4412c69861) (.L 0x110d24794c7))) (.N (.N (.L 0x10281bcc74ad81) (.L 0x1808300244a963)) (.L 0x1c08398434a96d))) (.N (.N (.N (.L 0x18072044953cc8) (.L 0x1c0d48c013a14b)) (.N (.L 0x20de2740c5) (.L 0x168cc823cec))) (.N (.N (.L 0x140a1902e4258d) (.L 0x1c0c58c2e3a12a)) (.L 0x182d40de74ad81)))) (.N (.N (.N (.N (.L 0x89f01a9c5) (.L 0x221c67c1a2)) (.N (.L 0x1c2a418703b1a1) (.L 0x1007088684ad84))) (.N (.N (.L 0x609828c00910c) (.L 0x1c0e398221a14b)) (.L 0x2216273cd0))) (.N (.N (.N (.L 0x21d0b13d46) (.L 0x10060304f1a5b0)) (.L 0x1c0c518647a12b)) (.N (.N (.L 0x16083c0c110d4c) (.L 0x1c2c5a06e32541)) (.L 0x1009004874296c))))) (.N (.N (.N (.N (.N (.L 0x1c0a4980121da3) (.L 0x10080892c790c7)) (.N (.L 0x1808304434ad84) (.L 0x1faf62d2830c81))) (.N (.N (.L 0x1c0a4a02f219a3) (.L 0x80d70024388af)) (.L 0x18062044c6bce8))) (.N (.N (.N (.L 0x180a3860342584) (.L 0x1c2d418704ad81)) (.L 0x18082044e534c7)) (.N (.N (.L 0x18093120742d8d) (.L 0x3234c74254b)) (.L 0x1e0d4a0617996c)))) (.N (.N (.N (.N (.L 0x220624a9c6) (.L 0x1e0d4a0617196c)) (.N (.L 0x178d442990c) (.L 0x1808300243a54c))) (.N (.N (.L 0xa53a16c68c81) (.L 0x1fae62d2830c81)) (.L 0x10090216c78ccd))) (.N (.N (.N (.L 0x10ea3c10969861) (.L 0x18ed59e0849861)) (.L 0x238c5689f0)) (.N (.N (.L 0x140d1902e31d4c) (.L 0x180c385c33254b)) (.L 0x1c0b4183019da4))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1fab5250730c81) (.L 0x1c0930c013a14c)) (.N (.L 0x1c0b4186481d2c) (.L 0x180a305e43a183))) (.N (.N (.L 0x4021c008299cf) (.L 0x453a12a5b464)) (.L 0x20df0139a5))) (.N (.N (.N (.L 0x182830de74a9a1) (.L 0x1808304435b607)) (.N (.L 0x221e5329c2) (.L 0x1e872d8f39861))) (.N (.N (.L 0x1808204496bcc7) (.L 0x1e2b41cc37a541)) (.L 0x221e5689d0)))) (.N (.N (.N (.N (.L 0x90e813946) (.L 0x1c0930c013a14b)) (.N (.L 0x221c5509f0) (.L 0x1c2b5246479d81))) (.N (.N (.L 0x1c08398704a96c) (.L 0xa4ad3206e)) (.L 0x1808308695b1a4))) (.N (.N (.N (.L 0x80250087438cf) (.L 0x20de2741a5)) (.L 0x10060304f1a550)) (.N (.N (.L 0x1c0a4980122d83) (.L 0x102b191c742541)) (.L 0x182830c903b1a1))))) (.N (.N (.N (.N (.N (.L 0x238c5509f0) (.L 0x1c0d5a02f19d2a)) (.N (.L 0x803205c64254c) (.L 0x2390f115a6))) (.N (.N (.L 0x1e0d51c617a12b) (.L 0x182730c8d431c1)) (.L 0x1a0d40c8171d2c))) (.N (.N (.N (.L 0x21c65709f0) (.L 0x1e0d6206171d2a)) (.N (.L 0x1c0a30c2f4320d) (.L 0x168cc923d6c))) (.N (.N (.L 0x1c0930c013a16c) (.L 0x1710e36996c)) (.L 0x1808384434ad84)))) (.N (.N (.N (.N (.L 0xa531d2c68c81) (.L 0x1c0c4a06479d6d)) (.N (.L 0x1c0d5202e21d23) (.L 0x1710c91bd4b))) (.N (.N (.L 0x10ea3c10c69861) (.L 0x10ae29d0a58c81)) (.L 0x184d41dc952c64))) (.N (.N (.N (.L 0x1c0d4a02f198ea) (.L 0x10060886b6bce8)) (.L 0x90e32992d)) (.N (.N (.L 0x140d1902e31d0a) (.L 0x229e22b5c6)) (.L 0x180d300243a963)))))) (.N (.N (.N (.N (.N (.N (.L 0xa53254c68c81) (.L 0x1808384434ad8d)) (.N (.L 0x1c0c5202f198ed) (.L 0x1c0f4180121d63))) (.N (.N (.L 0x1718e952d8d) (.L 0x23238e542541)) (.L 0x1a0d40c817192c))) (.N (.N (.N (.L 0xa1c64bc6a) (.L 0x182830c8f3ada1)) (.N (.L 0x21d0d13a0a) (.L 0x168cca23cec))) (.N (.N (.L 0x2206f1192a) (.L 0x1c0c41c6d3254b)) (.L 0x182d399e84a963)))) (.N (.N (.N (.N (.L 0x1c08398221a54c) (.L 0x21dc913db0)) (.N (.L 0x1e0d520617196c) (.L 0x23798e84ad81))) (.N (.N (.L 0x1e0d5206179d6c) (.L 0x1c0c5986d3a12a)) (.L 0x14081902e3256c))) (.N (.N (.N (.L 0x110d84298e8) (.L 0x10060218f1406d)) (.L 0x2053254009070)) (.N (.N (.L 0x104d338e853064) (.L 0x3238c74a96c)) (.L 0x180c385e33212b))))) (.N (.N (.N (.N (.N (.L 0x1c08398221a584) (.L 0x10090048863ccd)) (.N (.L 0x689d01a546) (.L 0x608ae199af))) (.N (.N (.L 0x1c0d51c302216c) (.L 0xa0d714c00904f)) (.L 0x10090050c78ccd))) (.N (.N (.N (.L 0x1807304434ad84) (.L 0x1006010e85be02)) (.L 0x10060886a6bce8)) (.N (.N (.L 0x415ca10df0) (.L 0x1007088684a96c)) (.L 0x14081902e3256d)))) (.N (.N (.N (.N (.L 0x100810d4d238c7) (.L 0x416066b84f)) (.N (.L 0x20531d0110c90) (.L 0x2323ce532161))) (.N (.N (.L 0x1c0a498043ada3) (.L 0xb9e82b4c3)) (.L 0x21d0c788cd))) (.N (.N (.N (.L 0x14081902e31d4d) (.L 0x110610d2d021f0)) (.L 0x1e0d4986009d6c)) (.N (.N (.L 0x140d1902e3214b) (.L 0x1c28398647a981)) (.L 0x182d40de74a961))))))))
private def fTab_15 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1e0a498600a18d) (.L 0x104c338e853464)) (.N (.L 0xa531d4b68c81) (.L 0x1ceb520ef49861))) (.N (.N (.L 0x102a23cc74ad81) (.L 0x1c0d30c2f4320b)) (.L 0x1808204496b8c7))) (.N (.N (.N (.L 0x20e02798ae) (.L 0x21cb03344f)) (.N (.L 0x1006010e863e02) (.L 0x1c0f398221a964))) (.N (.N (.L 0x104a338e863464) (.L 0x18073044342964)) (.L 0x1c0c398648216d)))) (.N (.N (.N (.N (.L 0x1c0d4182f1a54c) (.L 0x180d300245b209)) (.N (.L 0x1006010e86c04f) (.L 0x1710e32990b))) (.N (.N (.L 0x1c2d520cf3a583) (.L 0x1e0c5a0c369d2a)) (.L 0x1e0d618618212b))) (.N (.N (.N (.L 0x1c0941c2f1994d) (.L 0x415e66b850)) (.L 0x100601df04886a)) (.N (.N (.L 0x18082044f4b4c7) (.L 0x91832b8c8)) (.L 0x1c08310225b607))))) (.N (.N (.N (.N (.N (.L 0x1fcd62d4941864) (.L 0x1c0d4980122143)) (.N (.L 0x186b51e084b0c3) (.L 0x10060b46742564))) (.N (.N (.L 0x1e0d51c617a12c) (.L 0x1fae5a92830c81)) (.L 0x184d419ca5b064))) (.N (.N (.N (.L 0x1c0a30c0142d8d) (.L 0x180d180e8638c9)) (.N (.L 0x1c0a41c2e1992c) (.L 0x168cca2396c))) (.N (.N (.L 0x1c0c4186481d4d) (.L 0x23234c84a961)) (.L 0x2021a5a03a1e6)))) (.N (.N (.N (.N (.L 0x1e0d5186179d09) (.L 0x1c0c4a02f1994b)) (.N (.L 0x1c083102253cf0) (.L 0x1710ca1bd0b))) (.N (.N (.L 0x221a37192a) (.L 0x182c30c8d52dc1)) (.L 0x100d0048743cc9))) (.N (.N (.N (.L 0x435c64bc6a) (.L 0x1828311e74a981)) (.L 0x1006004874092d)) (.N (.N (.L 0x21a5a4718e8) (.L 0x100b0bc6742544)) (.L 0x180d611e63a54b)))))) (.N (.N (.N (.N (.N (.N (.L 0x453212b63464) (.L 0x1c0a4186481d6d)) (.N (.L 0x1c08398221a54b) (.L 0x80530083709af))) (.N (.N (.L 0x182a40de75b1a1) (.L 0x182c58c8d42541)) (.L 0x1e0d6186179d0b))) (.N (.N (.N (.L 0x20e0f315ca) (.L 0x42dc64bc6d)) (.N (.L 0x182a311e74b1a1) (.L 0x89cf1a0a6))) (.N (.N (.L 0x20c50514ce) (.L 0x90eb60da6)) (.L 0x3a84f1a5a6)))) (.N (.N (.N (.N (.L 0x1e0d5186181d0c) (.L 0x10281c0c74a961)) (.N (.L 0x1e0d520617192c) (.L 0x180c38de64254b))) (.N (.N (.L 0x182830e074b1a1) (.L 0x182b50c8d3a121)) (.L 0x1c0d61c301a124))) (.N (.N (.N (.L 0x180d385e33216c) (.L 0xb9f01a4ad)) (.L 0x1c0c518647a16d)) (.N (.N (.L 0x803205c74258d) (.L 0x102c1b8c84a961)) (.L 0x14081902e3296c))))) (.N (.N (.N (.N (.N (.L 0x10080bd4c710cd) (.L 0x23cc573450)) (.N (.L 0x182830de7531a1) (.L 0x178d04298ec))) (.N (.N (.L 0x421a9c67c008) (.L 0x182730c8d42d81)) (.L 0x395d06886f))) (.N (.N (.N (.L 0x184a419c74b064) (.L 0x180d300243a209)) (.L 0x180a300243a16d)) (.N (.N (.L 0x1009004875b1a3) (.L 0x180b305c43a143)) (.L 0x1c0d61c3022123)))) (.N (.N (.N (.N (.L 0x110c8f394c8) (.L 0x4304e1a5a6)) (.N (.L 0x18093002442da3) (.L 0x1e0f4186009d4c))) (.N (.N (.L 0x1c0a30c0143609) (.L 0x1790e32990c)) (.L 0x24b2043a1e6))) (.N (.N (.N (.L 0x1c083982252d8d) (.L 0x1c0d5983021d2c)) (.L 0x1c0c4183019d6d)) (.N (.N (.L 0x4531d0a5b464) (.L 0x180c385c33214b)) (.L 0x803205c63a16d))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1fad62d4930c81) (.L 0x1e0d5a06179d2a)) (.N (.L 0x1c0c418303a96d) (.L 0x1008004874ad83))) (.N (.N (.L 0x100a004ed78cc9) (.L 0x1c0d6206e3a54b)) (.L 0x100d0bd0b70ccc))) (.N (.N (.N (.L 0x4531d0963464) (.L 0x1c2d418703ad81)) (.N (.L 0x180a30024431a3) (.L 0x100f01cae33462))) (.N (.N (.L 0x1e0d4986181d4c) (.L 0x90e22b5e6)) (.L 0x1c0d30c013a96c)))) (.N (.N (.N (.N (.L 0xa53a12c68c81) (.L 0x1790c74a963)) (.N (.L 0x1c08310227b4f0) (.L 0x10060b88742583))) (.N (.N (.L 0x160a4c0c00910c) (.L 0x1fae62d4940c81)) (.L 0x14081902e4a96c))) (.N (.N (.N (.L 0x90e813d46) (.L 0x80268087440ce)) (.L 0x100a0b9e33310d)) (.N (.N (.L 0x1e0c4986181d4d) (.L 0x395cf30c4d)) (.L 0x1c2d4186481d61))))) (.N (.N (.N (.N (.N (.L 0xa53a54c68c81) (.L 0x186d61e084a8c3)) (.N (.L 0x2206e1192a) (.L 0x10af298ea60c81))) (.N (.N (.L 0x20df0128ae) (.L 0x916c1bcc8)) (.L 0xa1d02b5e3))) (.N (.N (.N (.L 0x21d0e8244f) (.L 0x1c28398704ad81)) (.L 0x1c0a30c016bd30)) (.N (.N (.L 0x1006010e86404a) (.L 0x1006004874a963)) (.L 0x421b5c67c008)))) (.N (.N (.N (.N (.L 0x1a0a40c81718e9) (.L 0x1106240e80896d)) (.N (.L 0x1006010e86404f) (.L 0x168cc952d84))) (.N (.N (.L 0x1e0c5186181d0b) (.L 0xade56986e)) (.L 0x10060896d810e8))) (.N (.N (.N (.L 0x1c08398221a56c) (.L 0x1c2d5986481d81)) (.L 0x1c0930c074296c)) (.N (.N (.L 0x182a40c8f3a581) (.L 0x110d0b23cc7)) (.L 0x186d41de952c61)))))) (.N (.N (.N (.N (.N (.N (.L 0x1fac5a90730c81) (.L 0x21a984718e8)) (.N (.L 0x180a4802442da3) (.L 0x1faf6292730c81))) (.N (.N (.L 0x4531d0953064) (.L 0x110d84694c7)) (.L 0x100d0048870cc9))) (.N (.N (.N (.L 0x1009004e878cca) (.L 0x1c2b418703a5a1)) (.N (.L 0x1138c53a204) (.L 0x10af2990958c81))) (.N (.N (.L 0x1c0940c2f3a96c) (.L 0x18083008752d83)) (.L 0x1e0d61c617a14b)))) (.N (.N (.N (.N (.L 0x1c08398221a96c) (.L 0x1c0c4a0648296d)) (.N (.L 0x431c64bc6a) (.L 0x180b185c63a54c))) (.N (.N (.L 0x180a385e33258d) (.L 0x10060056c68d0e)) (.L 0x100d0110c1b8c9))) (.N (.N (.N (.L 0x180a385e342584) (.L 0x18ed5a20961861)) (.L 0x1e0c5186179d0d)) (.N (.N (.L 0x17190a791a3) (.L 0x1791837194b)) (.L 0x178cc42a18d))))) (.N (.N (.N (.N (.N (.L 0x18093002442d83) (.L 0x10081258d790c7)) (.N (.L 0x4344e80d2a) (.L 0x178d04718eb))) (.N (.N (.L 0x100708a0a690c8) (.L 0x10ae298eb60c81)) (.L 0x182940de752d81))) (.N (.N (.N (.L 0x1c0c4a06481d4d) (.L 0x221e5335c2)) (.L 0x182a30c8f82181)) (.N (.N (.L 0x395ca10df0) (.L 0x100e00487134a6)) (.L 0x9070494cd)))) (.N (.N (.N (.N (.L 0x91c37c145) (.L 0x221d02b44f)) (.N (.L 0x10060110c1414f) (.L 0x1021a1a601dcf))) (.N (.N (.L 0x186941dea63461) (.L 0x100b0bc8742543)) (.L 0x1c0d30c0142e09))) (.N (.N (.N (.L 0x180a1802743cc9) (.L 0x1c0d6202e198ea)) (.L 0x186d419c952c61)) (.N (.N (.L 0x1c2c520cf3ada3) (.L 0x1e2b51cc323d01)) (.L 0x1008089e9690c7))))))))
private def fTab : FTree := (.N (.N (.N (.N fTab_0 fTab_1) (.N fTab_2 fTab_3)) (.N (.N fTab_4 fTab_5) (.N fTab_6 fTab_7))) (.N (.N (.N fTab_8 fTab_9) (.N fTab_10 fTab_11)) (.N (.N fTab_12 fTab_13) (.N fTab_14 fTab_15))))

private def liveSeeds : ℕ → List (List ℕ)
  | 0 => [[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[1,1,4,4,5,5,5]]
  | _ => [[1,1,4,4,5,5,5]]

private abbrev Vr0 := verify fTab false (liveSeeds 0)
private def rw0 : Rows := seedRowsMissed [0,1,1,4,4,5,5]
private def rw1 : Rows := extend rw0 13 37
private def sc1 : Cert := .A 14 [37,38,39,40,41] []
private theorem st1 : Vr0 10 (extend rw1 14 15040) 15 sc1 = true := by decide +kernel
private def sc2 : Cert := .A 6 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] [.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st2 : Vr0 10 (extend rw1 14 16320) 15 sc2 = true := by decide +kernel
private def sc3 : Cert := .A 14 [2,42,43,3,44,45] [.M 0xa41bc20]
private theorem st3 : Vr0 10 (extend rw1 14 6864) 15 sc3 = true := by decide +kernel
private def sc4 : Cert := .A 3 [46,47,48,9,49,50,51,52,35,19,53,54,55,56,7,57,58,21,17,59,60,61,8,62,23,24,63,25,64,65,26,66,67,11,27,68,69,28,70,29,71,72,30,73,74,75,76,31,77,32,78,79,80,81,82] [.M 0x7d0971062,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7d2778c80,.M 0x7d0971062,.M 0x7d0971062,.M 0x7d0971062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [46,47,48,9,49,50,51,52,35,19,53,54,55,56,7,57,58,21,17,59,60,61,8,62,23,24,63,25,64,65,26,66,67,11,27,68,69,28,70,29,71,72,30,73,74,75,76,31,77,32,78,79,80,81,82] [.M 0x7d0971062,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d2780c80,.M 0x7d0971062,.M 0x7d0971062,.M 0x7d0971062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [83,84,85,86,87,2,88,23,63,70] [],.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.A 11 [89,90,84,87,91,2,92,93,54,0,94,95,96,23,97,98,63,64,99,100,101,74,102,24,26,103,104,105,106,107,28,71,30,76,79,108,109] [.M 0x7cea89062,.M 0x7cf120c41],.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41bc20,.M 0x4a41bc20,.M 0x4a41bc20,.A 3 [46,110,111,43,112,113,114,115,116,53,117,54,118,119,120,121,122,123,49,52,124,125,62,126,21,127,128,50,129,130,131,48,58,17,59,23,132,133,134,24,63,1,25,64,65,26,66,67,11,135,27,104,99,136,100,137,105,61,8,15,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,81,57,82,138,139,140,141,142] [.M 0x7d0971062,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d2780c80,.M 0x7d0971062,.M 0x7d0971062,.M 0x7d0971062,.M 0x7d0971062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 11 [89,90,84,87,91,2,143,93,54,0,94,95,144,23,97,98,63,64,99,100,101,74,145,24,26,103,104,105,106,107,28,71,30,76,79,108,109] [.M 0x7cea89062,.M 0x7cf120c41],.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.A 11 [89,90,84,87,91,2,143,146,93,54,0,94,23,97,98,63,64,99,100,101,95,74,145,147,24,26,104,105,106,107,28,71,30,76,79,148] [],.A 11 [89,90,84,87,91,2,143,93,54,0,94,95,144,23,97,98,63,64,99,100,101,74,145,24,26,103,104,105,106,107,28,71,30,76,79,108,109] [.M 0x7cea89062,.M 0x7cf120c41],.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.M 0x4a41bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st4 : Vr0 10 (extend rw1 14 15056) 15 sc4 = true := by decide +kernel
private def sc5 : Cert := .A 14 [3,42,149,2,150,151] [.M 0x7c4773c80]
private theorem st5 : Vr0 10 (extend rw1 14 6856) 15 sc5 = true := by decide +kernel
private def sc6 : Cert := .A 4 [152,153,154,155,6,94,51,156,19,157,158,62,159,160,161,106,162,13,16,59,61,36,163,54,23,24,63,25,64,65,26,67,103,128,34,10,60,69,164,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,165,166] [.M 0x7d4770c80,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7d4770c80,.M 0x7d4770c80,.M 0x7c2e3bc83,.M 0x7d4770c80,.M 0x7d4770c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d4770c80,.M 0x8af20c41,.M 0x7d4770c80,.M 0x4af20c41,.M 0x7d4770c80,.A 4 [152,153,154,155,6,94,51,156,19,157,158,62,159,160,161,106,162,13,16,59,61,36,163,54,23,24,63,25,64,65,26,67,103,128,34,10,60,69,164,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,165,166] [.M 0x7d4770c80,.M 0x7c2e3c083,.M 0x7c2e3c083,.M 0x7d4770c80,.M 0x7d4770c80,.M 0x7c2e3c083,.M 0x7d4770c80,.M 0x7d4770c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d4770c80,.M 0x8b020c41,.M 0x7d4770c80,.M 0x4b020c41,.M 0x7d4770c80,.A 4 [167,168,169,170,171,3,107,23,64,164] [],.A 11 [172,173,168,171,174,2,175,156,54,0,50,159,176,23,119,177,63,64,99,100,118,74,178,25,26,66,136,105,88,15,73,76,31,32,79,179,109] [.M 0x7d2888c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [152,180,181,149,182,183,184,185,186,158,187,62,101,97,188,189,190,191,154,192,193,194,54,126,13,195,67,94,55,196,197,155,162,16,59,23,198,199,127,24,200,63,1,25,64,65,26,103,128,34,10,135,104,99,136,100,137,105,68,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,161,165,166,201,202,203,204,205] [.M 0x7d4770c80,.M 0x7c2e3c083,.M 0x7c2e3c083,.M 0x7d4770c80,.M 0x7d4770c80,.M 0x7c2e3c083,.M 0x7d4770c80,.M 0x7d4770c80,.M 0x7d4770c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d4770c80,.M 0x8b020c41,.M 0x7d4770c80,.M 0x4b020c41,.M 0x7d4770c80,.M 0x7d4770c80,.A 11 [172,173,168,171,174,2,206,156,54,0,50,159,207,23,119,177,63,64,99,100,118,74,208,25,26,66,136,105,88,15,73,76,31,32,79,179,109] [.M 0x7d2888c80,.M 0x7d241c420],.A 11 [172,173,168,171,174,2,206,209,156,54,0,50,23,119,177,63,64,99,100,159,118,74,208,210,25,26,136,105,88,15,73,76,31,32,79,211] [],.A 11 [172,173,168,171,174,2,206,156,54,0,50,159,207,23,119,177,63,64,99,100,118,74,208,25,26,66,136,105,88,15,73,76,31,32,79,179,109] [.M 0x7d2888c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st6 : Vr0 10 (extend rw1 14 15048) 15 sc6 = true := by decide +kernel
private def sc7 : Cert := .A 14 [212,38,2,213] []
private theorem st7 : Vr0 10 (extend rw1 14 6850) 15 sc7 = true := by decide +kernel
private def sc8 : Cert := .A 3 [214,165,9,215,216,217,218,219,220,221,11,21,120,50,222,68,55,223,224,2,225,15,226,227,228,17,23,24,63,25,64,65,26,27,8,46,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,229] [.A 15 [39,33,230,42,231,232,233] [],.A 15 [38,153,81,234,235,54,40,236] [],.A 15 [38,153,39,237,238,13,239] [],.A 15 [3,42,149,238,240,241] [],.A 9 [242,243,244,245,36,231,11,246,247,121,248,249,250,16,251,50,8,23,24,25,64,65,26,120,71,30,31,32,78,79,80,226,252,13,34,10,19,29,72] [.M 0x7cc418820,.M 0x7c2f3c083,.M 0x7ce981062,.M 0x7ce981062,.M 0x7c2f3c083,.M 0x7dc880c80,.A 11 [253,254,255,256,257,258,259,260,0,243,245,88,23,63,64,26,74,76,261,262,24,25,27,8,36,28,73] [],.M 0x7ccb10c80,.M 0x7cc778c80,.M 0x7cc778c80,.M 0x8b020c41,.A 11 [263,264,242,265,266,267,2,268,54,0,269,270] [.M 0x7ccb10c80,.M 0x7cc778c80,.M 0x7cc778c80,.M 0x7cc778c80],.M 0xb020c41,.A 11 [271,272,273,274,275,276,228,2,277,54,0,278,279,23,63,64,99,100,118,74,217,270,24,26,104,105,28,71,76,79] []],.M 0x7dc878c80,.A 15 [38,81,234,54,238,280] [],.A 4 [281,282,6,283,81,217,101,284,285,19,224,36,286,223,13,94,287,67,196,229,288,16,23,24,63,25,64,65,26,103,34,289,61,28,29,71,30,73,74,75,76,31,77,32,78,79,80,290] [.M 0x7d4778c80,.M 0x7ce981062,.M 0x7d4778c80,.M 0x7d4778c80,.M 0x7d0981062,.M 0x7d4778c80,.M 0x7d4778c80,.M 0x7d4778c80,.M 0xb020c41,.M 0x7cf020c41,.M 0x7cf020c41,.M 0x7d1020c41,.M 0x7d1020c41],.M 0x7dc878c80,.A 4 [214,81,215,291,6,94,248,292,288,36,14,61,3,223,293,13,106,294,16,246,228,295,23,24,63,25,64,65,26,67,128,34,10,289,19,164,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80] [.M 0x7d4878c80,.M 0x7c2f44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d4878c80,.M 0x8b020c41,.M 0x4b020c41,.A 8 [271,296,297,298,299,300,259,2,265,70,23,63,118,301,24,64,26,8,74,76,79] [],.A 8 [271,296,297,302,303,54,304,301,118,305,278,23,133,63,306,135,99,217,24,307,64,26,27,104,100,105,8,28,74,76,79,259] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [3,238,308,54,38,309] [],.A 4 [214,81,215,310,311,312,248,218,6,313,34,101,3,314,223,315,94,129,316,13,188,317,196,318,16,23,24,63,25,64,65,26,10,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,319] [.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d2778c80,.M 0x4b020c41,.M 0x7d2778c80,.M 0x7d2778c80,.A 4 [320,321,271,293,322,212,323,103,164,3,23,24,64,26,61,71,79] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [3,42,149,238,240,324] [],.A 4 [214,81,6,215,325,326,94,248,218,327,34,101,120,224,19,8,223,328,315,3,10,318,16,23,24,43,63,25,64,65,26,128,68,61,36,164,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,329] [.M 0x7d4778c80,.M 0x7c2f3c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d4778c80,.M 0x8b020c41,.M 0x7d4778c80,.M 0x7d4778c80,.A 4 [296,320,330,325,282,228,331,332,23,63,64,74] [],.A 7 [271,296,333,334,54,320,299,335,304,336,133,23,337,63,307,135,99,15,338,24,25,26,27,104,136,105,68,8,28,73,76,32,339] [.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [243,340,242,302,220,118,8,341,21,95,15,217,17,68,259,342,23,24,63,25,64,65,26,11,27,28,70,71,30,73,74,75,76,32,79,80] [.M 0x7dc880c80,.A 11 [253,343,344,345,257,0,88,23,63,101,261,24,25,26,27,8,36,28,73,76] [],.A 16 [3,346,347,54,38,348] [],.A 11 [253,349,345,350,351,352,353,94,228,354,0,106,95,23,63,64,355,24,25,26,15,28,71,30,74,76,356] [.M 0x7cc418820],.M 0xa41c020,.A 11 [253,343,243,257,258,2,299,357,54,0,358,17,23,63,26,34,99,105,76,359,132,133,24,25,11,27,104,136,68,8,36,28,30,73,32] [.M 0x7cc418820,.M 0x7cc418820],.A 11 [253,360,349,350,351,353,91,299,354,0,245,183,95,13,23,198,63,64,11,99,100,361,278,362,24,26,34,104,105,28,71,30,74,76,32,79,259,363] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]],.M 0x4a41bc20,.M 0x4a41bc20,.M 0x4a41bc20,.A 3 [243,242,364,365,366,56,110,367,15,368,259,369,8,341,21,370,371,17,372,373,374,248,249,2,16,23,133,375,24,63,307,25,64,65,26,11,135,27,104,99,136,100,137,105,244,68,28,71,30,73,74,75,76,31,32,78,79,80,223,140,122,141,142] [.M 0x7dc880c80,.A 11 [253,345,350,243,376,377,228,354,33,278,98,378,94,379,380,23,100,106,95,248,144,381,63,25,26,50,104,99,105,28,30,74,76,31,79,382,383] [],.A 11 [253,345,350,243,377,380,91,33,245,143,354,259,56,361,145,23,98,64,100,225,24,63,25,26,11,128,104,99,136,105,28,71,30,74,76,31,79,140,356] [.M 0x7cc418820],.A 11 [253,360,349,350,384,228,91,0,380,143,259,377,106,382,354,23,198,98,64,100,95,24,63,26,34,94,104,99,105,28,71,30,74,76,32,79,144] [.M 0x7cc418820,.M 0x7cc418820],.A 11 [253,256,385,257,258,243,278,259,386,2,387,228,198,54,13,17,0,23,63,64,26,99,100,105,159,74,76,79,251,388,16,132,199,133,25,34,104,136,36,28,30,73,31,32,358] [.M 0x7cc418820,.M 0x7cc418820],.A 11 [253,360,350,243,377,380,91,33,245,143,354,16,259,361,145,389,23,198,98,64,100,95,24,63,26,34,104,99,105,28,71,30,74,76,32,79,390] [],.A 11 [253,360,391,350,392,228,91,393,380,143,259,377,106,382,354,16,23,98,64,100,95,198,24,63,26,94,104,99,105,28,71,30,74,76,32,79,144] [.M 0x7cc418820,.M 0x7cc418820]],.M 0xa41bc20,.M 0x4a41bc20,.A 4 [214,81,394,6,387,395,396,159,228,34,94,13,312,246,238,223,218,248,319,397,188,229,398,399,16,23,24,63,25,64,65,26,10,129,244,61,400,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80] [.M 0x7d241bc20,.M 0x7d241bc20,.A 16 [38,401,39,402,403,404] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241bc20,.M 0x7d241bc20,.M 0x4b020c41,.M 0x7d241bc20,.M 0x7d241bc20,.A 10 [271,405,265,406,320,245,50,20,23,64,26,103,79,2,25,15,31,32] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 10 [407,364,408,217,36,409,410,411,245,412,34,223,341,413,68,318,16,23,63,25,64,65,26,10,70,73,74,75,76,32,79,80,229,414,13,43,67,400,31,77,78] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.A 16 [3,238,308,39,415,348] [],.A 3 [416,351,410,417,349,418,56,419,23,25,64,70] [],.A 11 [420,320,410,421,422,423,217,299,424,103,23,63,26,76,224,65,60,75,80] [.M 0x7cc418820,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80],.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.A 3 [360,410,417,351,329,425,419,198,130,23,306,64,34,135,100,32] []],.M 0xa41bc20,.A 4 [81,342,180,426,427,428,245,361,429,200,430,13,317,431,367,432,132,47,433,199,94,434,435,248,2,436,437,67,128,259,341,332,438,16,23,439,187,440,117,24,126,63,25,64,65,26,34,10,135,104,99,136,100,137,105,244,61,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,226,441] [.M 0x7d441bc20,.M 0x7dcf44083,.M 0x7dcf44083,.A 11 [271,442,297,443,444,0,265,330,101,21,357,445,433,23,63,25,34,99,136,56,73,364,446,17,132,64,26,11,100,105,36,30,74,76,31,32,259,447,448,449] [.M 0x7cc418820,.M 0x7c313c083],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441bc20,.M 0x8b020c41,.M 0x4b020c41,.M 0x7d441bc20,.A 8 [271,297,298,299,450,303,330,278,221,132,451,23,63,307,26,135,99,105,118,76,3,24,306,64,11,104,100,8,30,74,79,259] [],.A 8 [271,297,303,238,330,371,452,259,221,11,453,454,228,306,153,23,455,63,26,135,99,105,456,457,76,17,458,459,132,133,24,307,64,27,104,460,100,461,8,462,28,30,74,79] [],.M 0xb020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.A 4 [81,342,180,463,426,464,245,361,465,466,13,198,227,61,310,183,248,47,467,373,10,189,468,469,259,249,470,2,129,318,471,16,23,439,199,127,24,126,63,25,436,64,65,26,11,34,135,104,99,136,100,137,105,244,289,68,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,229] [.M 0x7d241bc20,.M 0x7d241bc20,.M 0x7d241bc20,.A 16 [38,472,39,402,473,404] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241bc20,.M 0x4b020c41,.M 0x7d241bc20,.M 0x7d241bc20,.M 0x7d241bc20,.A 10 [271,405,265,406,320,245,113,20,474,50,23,64,26,135,100,105,475,79,2,25,136,31,32] [],.M 0x7d241bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [81,342,180,426,329,476,477,101,224,13,129,14,278,198,219,183,373,478,327,440,126,436,196,468,248,318,16,479,94,55,434,480,481,23,439,199,134,24,200,63,25,64,65,26,34,10,135,104,99,136,100,137,105,19,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80] [.M 0x7d441bc20,.M 0x7d441bc20,.M 0x7d441bc20,.A 16 [38,482,483,484,485,0] [],.A 11 [271,442,320,410,486,330,228,2,487,54,0,278,488,489,23,63,99,100,101,56,248,490,64,26,136,105,73,76,79] [],.A 11 [271,442,320,410,486,330,228,2,445,54,0,278,487,23,63,64,99,100,101,74,248,491,25,26,136,105,73,76,31,79] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441bc20,.M 0x8b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x7d441bc20,.A 4 [330,320,329,245,492,278,371,331,101,332,23,63,64,26,135,99,100,105,74,76,79,259] [],.A 7 [271,333,334,238,320,493,335,371,494,299,17,495,304,459,496,23,455,133,63,123,26,135,99,105,456,457,497,76,498,458,132,24,307,499,25,11,27,500,104,460,136,461,8,501,15,28,30,73,32,211] [.M 0x7d2788c80,.M 0x7d241c420],.M 0xb020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st8 : Vr0 10 (extend rw1 14 15042) 15 sc8 = true := by decide +kernel
private def sc9 : Cert := .A 6 [6,244,9,160,36,27,13,34,225,230,20,8,16,118,21,22,17,18,10,23,24,25,64,26,11,502,28,29,71,30,31,32,79,503,33,103,35,107] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [46,504,153,505,506,9,56,507,508,35,67,54,509,50,27,510,21,335,59,19,8,503,300,17,23,24,63,25,64,65,26,66,11,128,215,28,70,29,71,72,30,73,74,75,76,31,77,32,78,79,80,511] [.M 0x7c3043c83,.M 0x7ce979062,.M 0x7d2780c80,.M 0x1c880c80,.M 0x7ce979062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 8 [512,513,514,35,515,361,94,70,23,24,63,26,28,30,76,17,66,11,27,88,8] [],.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,513,516,15,357,517,39,518,519,520,7,521,307,9,522,523,17,0,23,119,132,133,24,63,25,26,66,11,135,27,104,99,136,105,289,19,8,28,70,29,30,73,76,32,505,524,525] [.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2,42,43,526,527,528] [],.A 3 [46,504,529,9,282,51,118,497,530,511,531,54,8,50,532,59,7,19,503,227,21,47,475,533,62,17,23,24,63,25,64,65,26,66,67,11,27,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80] [.M 0x7d0979062,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7d2780c80,.M 0x1c880c80,.M 0x7d0979062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [534,535,514,536,537,538,215,23,63,64,70,74] [],.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.A 9 [512,534,536,62,514,535,539,540,106,541,107,20,23,191,64,135,100,244,199,24,25,436,26,103,10,104,136,105,36,71,30,31,79] [.M 0x7cf120c41],.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [542,153,291,302,6,51,101,189,543,295,294,526,504,34,13,59,94,107,503,544,106,300,54,16,23,24,63,25,64,65,26,67,103,128,10,289,19,164,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,328] [.M 0x7d4878c80,.M 0x7d4878c80,.M 0x7d4878c80,.M 0x7c2f44083,.M 0x7d4878c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d4878c80,.M 0x7d4878c80,.M 0x8b020c41,.M 0x7d4878c80,.M 0x4b020c41,.A 4 [271,545,153,302,36,38,101,282,13,16,159,107,23,63,25,64,26,103,34,10,289,164,73,74,76,31,32,79,546] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [271,545,174,175,0,9,547,302,548,549,50,550,130,195,475,176,23,63,25,64,26,66,135,99,136,100,105,88,73,74,76,31,32,79,546] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [3,42,149,2,551,526,415] [],.A 4 [152,552,6,342,327,225,361,553,62,554,157,120,189,13,503,59,94,51,555,16,7,68,328,54,23,24,63,25,64,65,26,103,34,10,36,164,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,556,300] [.M 0x7d4778c80,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7d4778c80,.M 0x7d4778c80,.M 0x7c2f3c083,.M 0x7d4778c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d4778c80,.M 0x8b020c41,.M 0x7d4778c80,.M 0x4b020c41,.M 0x7d4778c80,.A 4 [320,557,271,302,153,101,558,3,23,63,64,26,103,60,164,74,76,79] [.M 0x7cc418820],.A 4 [320,557,271,302,101,153,558,97,479,559,3,23,63,64,26,103,135,99,100,105,60,74,76,79,560] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0xaf20c41,.A 3 [46,504,51,9,561,562,8,54,503,563,7,120,50,564,565,21,17,128,19,130,62,23,24,25,64,65,26,11,27,28,29,71,72,30,31,77,32,78,79,80,526,566] [.A 16 [39,567,568,569,62,570] [],.A 3 [512,513,47,8,571,572,2,15,17,127,573,21,23,24,25,26,11,27,28,70,29,30,32,574] [.M 0x7cc418820,.M 0x7cc418820],.M 0x1c880c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 8 [512,513,514,8,515,17,35,23,24,26,11,27,28,70,30] [],.M 0x4a41c020,.A 3 [512,513,516,15,132,47,525,39,133,123,21,17,307,7,317,23,24,25,26,11,135,27,104,136,105,8,28,70,29,30,32,523,524] [.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [575,110,342,576,577,564,578,506,118,55,579,54,580,9,56,59,581,307,503,582,21,200,306,66,583,47,584,187,67,50,585,2,17,23,439,132,133,127,24,126,63,25,64,65,26,11,135,27,104,99,136,100,137,105,68,88,61,8,46,28,70,29,71,72,30,73,74,75,76,31,77,32,78,79,80,556,586,587] [.A 16 [39,567,588,569,62,570] [],.A 3 [512,513,516,15,357,589,580,307,317,21,123,88,590,591,571,592,17,23,132,133,24,195,63,25,26,66,11,135,27,104,99,136,105,8,28,70,29,30,73,76,32,582,574,593,573] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x1c880c80,.M 0x7cef20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 8 [512,513,514,183,70,515,94,520,35,133,23,24,195,63,307,26,135,104,99,105,88,8,28,30,76,17,119,132,66,11,27] [],.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,513,516,571,454,594,595,39,458,596,119,110,597,598,599,600,132,317,15,335,584,601,17,23,459,455,133,24,126,63,307,25,26,11,135,27,104,602,99,460,136,105,461,88,456,8,501,457,28,70,29,30,73,76,32,603,604,605] [.M 0x7cc418820,.M 0x7cc418820],.M 0xb0191e1,.M 0x4a41c020,.M 0x7cef20c41,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cef20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 6 [6,244,9,160,36,27,13,34,225,230,20,8,16,118,21,22,17,18,10,23,24,25,64,26,11,502,28,29,71,30,31,32,79,503,33,103,35,107,606] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 7 [607,608,609,610,611,227,54,612,11,613,614,23,187,63,65,75,586,17,25,26,66,34,289,101,73,76,77,32,80,615,616,617] [.M 0x7ce981062,.M 0x7ce981062,.M 0x7d2788c80,.M 0x7ccb10c80],.A 16 [2,42,43,526,618,619] [],.A 9 [607,620,621,622,623,624,625,157,526,20,23,64,26,103,107,79,25,34,36,32] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.A 4 [607,626,300,627,20,616,499,34,3,23,25,64,65,26,103,35,107,36,32,78,79,80,628,615,629] [],.A 7 [607,609,624,630,119,227,70,47,631,36,66,632,68,633,634,635,132,611,636,23,198,479,63,25,65,26,34,135,27,99,136,137,105,101,73,75,76,32,80,637,33,195,436,289,88,77,638,615,616,639,640,641,642,643] [.M 0x7ce981062,.M 0x7ccb10c80,.M 0x7ce981062,.M 0x7ce981062,.M 0x7cf020c41,.M 0x4a41c420,.M 0x7cc418820],.A 11 [607,644,645,621,625,623,33,103,23,64,34,118,16,26,107,32,79] [],.A 1 [607,644,620,625,623,583,646,130,23,647,63,64,135,99,100,74,648,195,540,88,107] [.M 0x7cea89062,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [649,61,110,492,650,113,577,575,651,652,571,653,439,21,654,307,118,655,128,88,503,529,126,11,188,475,302,62,127,306,50,225,656,657,658,659,54,17,23,132,133,134,24,200,63,1,25,64,65,26,66,135,27,104,99,136,100,137,105,8,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,660] [.A 16 [39,661,567,662,663,62,570] [],.A 11 [512,664,665,666,535,667,668,33,514,669,670,671,672,23,99,100,118,673,26,66,107,76,79] [],.A 11 [512,664,665,666,535,33,674,675,514,676,16,302,118,198,63,64,99,100,677,678,26,34,105,76,32,79] [],.A 11 [512,665,536,514,535,2,679,680,681,54,0,430,682,683,361,302,684,23,63,99,100,677,16,198,64,26,66,34,104,105,88,107,28,76,32,79,685,686] [],.A 11 [512,665,536,514,535,687,2,302,681,54,13,0,16,361,677,23,198,63,64,99,100,74,688,689,24,26,66,34,104,105,60,88,28,71,76,32,79,690,691,692] [.M 0x7c303c483],.M 0x1c880c80,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [535,536,514,302,118,693,677,195,306,39,23,63,64,26,66,135,99,100,105,88,70,74,76,79] [.M 0x7cc418820],.M 0x4a41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.A 3 [535,536,514,694,695,696,697,88,40,698,2,118,677,23,455,195,63,64,26,66,135,602,99,100,105,215,456,462,457,70,74,76,79,699] [],.M 0xb0191e1,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [542,47,539,6,418,632,700,106,36,503,19,62,701,13,188,702,556,703,16,94,215,107,646,328,23,24,63,25,64,65,26,103,34,10,7,68,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,553,704] [.M 0x7d441bc20,.A 11 [271,545,360,349,0,675,705,706,707,708,709,710,23,63,64,711,119,25,26,136,105,60,36,73,76,79,712] [],.A 16 [39,713,282,404,62,714] [],.M 0x7d441bc20,.M 0x7d441bc20,.A 11 [271,545,320,54,174,302,62,487,0,103,101,15,715,716,21,23,63,64,26,74,76,79,16,25,66,60,107,73,31,32,717] [.M 0x7cc418820,.M 0x7d2888c80,.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x8b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x4b020c41,.M 0x7d441bc20,.A 9 [271,545,320,718,681,719,20,50,54,23,64,26,79,2,25,103,35,107,15,31,32,715] [],.A 11 [271,545,320,54,174,302,62,175,0,101,715,103,15,176,23,63,64,26,9,99,100,105,107,74,76,79,548,97,25,66,50,136,60,68,88,73,31,32,560,720,338] [.M 0x7d2788c80,.M 0x7cc418820,.M 0x7d241c420,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.A 4 [721,117,180,492,427,302,101,441,700,129,722,3,723,432,16,13,183,724,200,540,553,725,191,120,36,54,439,94,68,95,646,656,438,726,2,23,97,199,647,127,24,126,63,25,64,65,26,103,34,10,135,104,99,136,100,137,105,106,107,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,556,503] [.M 0x7d441bc20,.M 0x7d441bc20,.A 3 [271,545,174,727,1,728,306,729,119,730,113,487,21,50,547,302,731,716,23,63,25,64,26,66,135,99,136,100,105,73,74,76,31,32,79] [.M 0x7d2888c80,.M 0x7d2788c80],.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x8b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x4b020c41,.M 0x7d441bc20,.A 4 [271,545,153,302,433,732,38,101,13,16,159,733,447,479,43,34,23,97,199,63,540,25,436,64,26,103,10,135,99,136,100,105,107,36,164,73,74,76,31,32,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d441bc20,.A 3 [271,545,734,735,153,118,211,2,404,56,736,737,119,123,130,738,739,159,210,23,455,195,63,25,64,26,135,99,136,597,100,105,289,88,456,501,462,457,73,74,76,31,32,79,586] [.M 0x7d241c420],.M 0xb020de1,.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.A 4 [575,740,180,477,539,152,106,741,189,579,198,327,62,13,183,67,742,120,743,479,126,499,188,744,54,16,94,129,95,646,556,553,745,746,747,23,199,134,24,200,191,63,25,436,64,65,26,103,34,10,135,104,99,136,100,137,105,7,19,107,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,748] [.M 0x7d441bc20,.A 11 [271,545,360,666,749,33,675,705,750,751,752,672,159,23,113,99,100,101,339,199,25,26,103,10,136,105,36,73,76,31,32,79,753,754,755] [],.A 16 [39,483,282,404,62,714] [],.M 0x7d441bc20,.M 0x7d441bc20,.A 4 [320,557,271,302,101,153,756,479,540,3,23,63,64,26,103,135,99,100,105,60,107,164,74,76,79,717] [],.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441bc20,.M 0x8b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x4b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.A 4 [320,557,271,302,101,153,756,479,540,3,23,63,64,26,103,135,99,100,105,60,107,164,74,76,79] [.M 0x7cc418820],.M 0x7d441bc20,.A 4 [320,557,271,696,757,153,758,479,107,101,302,756,3,23,455,63,540,64,26,103,135,99,759,100,105,456,462,457,164,74,76,79,760] [],.M 0xb020de1,.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st9 : Vr0 10 (extend rw1 14 16066) 15 sc9 = true := by decide +kernel
private def sc10 : Cert := .A 6 [6,289,9,7,8,10,13,11,317,12,70,36,17,101,21,16,22,18,27,761,23,24,63,25,26,34,28,29,30,73,76,31,32,762,66,35,88] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [287,394,763,9,764,765,766,95,50,35,767,768,67,769,2,770,771,17,188,244,68,88,475,62,21,23,24,63,25,64,65,26,66,11,27,19,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,772,283,773] [.M 0x7d0a79062,.M 0x7c303bc83,.M 0x7d0a79062,.M 0x7d4780c80,.M 0x7d0a79062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,364,8,39,118,282,21,17,88,95,23,24,63,64,26,66,11,27,244,28,70,71,30,74,76,79,775] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,774,368,364,132,118,39,776,195,282,777,27,21,547,767,778,17,23,119,133,24,63,64,26,66,11,128,135,104,99,100,105,244,88,28,71,30,74,76,79,779,780,781] [.M 0x7cc418820,.M 0x7cc418820],.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2,42,43,3,527,782,528] [],.A 3 [46,783,9,492,784,317,56,765,532,762,35,54,770,188,61,531,21,50,17,59,7,8,785,62,23,24,63,25,64,65,26,66,11,27,28,70,29,71,72,30,73,74,75,76,31,77,32,78,79,80,772,283] [.M 0x7d0979062,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7d2780c80,.M 0x7d0979062,.M 0x7d0979062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [786,787,512,364,368,118,537,2,23,63,64,26,66,60,70,74,76,79] [.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.A 3 [786,787,512,364,118,368,537,119,306,788,2,23,63,64,26,66,135,99,100,105,60,74,76,79,779] [],.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [152,789,790,791,310,94,6,323,765,157,59,62,13,88,225,792,793,316,128,91,36,762,319,794,16,23,24,63,25,64,65,26,103,34,10,215,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,283,315] [.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7c2f3c083,.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d2778c80,.M 0x8b020c41,.M 0x4b020c41,.M 0x7d2778c80,.M 0x7d2778c80,.A 10 [271,405,265,157,406,795,796,20,23,25,64,26,31,32,79,16,103,34,10,107,36] [],.A 3 [271,405,216,797,798,0,225,118,799,8,123,800,50,130,13,23,24,307,25,64,26,11,135,104,136,100,105,15,29,71,30,31,32,79,801,775,802] [.M 0x7d4888c80,.M 0x7d441c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [3,42,149,782,551,415] [],.A 4 [152,789,326,6,803,94,51,804,769,743,315,62,106,19,805,59,160,554,13,103,772,559,54,16,23,24,63,25,64,65,26,67,128,34,10,61,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,785] [.M 0x7d4778c80,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7d4778c80,.M 0x7d4778c80,.M 0x7c2f3c083,.M 0x7d4778c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d4778c80,.M 0x8b020c41,.M 0x7d4778c80,.M 0x4b020c41,.M 0x7d4778c80,.A 4 [296,330,265,806,558,331,215,23,63,64,164,74] [],.A 7 [271,296,806,54,265,301,807,195,15,338,88,70,23,63,123,135,99,289,133,24,307,25,26,66,27,104,136,105,8,28,73,76,32] [.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0xaf20c41,.M 0xaf20c41,.A 3 [287,246,807,9,606,793,808,8,15,762,19,54,809,21,120,810,772,811,17,50,215,88,130,812,23,24,63,25,64,65,26,66,11,27,7,61,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,785,633] [.A 11 [512,774,813,814,33,675,815,816,817,709,708,818,23,63,64,819,97,24,26,104,105,60,8,71,76,79,820] [],.A 16 [38,821,282,822,54,714] [],.A 11 [512,774,786,54,91,364,62,680,0,66,106,118,823,687,13,23,63,64,26,74,76,79,17,24,103,60,88,28,71,30,690] [.M 0x7cea89062,.M 0x7ce989062,.M 0x7ce989062,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 7 [512,774,786,824,101,825,70,94,54,23,63,26,76,62,24,66,35,88,106,28,30,823] [],.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.A 11 [512,774,786,54,91,364,62,826,0,94,118,823,60,106,102,23,63,64,26,99,100,105,88,95,74,76,79,119,24,66,103,104,107,28,71,30,779,780,778] [.M 0x7ce989062,.M 0x7cf120c41,.M 0x7cf120c41,.M 0x7cc418820],.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [827,187,110,342,828,364,118,829,808,55,830,2,831,766,17,21,113,832,134,195,785,833,123,188,8,62,440,50,159,61,130,834,835,836,3,23,119,133,647,127,24,126,63,25,64,65,26,66,11,135,27,104,99,136,100,137,105,88,15,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,772,762] [.A 3 [512,774,368,364,837,454,838,118,21,17,95,839,840,306,11,54,23,119,133,24,195,63,307,64,26,66,135,27,104,99,100,105,88,8,28,70,71,30,74,76,79,841,842,690,691] [.M 0x7cc418820,.M 0x7cc418820],.M 0x7d4780c80,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,364,837,454,39,118,21,17,95,839,840,306,149,11,23,119,133,24,195,63,307,64,26,66,135,27,104,99,100,105,88,8,28,70,71,30,74,76,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,774,368,843,831,17,306,21,54,460,95,844,697,35,845,846,847,232,459,130,848,837,23,119,455,133,24,195,63,307,64,26,66,11,135,27,104,602,99,100,105,461,88,456,8,462,457,28,71,30,74,76,79,849,850,851,699] [.M 0x7cc418820],.M 0xb0191e1,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [575,852,110,853,807,46,15,655,121,805,132,854,54,21,113,67,651,188,95,855,195,126,306,856,62,17,59,50,225,55,130,772,785,657,857,23,133,134,24,200,63,307,25,123,64,65,26,66,11,135,27,104,99,136,100,137,105,7,88,8,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,660,858] [.A 11 [512,774,813,714,859,0,675,815,668,860,752,672,95,23,183,99,100,118,861,133,24,26,66,27,104,105,8,28,71,30,76,79,862,863,864] [],.A 16 [38,865,282,822,54,714] [],.A 3 [786,787,512,364,118,368,677,195,306,2,23,63,64,26,66,135,99,100,105,60,88,70,74,76,79,690] [],.M 0x7d2780c80,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [786,787,512,364,118,368,677,195,306,2,23,63,64,26,66,135,99,100,105,60,88,70,74,76,79] [.M 0x7cc418820],.M 0x4a41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.A 3 [786,787,512,866,697,368,698,306,88,118,364,677,2,23,455,195,63,64,26,66,135,602,99,100,105,456,462,457,70,74,76,79,699] [],.M 0xb0191e1,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [152,789,51,6,867,868,36,62,762,319,88,188,94,189,399,13,16,67,7,869,54,23,24,63,25,65,26,34,10,19,28,29,72,30,73,75,76,31,77,32,80,782] [.M 0x7d241bc20,.A 16 [38,870,401,871,54,872] [],.A 3 [271,405,216,798,0,873,35,874,21,50,23,24,25,26,11,70,29,30,31,32,875] [.M 0x7d4788c80,.M 0x7d4788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241bc20,.M 0x4b020c41,.M 0x7d241bc20,.M 0x7d241bc20,.A 10 [271,405,265,36,406,16,35,23,25,26,34,10,70,31,32] [],.A 3 [271,405,216,798,797,0,15,800,8,225,123,13,23,24,307,25,26,11,50,135,104,136,105,70,29,30,31,32,802] [.M 0x7d4788c80,.M 0x7d441c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 6 [6,289,9,7,8,10,13,11,317,12,70,36,17,101,21,16,22,18,27,761,23,24,63,25,26,34,28,29,30,73,76,31,32,762,66,35,88,418] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 9 [876,416,877,878,879,283,62,106,34,880,881,23,117,64,65,78,849,16,24,26,11,103,244,118,71,72,30,79,80,882,883,884] [.M 0x7d441bc20,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80],.A 16 [3,42,149,782,885,886] [],.A 7 [876,887,888,889,890,891,892,35,782,70,23,63,26,66,88,76,24,11,8,30] [],.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [876,893,220,894,70,883,855,11,2,23,24,63,65,26,66,35,88,8,30,75,76,80,414,882,409] [],.A 11 [876,442,895,888,892,890,0,66,23,63,11,101,17,26,88,30,76] [],.A 9 [876,877,896,897,97,283,246,20,898,8,103,793,61,704,899,900,198,879,901,23,132,24,306,64,65,26,11,10,135,104,100,137,105,118,71,30,78,79,80,902,0,307,540,244,107,72,903,882,883,904,905,362,906,907] [.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d441bc20,.M 0x7d241c020,.M 0x7cc418820,.M 0x7d2780c80,.M 0x7d2780c80],.A 1 [876,442,887,892,890,583,646,130,23,647,63,64,135,99,100,74,648,195,540,88,107] [.M 0x7cc418820,.M 0x7d2888c80]],.M 0xa41bc20,.A 4 [575,180,492,464,908,909,910,911,183,129,805,62,106,465,6,59,540,646,246,762,310,13,134,436,103,912,913,128,94,471,16,23,440,117,198,199,647,127,24,126,191,63,25,64,65,26,34,10,135,104,99,136,100,137,105,244,68,61,46,107,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,772,849] [.M 0x7d241bc20,.A 16 [38,870,472,871,54,872] [],.A 3 [271,405,216,873,798,0,113,914,132,306,915,916,21,50,547,917,23,127,24,25,64,26,11,135,104,136,100,105,8,29,71,30,31,32,79,801] [.M 0x7d4888c80,.M 0x7d4788c80,.M 0x7d4788c80],.M 0x7d241bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241bc20,.M 0x8b020c41,.M 0x7d241bc20,.M 0x4b020c41,.M 0x7d241bc20,.M 0x7d241bc20,.M 0x7d241bc20,.A 10 [271,405,265,918,20,406,796,919,157,199,23,540,25,436,64,26,135,136,100,105,107,36,31,32,79,16,97,198,103,34,10] [],.A 3 [271,405,855,920,790,118,921,54,922,56,923,132,924,123,130,925,307,216,225,915,23,455,24,25,64,26,135,104,136,597,100,105,461,8,501,462,457,29,71,30,31,32,79,926,927] [.M 0x7d4788c80,.M 0x7d441c420],.M 0xb020de1,.M 0x7d241bc20,.M 0x7d241bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [928,68,180,342,476,183,908,575,742,929,14,930,440,13,467,466,101,67,107,762,478,741,198,126,120,196,54,16,520,436,94,317,394,364,834,745,931,747,62,23,199,479,24,200,63,25,64,65,26,103,34,10,135,104,99,136,100,137,105,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,748] [.A 11 [271,932,442,714,330,750,933,0,265,669,934,935,672,23,99,100,107,936,26,66,103,76,79] [],.A 11 [271,932,442,714,330,0,937,675,265,676,17,364,101,132,63,64,99,100,756,938,26,11,105,30,76,79] [],.M 0x7d441bc20,.A 16 [38,482,870,662,939,54,872] [],.A 11 [271,442,806,265,330,2,940,487,101,54,0,357,941,488,56,364,489,23,63,99,100,756,17,132,64,26,11,103,136,105,88,107,30,73,76,79,685,490] [],.A 11 [271,442,806,265,330,942,2,364,101,54,21,0,17,56,756,23,132,63,64,99,100,74,446,445,25,26,11,103,136,105,60,107,30,73,76,31,79,448,717,449] [.M 0x7c3144083],.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441bc20,.M 0x8b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x4b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.A 4 [330,806,265,364,101,943,756,479,540,38,23,63,64,26,103,135,99,100,105,107,164,74,76,79] [.M 0x7cc418820],.M 0x7d441bc20,.A 4 [330,806,265,944,945,866,757,107,153,758,101,38,756,23,455,63,540,64,26,103,135,99,759,100,105,215,456,462,457,164,74,76,79,760] [],.M 0xb020de1,.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st10 : Vr0 10 (extend rw1 14 15298) 15 sc10 = true := by decide +kernel
private def sc11 : Cert := .A 6 [180,7,132,110,199,8,13,919,9,499,34,946,17,218,16,439,133,15,947,22,23,24,307,25,436,26,11,373,10,135,27,104,136,105,822,164,28,29,948,30,31,32,21,198,36,70] [.M 0x7cc418820,.M 0x7cc418820,.A 15 [2,42,43,949,950,528] [],.A 3 [46,951,110,952,47,113,953,532,55,511,119,571,9,825,118,954,784,307,188,955,956,200,11,475,529,21,134,306,50,129,225,957,958,531,959,17,23,132,133,127,24,126,63,25,64,65,26,66,135,27,104,99,136,100,137,105,60,68,8,69,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,960,961] [.M 0x7d0979062,.M 0x7c303bc83,.M 0x7d2780c80,.M 0x1cd80c80,.M 0x7d0979062,.M 0x7d0979062,.M 0x7d0979062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,118,357,962,39,963,119,307,373,244,964,547,965,784,537,17,23,132,133,24,63,64,26,66,11,135,27,104,99,100,105,60,61,8,28,71,30,74,76,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,774,368,966,454,967,968,39,969,964,847,458,119,924,306,963,132,970,697,971,17,844,23,459,455,133,24,63,307,64,26,11,135,27,104,99,460,100,105,35,60,461,88,61,456,8,462,457,28,71,30,74,76,79,972,846,973,850,974] [.M 0x7cc418820],.A 3 [512,774,368,118,357,962,39,963,119,307,373,244,964,547,965,784,537,17,23,132,133,24,63,64,26,66,11,135,27,104,99,100,105,60,61,8,28,71,30,74,76,79,779,780,781,776] [.M 0x7cc418820,.M 0x7cc418820],.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [3,42,149,975,976,415] [],.A 4 [152,977,180,978,979,129,183,555,980,13,97,61,14,981,327,101,982,436,373,153,59,126,34,196,960,326,520,188,94,317,983,984,554,16,23,198,199,127,134,479,24,200,63,25,64,65,26,103,10,135,104,99,136,100,137,105,60,36,69,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,955,957,961,985] [.M 0x7d4778c80,.M 0x7d4778c80,.M 0x7d4778c80,.M 0x7c2f3c083,.M 0x7d4778c80,.M 0x7d4778c80,.M 0x7d4778c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d4778c80,.M 0x8b020c41,.M 0x7d4778c80,.M 0x4b020c41,.M 0x7d4778c80,.M 0x7d4778c80,.A 4 [271,545,153,101,430,986,38,987,97,436,373,289,988,164,989,327,558,16,23,198,199,63,25,64,26,103,34,10,135,99,136,100,105,60,68,36,73,74,76,31,32,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [271,545,734,735,153,118,211,2,404,56,737,119,466,123,130,990,739,174,988,210,23,455,195,63,25,64,26,135,99,136,597,100,105,68,456,501,462,457,73,74,76,31,32,79,991] [.M 0x7d241c420],.A 3 [271,545,174,175,0,992,694,548,159,15,88,130,338,123,50,23,195,63,25,64,26,66,135,99,136,100,105,73,74,76,31,32,79,339,993,176] [.M 0x7d2888c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0x7ccb10c80,.M 0xaf20c41,.A 3 [46,951,110,561,219,994,606,995,218,812,571,133,9,996,113,997,11,120,55,475,983,809,2,540,50,189,374,957,811,998,21,17,23,132,24,307,25,64,65,26,135,27,104,136,100,137,105,8,28,29,71,72,30,31,77,32,78,79,80,999] [.A 11 [512,774,664,54,1000,818,62,709,0,823,708,1001,23,63,64,26,105,35,76,79,119,97,74] [],.A 16 [39,1002,234,42,989,714] [],.A 3 [512,774,368,118,132,1003,962,39,1004,306,21,17,244,841,23,133,24,307,64,26,11,135,27,104,100,105,28,70,71,30,79,999,1005,691] [.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x1cd80c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,118,132,1003,962,39,306,27,21,307,244,95,17,23,133,24,64,26,11,135,104,100,105,8,28,70,71,30,79,999] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,774,368,966,17,1003,1006,850,306,460,39,133,697,847,132,157,95,130,458,23,459,455,24,307,64,26,11,135,27,104,100,105,461,8,462,457,28,71,30,79,973,974] [.M 0x7cc418820],.A 3 [512,774,368,118,132,1003,776,39,133,306,21,17,307,244,95,23,24,64,26,11,135,27,104,100,105,8,28,70,71,30,79,780,781] [.M 0x7cc418820,.M 0x7cc418820],.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [1007,827,21,1008,650,1009,317,4,1010,1011,1012,1013,118,452,1014,110,18,1015,1016,123,11,1017,120,1018,1019,121,1020,187,126,981,1021,597,88,56,1022,1023,117,466,1024,215,130,1025,1026,1027,17,458,23,459,119,132,455,133,24,195,63,307,25,64,65,26,128,135,27,1028,104,99,460,136,100,137,105,461,61,456,8,501,462,1029,457,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,1030,955,1031,1032,960,957] [.A 11 [512,774,664,54,1000,818,62,709,0,1033,708,1001,23,63,64,26,105,35,76,79,119,97,74] [],.A 16 [39,1034,234,42,989,714] [],.A 3 [512,774,368,966,454,1035,964,838,458,962,691,119,306,11,598,1036,118,694,1037,842,21,17,23,459,132,455,133,24,195,63,307,64,26,135,27,104,602,99,460,100,105,461,88,456,8,462,457,28,70,71,30,74,76,79,1032,841,1038,1005] [.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x1cd80c80,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,966,454,1035,964,39,458,962,119,306,11,9,598,1036,95,118,694,1037,17,23,459,132,455,133,24,195,63,307,64,26,135,27,104,602,1039,99,460,100,105,461,88,456,8,462,457,28,70,71,30,74,76,79,1032] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,774,368,966,454,1035,964,39,1040,458,119,1041,306,1003,1036,1042,17,1043,118,1044,23,459,132,455,133,24,195,63,307,64,26,11,135,27,104,1039,99,460,100,105,461,88,456,8,462,457,28,70,71,30,74,76,79,1032,1045,1046,1047,1048,1049] [.M 0x7cc418820],.M 0xb0191e1,.A 3 [512,774,368,966,454,1035,964,39,458,962,119,306,11,9,598,1036,95,118,694,1037,780,17,23,459,132,455,133,24,195,63,307,64,26,135,27,104,602,1039,99,460,100,105,461,88,456,8,462,457,28,70,71,30,74,76,79,781,1050,778,776] [.M 0x7cc418820,.M 0x7cc418820],.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [980,654,110,853,856,113,529,651,1051,497,35,2,21,56,652,68,1052,854,655,307,188,957,126,306,27,128,50,60,225,475,1006,660,657,659,17,23,132,133,24,63,25,64,65,26,66,11,135,104,99,136,100,137,105,215,7,88,8,564,69,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,1030,1020] [.A 3 [512,774,368,964,118,454,838,677,132,306,66,95,854,970,1006,17,23,133,24,195,63,307,64,26,11,135,27,104,99,100,105,60,88,8,28,70,71,30,74,76,79,841,1005,690,691] [.M 0x7cc418820,.M 0x7cc418820],.M 0x1cd80c80,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,964,118,454,39,677,132,306,66,9,970,95,1006,854,17,23,133,24,195,63,307,64,26,11,135,27,104,99,100,105,60,88,8,28,70,71,30,74,76,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,774,368,962,306,452,1053,39,1054,602,8,1055,697,853,970,66,118,583,698,17,458,23,459,132,455,133,24,63,307,64,26,11,135,27,104,99,460,100,105,60,461,88,456,462,457,28,70,71,30,74,76,79,999,677,973,850,974,699,847] [.M 0x7cc418820],.M 0xb0191e1,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [152,977,180,867,550,1056,328,19,957,198,719,191,6,1057,499,189,418,199,94,1058,13,16,133,126,67,312,497,701,23,187,479,24,63,25,436,65,26,128,34,10,135,104,99,136,137,105,106,400,36,28,29,72,30,73,75,76,31,77,32,80,955,1020] [.A 11 [271,932,545,54,710,1059,62,709,0,715,708,1060,23,63,64,26,105,35,76,79,119,97,74] [],.M 0x7d441bc20,.M 0x7d441bc20,.A 16 [38,423,1061,42,965,666] [],.A 3 [271,545,174,1,727,1062,123,825,119,15,1063,21,1064,16,23,63,25,26,66,135,99,136,105,73,76,31,32,1020,1065] [.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x4b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.A 4 [271,545,153,101,198,1003,986,38,479,10,13,436,289,159,16,23,199,63,25,26,34,135,99,136,105,36,164,73,76,31,32,1020] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [271,545,335,494,0,110,113,498,1066,119,123,497,739,15,211,23,455,195,63,25,26,50,135,602,99,136,105,88,456,501,457,70,73,76,31,32,1020] [.M 0x7d241c420],.A 3 [271,545,174,0,1067,123,992,176,88,15,338,159,56,23,195,63,25,26,66,135,99,136,105,70,73,76,31,32] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.A 4 [1068,721,13,1069,476,1070,225,1071,1072,961,1018,979,101,1073,1074,180,981,1015,1075,191,34,1076,67,1024,60,999,117,126,1041,18,1077,1078,68,107,361,1079,1080,436,128,646,1081,1082,1083,1084,16,1085,1086,23,97,198,199,455,24,63,540,25,64,65,26,188,10,135,104,1039,99,136,1087,1088,100,137,105,215,461,456,501,36,462,1029,457,564,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,955,1031,1032,960,957] [.A 11 [271,932,545,54,710,1059,62,709,0,1089,708,1060,23,63,64,26,105,35,76,79,119,97,74] [],.M 0x7d441bc20,.M 0x7d441bc20,.A 16 [38,450,1061,42,965,666] [],.A 3 [271,545,734,1090,992,0,50,1091,597,716,844,1092,21,306,15,730,119,174,988,487,23,455,63,25,64,26,66,135,1028,99,136,100,105,456,501,462,457,70,73,74,76,31,32,79,1031] [.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7d441bc20,.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441bc20,.M 0x8b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x4b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x7d441bc20,.A 4 [271,545,153,1093,732,1094,988,38,1085,986,97,479,34,6,515,1095,159,101,944,1096,16,1086,23,198,199,455,63,540,25,436,64,26,10,135,1097,99,759,136,1088,100,105,456,107,501,36,462,457,164,73,74,76,31,32,79,1031] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d441bc20,.A 3 [271,545,734,1098,153,697,1099,2,404,1100,1101,1102,466,195,123,130,1103,1018,1104,23,455,63,25,64,26,135,1028,602,99,136,100,105,456,501,15,462,457,73,74,76,31,32,79,1031,1105] [.M 0x7d241c420],.M 0xb020de1,.A 3 [271,545,1106,1107,153,118,338,2,404,56,1108,66,1018,597,130,1109,602,159,174,1092,23,455,63,25,123,64,26,135,99,136,100,105,88,456,501,462,457,73,74,76,31,32,79,1110,548] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7d441bc20,.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1111,467,180,476,477,1082,183,742,46,13,157,999,361,981,743,327,1112,741,67,479,126,436,120,128,1113,478,16,94,317,196,1114,1115,745,747,23,198,199,134,24,200,63,25,64,65,26,103,34,10,135,104,99,136,100,137,105,215,7,107,36,564,69,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,748] [.M 0x7d441bc20,.A 3 [271,545,174,727,1,728,306,825,119,730,113,988,487,50,547,339,716,23,63,25,64,26,66,135,99,136,100,105,73,74,76,31,32,79,1116] [.M 0x7d2888c80,.M 0x7d2788c80],.M 0x7d441bc20,.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441bc20,.M 0x8b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.M 0x4b020c41,.M 0x7d441bc20,.M 0x7d441bc20,.A 4 [271,545,153,988,101,732,38,756,198,479,103,6,1117,159,1118,327,16,23,199,63,540,25,436,64,26,34,10,135,99,136,100,105,60,107,36,164,73,74,76,31,32,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d441bc20,.A 3 [271,545,734,735,153,118,211,2,404,56,737,119,466,123,130,739,195,159,174,988,210,23,455,63,25,64,26,135,99,136,597,100,105,88,456,501,462,457,73,74,76,31,32,79,685] [.M 0x7d241c420],.M 0xb020de1,.M 0x7d441bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st11 : Vr0 10 (extend rw1 14 8130) 15 sc11 = true := by decide +kernel
private def sc12 : Cert := .A 3 [46,542,561,9,1119,1120,8,19,1121,118,7,1122,120,50,1123,54,21,17,61,15,1124,23,24,25,64,65,26,11,128,27,28,70,29,71,72,30,31,77,32,78,79,80] [.A 15 [39,1125,38,515,1126,33,233] [],.A 15 [38,1125,1121,944,236,1127,647] [],.A 15 [38,1128,1003,1125,1129,236] [],.A 15 [39,1125,234,42,239,149,1130] [],.A 4 [1131,246,1126,225,1132,106,400,314,1133,1121,103,239,1134,1135,129,94,36,1130,1136,16,23,24,25,64,65,26,34,10,61,164,28,29,71,72,30,31,77,32,78,79,80,1137,1138,1139] [.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7ce981062,.M 0x7ce981062,.M 0xb020c41,.M 0x4b020c41,.A 11 [1140,1141,263,1142,267,1143,1144,33,107,62,23,64,118,25,26,10,36,28,31,79,1139] [],.A 11 [1140,1141,263,1142,267,1145,2,1146,54,0,118,1135,548,23,199,63,64,66,99,100,1019,74,24,25,26,10,104,136,105,88,36,71,76,31,79,269,1147] [.M 0x7cc418820],.A 11 [1148,1149,272,1150,276,1151,1152,33,1153,62,23,64,118,65,26,28,78,79,1138,1133,1139] [],.A 11 [1148,1149,272,1150,276,1154,2,1146,54,0,118,1135,1155,23,63,64,66,99,100,1019,74,1156,24,65,26,104,137,105,88,71,76,78,79,1138,1133,269,1157] [.M 0x7cc418820]],.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [46,542,561,9,1119,1120,8,19,1121,118,7,1122,120,50,1123,54,21,17,61,15,1124,23,24,25,64,65,26,11,128,27,28,70,29,71,72,30,31,77,32,78,79,80] [.A 16 [39,1158,230,33,42,1159] [],.A 11 [89,90,1160,1161,1162,1163,1164,1165,1166,0,1119,820,1167,11,23,183,104,105,157,71,132,24,63,64,26,8,28,30,76,79,938] [],.A 11 [89,90,1160,1161,1162,860,752,106,1165,0,1119,1168,1169,23,24,26,94,30,11,35,8,28,71,76,79] [],.A 11 [89,90,1160,1125,87,860,1170,106,1171,118,820,23,64,26,94,105,79,1163,24,28,30] [],.A 11 [89,90,1160,1125,87,91,103,680,35,1172,13,23,64,26,94,79,24,118,28,71,30] [.M 0x7ce989062,.M 0x7ce989062],.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [1173,1160,1174,1175,1119,118,1176,23,26,70] [],.M 0x4a41c020,.M 0x4a41c020,.A 11 [89,90,1160,1125,87,91,541,681,94,102,23,98,64,26,103,100,105,106,95,79,24,104,107,28,71,30] [.M 0x7ce989062,.M 0x7cf120c41],.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41bc20,.M 0x4a41bc20,.A 3 [46,1121,110,561,121,1120,54,122,306,1122,132,654,1177,128,15,19,142,133,50,1178,21,199,126,120,475,17,23,117,127,24,1179,307,1,25,1180,64,65,26,11,135,27,104,136,100,137,105,61,8,28,29,71,72,30,31,77,32,78,79,80,1119,1181,1137,139,140,141,1182] [.A 11 [89,90,1160,1183,1125,87,1184,1185,106,118,144,100,105,23,64,26,28,71,30,79,382] [],.A 11 [89,90,1160,1161,1186,1187,2,1188,1165,752,0,1119,671,1168,1189,23,26,103,94,100,79,132,24,104,99,28,71,30,76,860] [],.A 11 [89,90,1160,1161,1165,2,1189,1190,1191,0,1119,1188,97,183,709,26,103,94,104,105,30,79,1166,23,132,24,63,64,35,28,71,76,382,860] [],.A 11 [89,90,1160,1125,87,686,1190,684,118,1192,864,23,183,26,100,105,79,1163,104,28,30] [],.A 11 [89,90,1160,1183,1125,87,1170,1171,94,118,382,23,105,24,64,26,100,106,28,30,79] [],.A 11 [89,90,1160,1125,87,91,382,681,1193,144,23,98,64,26,103,100,105,106,79,1172,24,104,28,71,30] [.M 0x7ce989062],.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 11 [89,90,1160,1125,87,91,382,681,94,145,23,98,64,26,103,100,105,106,95,79,24,104,107,28,71,30] [.M 0x7ce989062,.M 0x7cf120c41],.M 0x4a41c020,.M 0x4a41c020,.A 11 [89,90,1160,1125,87,91,382,681,1194,145,23,98,64,26,103,100,105,106,79,24,104,61,107,28,71,30,148] [],.A 11 [89,90,1160,1125,87,91,382,681,94,145,23,98,64,26,103,100,105,106,95,79,24,104,107,28,71,30] [.M 0x7ce989062,.M 0x7cf120c41],.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.M 0x4a41bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st12 : Vr0 10 (extend rw1 14 14546) 15 sc12 = true := by decide +kernel
private def sc13 : Cert := .A 3 [575,110,1195,1196,550,1197,56,19,357,1198,54,21,1199,15,1200,126,307,855,1003,49,1201,1202,1203,1204,59,195,970,373,50,475,1205,62,17,23,187,132,117,133,375,134,24,200,1179,63,1,25,64,65,26,66,11,135,27,104,99,136,100,137,105,215,7,60,88,8,564,69,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,81,1206,1207] [.A 15 [39,1208,38,515,1209,761] [],.A 15 [38,81,1210,153,1211,39,236,1212] [],.A 15 [38,1213,1003,81,1214,236] [],.A 15 [39,81,234,42,239,149,1215] [],.A 3 [575,110,1216,550,1196,1197,56,1200,239,121,1217,67,1218,15,122,1199,654,88,1201,21,307,306,225,152,49,467,134,924,50,215,1003,475,1205,1219,62,17,23,132,133,1220,24,63,1,25,1180,64,65,26,66,11,120,135,27,104,99,136,100,137,105,8,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,81,1204,1206,1139,1221,269,250,1222] [.A 11 [89,90,1223,1224,0,1225,675,1226,1227,864,1228,672,1229,99,118,28,1189,23,24,26,27,100,105] [],.A 11 [89,90,1223,1224,0,95,1230,1226,1189,1231,1228,361,1166,23,24,63,64,104,28,1232,133,27,99,100,105,8,74] [],.A 11 [89,90,1223,87,1224,1146,0,1233,1226,1234,23,99,118,361,1235,24,63,64,26,104,100,105,88,74,1206] [],.A 11 [89,90,1223,87,1224,1146,0,277,1226,23,63,64,99,100,118,361,74,268,24,26,104,105,88,28,71,269,250] [],.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 11 [89,90,87,1236,91,62,1146,0,119,94,277,1237,106,681,1238,13,23,63,64,26,99,100,105,76,1239,97,24,66,103,104,88,28,71,30,74,79,1240,250] [.M 0x7cea89062,.M 0x7ce989062,.M 0x7ce989062],.M 0x4a41c020,.M 0x7d0e20c41,.M 0x4a41c020,.M 0x4a41c020,.A 11 [89,90,87,54,91,62,1146,1194,681,0,119,1239,277,1241,106,1242,148,23,97,63,64,26,99,100,105,74,76,79,24,66,104,88,28,71,30,1206,269] [.M 0x7ce989062],.M 0xb0191c1,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d2778c80,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [575,110,1195,1196,550,1197,56,19,357,1198,54,21,1199,15,1200,126,307,855,1003,49,1201,1202,1203,1204,59,195,970,373,50,475,1205,62,17,23,187,132,117,133,375,134,24,200,1179,63,1,25,64,65,26,66,11,135,27,104,99,136,100,137,105,215,7,60,88,8,564,69,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,81,1206,1207] [.A 16 [39,1209,230,33,42,1243] [],.A 11 [89,90,1162,1169,1165,1187,0,675,1244,1245,1186,66,752,672,27,23,24,26,99,100,28,76,671,860,17,119,133,11,104,8,71,30,79] [],.A 11 [89,90,1162,1169,1165,0,183,675,1245,860,676,66,8,686,24,63,64,26,27,104,99,100,105,35,28,30,76,13,17,119,132,133,11,71,79] [],.A 11 [89,90,87,1162,1246,62,686,1233,101,0,1237,1247,682,1163,23,183,26,99,105,106,76,1235,13,119,24,63,64,66,104,100,35,88,30,79] [],.A 11 [89,90,87,1162,91,62,687,0,119,94,689,1237,106,681,1248,13,23,63,64,26,99,100,105,76,1239,97,24,66,103,104,88,28,71,30,74,79,1240,691] [.M 0x7cea89062,.M 0x7ce989062,.M 0x7ce989062],.M 0x7d2780c80,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [1173,87,85,1249,119,149,70,547,1250,23,195,63,26,66,135,99,105,88,76] [],.M 0x4a41c020,.M 0x7d0e20c41,.M 0x4a41c020,.M 0x4a41c020,.A 11 [89,90,87,54,91,62,147,1247,0,119,106,146,1251,95,681,361,1248,23,63,64,26,99,105,76,79,1252,13,24,66,104,100,88,107,28,71,30,74,1253,148] [.M 0x7ce989062,.M 0x7cf120c41],.M 0xb0191c1,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41bc20,.M 0x7d0e20c41,.M 0x4a41bc20,.M 0x4a41bc20,.A 3 [1,49,1061,1195,51,1217,4,1205,1254,1198,1016,1200,118,1219,317,1255,21,134,66,123,1012,458,654,1019,1256,62,117,43,970,1257,597,56,909,130,1258,1259,459,200,120,1260,159,1204,1261,1197,1206,1262,54,17,33,23,132,455,133,24,126,63,307,25,64,65,26,11,128,135,27,1263,104,602,99,460,136,100,137,105,129,461,88,456,8,501,462,1029,457,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,81,1264,1265,1266,1267] [.A 11 [89,90,87,1268,54,1269,62,1270,1238,101,0,1271,118,1272,64,26,76,1273,1274,23,119,24,63,66,99,100,105,71,30,74,79,1275] [],.A 7 [89,90,1276,1277,458,1278,54,1279,101,1280,1281,27,1282,361,1283,455,24,26,135,105,456,28,76,547,17,459,11,104,460,461,457,30] [],.A 11 [89,90,714,0,937,1165,1279,1033,675,1245,1284,676,66,1285,1189,97,183,24,63,64,26,103,27,99,100,105,28,30,76,79,17,119,11,104,35,71,1273,686] [],.A 16 [38,81,180,662,1286,1287] [],.A 11 [89,90,87,1268,54,1192,62,1233,1288,1275,0,1241,183,118,23,26,106,76,1235,24,63,64,66,104,99,100,105,101,30,74,79,1239] [],.A 11 [89,90,87,54,91,62,1275,1193,681,0,119,1253,1272,1241,106,1289,1172,23,97,63,64,26,99,100,105,74,76,79,24,66,104,88,28,71,30,1239,1259] [.M 0x7ce989062],.M 0x7d2780c80,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 11 [89,90,87,54,91,62,1275,1290,0,119,106,1272,1251,95,681,361,1238,23,63,64,26,99,105,76,79,1252,13,24,66,104,100,88,107,28,71,30,74,1253,1273] [.M 0x7ce989062,.M 0x7cf120c41],.M 0x4a41c020,.M 0x7d0e20c41,.M 0x4a41c020,.M 0x4a41c020,.A 1 [89,90,1251,87,583,646,1291,1041,130,1292,196,1293,1294,23,455,63,64,135,99,100,456,462,74,232,24,540,104,602,759,461,88,107,28,71,1259] [],.A 11 [89,90,87,54,91,62,1275,1295,0,119,106,1272,1251,95,681,361,23,63,64,26,99,105,74,76,79,1239,13,97,24,66,104,100,88,107,28,71,30,1253,1259,1273] [.M 0x7ce989062,.M 0x7cf120c41],.M 0xb0191c1,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xaf191c1,.M 0xa41bc20,.M 0x4a41bc20,.M 0x4a41bc20,.M 0x4a41bc20,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st13 : Vr0 10 (extend rw1 14 6866) 15 sc13 = true := by decide +kernel
private def sc14 : Cert := .A 4 [152,287,867,6,1296,1297,36,19,1298,101,160,161,188,94,1299,62,13,16,68,106,1300,23,24,63,25,65,26,67,34,10,164,28,29,72,30,73,75,76,31,77,32,80] [.A 15 [39,1301,1298,1302,1303,956,647] [],.A 15 [39,1304,1003,1301,1305,1303] [],.M 0x7d441b820,.M 0x7d441b820,.A 15 [38,1301,484,1304,1306,0,1307] [],.A 15 [38,1301,1061,42,280,43,151] [],.A 3 [1308,47,1306,317,1309,15,1310,1311,1312,1298,66,280,1313,1314,19,50,8,151,1315,17,23,24,63,25,65,26,11,128,27,28,70,29,72,30,73,75,76,31,77,32,80,1316,1317,1318] [.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7d2780c80,.M 0x7d2780c80,.A 11 [1319,1320,1321,1322,1323,1324,1325,0,88,54,23,63,101,24,26,27,8,28,76,31,1318] [],.A 11 [1319,1320,1321,1322,1323,1326,2,1327,54,0,101,1314,826,23,133,63,64,103,99,100,60,74,24,25,26,27,104,136,105,8,107,28,73,76,79,1328,1329] [.M 0x7cc418820],.M 0xa41c020,.M 0x4a41c020,.A 11 [1330,1331,1332,1333,1334,1335,1336,0,1337,54,23,63,101,65,26,75,76,31,1317,1312,1318] [],.A 11 [1330,1331,1332,1333,1334,1338,2,1327,54,0,101,1314,1339,23,63,64,103,99,100,60,74,1340,25,65,26,136,137,105,107,73,75,76,79,1317,1312,1328,1341] [.M 0x7cc418820]],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441b820,.M 0x7d441b820,.M 0x4af20c41,.M 0x7d441b820,.A 4 [152,287,867,6,1296,1297,36,19,1298,101,160,161,188,94,1299,62,13,16,68,106,1300,23,24,63,25,65,26,67,34,10,164,28,29,72,30,73,75,76,31,77,32,80] [.A 11 [172,173,1342,1343,1344,1345,1346,1347,1348,0,1296,712,1349,34,23,113,136,105,35,73,198,63,25,64,26,36,76,31,32,79,678] [],.A 11 [172,173,1342,1343,1344,751,672,612,1347,0,1296,1350,1351,23,25,26,50,32,34,35,36,73,76,31,79] [],.M 0x7d441b820,.M 0x7d441b820,.A 16 [38,1352,484,0,42,1353] [],.A 11 [172,173,1342,1301,171,751,1354,15,1355,101,712,23,63,26,50,105,76,1345,25,31,32] [],.A 11 [172,173,1342,1301,171,174,66,487,157,1063,21,23,63,26,50,76,25,101,73,31,32] [.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441b820,.M 0x7d441b820,.M 0x4b020c41,.M 0x7d441b820,.A 4 [171,172,1356,1357,1358,35,23,26,164] [],.A 11 [172,173,1342,1301,171,174,175,101,15,338,23,177,63,26,66,99,105,159,76,25,50,136,88,73,31,32,176] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [152,1298,180,867,189,1297,62,190,479,161,198,467,1359,67,106,19,205,199,94,1360,13,133,126,188,196,16,23,187,127,24,1179,63,1,25,1180,436,65,26,34,10,135,104,99,136,137,105,68,36,28,29,72,30,73,75,76,31,77,32,80,1296,1361,1316,201,203,204,1362] [.A 11 [172,173,1342,1343,1363,1364,3,1365,1347,672,0,1296,935,1350,1366,23,26,66,50,99,76,198,25,136,100,73,31,32,79,751] [],.A 11 [172,173,1342,1343,1347,3,1366,1367,1368,0,1296,1365,119,113,708,26,66,50,136,105,76,32,1348,23,198,63,25,64,35,73,31,79,1369,751] [],.M 0x7d441b820,.M 0x7d441b820,.A 11 [172,173,1342,1370,1301,171,1371,1372,15,101,207,99,105,23,63,26,73,76,31,32,1369] [],.A 11 [172,173,1342,1301,171,490,1367,1373,101,1374,755,23,113,26,99,105,76,1345,136,31,32] [],.A 11 [172,173,1342,1375,1301,171,1354,1355,50,101,1369,23,105,63,25,26,99,15,76,31,32] [],.A 11 [172,173,1342,1301,171,174,206,101,1063,487,23,119,177,63,26,99,105,15,76,25,66,136,73,31,32,203] [.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441b820,.M 0x7d441b820,.M 0x4b020c41,.M 0x7d441b820,.M 0x7d441b820,.A 11 [172,173,1342,1301,171,174,206,101,15,1369,23,177,63,26,66,99,105,159,76,25,50,136,88,73,31,32,207] [.M 0x7d2788c80,.M 0x7d241c420],.A 11 [172,173,1342,1301,171,174,206,101,211,1376,23,119,177,63,26,99,105,15,76,25,136,68,88,73,31,32,1369] [],.A 11 [172,173,1342,1301,171,174,206,101,15,1369,23,177,63,26,66,99,105,159,76,25,50,136,88,73,31,32,207] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st14 : Vr0 10 (extend rw1 14 14922) 15 sc14 = true := by decide +kernel
private def sc15 : Cert := .A 4 [575,180,1377,1378,219,1379,361,129,1380,198,62,13,1381,479,19,155,1382,94,394,1383,59,126,540,103,373,1384,54,191,499,1385,436,1117,164,1386,16,23,117,199,134,24,200,63,25,1180,64,65,26,34,10,135,104,99,136,100,137,105,215,7,287,107,36,564,69,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,165,1387,1388] [.M 0x7d441b820,.A 15 [39,165,1389,368,1390,38,1303,1391] [],.A 15 [39,1392,1003,165,1393,1303] [],.M 0x7d441b820,.M 0x7d441b820,.A 15 [38,1394,484,1392,1395,0] [],.A 15 [38,165,1061,42,280,43,1396] [],.A 4 [575,180,1397,219,1377,1379,361,155,280,189,1398,128,1381,479,1399,1382,467,94,159,1400,13,924,46,107,59,198,191,188,164,1003,1383,1386,1401,1402,54,16,23,187,199,375,24,200,1179,63,1,25,436,64,65,26,103,34,10,135,104,99,136,100,137,105,215,19,36,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,165,1387,1318,1328,1403] [.A 11 [172,173,1404,1405,1406,1407,33,675,1408,1409,1410,672,1366,1411,99,935,23,25,26,100,107,73,31] [],.A 11 [172,173,1404,1405,1406,159,33,1230,1412,1366,1410,56,1348,23,63,25,64,136,31,1413,199,10,99,100,105,36,74] [],.M 0x7d441b820,.A 11 [172,173,1404,171,1405,1327,0,1414,101,1415,23,100,56,1416,1406,63,25,64,26,99,136,105,107,74,1417] [],.A 11 [172,173,1404,171,1405,1327,0,101,1418,23,63,64,99,100,56,74,1419,1406,25,26,136,105,107,73,31,1328,1403] [],.M 0x7d441b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441b820,.M 0x8b020c41,.M 0x7d441b820,.M 0x7d441b820,.M 0x4b020c41,.M 0x7d441b820,.M 0x7d441b820,.A 11 [172,173,171,1420,174,54,1421,0,97,1327,1422,50,35,1423,21,23,63,64,26,99,100,105,79,1424,1418,119,198,25,66,103,136,101,107,73,74,76,31,32,179,1403] [.M 0x7d2888c80,.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7d441b820,.A 11 [172,173,171,54,174,62,1421,1425,101,0,97,1253,209,1422,15,1426,1314,23,119,63,64,26,99,100,105,74,76,79,25,103,136,107,73,31,32,1424,1328] [.M 0x7d2788c80],.M 0xb020dc1,.M 0x7d441b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d441b820,.M 0x7d441b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441b820,.M 0x8af20c41,.M 0x7d441b820,.M 0x7d441b820,.M 0x4af20c41,.M 0x7d441b820,.M 0x7d441b820,.A 4 [575,180,1377,1378,219,1379,361,129,1380,198,62,13,1381,479,19,155,1382,94,394,1383,59,126,540,103,373,1384,54,191,499,1385,436,1117,164,1386,16,23,117,199,134,24,200,63,25,1180,64,65,26,34,10,135,104,99,136,100,137,105,215,7,287,107,36,564,69,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,165,1387,1388] [.M 0x7d441b820,.A 11 [172,173,1344,1351,1347,1364,33,675,1427,1428,1363,103,752,672,10,23,25,26,99,100,31,79,935,751,16,97,199,34,136,36,73,76,32] [],.A 11 [172,173,1344,1351,1347,33,918,675,1428,751,676,103,36,490,63,25,64,26,10,99,136,100,105,35,31,32,79,21,16,97,198,199,34,73,76] [],.M 0x7d441b820,.M 0x7d441b820,.A 16 [38,1395,484,0,42,1429] [],.A 11 [172,173,171,1344,1430,54,490,1414,681,0,1422,1431,488,1345,23,113,26,100,105,15,79,1416,21,97,63,25,64,103,99,136,35,107,76,32] [],.A 11 [172,173,171,1344,174,54,727,0,97,942,1422,50,35,1423,21,23,63,64,26,99,100,105,79,1424,445,119,198,25,66,103,136,101,107,73,74,76,31,32,179,449] [.M 0x7d2888c80,.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7d441b820,.M 0x7d441b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441b820,.M 0x8b020c41,.M 0x7d441b820,.M 0x7d441b820,.M 0x4b020c41,.M 0x7d441b820,.M 0x7d441b820,.A 4 [1432,171,169,1433,97,43,164,540,1093,3,23,64,26,103,135,100,105,107,79] [],.M 0x7d441b820,.A 11 [172,173,171,54,174,62,1434,1423,101,0,97,1357,159,15,209,23,119,63,64,26,99,100,105,107,76,79,1253,210,21,113,25,103,136,88,73,74,31,32,211] [.M 0x7d2788c80,.M 0x7d241c420],.M 0xb020dc1,.M 0x7d441b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d441b820,.A 4 [1435,1383,234,1378,51,1436,1071,1386,1437,1380,1075,155,101,1401,225,1438,13,200,103,191,1018,1085,467,60,1439,54,187,149,1117,1039,1077,361,646,1440,1441,1016,1086,370,120,759,1260,215,1387,1442,1379,1382,1443,62,16,0,23,117,198,199,455,24,63,25,436,64,65,26,34,10,135,1444,1263,104,99,136,1088,100,137,105,461,61,456,107,501,36,462,1029,457,28,29,71,72,30,73,74,75,76,31,77,32,78,79,80,165,1445,1446,1447,1448] [.M 0x7d441b820,.A 7 [173,172,1422,1449,1450,1451,101,1452,674,1453,708,1454,1455,676,33,455,25,26,135,602,105,456,73,76,1456,1085,34,136,501,32,1447] [],.A 11 [172,173,1089,666,674,1347,1450,33,675,1428,1457,676,103,1458,1366,119,113,63,25,64,26,66,10,99,100,105,76,31,32,79,16,97,34,136,35,73,1459,490] [],.M 0x7d441b820,.M 0x7d441b820,.A 11 [172,173,171,1460,54,1461,62,1462,1423,681,0,1463,101,1464,63,26,79,1459,1465,23,97,25,64,103,99,100,105,73,74,76,32,1466] [],.A 16 [39,165,110,662,1467,1468] [],.A 11 [172,173,171,1415,54,1374,62,1414,1469,1470,0,1422,113,101,23,26,15,79,1416,63,25,64,103,99,136,100,105,118,74,76,32,1424] [],.A 11 [172,173,171,54,174,62,1471,942,101,0,97,1424,445,1422,15,1472,1459,23,119,63,64,26,99,100,105,74,76,79,25,103,136,107,73,31,32,1417,1441] [.M 0x7d2788c80],.M 0x7d441b820,.M 0x7d441b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d441b820,.M 0x8b020c41,.M 0x7d441b820,.M 0x7d441b820,.M 0x4b020c41,.M 0x7d441b820,.M 0x7d441b820,.M 0x7d441b820,.A 11 [172,173,171,54,174,62,1471,1423,101,0,97,1357,159,15,1464,23,119,63,64,26,99,100,105,107,76,79,1253,1466,21,113,25,103,136,88,73,74,31,32,1459] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7d441b820,.A 1 [172,173,1357,171,583,130,1473,466,646,1103,475,1474,1475,23,455,63,64,135,99,100,456,462,74,1476,195,25,602,759,136,88,107,501,73,31,1441] [],.A 11 [172,173,171,54,174,62,1471,1469,101,0,1470,1357,113,159,23,119,177,63,64,26,99,105,118,74,76,79,1424,1464,25,103,136,100,88,15,73,31,32,1253,1441,1459] [.M 0x7d2788c80,.M 0x7d241c420],.M 0xb020dc1,.M 0x7d441b820,.M 0x7d441b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xaf20dc1,.M 0x7d441b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st15 : Vr0 10 (extend rw1 14 6858) 15 sc15 = true := by decide +kernel
private def sc0 : Cert := .A 6 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] [sc1,sc2,sc3,sc4,sc5,sc6,sc7,sc8,sc9,sc10,sc11,.M 0xae20c41,sc12,sc13,sc14,.M 0xa41b820,sc15]
set_option maxHeartbeats 16000000 in
private theorem st0 : Vr0 11 rw1 14 sc0 = true := by
  refine verify_ask_split (surv := [15040,16320,6864,15056,6856,15048,6850,15042,16066,15298,8130,14930,14546,6866,14922,14538,6858]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st1,st2,st3,st4,st5,st6,st7,st8,st9,st10,st11,(by decide +kernel : Vr0 10 (extend rw1 14 14930) 15 (.M 0xae20c41) = true),st12,st13,st14,(by decide +kernel : Vr0 10 (extend rw1 14 14538) 15 (.M 0xa41b820) = true),st15⟩
private def r0c0 : Cert := .A 0 [0,1,2,3,4,5] [sc0]
set_option maxHeartbeats 16000000 in
private theorem r0t0 : Vr0 12 rw0 13 r0c0 = true := by
  refine verify_ask_split (surv := [37]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  exact st0
private def rw2 : Rows := seedRowsMissed [0,1,1,4,5,5,5]
private def rw3 : Rows := extend rw2 13 36
private def sc17 : Cert := .A 14 [1492,1477,39,1493,41] []
private theorem st17 : Vr0 10 (extend rw3 14 7872) 15 sc17 = true := by decide +kernel
private def sc18 : Cert := .A 6 [1479,127,70,1480,1481,35,1482,1483,14,1484,1485,439,66,189,1486,23,63,25,26,1487,1488,135,136,105,88,31,32,520,1489,1490,1491] [.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st18 : Vr0 10 (extend rw3 14 16320) 15 sc18 = true := by decide +kernel
private def sc19 : Cert := .A 14 [2,42,1494,1495,1496,1497] [.M 0xa41bc20]
private theorem st19 : Vr0 10 (extend rw3 14 3792) 15 sc19 = true := by decide +kernel
private def sc20 : Cert := .A 3 [550,1435,1498,1480,1499,1500,287,1501,520,189,1502,1503,18,909,1504,1505,1506,1507,119,307,1487,67,23,187,127,134,1179,63,25,64,65,26,1508,66,135,99,136,100,137,105,35,88,564,70,73,74,75,76,31,77,32,78,79,80,1509,1510] [.M 0x7d0971062,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7d2778c80,.M 0x7d0971062,.M 0x7d0971062,.M 0x7d0971062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [550,1435,1498,1480,1499,1500,287,1501,520,189,1502,1503,18,909,1504,1505,1506,1507,119,307,1487,67,23,187,127,134,1179,63,25,64,65,26,1508,66,135,99,136,100,137,105,35,88,564,70,73,74,75,76,31,77,32,78,79,80,1509,1510] [.M 0x7d0971062,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d2780c80,.M 0x7d0971062,.M 0x7d0971062,.M 0x7d0971062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [83,84,85,86,1511,2,195,307,135,99] [],.M 0x4a41c020,.M 0x4a41c020,.A 10 [89,90,84,1511,944,2,1512,1513,54,18,479,583,1514,1127,135,99,100,1515,101,456,462,74,147,23,455,63,64,26,105,457,164,1516,76,79,1517,1518,1519] [.M 0x7cea89062,.M 0x7cf120c41],.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41bc20,.M 0x4a41bc20,.A 3 [550,1520,1521,1494,1522,1523,1524,1525,1526,1502,1444,18,1527,844,129,121,1528,1529,1499,1501,1530,1531,1508,1024,1532,1533,1487,215,1500,1534,1535,1498,1507,1016,23,119,187,455,63,25,64,65,26,66,67,135,500,602,99,1007,136,100,137,105,35,461,88,456,501,462,1029,457,564,70,1484,73,74,75,76,31,77,32,78,79,80,1509,1510,1504,1536,1537,1538,1259,1539] [.M 0x7d0971062,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d2780c80,.M 0x7d0971062,.M 0x7d0971062,.M 0x7d0971062,.M 0x7d0971062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 10 [89,90,84,1511,944,2,1540,1513,54,18,479,583,1541,1127,135,99,100,1515,101,456,462,74,1275,23,455,63,64,26,105,457,164,1516,76,79,1517,1518,1542] [.M 0x7cea89062,.M 0x7cf120c41],.M 0x4a41c020,.M 0x4a41c020,.A 10 [89,90,84,1511,944,2,1540,1543,1513,54,18,1544,646,1545,520,135,1546,99,100,456,462,583,74,23,455,1127,63,64,26,105,457,1516,76,79] [],.A 10 [89,90,84,1511,944,2,1540,1513,54,18,479,583,1541,1127,135,99,100,1515,101,456,462,74,1275,23,455,63,64,26,105,457,164,1516,76,79,1517,1518,1542] [.M 0x7cea89062,.M 0x7cf120c41],.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41bc20,.M 0xa41bc20,.M 0x4a41bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st20 : Vr0 10 (extend rw3 14 7888) 15 sc20 = true := by decide +kernel
private def sc21 : Cert := .A 14 [1495,42,1547,2,1548,1497] [.M 0x7c4773c80]
private theorem st21 : Vr0 10 (extend rw3 14 3784) 15 sc21 = true := by decide +kernel
private def sc22 : Cert := .A 4 [47,662,1549,1550,1479,479,287,200,1551,1552,1491,1127,1508,189,1515,1553,101,1554,127,191,1483,67,23,187,134,1179,63,25,64,65,26,18,1485,135,99,136,100,137,105,215,1490,1481,564,164,73,74,75,76,31,77,32,78,79,80,1509,1555] [.M 0x7da770c80,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7da770c80,.M 0x7da770c80,.M 0x7da770c80,.M 0x7da770c80,.M 0x7c2e3bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da770c80,.M 0x8af20c41,.M 0x7da770c80,.M 0x7da770c80,.M 0x4af20c41,.A 4 [47,662,1549,1550,1479,479,287,200,1551,1552,1491,1127,1508,189,1515,1553,101,1554,127,191,1483,67,23,187,134,1179,63,25,64,65,26,18,1485,135,99,136,100,137,105,215,1490,1481,564,164,73,74,75,76,31,77,32,78,79,80,1509,1555] [.M 0x7da770c80,.M 0x7c2e3c083,.M 0x7c2e3c083,.M 0x7da770c80,.M 0x7da770c80,.M 0x7da770c80,.M 0x7da770c80,.M 0x7c2e3c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da770c80,.M 0x8b020c41,.M 0x7da770c80,.M 0x7da770c80,.M 0x4b020c41,.A 4 [1556,168,1557,1558,171,1495,1516,191,135,100] [],.A 10 [172,1559,168,171,1560,2,1561,1562,54,18,466,1500,1563,844,5,135,99,100,456,462,1527,74,1564,119,195,136,105,501,457,1484,73,76,31,32,79,1565,1518] [.M 0x7d2888c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [47,1566,1567,1547,1568,479,1569,1570,1571,1551,1476,1508,757,126,1546,68,1572,1127,1549,1554,1573,1574,191,18,1024,187,1575,101,909,1576,1550,1552,1532,23,455,134,63,25,64,65,26,1483,1485,67,135,1577,1578,1039,99,1007,136,100,137,105,1515,215,1490,1481,461,456,501,462,1029,457,164,1491,73,74,75,76,31,77,32,78,79,80,1509,1555,1553,1579,1580,1581,1582] [.M 0x7da770c80,.M 0x7c2e3c083,.M 0x7c2e3c083,.M 0x7da770c80,.M 0x7da770c80,.M 0x7da770c80,.M 0x7da770c80,.M 0x7da770c80,.M 0x7c2e3c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da770c80,.M 0x8b020c41,.M 0x7da770c80,.M 0x7da770c80,.M 0x7da770c80,.M 0x4b020c41,.A 10 [172,1559,168,171,1560,2,1583,1562,54,18,466,1500,1584,844,5,135,99,100,456,462,1527,74,1585,119,195,136,105,501,457,1484,73,76,31,32,79,1565,1518] [.M 0x7d2888c80,.M 0x7d241c420],.A 10 [172,1559,168,171,1560,2,1583,1586,1562,54,18,1500,844,5,466,135,99,100,456,462,1527,74,1585,1587,195,136,105,501,457,1484,73,76,31,32,79,1588] [],.A 10 [172,1559,168,171,1560,2,1583,1562,54,18,466,1500,1584,844,5,135,99,100,456,462,1527,74,1585,119,195,136,105,501,457,1484,73,76,31,32,79,1565,1518] [.M 0x7d2888c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st22 : Vr0 10 (extend rw3 14 7880) 15 sc22 = true := by decide +kernel
private def sc23 : Cert := .A 14 [989,1477,2,1589] []
private theorem st23 : Vr0 10 (extend rw3 14 3778) 15 sc23 = true := by decide +kernel
private def sc24 : Cert := .A 3 [212,1590,647,855,1480,1591,218,219,1011,1592,35,1487,129,1500,134,1593,909,1594,1595,2,1596,586,1597,23,63,25,64,65,26,66,135,99,136,100,137,105,88,564,69,70,550,1484,73,74,75,76,31,77,32,78,79,80,1598,1599] [.A 15 [39,1600,230,42,1601,232,1602] [],.A 15 [1477,662,1603,1604,1605,18,1493,1606] [],.A 15 [1495,42,1547,1607,1608,1609] [],.A 15 [1477,662,39,1610,1607,59,239] [],.A 9 [242,1611,1220,1612,1491,1601,35,246,1613,121,1614,1615,1616,1485,1617,1500,70,23,64,26,135,136,100,137,105,129,31,32,78,79,80,1598,1618,25,65,1483,1490,1481,189] [.M 0x7cc418820,.M 0x7c2f3c083,.M 0x7ce981062,.M 0x7ce981062,.M 0x7c2f3c083,.M 0x7dc880c80,.A 10 [253,254,1619,1620,1621,1622,1623,260,54,1611,1612,195,135,99,100,105,74,76,1624,262,23,63,136,88,70,1491,73] [],.M 0x7cca10c80,.M 0x7cc778c80,.M 0x7cc778c80,.M 0x8b020c41,.A 10 [263,264,242,1625,1626,267,2,1627,54,18,268,1628] [.M 0x7cca10c80,.M 0x7cc778c80,.M 0x7cc778c80,.M 0x7cc778c80],.M 0xb020c41,.A 10 [271,272,1629,1630,1631,276,1597,2,1632,54,18,1633,1146,135,99,100,456,462,1527,74,1634,23,119,455,63,64,105,457,164,76,79] []],.M 0x7dc878c80,.A 15 [1477,1603,1604,18,989,1635] [],.A 4 [1636,1637,1479,961,1603,1591,479,1638,1639,924,1011,515,1595,1483,1490,101,1594,187,191,189,1640,23,63,25,64,26,1485,135,99,136,100,137,105,1515,564,164,1491,73,74,75,76,31,77,32,78,79,80,1599,1641] [.M 0x7da778c80,.M 0x7ce981062,.M 0x7da778c80,.M 0x7da778c80,.M 0x7d0981062,.M 0x7da778c80,.M 0x7da778c80,.M 0x7da778c80,.M 0xb020c41,.M 0x7cf020c41,.M 0x7cf020c41,.M 0x7d1020c41,.M 0x7d1020c41],.M 0x7dc878c80,.A 4 [212,1603,647,1642,1479,479,1614,1640,662,1643,1491,733,564,1595,1483,101,1594,2,187,191,1485,189,1644,1645,23,375,63,25,64,65,26,135,99,136,100,137,105,215,1490,1481,164,73,74,75,76,31,77,32,78,79,80] [.M 0x7da878c80,.M 0x7c2f44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da878c80,.M 0x8b020c41,.M 0x4b020c41,.A 8 [271,1646,1647,1648,1649,434,1623,2,1625,307,135,99,1527,1650,23,100,105,70,74,76,79] [],.A 8 [271,1646,1647,733,1651,18,1652,1650,1527,305,1633,1653,135,99,1654,461,456,1623,23,455,63,602,460,100,105,88,462,457,70,74,76,79] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [1495,1607,247,54,1477,309] [],.A 4 [212,1603,647,1655,1656,1093,1614,218,1479,1657,1490,479,1495,1658,1594,791,1533,101,313,134,1483,196,1659,23,126,63,25,64,65,26,1485,135,99,136,100,137,105,215,1481,1491,73,74,75,76,31,77,32,78,79,80,1660] [.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d2778c80,.M 0x4b020c41,.M 0x7d2778c80,.M 0x7d2778c80,.A 4 [320,321,271,1661,1662,989,1663,1515,164,23,1494,64,135,100,105,79,1664] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [1495,42,1547,1607,1608,1665] [],.A 4 [212,1603,647,1666,1667,1093,1614,218,1668,129,1490,479,1595,466,66,189,1594,1669,791,1494,215,101,196,1659,2,23,63,25,64,65,26,1485,135,99,136,100,137,105,68,1481,564,1491,73,74,75,76,31,77,32,78,79,80,1670] [.M 0x7da778c80,.M 0x7c2f3c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da778c80,.M 0x8b020c41,.M 0x7da778c80,.M 0x7da778c80,.A 4 [1646,320,1671,1666,1637,1597,1672,1673,135,99,100,74] [],.A 7 [271,1646,1674,1675,18,320,1649,1676,1652,1677,602,1678,135,99,460,461,456,1484,1679,23,455,134,63,136,105,88,501,457,70,73,76,32,1680] [.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [1611,1681,242,733,1011,1527,70,1682,1487,924,1591,66,583,1484,744,1623,23,134,63,307,64,26,135,99,136,100,137,105,35,88,73,74,75,76,32,79,80] [.M 0x7dc880c80,.A 10 [253,343,344,345,1621,54,195,479,135,99,1624,23,63,136,105,88,70,1491,73,76] [],.A 16 [1495,1683,1684,54,1477,348] [],.A 10 [253,349,345,350,351,352,1685,101,1597,1686,54,164,583,135,99,100,1687,23,63,64,26,136,105,1484,74,76,1688] [.M 0x7cc418820],.M 0xa41c020,.A 10 [253,343,1611,1621,1622,2,1649,493,54,18,1689,375,135,99,105,1490,456,457,76,23,455,134,63,26,66,500,602,136,35,88,501,70,1491,73,32,1690] [.M 0x7cc418820,.M 0x7cc418820],.A 10 [253,360,349,350,351,1685,944,1649,1686,54,1612,757,583,1127,135,1577,99,100,101,456,462,1633,1691,23,455,63,64,26,1483,105,1490,457,164,74,76,32,79,1623,1692] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]],.M 0x4a41bc20,.M 0x4a41bc20,.A 3 [1611,242,1693,1694,1695,1506,1520,1696,1484,368,1623,1697,70,1682,466,1487,1698,1531,66,1699,583,1614,1615,2,1700,1016,23,455,1220,63,64,26,1485,135,602,99,136,100,137,105,35,461,88,456,501,462,1029,457,73,74,75,76,31,32,78,79,80,1594,1538,1528,1259,1539] [.M 0x7dc880c80,.A 10 [253,345,350,1611,1701,377,1597,1686,1600,1633,1702,1703,101,1704,380,135,462,164,583,1614,1275,1705,455,63,26,99,136,105,1500,456,457,74,76,31,79,1542,1706] [],.A 10 [253,345,350,1611,377,380,944,1600,1612,1540,1686,1623,1506,646,1545,1127,135,100,462,743,23,455,63,64,26,99,136,105,35,215,456,501,457,74,76,31,79,1538,1688] [.M 0x7cc418820],.A 10 [253,360,349,350,1707,1597,944,54,380,1540,1623,377,164,1542,1686,1127,135,1577,100,462,583,23,455,63,64,26,99,105,1490,101,456,457,74,76,32,79,1275] [.M 0x7cc418820,.M 0x7cc418820],.A 10 [253,1620,1708,1621,1622,1611,1633,1623,1709,2,1710,1597,1577,54,439,466,1483,66,135,99,100,105,456,462,457,74,76,79,1617,1711,455,63,26,1485,500,1578,602,136,1490,501,1491,73,31,32,1689] [.M 0x7cc418820,.M 0x7cc418820],.A 10 [253,360,350,1611,377,380,944,1600,1612,1540,1686,1485,1623,646,1545,1712,1127,135,1577,100,462,583,23,455,63,64,26,99,105,1490,456,457,74,76,32,79,1713] [],.A 10 [253,360,1714,350,1715,1597,944,1255,380,1540,1623,377,164,1542,1686,1127,1485,135,100,462,583,23,455,63,64,26,1577,99,105,101,456,457,74,76,32,79,1275] [.M 0x7cc418820,.M 0x7cc418820]],.M 0x4a41bc20,.M 0xa41bc20,.M 0x4a41bc20,.A 4 [212,1603,394,647,1093,1716,1614,1491,1483,1717,1718,134,159,1594,1682,2,101,1719,1660,1,1485,743,1599,1597,1720,23,1220,191,63,25,64,65,26,135,99,136,100,137,105,215,1490,1481,1721,73,74,75,76,31,77,32,78,79,80] [.M 0x7d241bc20,.M 0x7d241bc20,.A 16 [1477,1722,39,1723,1724,1478] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241bc20,.M 0x7d241bc20,.M 0x4b020c41,.M 0x7d241bc20,.M 0x7d241bc20,.A 13 [271,405,1625,1725,320,1612,1500,1486,135,100,105,1515,79,2,136,1484,31,32] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 13 [1726,1693,1727,1591,1491,1728,1729,1730,1612,1731,1490,1594,1682,1732,134,1659,307,1485,135,99,136,100,137,105,1481,73,74,75,76,32,79,80,1599,1733,1494,187,1483,1721,31,77,78] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7cc418820,.M 0x7cc418820,.A 16 [1495,1607,247,39,1734,348] [],.A 3 [1735,351,1729,1736,349,1737,1506,1738,307,135,136,100] [],.A 10 [420,320,1729,1739,1740,1741,1591,1649,1742,1515,135,99,105,76,1595,1127,137,75,80] [.M 0x7cc418820,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80],.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7cc418820,.M 0x7cc418820,.A 3 [360,1729,1736,351,1670,1743,1738,1577,1534,200,135,100,1490,461,462,32] []],.M 0xa41bc20,.A 4 [1603,744,1566,1719,1744,1745,1694,479,1746,924,1483,1577,1595,1435,1444,757,1747,374,1594,1748,68,196,1749,1750,2,466,1485,1024,101,1751,1614,1659,1752,0,1476,1532,23,455,1220,375,63,25,64,65,26,135,1578,99,136,100,137,105,215,1490,1481,461,456,501,462,1029,457,1491,73,74,75,76,31,77,32,78,79,80,1598] [.M 0x7da41bc20,.M 0x7dcf44083,.M 0x7dcf44083,.A 10 [271,1753,1647,1754,1755,54,1625,1671,479,1487,493,1756,1757,127,135,99,136,456,501,1506,73,1693,26,66,500,100,105,35,1490,462,457,1491,74,76,31,32,1623,1758,1759,1760,1761] [.M 0x7cc418820,.M 0x7c313c083],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x8b020c41,.M 0x7da41bc20,.M 0x4b020c41,.A 8 [271,1647,1648,1649,1762,1651,1671,1633,1592,500,1763,135,99,460,105,461,456,457,1527,76,23,1494,455,26,1654,100,35,462,70,74,79,1623] [],.A 8 [271,1647,1651,1607,1671,1698,1764,1623,1592,35,1644,454,1597,662,1654,135,104,99,105,461,456,457,28,30,76,23,455,24,63,26,66,11,27,500,602,460,100,88,8,462,70,71,74,79] [],.M 0xb020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1603,744,1566,1765,1766,1767,1612,646,1768,1769,1483,1577,1719,564,1655,757,1614,1435,1016,1533,159,1770,1771,1751,1623,2,370,1485,196,434,1659,1772,0,1532,23,455,375,63,25,64,65,26,135,1444,1578,1024,99,136,1773,100,137,105,35,1490,1481,461,456,501,462,1029,457,1491,73,74,75,76,31,77,32,78,79,80,1599,1710] [.M 0x7d241bc20,.M 0x7d241bc20,.M 0x7d241bc20,.A 16 [1477,1774,39,1723,1775,1478] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241bc20,.M 0x4b020c41,.M 0x7d241bc20,.M 0x7d241bc20,.M 0x7d241bc20,.A 13 [271,405,1625,1725,320,1612,1523,1486,1750,1500,135,100,105,461,462,457,1776,79,2,136,501,31,32] [],.M 0x7d241bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.A 4 [1603,744,1566,1719,1670,1777,1694,479,1778,1696,1533,1483,1577,1078,1024,1595,1077,159,1591,1668,43,1773,101,1623,1779,0,437,1485,909,646,1749,1780,1781,1016,23,455,63,25,64,65,26,135,1578,1039,99,136,1782,100,137,105,1490,1481,461,456,501,462,1029,457,189,1491,73,74,75,76,31,77,32,78,79,80] [.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.A 16 [1477,1783,1784,1785,1786,54] [],.A 10 [271,1753,320,1729,1787,1671,1597,2,1788,54,18,1633,1789,1790,479,135,99,456,462,1506,1614,1791,100,105,501,457,73,76,79] [],.A 10 [271,1753,320,1729,1787,1671,1597,2,1756,54,18,1633,1788,479,135,99,100,456,462,74,1614,1792,136,105,501,457,73,76,31,79] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x8b020c41,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.A 4 [1671,320,1670,1637,1633,1612,662,1071,479,1477,1673,135,99,100,105,461,456,462,457,74,76,79,1623] [],.A 7 [271,1674,1675,1607,320,452,1676,1698,1793,1649,133,66,460,1678,35,1776,191,370,135,104,602,99,105,461,456,457,28,30,76,1794,23,455,24,1795,63,26,11,27,500,1577,136,88,8,501,70,29,73,32,1588] [.M 0x7d2788c80,.M 0x7d241c420],.M 0xb020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st24 : Vr0 10 (extend rw3 14 7874) 15 sc24 = true := by decide +kernel
private def sc25 : Cert := .A 6 [1479,1220,1480,496,1491,88,1795,1483,1515,743,307,1516,1485,66,164,439,1796,1487,1488,300,23,63,25,64,26,135,136,100,105,1490,1481,31,32,79,520,35,70] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [550,1797,662,1798,1799,1480,1506,1719,1800,287,70,18,1801,1500,1676,302,187,1802,1487,67,189,1803,989,23,119,647,63,25,64,65,26,66,135,99,136,100,137,105,35,215,88,73,74,75,76,31,77,32,78,79,80,553,1804] [.M 0x7c3043c83,.M 0x7ce979062,.M 0x7d2780c80,.M 0x7ce979062,.M 0x1c880c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 8 [512,513,514,520,515,646,101,307,23,63,26,135,99,105,76,119,195,66,35,88,70] [],.M 0x4a41c020,.A 3 [512,513,516,1593,844,39,1805,497,1806,460,662,1529,35,1807,1490,1803,1798,23,459,119,455,375,63,25,26,66,135,500,602,99,136,105,461,88,456,501,457,70,73,76,32,989,1808,601] [.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2,42,1494,1809,1810,1665] [],.A 3 [550,1797,1811,662,1480,1506,1719,287,1812,70,1804,18,189,300,1500,1813,1593,1487,67,227,1814,1803,23,119,187,134,63,25,64,65,26,1508,66,135,99,136,100,137,105,35,88,73,74,75,76,31,77,32,78,79,80,586] [.M 0x7d0979062,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7d2780c80,.M 0x7d0979062,.M 0x1c880c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [534,535,514,1815,1816,538,647,307,135,99,100,74] [],.M 0x4a41c020,.M 0x4a41c020,.A 9 [512,534,1815,1508,514,535,1661,191,1817,1519,1516,293,135,1773,100,461,462,164,1818,23,455,307,64,26,1578,1077,136,105,1515,1481,501,457,1491,31,79] [.M 0x7cf120c41],.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1003,662,1642,733,1479,479,287,126,1819,1645,1643,1809,1797,1490,187,1483,101,1516,300,191,67,434,1820,23,375,63,25,64,65,26,18,1485,135,99,136,100,137,105,1515,215,1481,189,164,73,74,75,76,31,77,32,78,79,80,1669] [.M 0x7da878c80,.M 0x7da878c80,.M 0x7da878c80,.M 0x7da878c80,.M 0x7c2f44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da878c80,.M 0x7da878c80,.M 0x7da878c80,.M 0x8b020c41,.M 0x4b020c41,.A 4 [271,1821,662,733,1477,1491,479,1637,466,1483,1485,1516,375,191,135,99,136,100,105,1515,1490,1481,73,74,76,31,32,79,1822] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [271,1821,1560,1561,54,1,1823,1824,466,1484,195,1534,1679,1529,1500,1825,459,119,135,99,136,100,105,461,456,501,462,457,73,74,76,31,32,79,586,1822,1563] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [1495,42,1547,2,1826,989,1665] [],.A 4 [47,632,1479,744,1668,924,646,287,586,1827,1828,1508,300,1483,67,1533,101,1829,127,1485,189,1669,23,134,191,63,25,64,65,26,18,135,99,136,100,137,105,1515,1490,1481,564,1491,73,74,75,76,31,77,32,78,79,80,434,553] [.M 0x7da778c80,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7da778c80,.M 0x7da778c80,.M 0x7da778c80,.M 0x7c2f3c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da778c80,.M 0x8b020c41,.M 0x7da778c80,.M 0x7da778c80,.M 0x4b020c41,.A 4 [320,1830,271,733,662,479,1831,1127,1477,191,135,99,100,105,1515,74,76,79] [.M 0x7cc418820],.A 4 [320,1830,271,733,479,662,1831,1071,1546,1832,1127,1477,135,99,100,105,1515,461,456,462,457,74,76,79,1833] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0xaf20c41,.A 3 [550,1797,287,1480,1834,1835,70,18,300,1836,127,200,129,1500,1837,1487,66,215,189,1534,23,63,25,64,65,26,1508,135,136,100,137,105,35,88,31,77,32,78,79,80,989,1838] [.A 16 [39,567,1839,569,1477,1840] [],.A 3 [512,513,1435,1593,70,1841,2,1484,1532,66,1842,23,63,307,25,26,1487,135,136,105,35,88,32,593] [.M 0x7cc418820,.M 0x7cc418820],.M 0x1c880c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 8 [512,513,514,70,515,520,66,23,63,307,26,135,105,35,88] [],.A 3 [512,513,516,1593,1435,500,1807,1484,39,602,307,1487,66,1843,497,23,455,63,25,26,135,460,136,1529,105,35,461,88,501,457,70,32,1808,601] [.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [43,1634,1520,702,1844,1523,1845,696,1257,1480,0,1012,1527,1719,1846,553,1847,1848,1529,70,1849,18,1487,1097,300,1850,1532,459,119,200,1435,1500,1534,1851,23,455,375,134,195,63,25,64,65,26,66,135,500,602,1024,99,460,136,100,137,105,35,215,461,88,456,501,462,1029,457,564,1484,73,74,75,76,31,77,32,78,79,80,1852,586,1853] [.A 16 [39,567,1854,569,1477,1840] [],.A 3 [512,513,516,1593,844,589,1855,497,460,1487,35,1484,1856,459,1676,1857,1858,23,119,455,195,63,307,25,26,66,135,500,602,99,136,105,461,88,456,501,457,70,73,76,32,1846,1859,593,1842] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cef20c41,.M 0x1c880c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 8 [512,513,514,479,460,515,757,458,35,459,88,23,455,63,307,26,135,99,105,461,456,457,70,76,844,119,520,195,66,500,602] [],.M 0x4a41c020,.A 3 [512,513,516,1593,454,1855,1860,39,11,1861,844,1435,1862,497,1863,1864,520,1865,1776,1866,1867,23,455,133,375,24,195,63,25,26,1487,66,135,27,500,104,602,1024,99,460,136,105,35,461,88,456,8,501,457,28,70,29,30,73,76,32,1868,1869,1870] [.M 0x7cc418820,.M 0x7cc418820],.M 0xb0191e1,.M 0x4a41c020,.M 0x7cef20c41,.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x7cef20c41,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 6 [1479,1220,1480,496,1491,88,1795,1483,1515,743,307,1516,1485,66,164,439,1796,1487,1488,300,23,63,25,64,26,135,136,100,105,1490,1481,31,32,79,520,35,70,1871] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 7 [1872,608,1873,1874,1875,1719,307,18,1876,1877,195,1878,149,135,99,137,88,75,119,375,1879,136,105,1490,73,76,77,32,80,1880,1881] [.M 0x7ce981062,.M 0x7ce981062,.M 0x7d2788c80,.M 0x7cca10c80],.A 16 [2,42,1494,1809,1882,1883] [],.A 9 [1872,1884,1885,1886,1887,1888,625,1827,1809,1486,135,100,105,1515,1516,79,136,1490,1491,32] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.A 4 [1872,626,434,627,1486,1889,479,1435,1490,135,136,100,137,105,1515,1516,1491,32,78,79,80,1890,1880,1891] [],.A 7 [1872,1873,1888,1892,844,1719,307,1435,1893,1491,119,1894,134,1895,1896,1897,459,1875,1898,479,66,135,1577,99,136,137,105,1490,461,456,501,1029,457,70,73,75,76,32,80,1899,458,375,195,1489,1773,77,1900,1880,1889,1901,1902,1903,1904,1905] [.M 0x7ce981062,.M 0x7cca10c80,.M 0x7ce981062,.M 0x7ce981062,.M 0x7cf020c41,.M 0x4a41c420,.M 0x7cc418820],.A 10 [1872,644,645,1885,625,1887,1600,1515,135,100,1490,1527,1485,105,1516,32,79] [],.A 1 [1872,644,1884,625,1887,1041,437,1534,232,135,99,100,461,456,462,74,1906,459,195,1817,1516] [.M 0x7ced89062,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [342,564,1520,1907,1908,1523,696,1909,1910,1848,1593,1911,0,195,200,1487,189,460,1500,300,1811,1912,67,1024,35,159,1803,1532,1508,1699,1506,733,1913,1914,1915,1476,1016,23,119,455,63,25,64,65,26,18,66,135,500,602,1039,99,1007,136,100,137,105,215,461,88,456,501,462,1029,457,70,73,74,75,76,31,77,32,78,79,80,434,1916] [.A 16 [39,1917,567,662,663,1477,1840] [],.A 10 [512,1918,665,1919,535,1920,1921,1600,514,1922,1923,1924,1925,135,456,462,1527,1926,119,105,1516,76,79] [],.A 10 [512,665,1815,514,535,2,1927,687,1928,54,18,1929,1930,1931,646,733,1932,135,99,456,462,1933,119,455,195,63,1485,1577,100,105,1490,457,1516,76,32,79,1934,1935] [],.A 10 [512,1918,665,1919,535,1600,1936,1937,514,1938,1485,733,1527,1577,99,100,456,462,1933,1939,105,1490,457,76,32,79] [],.A 10 [512,665,1815,514,535,1940,2,733,1928,54,18,1483,1485,646,1933,135,1577,99,100,456,462,74,1941,1942,23,119,455,1127,195,63,64,105,1490,457,76,32,79,842,1943,1944] [.M 0x7c303c483],.M 0x7d0f20c41,.M 0x1c880c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [535,1815,514,733,1527,282,1933,459,1654,39,119,195,307,135,99,100,105,461,456,462,457,74,76,79] [.M 0x7cc418820],.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.A 3 [535,1815,514,1823,1945,577,195,1493,1946,1947,2,1527,1933,459,119,133,647,307,135,104,99,100,105,461,456,462,457,28,71,30,74,76,79,1047] [],.M 0xb0191e1,.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1003,1435,293,1479,1737,1894,1948,164,1491,300,189,1508,1949,1483,68,702,586,647,437,1485,101,1093,1516,553,1669,23,134,63,25,64,65,26,135,99,136,100,137,105,1515,1490,1481,1721,73,74,75,76,31,77,32,78,79,80,1950] [.M 0x7da41bc20,.A 10 [271,1821,360,349,54,750,705,706,1951,1952,933,479,135,99,100,74,1953,1546,136,105,501,457,1491,73,76,79,1954] [],.M 0x7da41bc20,.A 16 [39,1955,1637,1478,1477,714] [],.M 0x7da41bc20,.A 10 [271,1821,320,18,1560,733,54,1956,1788,479,1515,1484,1957,1487,135,99,100,105,74,76,79,119,1127,1485,136,1516,73,31,32,1958] [.M 0x7cc418820,.M 0x7d2888c80,.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x8b020c41,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x4b020c41,.A 9 [271,1821,320,1959,1928,1960,1486,1500,18,135,100,105,79,2,520,136,1515,1516,1484,31,32,1956] [],.A 10 [271,1821,320,18,1560,733,54,1956,1561,479,1515,1484,1563,466,135,99,100,105,456,462,457,1505,1516,74,76,79,1824,119,195,1546,136,1500,501,73,31,32,1833,1961,1679] [.M 0x7d2788c80,.M 0x7cc418820,.M 0x7d241c420,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.A 4 [212,647,1566,702,1745,1962,164,1963,1909,1964,1929,1483,1965,924,646,1819,1477,1911,187,1966,1747,1546,1039,129,1757,0,1071,18,215,101,196,1852,1967,293,1748,1476,232,1532,23,455,134,63,25,64,65,26,1485,135,1578,1024,99,1817,136,100,137,105,1515,1490,1481,461,456,501,462,1029,457,1516,1491,73,74,75,76,31,77,32,78,79,80,1752] [.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.A 3 [271,1821,1560,1968,1007,1969,1654,1970,844,1971,1523,1788,1487,1500,1803,733,1972,1957,119,135,99,136,100,105,461,456,501,462,457,73,74,76,31,32,79] [.M 0x7d2888c80,.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x8b020c41,.M 0x7da41bc20,.M 0x4b020c41,.M 0x7da41bc20,.A 4 [271,1821,662,733,1757,1973,1477,479,466,1483,1485,1974,1975,1071,1490,59,375,191,135,1546,1578,99,1817,136,1773,100,105,1515,1481,461,456,501,462,457,1516,1491,73,74,76,31,32,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7da41bc20,.A 3 [271,1821,1976,1977,662,1527,1588,2,1478,1506,1718,1978,844,1529,1534,1979,1980,466,1587,459,375,195,135,104,99,136,100,105,461,456,501,1862,462,457,28,29,71,30,73,74,76,31,32,79,1852] [.M 0x7d241c420],.M 0xb020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.A 4 [43,1634,1566,702,1257,164,1981,293,1668,126,1508,1577,1479,300,1097,1071,1982,0,924,1483,656,479,1983,1948,370,1485,757,1039,1078,215,189,196,1984,1985,23,455,127,63,25,64,65,26,18,135,1578,1024,99,136,1782,1773,100,137,105,1515,1490,101,1481,461,456,501,462,1029,457,1516,1491,73,74,75,76,31,77,32,78,79,80,586,553] [.M 0x7da41bc20,.A 10 [271,1821,360,1919,1986,1600,1987,705,820,1988,1789,1925,1989,479,135,1523,1578,456,462,136,105,1515,1481,501,457,1491,73,76,31,32,79,1680,1934,1990] [],.M 0x7da41bc20,.A 16 [39,1784,1637,1478,1477,714] [],.M 0x7da41bc20,.M 0x7da41bc20,.A 4 [320,1830,271,733,479,662,1991,1071,1817,1127,1477,191,135,99,100,105,1515,461,456,462,457,1516,74,76,79,1958] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x8b020c41,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x4b020c41,.M 0x7da41bc20,.A 4 [320,1830,271,733,479,662,1991,1071,1817,1127,1477,191,135,99,100,105,1515,461,456,462,457,1516,74,76,79] [.M 0x7cc418820],.M 0x7da41bc20,.A 4 [320,1830,271,577,183,662,1992,1071,1516,479,733,1991,1477,191,135,104,99,1817,100,105,1515,461,456,1993,462,457,28,71,30,74,76,79,1994] [],.M 0xb020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st25 : Vr0 10 (extend rw3 14 16066) 15 sc25 = true := by decide +kernel
private def sc26 : Cert := .A 6 [1566,127,500,1520,1578,70,1483,1995,1480,1485,1078,66,1843,218,1490,0,602,1484,1996,23,455,1489,191,63,25,1997,26,1488,135,460,136,1773,105,35,159,1481,461,88,501,457,31,32,307,1487,1577,1491] [.M 0x7cc418820,.M 0x7cc418820,.A 15 [2,42,1494,1998,1999,1665] [],.A 3 [550,2000,1520,2001,1435,1523,2002,1812,909,1804,844,1593,1480,2003,1527,2004,2005,134,460,2006,2007,1039,35,1776,2008,1811,1016,1654,129,1500,743,1996,2009,1814,2010,1532,23,119,455,1127,1179,63,25,64,65,26,66,135,500,602,1024,99,136,100,137,105,461,88,456,501,462,1029,457,70,73,74,75,76,31,77,32,78,79,80,2011,2012] [.M 0x7d0979062,.M 0x7c303bc83,.M 0x7d2780c80,.M 0x7d0979062,.M 0x7d0979062,.M 0x7d0979062,.M 0x1cc80c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,2013,844,39,2014,2015,70,1527,662,2016,458,119,1480,1505,1816,23,455,63,307,64,26,66,135,500,602,99,460,100,105,35,461,88,456,462,457,564,74,76,79,972,2005] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,774,368,2013,454,2017,2018,39,2019,2016,2020,844,662,11,1654,2015,520,1515,374,2021,17,23,132,455,1127,24,195,63,64,26,66,135,27,500,104,602,99,460,100,105,35,461,88,456,8,462,457,28,70,71,30,74,76,79,972,2022,2023,1042,1049] [.M 0x7cc418820],.A 3 [512,774,368,2013,844,39,2014,2015,70,1527,662,2016,458,119,1480,1505,1816,23,455,63,307,64,26,66,135,500,602,99,460,100,105,35,461,88,456,462,457,564,74,76,79,972,2005,846,2024,699,2025] [.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [1495,42,1547,2026,2027,1665] [],.A 4 [47,2028,1566,2029,2030,1533,479,1829,2031,1483,1546,564,14,2032,1668,757,2033,662,1773,159,67,1024,1490,196,2011,1667,458,370,68,101,2034,2035,1828,1532,1071,23,455,1127,1179,63,25,64,65,26,1485,135,1577,1578,1039,99,136,100,137,105,1515,1481,461,456,501,462,1029,457,189,1491,73,74,75,76,31,77,32,78,79,80,2012,2006,2036,2037] [.M 0x7da778c80,.M 0x7da778c80,.M 0x7da778c80,.M 0x7da778c80,.M 0x7da778c80,.M 0x7da778c80,.M 0x7c2f3c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da778c80,.M 0x8b020c41,.M 0x7da778c80,.M 0x7da778c80,.M 0x7da778c80,.M 0x4b020c41,.A 4 [271,1821,662,479,1929,2038,1477,2039,375,1546,1773,159,2040,191,989,1668,1831,1127,134,1485,135,1577,1578,99,136,100,105,1515,1490,1481,461,456,501,462,457,1491,73,74,76,31,32,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [271,1821,1976,1977,662,1527,1588,2,1478,1506,1978,844,1769,1529,1534,2041,1980,1560,2040,1587,459,134,135,104,99,136,100,105,461,456,501,1862,462,457,28,29,71,30,73,74,76,31,32,79,2042] [.M 0x7d241c420],.A 3 [271,1821,1560,1561,54,2043,1823,1824,466,1484,195,1534,1679,1529,1500,459,119,135,99,136,100,105,461,456,501,462,457,73,74,76,31,32,79,1680,2044,1563] [.M 0x7d2888c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0xaf20c41,.A 3 [550,2000,1520,1834,219,2045,1871,2046,218,2047,1593,602,1480,2048,1523,2003,2036,35,129,909,1776,2049,1532,126,1487,1500,374,2050,2051,23,455,63,25,64,65,26,66,135,500,460,136,100,137,105,461,88,501,462,1029,457,70,31,77,32,78,79,80,2052,2053,1895] [.A 10 [512,774,1918,18,2054,2055,54,2056,1951,1952,2057,520,135,99,100,105,457,76,79,844,1546,74] [],.A 16 [39,2058,1604,42,989,714] [],.A 3 [512,774,368,2013,149,500,583,1527,39,2059,1487,66,1843,1534,23,455,63,64,26,135,602,100,105,35,461,88,462,457,70,79,2053,690,2060,1943] [.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x1cc80c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,2013,149,500,583,1527,39,1487,460,66,1843,1534,2061,23,455,63,64,26,135,602,100,105,35,461,88,462,457,70,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.A 3 [512,774,368,2013,149,66,2061,1042,1654,8,39,602,1946,2020,520,583,1516,23,455,24,63,307,64,26,11,135,27,500,104,460,100,105,35,461,88,462,457,70,71,30,79,2023,1049] [.M 0x7cc418820],.A 3 [512,774,368,2013,149,500,2025,1527,39,602,307,1487,66,1843,583,23,455,63,64,26,135,460,1654,100,105,35,461,88,462,457,70,79,2024,699] [.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [46,965,1487,2062,1908,2063,497,2064,2065,2066,2067,2068,159,1527,439,500,2052,2069,2070,1012,1529,357,188,19,1505,564,1476,2071,195,1862,1506,1534,2072,2073,2074,2075,1257,460,2032,215,2076,2077,2078,2079,2080,2081,2082,844,23,459,187,2083,455,647,24,63,25,64,65,26,1483,66,11,135,27,104,602,99,136,100,137,105,35,461,88,61,456,8,501,462,1029,457,28,70,29,71,72,30,73,74,75,76,31,77,32,78,79,80,2011,2084,2085] [.A 10 [512,774,1918,18,2054,2055,54,2056,1951,1952,2057,520,135,99,100,105,457,76,79,844,1546,74] [],.A 16 [39,2086,1604,42,989,714] [],.A 3 [512,774,368,2013,454,2087,2016,838,11,2014,1943,844,1654,35,1856,2079,1527,1823,2082,2088,23,459,455,133,24,195,63,307,64,26,1487,66,135,27,500,104,602,99,460,100,105,461,88,456,8,462,457,28,70,71,30,74,76,79,2084,690,691,2060] [.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x1cc80c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,2013,454,2087,2016,39,11,2014,844,149,1654,35,583,2079,2089,1527,2082,23,459,455,133,1127,24,195,63,307,64,26,1487,66,135,27,500,104,602,99,460,100,105,461,88,61,456,8,462,457,28,70,71,30,74,76,79,2084] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,774,368,2013,454,2087,2016,39,2090,11,844,149,1012,1654,2079,2091,119,2089,1527,23,459,455,133,24,195,63,307,64,26,66,135,27,500,104,602,99,460,100,105,35,461,88,61,456,8,462,457,28,70,71,30,74,76,79,2084,2092,2093,2094,2095,2096] [.M 0x7cc418820],.M 0xb0191e1,.A 3 [512,774,368,2013,454,2087,2016,39,11,2014,844,149,1654,35,583,2079,2089,1527,2082,2024,23,459,455,133,1127,24,195,63,307,64,26,1487,66,135,27,500,104,602,99,460,100,105,461,88,61,456,8,462,457,28,70,71,30,74,76,79,851,699,847,2025] [.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [2031,1257,1520,2097,2098,1523,1811,1910,2073,370,520,2,1487,1506,1848,134,2099,2100,1912,460,68,2036,1024,1654,88,1127,215,1500,743,1776,2061,1916,1913,1915,23,119,455,647,127,195,200,1179,63,25,64,65,26,66,135,500,602,99,136,100,137,105,35,461,456,501,462,1029,457,70,73,74,75,76,31,77,32,78,79,80,2052,2101] [.A 3 [512,774,368,2016,1527,454,838,1933,119,1220,500,583,1487,1654,2060,54,23,459,455,1127,195,63,307,64,26,66,135,602,99,460,100,105,35,461,88,456,462,457,70,74,76,79,2100,842,690,1943] [.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x1cc80c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,2016,1527,454,39,1933,119,1220,500,1480,1654,583,2061,54,23,459,455,1127,195,63,307,64,26,66,135,602,99,460,100,105,35,461,88,456,462,457,70,74,76,79,2100] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,774,368,2014,2013,119,1945,39,1047,11,70,2023,133,1946,1947,844,647,1723,1527,374,2102,23,455,1127,24,195,63,307,64,26,66,135,27,500,104,602,99,460,100,105,35,461,88,456,8,462,457,28,71,30,74,76,79,2053,1042,1049,2020] [.M 0x7cc418820],.M 0xb0191e1,.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [47,2028,1566,2103,1,2104,1669,126,2036,1577,1737,1077,2105,1479,2106,189,1533,757,2107,1769,134,1477,1483,1485,1024,101,1093,1949,1071,23,455,63,25,65,26,135,1578,99,136,1773,137,105,215,1490,1481,461,456,501,1029,457,164,1721,1491,73,75,76,31,77,32,80,2101,2006] [.A 10 [271,932,1821,18,750,933,54,1956,1951,1952,2108,520,135,99,100,105,457,76,79,844,1546,74] [],.M 0x7da41bc20,.M 0x7da41bc20,.A 16 [1477,1741,2109,42,972,1919] [],.A 3 [271,1821,1560,1007,1968,2110,1529,2111,844,1484,2112,1487,2113,119,1485,135,99,136,105,461,456,501,457,73,76,31,32,2101,2114] [.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x4b020c41,.A 4 [271,1821,662,479,149,1577,2038,1477,1071,466,375,1483,1485,1773,191,135,1578,99,136,105,1490,1481,461,456,501,457,1491,73,76,31,32,2101] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [271,1821,1676,1793,54,1520,1523,1794,2115,844,370,1529,1980,1484,1588,459,133,195,307,135,104,99,136,105,1500,461,456,501,457,28,29,30,73,76,31,32,2101] [.M 0x7d241c420],.A 3 [271,1821,1560,54,2116,1529,2043,1563,195,1484,1679,466,1506,459,119,307,135,99,136,105,461,456,501,457,73,76,31,32] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.A 4 [1435,2117,1483,1778,550,2034,1071,2118,2074,2061,317,2030,361,507,2119,2120,2032,2046,1476,479,1490,2063,134,1097,55,743,394,1127,200,757,1012,106,196,2077,2121,2122,2123,2124,654,1546,1773,215,14,1081,2125,2011,23,439,2126,455,647,24,63,25,64,65,26,1487,1485,2127,2128,135,1577,1578,104,99,1817,136,100,137,105,129,1481,461,61,456,501,2129,462,1029,457,28,1516,29,1491,71,72,30,73,74,75,76,31,77,32,78,79,80,2006] [.A 10 [271,932,1821,18,750,933,54,2130,1951,1952,2108,520,135,99,100,105,457,76,79,844,1546,74] [],.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.A 16 [1477,1762,2109,42,972,1919] [],.A 3 [271,1821,1976,2131,2043,54,1500,2132,1862,1957,17,2133,1487,1654,1484,1971,844,1560,2040,1788,119,2083,307,135,104,99,136,100,105,461,456,501,462,457,28,29,71,30,73,74,76,31,32,79,2125] [.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x8b020c41,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x4b020c41,.M 0x7da41bc20,.A 4 [271,1821,662,499,1973,2134,2040,1477,2127,2038,1071,466,149,1546,1490,2135,98,479,2136,467,1127,191,1483,1485,2128,135,1577,1578,104,99,1817,136,1773,100,105,1481,461,456,1993,501,2129,462,457,28,1516,29,1491,71,30,73,74,76,31,32,79,2125] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7da41bc20,.A 3 [271,1821,1976,1107,662,1946,338,2,1478,2137,1108,2138,1769,459,1529,1534,1109,2074,548,2083,133,135,104,99,136,100,105,461,456,501,462,457,28,29,1484,71,30,73,74,76,31,32,79,2125,2139] [.M 0x7d241c420],.M 0x7da41bc20,.M 0xb020de1,.A 3 [271,1821,2140,2141,662,1527,1679,2,1478,1506,2142,119,2074,1862,1534,2143,133,466,1560,2133,195,135,104,99,136,1529,100,105,461,456,501,462,457,28,29,71,30,73,74,76,31,32,79,2144,1824] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [2145,1097,1566,1778,1777,2146,479,1982,550,1483,1516,14,2053,2032,1668,757,2147,187,1773,2105,1024,129,215,1490,196,1779,1984,2148,101,497,2066,2008,2149,23,455,647,1127,200,1179,63,25,64,65,26,1485,135,1577,1578,1039,99,136,100,137,105,1515,1481,461,456,501,462,1029,457,1491,73,74,75,76,31,77,32,78,79,80,2036,1983,1991] [.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.A 3 [271,1821,1560,1968,1007,1969,1654,2111,844,1971,1523,2040,1788,1500,1803,1680,1957,119,135,99,136,100,105,461,456,501,462,457,73,74,76,31,32,79,2150] [.M 0x7d2888c80,.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x8b020c41,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x4b020c41,.M 0x7da41bc20,.A 4 [271,1821,662,2040,479,1973,1477,1991,1071,466,1577,1515,1668,1016,1127,191,149,1483,1485,135,1578,99,1817,136,1773,100,105,1490,1481,461,456,501,462,457,1516,1491,73,74,76,31,32,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7da41bc20,.A 3 [271,1821,1976,1977,662,1527,1588,2,1478,1506,1978,844,1769,1529,1534,1980,459,466,1560,2040,1587,195,135,104,99,136,100,105,461,456,501,1862,462,457,28,29,71,30,73,74,76,31,32,79,1934] [.M 0x7d241c420],.M 0xb020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st26 : Vr0 10 (extend rw3 14 12226) 15 sc26 = true := by decide +kernel
private def sc27 : Cert := .A 6 [1479,375,127,1480,70,1481,1482,35,370,1483,499,119,1485,1484,439,1487,1488,66,497,23,479,63,307,25,26,135,99,136,105,88,73,76,31,32,1020,195,1489,1490,1491] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [43,394,2151,1480,2152,827,2153,583,520,1500,2154,2155,187,988,2,763,2156,119,1220,134,195,68,1776,23,63,25,64,65,26,1508,1487,66,135,99,136,100,137,105,35,88,189,73,74,75,76,31,77,32,78,79,80,1030,961,2157] [.M 0x7d0a79062,.M 0x7c303bc83,.M 0x7d0a79062,.M 0x7d0a79062,.M 0x7da780c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,1637,520,39,2154,583,119,1220,195,1487,23,63,307,64,26,66,135,99,100,105,35,1515,88,74,76,79,960] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.A 3 [512,774,368,1693,500,1527,39,2025,459,1637,777,88,1487,2154,851,844,458,23,119,455,1220,195,63,64,26,66,135,602,99,460,100,105,35,215,461,456,462,457,74,76,79,846,2024,699] [.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2,42,1494,1495,1810,972,1665] [],.A 3 [550,2158,1480,1907,2005,497,1506,827,1812,1020,520,18,763,68,564,1814,1487,1500,119,127,307,67,960,23,63,25,64,65,26,1508,66,135,99,136,100,137,105,35,88,70,73,74,75,76,31,77,32,78,79,80,1030,961] [.M 0x7d0979062,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7d2780c80,.M 0x7d0979062,.M 0x7d0979062,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [2159,2160,512,1693,368,1527,1816,2,119,1127,307,135,99,100,105,74,76,79] [.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.A 3 [2159,2160,512,1693,1527,368,1816,844,1654,2161,2,119,1127,135,99,100,105,461,456,462,457,74,76,79,846] [],.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [47,2162,790,2163,1655,479,1479,2164,827,1693,67,1508,1491,1483,1657,66,129,1660,1485,101,1020,961,313,23,1220,191,63,25,64,65,26,135,99,136,100,137,105,1515,215,1490,1481,189,73,74,75,76,31,77,32,78,79,80,791] [.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7c2f3c083,.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d2778c80,.M 0x8b020c41,.M 0x4b020c41,.M 0x7d2778c80,.M 0x7d2778c80,.A 3 [271,405,855,920,992,54,743,1527,2165,70,1529,2166,1500,1534,1825,23,455,25,64,26,135,460,136,100,105,35,461,501,462,457,1484,31,32,79,2167,1664,2168] [.M 0x7da888c80,.M 0x7da41c420],.A 13 [271,405,1625,1827,1725,2169,2170,1486,135,136,100,105,31,32,79,1485,1515,1490,1481,1516,1491] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [1495,42,1547,975,1826,1665] [],.A 4 [47,2162,1667,1479,1052,479,287,924,988,791,1828,1508,101,189,70,2171,1829,67,1483,1515,1030,23,187,127,191,63,25,64,65,26,18,1485,135,99,136,100,137,105,215,1490,1481,564,1491,73,74,75,76,31,77,32,78,79,80,960] [.M 0x7da778c80,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7da778c80,.M 0x7da778c80,.M 0x7da778c80,.M 0x7c2f3c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da778c80,.M 0x8b020c41,.M 0x7da778c80,.M 0x7da778c80,.M 0x4b020c41,.A 4 [1646,1671,1625,2172,1831,1672,647,191,135,99,100,74] [],.A 7 [271,1646,2172,18,1625,1650,1118,459,1484,1679,195,307,375,135,99,1529,461,456,23,119,455,63,602,460,136,105,88,501,457,70,73,76,32] [.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0xaf20c41,.M 0xaf20c41,.A 3 [965,1476,1520,744,2173,1693,1527,2174,2175,909,1031,2,2176,2153,844,1487,1523,2177,1016,960,2178,459,1529,35,68,466,200,307,1508,2179,1500,2180,2181,232,1532,23,119,455,195,63,25,64,65,26,1495,66,135,602,1024,99,460,136,100,137,105,461,88,456,501,462,1029,457,564,70,1484,73,74,75,76,31,77,32,78,79,80,1030,1020,961] [.A 3 [512,774,368,1693,2182,454,838,1527,844,1487,35,583,2183,2013,967,54,23,459,119,455,195,63,307,64,26,66,135,602,99,460,100,105,461,88,456,462,457,70,74,76,79,2088,842,690,1943] [.M 0x7cc418820,.M 0x7cc418820],.M 0x7da780c80,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [512,774,368,1693,2182,454,39,1527,844,1487,35,583,2183,232,2013,54,23,459,119,455,1127,195,63,307,64,26,66,135,602,99,460,100,105,461,88,456,462,457,70,74,76,79] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41c020,.M 0x7d0f20c41,.M 0x4a41c020,.A 3 [512,774,368,962,2183,2013,66,1487,54,8,583,17,520,1946,2184,2022,2020,459,662,1534,2182,1046,844,23,119,455,133,24,195,63,64,26,135,27,104,602,99,460,100,105,35,461,88,456,462,457,28,70,71,30,74,76,79,2185,1047,1042] [.M 0x7cc418820],.M 0xb0191e1,.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [43,246,1118,1480,1871,2186,2175,70,1484,1020,189,18,2050,1487,129,2049,997,1030,119,647,195,1500,1534,2047,23,127,63,25,64,65,26,66,135,99,136,100,137,105,35,88,564,73,74,75,76,31,77,32,78,79,80,960,1895] [.A 10 [512,774,2187,2188,1600,1937,2189,2190,2191,1951,1952,2055,135,99,100,2192,23,455,1127,64,1546,105,457,70,76,79,2193] [],.A 16 [1477,2194,1637,1489,18,714] [],.A 10 [512,774,2159,18,944,1693,54,1940,101,2195,520,1127,135,99,100,105,1515,74,76,79,687,23,119,195,63,64,26,1508,1483,164,1527,2196,842] [.M 0x7cea89062,.M 0x7ce989062,.M 0x7ce989062,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 7 [512,774,2159,824,479,2195,307,101,18,135,99,105,76,23,119,520,195,63,26,1508,164,2196] [],.M 0x4a41c020,.M 0x4a41c020,.M 0x4a41c020,.A 10 [512,774,2159,18,944,1693,54,1514,1508,101,1527,2196,1127,164,2197,195,135,99,100,105,456,462,457,583,74,76,79,844,23,119,455,63,64,26,1515,1516,846,851,2024] [.M 0x7ce989062,.M 0x7cf120c41,.M 0x7cf120c41,.M 0x7cc418820],.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [43,1520,744,1909,2171,2097,2198,1484,1016,2175,493,1487,1031,187,18,1933,1024,460,1506,2075,960,2199,2200,129,497,1916,2100,1915,1097,1654,1500,1776,2201,1913,23,119,455,647,127,195,63,25,64,65,26,1508,66,135,500,602,1039,2202,99,1007,136,100,137,105,35,461,88,456,501,462,1029,457,70,73,74,75,76,31,77,32,78,79,80,1020] [.A 10 [512,774,2187,714,2203,54,1937,2189,1921,1163,2204,1925,1527,2205,135,757,602,456,462,2206,23,119,455,63,64,26,105,88,457,70,76,79,1930] [],.A 16 [1477,2207,1637,1489,18,714] [],.A 3 [2159,2160,512,1693,1527,368,1933,459,1654,2,119,1127,195,307,135,99,100,105,461,456,462,457,74,76,79,842] [],.M 0x7d2780c80,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [2159,2160,512,1693,1527,368,1933,459,1654,2,119,1127,195,307,135,99,100,105,461,456,462,457,74,76,79] [.M 0x7cc418820],.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.A 3 [2159,2160,512,964,1946,368,1947,195,1654,1527,1693,1933,2,459,119,133,307,135,104,99,100,105,461,456,462,457,28,71,30,74,76,79,1047] [],.M 0xb0191e1,.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x7d0f20c41,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [47,2162,287,1479,2103,1717,1491,1508,1020,1660,195,126,68,101,1720,187,127,1483,1485,2208,23,63,25,65,26,18,135,99,136,137,105,1490,1481,189,73,75,76,31,77,32,80,972] [.M 0x7d241bc20,.A 16 [1477,2209,1722,2210,18,2211] [],.A 3 [271,405,855,992,54,2212,520,2213,1487,1500,23,307,25,26,135,136,105,35,31,32,2214] [.M 0x7da788c80,.M 0x7da788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241bc20,.M 0x4b020c41,.M 0x7d241bc20,.M 0x7d241bc20,.A 3 [271,405,855,992,920,54,1484,2166,70,743,1529,1825,23,455,307,25,26,135,460,136,105,35,1500,461,501,457,31,32,2168] [.M 0x7da788c80,.M 0x7da41c420],.A 13 [271,405,1625,1491,1725,520,1485,307,135,136,105,1490,1481,31,32] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 6 [1479,375,127,1480,70,1481,1482,35,370,1483,499,119,1485,1484,439,1487,1488,66,497,23,479,63,307,25,26,135,99,136,105,88,73,76,31,32,1020,195,1489,1490,1491,1737] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 9 [876,1735,2215,2216,2217,961,1508,164,1490,2218,878,1494,135,100,137,78,2219,23,1220,64,65,26,1485,105,35,1515,2220,1527,79,80,2221,2222] [.M 0x7da41bc20,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80],.A 16 [1495,42,1547,975,2223,1883] [],.A 7 [876,2224,2225,2226,2227,2228,2229,520,975,307,119,195,135,99,105,76,23,26,35,70] [],.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [876,2230,1011,2231,307,2222,2199,520,2,23,119,195,26,135,99,137,105,35,70,75,76,80,1733,2221,1728] [],.A 10 [876,1753,2232,2225,2229,2227,54,119,520,195,135,99,26,66,105,35,76] [],.A 9 [876,2215,2233,2234,1827,1692,200,2235,70,1485,2236,961,2237,564,2238,2239,1577,1654,2240,2241,23,455,307,64,26,135,100,137,105,35,1515,461,462,1029,457,1516,78,79,80,2221,2222,2242,2,65,500,1817,1490,2243,2244,2245,1691,2246,2247,2248] [.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7da41bc20,.M 0x7d241c020,.M 0x7cc418820,.M 0x7d2780c80,.M 0x7d2780c80],.A 1 [876,1753,2224,2229,2227,1041,437,1534,232,135,99,100,461,456,462,74,1906,459,195,1817,1516] [.M 0x7cc418820,.M 0x7d2888c80]],.A 4 [1909,1566,1907,1767,2249,2075,2250,2251,479,1533,2171,1508,2252,437,1479,67,2253,1773,1020,1655,1016,1041,1483,1515,101,246,2254,1444,215,646,2255,1772,1532,23,455,134,63,25,64,65,26,1495,1485,135,2179,1577,1578,1024,99,136,100,137,105,1490,1481,461,456,501,462,1029,457,564,550,1516,1491,73,74,75,76,31,77,32,78,79,80,1030,2185] [.M 0x7d241bc20,.A 16 [1477,2209,1774,2210,18,2211] [],.A 3 [271,405,855,2212,992,54,1523,2256,458,70,2257,1487,1699,1500,1803,873,1532,23,455,25,64,26,135,500,460,136,100,105,35,461,501,462,457,31,32,79,2167] [.M 0x7da888c80,.M 0x7da788c80,.M 0x7da788c80],.M 0x7d241bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241bc20,.M 0x8b020c41,.M 0x7d241bc20,.M 0x4b020c41,.M 0x7d241bc20,.M 0x7d241bc20,.M 0x7d241bc20,.A 3 [271,405,2199,2258,790,1527,2259,54,922,1506,2260,500,2261,1529,1534,2262,855,460,743,2257,23,455,24,25,64,26,135,104,136,100,105,461,501,1862,462,457,70,29,71,30,31,32,79,2263,2264] [.M 0x7da788c80,.M 0x7da41c420],.M 0xb020de1,.A 13 [271,405,1625,2265,1486,1725,2170,1843,1827,1578,135,1817,136,1773,100,105,461,501,462,457,1516,1491,31,32,79,1485,1546,1577,1515,1490,1481] [],.M 0x7d241bc20,.M 0x7d241bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xa41bc20,.A 4 [856,134,1566,744,1778,479,2249,1909,1982,912,14,2201,2179,1016,466,1483,757,67,1773,1082,1981,1024,1516,196,1020,1779,458,127,18,129,101,497,995,2266,1984,1985,1071,23,455,63,25,64,65,26,1508,1485,135,1444,1577,1578,1039,99,1007,136,100,137,105,1515,1490,1481,461,456,501,462,1029,457,1491,73,74,75,76,31,77,32,78,79,80,960,1983] [.A 10 [271,932,1753,714,1671,1987,2267,54,1625,1922,1059,2268,1925,135,456,462,1516,2269,119,105,1515,76,79] [],.A 10 [271,932,1753,714,1671,54,1170,1937,1625,1938,844,710,35,479,1546,99,100,456,462,26,66,500,105,1515,457,76,79] [],.M 0x7da41bc20,.A 16 [1477,1783,2209,1785,54,42,2211] [],.A 10 [271,1753,2172,1625,1671,2,2270,1788,479,54,18,493,2271,1789,1506,1693,1790,135,99,456,462,1991,195,26,66,500,100,105,35,1515,501,457,1516,73,76,79,1934,1791] [],.M 0x7da41bc20,.A 10 [271,1753,2172,1625,1671,2272,2,1693,479,54,18,1487,66,1506,1991,135,500,99,100,456,462,74,1759,1756,1127,26,136,105,35,1515,501,457,1516,73,76,31,79,1760,1958,1761] [.M 0x7c3144083],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x8b020c41,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7da41bc20,.M 0x4b020c41,.M 0x7da41bc20,.A 4 [1671,2172,1625,1693,479,2273,1991,1071,1477,1817,191,135,99,100,105,1515,461,456,462,457,1516,74,76,79] [.M 0x7cc418820],.M 0x7da41bc20,.A 4 [1671,2172,1625,1385,2274,1112,183,1041,1515,1992,479,1477,1991,1994,191,135,104,99,1817,100,105,461,456,1993,462,457,28,1516,71,30,74,76,79] [],.M 0xb020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st27 : Vr0 10 (extend rw3 14 8130) 15 sc27 = true := by decide +kernel
private def sc28 : Cert := .A 3 [550,1003,1834,1480,2275,2276,70,189,2277,2013,1500,2278,2279,129,1491,18,1487,66,1534,2280,23,127,63,25,64,65,26,135,136,100,137,105,35,215,88,564,31,77,32,78,79,80] [.A 15 [39,2281,1477,515,2282,1489,1602] [],.A 15 [1477,2281,2277,1385,1606,2283,232] [],.A 15 [39,2281,1604,42,239,1489,2284] [],.A 15 [1477,2285,149,2286,2284,67,239] [],.A 4 [2287,246,2282,743,2288,164,1721,1658,2289,2277,1515,239,2290,2291,1533,101,1491,2284,2292,23,191,63,25,64,65,26,1485,135,136,100,137,105,1490,1481,564,31,77,32,78,79,80,2293,2294,269] [.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7ce981062,.M 0x7ce981062,.M 0xb020c41,.M 0x4b020c41,.A 10 [1140,2295,263,2296,267,2297,2298,1600,1516,1508,135,100,1527,63,136,105,1481,1491,31,79,269] [],.A 10 [1140,2295,263,2296,267,2299,2,2300,54,18,1527,2291,1824,119,135,1578,99,100,456,462,1505,74,23,455,195,64,136,105,1481,501,457,1491,76,31,79,268,2301] [.M 0x7cc418820],.A 10 [1148,2302,272,2303,276,2304,2305,1600,2306,1508,135,100,1527,63,137,105,78,79,2294,2289,269] [],.A 10 [1148,2302,272,2303,276,2307,2,2300,54,18,1527,2291,2308,119,135,99,100,456,462,1505,74,2309,23,455,195,64,137,105,1029,457,76,78,79,2294,2289,268,2310] [.M 0x7cc418820]],.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [550,1003,1834,1480,2275,2276,70,189,2277,2013,1500,2278,2279,129,1491,18,1487,66,1534,2280,23,127,63,25,64,65,26,135,136,100,137,105,35,215,88,564,31,77,32,78,79,80] [.A 16 [39,2311,230,1600,42,2312] [],.A 10 [89,90,1160,2313,1162,2206,2314,2315,2193,54,2276,2316,1247,35,455,64,135,757,457,1827,23,63,26,500,99,100,105,70,76,79,707] [],.A 10 [89,90,1160,2281,1511,1163,1192,164,2317,1527,2193,135,100,105,101,457,79,2206,23,63,26] [],.A 10 [89,90,1160,2313,1162,1163,820,164,2315,54,2276,2318,2319,23,26,135,105,101,520,63,64,35,70,76,79] [],.A 10 [89,90,1160,2281,1511,944,1515,687,520,2320,1483,135,100,105,101,79,23,63,64,26,1527] [.M 0x7ce989062,.M 0x7ce989062],.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [1173,1160,1174,2321,2276,1527,1176,307,135,105] [],.M 0x4a41c020,.A 10 [89,90,1160,2281,1511,944,1519,1928,101,2197,520,135,100,105,1515,1479,462,457,79,23,455,63,64,26,564,164,1516] [.M 0x7ce989062,.M 0x7cf120c41],.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41bc20,.A 3 [550,2277,1520,1834,121,2275,18,1528,1654,2278,126,500,129,2322,1500,909,1539,1257,1484,2323,1532,1487,602,1699,743,2324,23,455,63,25,64,65,26,66,135,1024,2202,460,1007,136,1782,100,137,105,35,215,461,88,501,462,1029,457,70,31,77,32,78,79,80,2276,2293,1537,1538,1259,2325] [.A 10 [89,90,1160,1268,2281,1511,1269,2326,164,1527,1275,462,457,63,64,26,135,100,105,79,1542] [],.A 10 [89,90,1160,2313,2327,2328,2,2329,2330,2331,54,1527,2276,2204,2332,479,135,105,1515,462,79,23,455,63,64,26,500,456,457,1516,76] [],.A 10 [89,90,1160,2281,1511,1935,2333,1932,1527,2334,2204,135,757,105,462,457,79,2206,455,63,26] [],.A 10 [89,90,1160,1268,2281,1511,1192,2317,101,1527,1542,135,457,23,63,26,100,105,462,164,79] [],.A 10 [89,90,1160,2313,2315,2,2332,2333,2335,54,2276,2329,479,1546,1951,455,26,105,1515,457,646,79,2316,23,520,63,64,135,500,99,100,76,1542,1163] [],.A 10 [89,90,1160,2281,1511,944,1542,1928,2336,1275,520,135,100,105,1515,462,457,79,2320,23,455,1127,63,64,26,35] [.M 0x7ce989062],.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 10 [89,90,1160,2281,1511,944,1542,1928,101,1545,520,135,100,105,1515,1479,462,457,79,23,455,63,64,26,564,164,1516] [.M 0x7ce989062,.M 0x7cf120c41],.M 0x4a41c020,.A 10 [89,90,1160,2281,1511,944,1542,1928,2337,1545,520,135,100,105,1515,462,457,79,23,455,1127,63,64,26,564,164,1516,1544] [],.A 10 [89,90,1160,2281,1511,944,1542,1928,101,1545,520,135,100,105,1515,1479,462,457,79,23,455,63,64,26,564,164,1516] [.M 0x7ce989062,.M 0x7cf120c41],.M 0x4a41c020,.M 0xa41c020,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a41bc20,.M 0xa41bc20,.M 0x4a41bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st28 : Vr0 10 (extend rw3 14 7378) 15 sc28 = true := by decide +kernel
private def sc29 : Cert := .A 3 [43,1520,2338,1007,1499,1523,2339,134,1480,493,18,1593,2340,2341,67,1024,460,1527,149,1487,2342,187,195,1508,1776,1532,1654,2343,68,1500,550,2344,2345,1476,1700,1016,23,119,455,647,1127,200,1179,63,25,64,65,26,66,135,500,2179,1444,602,1039,99,136,100,137,105,35,461,88,456,501,462,1029,457,189,70,73,74,75,76,31,77,32,78,79,80,1603,2346,1727] [.A 15 [39,2347,1477,515,2348,1795] [],.A 15 [1477,1603,2349,662,2350,39,1606,1385] [],.A 15 [39,1603,1604,42,239,1489,2351] [],.A 15 [1477,2352,149,2353,1603,1606] [],.A 3 [43,1520,2354,1909,2355,1523,2339,121,2340,239,2356,1257,1527,2341,1480,2357,195,187,662,1529,2346,1487,460,2358,1499,2359,1016,647,67,1500,189,1534,2344,2345,1818,23,119,455,63,25,64,65,26,1508,66,135,500,1444,602,1024,99,1007,136,1782,100,137,105,35,461,88,456,501,462,1029,457,70,1484,73,74,75,76,31,77,32,78,79,80,1603,268,269,1616,1528] [.A 10 [89,90,1223,1224,54,2360,1930,1226,2361,820,2362,2363,2364,63,456,1924,2332,23,195,135,105,462,2365] [],.A 10 [89,90,1223,1511,1224,2300,54,2331,1226,2366,135,456,1527,646,2367,23,455,195,99,100,105,462,457,74,2365] [],.A 10 [89,90,1223,1224,54,583,2368,1226,2332,2369,2362,646,2316,23,455,63,135,99,100,2370,602,88,456,462,457,70,74] [],.A 10 [89,90,1223,1511,1224,2300,54,1632,1226,135,99,100,456,462,1527,646,74,1627,23,455,195,63,64,105,457,268,1616] [],.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 10 [89,90,1511,1236,944,54,2300,1237,844,101,1632,164,1928,1238,1483,135,99,100,105,456,462,457,76,2371,23,119,455,195,63,64,26,1546,1515,74,79,2372,1616] [.M 0x7cea89062,.M 0x7ce989062,.M 0x7ce989062],.M 0x7d0e20c41,.M 0x4a41c020,.M 0x4a41c020,.A 10 [89,90,1511,18,944,54,2300,2337,1928,844,1508,2371,1632,1241,164,1329,1544,135,1546,99,100,105,456,462,457,74,76,79,23,119,455,195,63,64,26,2365,268] [.M 0x7ce989062],.M 0xb0191c1,.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x7d0e20c41,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d2778c80,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [43,1520,2338,1007,1499,1523,2339,134,1480,493,18,1593,2340,2341,67,1024,460,1527,149,1487,2342,187,195,1508,1776,1532,1654,2343,68,1500,550,2344,2345,1476,1700,1016,23,119,455,647,1127,200,1179,63,25,64,65,26,66,135,500,2179,1444,602,1039,99,136,100,137,105,35,461,88,456,501,462,1029,457,189,70,73,74,75,76,31,77,32,78,79,80,1603,2346,1727] [.A 16 [39,2348,230,1600,42,2373] [],.A 10 [89,90,1162,2319,2330,2328,54,2374,2375,2363,2327,2376,119,2331,195,23,63,135,105,456,76,2206,1924,844,455,64,26,66,602,35,462,70,79] [],.A 10 [89,90,1511,1162,2330,54,2206,1237,2331,479,1935,2377,1930,135,757,105,456,457,164,76,2367,844,23,119,455,520,1127,195,26,99,100,462,79] [],.A 10 [89,90,1162,2319,2315,54,479,1937,2375,1935,493,1938,1163,646,23,455,63,26,99,100,105,456,462,457,76,844,119,520,1127,64,66,500,602,35,88,70,79] [],.A 10 [89,90,1511,1162,944,54,1940,1237,844,101,1942,164,1928,1248,1483,135,99,100,105,456,462,457,76,2371,23,119,455,195,63,64,26,1546,1515,74,79,2372,1943] [.M 0x7cea89062,.M 0x7ce989062,.M 0x7ce989062],.M 0x7d2780c80,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 3 [1173,1511,85,2378,844,1547,307,1803,1250,459,119,195,135,99,105,461,456,457,76] [],.M 0x7d0e20c41,.M 0x4a41c020,.M 0x4a41c020,.A 10 [89,90,1511,18,944,54,1543,1251,2377,844,164,2379,583,1928,646,1248,135,99,100,105,456,457,76,79,2380,23,119,455,1127,195,63,64,26,462,1516,74,2381,1544] [.M 0x7ce989062,.M 0x7cf120c41],.M 0xb0191c1,.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x7d0e20c41,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0e20c41,.M 0x4a41bc20,.M 0x4a41bc20,.A 3 [1007,1499,2109,2338,287,2356,2064,2344,2382,2383,188,2340,1527,2345,370,2384,119,1487,1257,1016,2385,2386,11,1523,1776,2387,654,1508,27,2343,225,189,2388,2389,2390,1818,1494,466,128,2261,1500,1946,2346,2391,2365,2392,23,117,2393,455,133,24,195,63,25,64,65,26,18,66,1600,135,500,1444,104,602,99,460,136,100,137,105,35,68,461,88,456,8,501,462,1029,457,28,70,29,71,72,30,73,74,75,76,31,77,32,78,79,80,1603,2394,2395,2396] [.A 10 [89,90,1511,2397,18,2398,54,1271,2399,1238,479,1527,2400,100,105,76,2401,2402,844,23,119,64,26,135,99,456,462,457,74,79,2403] [],.A 7 [89,90,2404,1164,11,2405,18,2406,479,2407,2408,88,2409,646,2410,23,63,104,105,461,457,28,76,1803,455,24,26,66,27,35,8,30] [],.A 16 [1477,1603,1566,662,2411,2412] [],.A 10 [89,90,1511,2397,18,2334,54,2331,2413,2403,1508,1241,757,1527,135,105,164,76,2367,23,119,455,479,26,99,100,456,462,457,74,79,2371] [],.A 10 [89,90,714,54,1170,2315,2406,2056,1937,2375,2414,1938,119,2415,2332,1546,757,23,63,26,99,100,105,1515,88,456,462,457,76,79,844,455,520,64,66,35,2401,1935] [],.A 10 [89,90,1511,18,944,54,2403,2336,1928,844,1508,2381,2400,1241,164,2416,2320,135,1546,99,100,105,456,462,457,74,76,79,23,119,455,195,63,64,26,2371,2385] [.M 0x7ce989062],.M 0x7d2780c80,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7d0e20c41,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 10 [89,90,1511,18,944,54,2403,1251,2417,844,164,2400,583,1928,646,1238,135,99,100,105,456,457,76,79,2380,23,119,455,1127,195,63,64,26,462,1516,74,2381,2401] [.M 0x7ce989062,.M 0x7cf120c41],.M 0x7d0e20c41,.M 0x4a41c020,.M 0x4a41c020,.A 1 [89,90,1251,1511,1041,437,2418,2419,1012,1534,361,2420,2421,135,104,99,100,461,456,462,28,71,74,232,23,455,133,24,195,63,64,1077,1817,2385,2422] [],.A 10 [89,90,1511,18,944,54,2403,1251,2423,844,164,2400,583,1928,646,135,99,100,105,456,457,74,76,79,2371,23,119,455,1127,195,63,64,26,1546,462,1516,2381,2385,2401] [.M 0x7ce989062,.M 0x7cf120c41],.M 0xb0191c1,.M 0x4a41c020,.M 0x4a41c020,.M 0xa41c020,.M 0x7d0e20c41,.M 0x4a41c020,.M 0x7d0e20c41,.M 0x4a41c020,.M 0x4a41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xaf191c1,.M 0x4a41bc20,.M 0x4a41bc20,.M 0xa41bc20,.M 0x7d0e20c41,.M 0x4a41bc20,.M 0x4a41bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st29 : Vr0 10 (extend rw3 14 3794) 15 sc29 = true := by decide +kernel
private def sc30 : Cert := .A 4 [47,43,2103,1479,2424,2425,1491,189,2426,479,496,1553,134,101,2427,191,1508,1483,1485,68,2428,23,187,63,25,65,26,135,99,136,137,105,1490,1481,164,73,75,76,31,77,32,80] [.A 15 [39,2429,2426,2430,2431,2007,232] [],.M 0x7da41b820,.A 15 [39,2432,149,2429,2433,2431] [],.M 0x7da41b820,.A 15 [1477,2429,1785,2432,2434,54,2435] [],.A 15 [1477,2429,2109,42,1635,1494,2436] [],.A 3 [2437,1435,2434,497,2438,1484,69,2439,2440,2426,119,1635,2441,2442,189,307,1500,2436,2443,23,63,25,65,26,66,135,99,136,137,105,35,215,88,70,73,75,76,31,77,32,80,2444,2445,2446] [.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7d2780c80,.M 0x7d2780c80,.A 10 [1319,2447,1321,1322,2448,2449,2450,54,195,479,18,135,99,23,63,105,88,70,76,31,2446] [],.A 10 [1319,2447,1321,1322,2448,2451,2,2452,54,479,18,2442,1514,1127,135,602,99,100,1515,456,462,74,23,455,63,136,105,88,501,457,70,1516,73,76,79,2453,2454] [.M 0x7cc418820],.M 0xa41c020,.M 0x4a41c020,.A 10 [2455,2456,2457,2458,2459,2460,2461,54,2462,479,18,135,99,137,105,75,76,31,2445,2440,2446] [],.A 10 [2455,2456,2457,2458,2459,2463,2,2452,54,479,18,2442,2464,1127,135,99,100,1515,456,462,74,2465,136,137,105,501,1029,457,1516,73,75,76,79,2445,2440,2453,2466] [.M 0x7cc418820]],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.M 0x4af20c41,.A 4 [47,43,2103,1479,2424,2425,1491,189,2426,479,496,1553,134,101,2427,191,1508,1483,1485,68,2428,23,187,63,25,65,26,135,99,136,137,105,1490,1481,164,73,75,76,31,77,32,80] [.A 10 [172,1559,1342,1343,1344,2467,2468,2469,2470,54,2424,1954,2471,1490,520,135,1523,501,457,73,1577,99,136,100,105,1491,76,31,32,79,1939] [],.M 0x7da41b820,.A 10 [172,1559,1342,1343,1344,1988,1925,1876,2469,54,2424,2472,1351,135,136,105,1500,32,520,1490,1491,73,76,31,79] [],.M 0x7da41b820,.A 16 [1477,2473,1785,54,42,2474] [],.A 10 [172,1559,1342,2429,171,1988,2475,1484,2476,479,1954,135,99,105,1500,457,76,2467,136,31,32] [],.A 10 [172,1559,1342,2429,171,1560,119,1788,1827,2112,1487,135,99,105,1500,76,479,136,73,31,32] [.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.M 0x4b020c41,.A 4 [171,172,2477,2478,2479,520,191,135,105] [],.A 10 [172,1559,1342,2429,171,1560,1561,479,1484,1679,119,5,466,135,99,105,456,457,76,195,136,1500,501,73,31,32,1563] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [47,2426,1566,2103,126,2425,1,1572,1071,2480,1577,2481,68,164,1508,1553,2427,1582,466,1097,646,2482,1075,1024,189,2483,1532,23,455,63,25,65,26,1483,1485,66,135,1578,1077,99,1007,136,1782,1773,137,105,1490,1481,461,456,501,1029,457,1491,73,75,76,31,77,32,80,2424,1579,1580,1581,2484] [.A 10 [172,1559,1342,1343,2485,2486,54,2424,2487,2469,1925,2268,2472,2488,119,135,105,1500,456,76,1577,136,501,462,73,31,32,79,1988] [],.M 0x7da41b820,.A 10 [172,1559,1342,1343,2469,54,2424,2488,2489,2490,2487,844,1523,1952,119,105,1500,501,457,76,32,2470,520,135,1577,99,136,100,73,31,79,2491,1988] [],.M 0x7da41b820,.A 10 [172,1559,1342,2492,2429,171,2493,2494,1484,479,1584,456,457,135,99,105,73,76,31,32,2491] [],.A 10 [172,1559,1342,2429,171,1791,2489,2495,479,2496,1990,135,1523,105,456,457,76,2467,501,31,32] [],.A 10 [172,1559,1342,2497,2429,171,2475,2476,1500,479,2491,135,457,99,136,105,456,1484,76,31,32] [],.A 10 [172,1559,1342,2429,171,1560,1583,479,2112,1788,844,5,135,99,105,456,457,1484,76,119,136,501,73,31,32,1580] [.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.M 0x4b020c41,.A 10 [172,1559,1342,2429,171,1560,1583,479,1484,2491,119,5,466,135,99,105,456,457,76,195,136,1500,501,73,31,32,1584] [.M 0x7d2788c80,.M 0x7d241c420],.A 10 [172,1559,1342,2429,171,1560,1583,479,1588,2498,844,5,135,99,105,456,457,1484,76,134,195,136,501,73,31,32,2491] [],.A 10 [172,1559,1342,2429,171,1560,1583,479,1484,2491,119,5,466,135,99,105,456,457,76,195,136,1500,501,73,31,32,1584] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st30 : Vr0 10 (extend rw3 14 7754) 15 sc30 = true := by decide +kernel
private def sc31 : Cert := .A 4 [43,1566,2499,1068,1550,479,2500,1533,1479,1508,1577,286,134,2501,2502,924,757,0,1483,1097,2503,2504,1024,1515,196,2505,2506,1071,67,101,189,1081,2507,2508,2509,1016,23,455,647,127,1127,200,63,25,64,65,26,18,1485,135,1578,1039,99,136,1773,100,137,105,1490,1481,461,456,501,462,1029,457,1516,1491,73,74,75,76,31,77,32,78,79,80,1590,1565] [.M 0x7da41b820,.A 15 [39,1590,2510,368,2511,1477,2431,2512] [],.M 0x7da41b820,.A 15 [39,2513,149,1590,2514,2431] [],.M 0x7da41b820,.A 15 [1477,2515,1785,2513,2516,54] [],.M 0x7da41b820,.A 15 [1477,1590,2109,42,1635,1494,2517] [],.M 0x7da41b820,.A 4 [43,1566,2499,2518,1068,479,2500,2501,2519,126,1635,1550,1097,757,2502,2520,466,550,286,1483,2261,129,1516,196,2521,2503,1476,458,1577,101,497,2507,2508,2522,1700,1071,23,455,647,63,25,64,65,26,18,1485,135,1578,1039,2202,99,136,1773,100,137,105,1515,1490,1481,461,456,501,462,1029,457,1491,73,74,75,76,31,77,32,78,79,80,1590,2506,2446,2453,2523,2524] [.A 10 [172,1559,1404,1405,1406,2525,1600,1937,2526,2527,2528,1925,2488,2529,456,2530,135,136,105,462,457,73,31] [],.A 10 [172,1559,1404,1405,1406,466,1600,2368,2531,2488,2528,1506,2470,135,99,136,100,501,31,2532,1578,1481,456,462,457,1491,74] [],.M 0x7da41b820,.A 10 [172,1559,1404,171,1405,2452,54,2533,479,2534,135,462,1506,2535,1406,99,136,100,105,456,501,457,1516,74,2536] [],.M 0x7da41b820,.A 10 [172,1559,1404,171,1405,2452,54,479,2537,135,99,100,456,462,1506,74,2538,1406,136,105,501,457,1516,73,31,2453,2523] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41b820,.M 0x7da41b820,.M 0x8b020c41,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.M 0x4b020c41,.M 0x7da41b820,.A 10 [172,1559,171,1420,1560,18,2539,54,1546,2452,2540,520,1500,2541,1487,135,99,100,105,456,462,457,79,2542,2537,844,119,479,1577,136,1515,501,1516,73,74,76,31,32,1565,2523] [.M 0x7d2888c80,.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7da41b820,.A 10 [172,1559,171,18,1560,54,2539,2540,2543,479,1546,2381,1586,1484,2544,2442,844,135,99,100,105,456,462,457,74,76,79,136,1515,501,1516,73,31,32,2542,2453] [.M 0x7d2788c80],.M 0xb020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41b820,.M 0x7da41b820,.M 0x8af20c41,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.M 0x4af20c41,.M 0x7da41b820,.A 4 [43,1566,2499,1068,1550,479,2500,1533,1479,1508,1577,286,134,2501,2502,924,757,0,1483,1097,2503,2504,1024,1515,196,2505,2506,1071,67,101,189,1081,2507,2508,2509,1016,23,455,647,127,1127,200,63,25,64,65,26,18,1485,135,1578,1039,99,136,1773,100,137,105,1490,1481,461,456,501,462,1029,457,1516,1491,73,74,75,76,31,77,32,78,79,80,1590,1565] [.M 0x7da41b820,.A 10 [172,1559,1344,1351,2469,2486,1600,1937,2545,2546,2485,1515,820,1925,1481,135,136,105,456,462,31,79,2530,1988,1485,1578,1490,501,457,1491,73,76,32] [],.M 0x7da41b820,.A 10 [172,1559,1344,1351,2469,1600,2265,1937,2546,1988,1938,1515,1491,1791,520,99,136,100,105,1481,456,501,462,457,31,32,79,5,1485,1546,1577,1578,1490,73,76] [],.M 0x7da41b820,.A 16 [1477,2516,1785,54,42,2547] [],.M 0x7da41b820,.A 10 [172,1559,171,1344,2548,18,1791,2533,1928,54,2540,2549,1789,2467,135,1523,105,462,457,1484,79,2535,5,520,1546,99,136,100,1515,456,501,1516,76,32] [],.M 0x7da41b820,.A 10 [172,1559,171,1344,1560,18,1968,54,1546,2272,2540,520,1500,2541,1487,135,99,100,105,456,462,457,79,2542,1756,844,119,479,1577,136,1515,501,1516,73,74,76,31,32,1565,1761] [.M 0x7d2888c80,.M 0x7d2788c80,.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41b820,.M 0x7da41b820,.M 0x8b020c41,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.M 0x4b020c41,.M 0x7da41b820,.A 4 [2550,171,1557,2551,1494,1546,191,499,1817,1477,135,100,105,1515,461,462,457,1516,79] [],.M 0x7da41b820,.A 10 [172,1559,171,18,1560,54,2552,2478,2541,479,1546,466,1484,1586,844,135,99,100,105,456,462,457,1516,76,79,2381,1587,5,195,1523,136,1515,501,73,74,31,32,1588] [.M 0x7d2788c80,.M 0x7d241c420],.M 0xb020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7da41b820,.A 4 [1435,1483,246,2553,2503,2554,1071,188,2507,2555,1508,1097,101,2508,1571,1550,200,1515,2501,191,19,2556,18,2127,361,2557,1075,1127,466,1039,1077,2558,646,394,2559,2075,370,1012,1547,1377,2560,2500,2502,2561,2562,54,23,2393,455,24,63,25,64,65,26,1485,67,2128,135,1577,1578,104,99,136,1773,100,137,105,1490,68,1481,461,456,1993,501,2129,462,1029,457,564,28,1516,29,1491,71,72,30,73,74,75,76,31,77,32,78,79,80,1590,2506,2563,2564,2565,2566,2567] [.M 0x7da41b820,.A 7 [1559,172,2540,2568,2569,2570,479,2571,1936,2572,1952,712,2573,1938,133,149,104,136,105,461,457,28,73,76,2574,2127,1490,501,29,32,2566] [],.M 0x7da41b820,.A 10 [172,1559,2130,1919,1936,2469,2569,1600,1937,2546,2575,1938,1515,710,2488,844,1523,119,99,136,100,105,1481,456,462,457,76,31,32,79,520,1485,1546,1490,501,73,2576,1791] [],.M 0x7da41b820,.A 10 [172,1559,171,2577,18,2578,54,2540,2579,2541,1928,479,2580,99,105,79,2576,2581,135,1546,136,100,1515,456,462,457,73,74,76,32,2582] [],.M 0x7da41b820,.A 16 [39,1590,1520,2583,2584,2585] [],.A 10 [172,1559,171,2534,18,2496,54,2540,2533,2586,2587,479,1523,135,105,1484,79,2535,99,136,100,1515,456,501,462,457,1527,74,76,32,2542] [],.M 0x7da41b820,.A 10 [172,1559,171,18,1560,54,2588,2540,2272,479,1546,2542,1756,1484,2589,2576,844,135,99,100,105,456,462,457,74,76,79,136,1515,501,1516,73,31,32,2536,2562] [.M 0x7d2788c80],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41b820,.M 0x7da41b820,.M 0x8b020c41,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.M 0x4b020c41,.M 0x7da41b820,.A 10 [172,1559,171,18,1560,54,2588,2478,2541,479,1546,466,1484,2580,844,135,99,100,105,456,462,457,1516,76,79,2381,2582,5,195,1523,136,1515,501,73,74,31,32,2576] [.M 0x7d2788c80,.M 0x7d241c420],.M 0x7da41b820,.A 1 [172,1559,2478,171,1041,1534,2590,1769,437,1109,1776,2591,2592,135,104,99,100,461,456,462,28,71,74,59,459,133,195,136,1993,501,1516,29,73,31,2562] [],.M 0x7da41b820,.A 10 [172,1559,171,18,1560,54,2588,2478,2586,479,2587,466,1523,844,5,135,99,100,105,456,457,1527,74,76,79,2542,2580,195,136,1515,501,462,1484,73,31,32,2381,2562,2576] [.M 0x7d2788c80,.M 0x7d241c420],.M 0xb020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0xaf20dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st31 : Vr0 10 (extend rw3 14 3786) 15 sc31 = true := by decide +kernel
private def sc16 : Cert := .A 6 [1479,127,70,1480,1481,35,1482,1483,14,1484,1485,439,66,189,1486,23,63,25,26,1487,1488,135,136,105,88,31,32,520,1489,1490,1491] [sc17,sc18,sc19,sc20,sc21,sc22,sc23,sc24,sc25,sc26,sc27,.M 0xae20c41,sc28,sc29,sc30,.M 0xa41b820,sc31]
set_option maxHeartbeats 16000000 in
private theorem st16 : Vr0 11 rw3 14 sc16 = true := by
  refine verify_ask_split (surv := [7872,16320,3792,7888,3784,7880,3778,7874,16066,12226,8130,7762,7378,3794,7754,7370,3786]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st17,st18,st19,st20,st21,st22,st23,st24,st25,st26,st27,(by decide +kernel : Vr0 10 (extend rw3 14 7762) 15 (.M 0xae20c41) = true),st28,st29,st30,(by decide +kernel : Vr0 10 (extend rw3 14 7370) 15 (.M 0xa41b820) = true),st31⟩
private def r0c1 : Cert := .A 2 [1477,1117,662,2,1478] [sc16]
set_option maxHeartbeats 16000000 in
private theorem r0t1 : Vr0 12 rw2 13 r0c1 = true := by
  refine verify_ask_split (surv := [36]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  exact st16
private def rw4 : Rows := seedRowsMissed [0,1,4,5,5,5,5]
private def sc32 : Cert := .A 13 [2597,662,1875,232,2598,2599,1494,2594,370,2600,2601,2602,2603,2604,2605] [.M 0x7cc968c80,.M 0x4a418820,.M 0x7d0968c80]
private theorem st32 : Vr0 11 (extend rw4 13 3592) 14 sc32 = true := by decide +kernel
private def sc33 : Cert := .A 13 [2597,2594,149,499,1875,59,2603] [.M 0x7cc968c80,.M 0x4a418820,.M 0x7cae20c41]
private theorem st33 : Vr0 11 (extend rw4 13 7688) 14 sc33 = true := by decide +kernel
private def sc34 : Cert := .A 13 [2594,575,2606,2597,2607,2608,2609,59,1494,2610,2602,2611,2612] [.M 0x7dc418820,.A 13 [2613,2614,2606,2597,2615,2616,59,2617,2618,2619] [],.M 0x7cc968c80]
private theorem st34 : Vr0 11 (extend rw4 13 1800) 14 sc34 = true := by decide +kernel
private def sc35 : Cert := .A 13 [2594,1494,2597,2620,2621,575,2622,2623,2624] [.M 0x4a418820,.M 0x7cae20c41]
private theorem st35 : Vr0 11 (extend rw4 13 3848) 14 sc35 = true := by decide +kernel
private def sc36 : Cert := .A 13 [2597,2594,662,59,2625] [.A 3 [2626,2627,149,2628,126,2629,2630,2631,2632,2633,2634,2635,2636,23,1494,25,64,65,26,2637,2638,2639,2640,2641,2642,2643,2644,2645,2646,2647] [.A 14 [2648,2649,2650,2651,2652,2632,2630,2635,2653,2597,2637,2638,2640,2645] [],.A 15 [2597,2654,1494,2655,2656,2657] [],.A 7 [2658,2659,2660,2661,2662,2663,2664,2665,2666,2667,2628,2668,2632,455,1435,2669,2645,23,25,2670,2671,2637,2638,2640,2642,2672,2673] [],.A 15 [2597,2654,2674,2675,662,2676] [],.A 4 [2677,2678,1435,2679,2680,2654,2681,2682,2683,2684,2685,1494,2670,2637,2638,2639,2640,2672,2673,2686,2669,2687,2644] [],.M 0x7ca41bc20,.A 4 [2688,1,2689,2690,2691,2681,2692,2693,2694,2597,2684,2635,2685,2695,2696,2697,2668,23,455,25,26,2637,2638,2639,2640,2641,2672,2673,2686,2669,2698,2644,2645,2646,2699] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]],.M 0x4a418820,.M 0x7cae20c41]
set_option maxHeartbeats 16000000 in
private theorem st36 : Vr0 11 (extend rw4 13 7944) 14 sc36 = true := by decide +kernel
private def sc37 : Cert := .A 13 [2597,575,2617,2594,2700,232,2701,2702,2074,2703,1494,2602,2704] [.M 0x7dc418820,.M 0x7d0768c80,.M 0x7cc768c80]
private theorem st37 : Vr0 11 (extend rw4 13 1672) 14 sc37 = true := by decide +kernel
private def sc38 : Cert := .A 13 [2597,1494,2594,2705,2706,575,2707,2708] [.M 0x4a418820,.M 0x7c476b880]
private theorem st38 : Vr0 11 (extend rw4 13 3720) 14 sc38 = true := by decide +kernel
private def sc39 : Cert := .A 13 [2597,2594,59,232,2709] [.A 4 [1,2710,662,2687,2691,2711,2712,2713,2714,2715,2642,2695,2716,2717,2718,23,2597,25,64,65,26,2637,2638,2639,2640,2641,2634,2644,2645,2646,2719,2720,2721,2722] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc418820,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7cef20c41,.M 0x7caf20c41,.A 4 [2723,2724,1,2684,2725,2726,2727,2728,2729,2730,2731,2718,2642,2635,2732,23,455,64,2733,2637,2638,2639,2640,2641,2716,2672,2673,2686,2669,2698,2643,2644,2645,2719,2720] []],.M 0x4a418820,.M 0x7c476b880]
private theorem st39 : Vr0 11 (extend rw4 13 7816) 14 sc39 = true := by decide +kernel
private def sc40 : Cert := .A 13 [2597,575,2734,2735,187,2736,2737,2602,2738,2739] [.M 0x7dc418820,.M 0x7c476b880,.M 0x7cc768c80]
private theorem st40 : Vr0 11 (extend rw4 13 904) 14 sc40 = true := by decide +kernel
private def sc41 : Cert := .A 13 [2597,1494,2608,2740,59,2594,2741,2742,2743] [.A 13 [2597,2744,2745,1494,2746,2742,2747] [],.M 0x4a418820,.M 0x7c476b880]
private theorem st41 : Vr0 11 (extend rw4 13 1928) 14 sc41 = true := by decide +kernel
private def sc42 : Cert := .A 13 [2597,662,2594,2748,2602,2749] [.A 4 [1,2750,2751,232,2635,2752,2753,2754,2755,1041,2756,2729,2695,2757,2758,2759,2760,2761,1075,2762,2667,2642,2630,2763,2764,1700,23,455,25,64,65,26,2765,2637,2728,2638,2639,2640,2641,2716,2672,2673,2686,2669,2698,2766,2644,2645,2646,2719,2720,2721,2767] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7dc418820,.M 0x7dc418820,.M 0x7c2d3bc83,.M 0x7dc418820,.M 0x7dc418820,.M 0x7c2d3bc83,.M 0x7dc418820,.M 0x7dc418820,.M 0x7ce879062,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2594,2597,2758,2768,2769,662,2770] [],.A 4 [2771,2772,2773,2774,1494,2775,2776,2777,2778,2779,2685,2664,2620,2597,2637,2638,2639,2672,2673,2686,2669,2644] [],.A 15 [2594,2780,2769,2758,2781,2773] [],.A 4 [2773,2772,2774,2782,2775,1,2783,2667,2784,2074,2785,2779,2786,2685,2758,2752,2787,2637,2788,2638,2639,2672,2673,2686,2669,2789,2790,2791,2792,2644,2645,2721] [.M 0x7dc418820,.M 0x7dc418820],.M 0x7d8d3bc83,.M 0x7cef20c41,.M 0x7d8d3bc83,.M 0x7caf20c41,.M 0x7d8d3bc83],.M 0x4a418820,.M 0x7c476b880]
private theorem st42 : Vr0 11 (extend rw4 13 3976) 14 sc42 = true := by decide +kernel
private def sc43 : Cert := .A 4 [1,1435,2597,1533,2691,200,2595,499,23,25,64,65,26,2793,2794] [.M 0x7ce971062,.M 0x7ce971062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7ce971062,.M 0x7ce971062,.M 0x7ce971062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.A 14 [2594,2597,2768,2795,662,2796,2797] [.M 0x4a418820],.A 4 [1,1435,2597,1533,2691,200,2595,499,23,25,64,65,26,2793,2794] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2597,2594,2768,2798,2749,2795,2799] [],.A 4 [2800,2801,2802,1435,2597] [],.A 15 [2597,2594,2803,2795,662,2804,2805] [],.A 4 [2806,2802,2807,1,2808,200] [.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41],.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7caf20c41,.A 3 [2809,2810,662,2629,2594,2811,2601,23,455,2075,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20c41,.A 3 [2810,662,2795,2812,924,2813,2814,2629,370,23,2596,24,25,64,26,2815] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]],.A 14 [2594,2597,2816,2795,662,2817,2818] [.M 0x4a418820],.A 4 [1,1435,1075,2691,2597,1533,2075,2819,2620,2595,1041,2601,23,455,25,64,65,26,2793,2794,2820] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2594,2597,2795,2768,2821,662,2804,2770] [],.A 15 [2594,2597,2821,2768,2795,662,2804,2799] [],.A 4 [2806,2802,2807,1,2808,200] [.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41],.A 15 [2594,2597,2795,2822,2821,662,2804,2823] [],.A 15 [2594,2821,2597,662,2795,2824,2804,2805] [],.A 4 [2806,2802,1,1494,654,1075,2597,59,2620,2702,1533,2793] [.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41],.A 4 [2806,2802,2825,1,2826,1075] [.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41],.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 3 [2810,662,2795,2629,2827,2812,2814,924,2828,370,2829,23,2702,455,2596,24,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [2810,662,2795,2629,2827,2830,2831,924,2601,23,455,2596,25,64,26,2820] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20c41,.M 0x7caf20c41,.A 3 [2810,662,2795,2832,2827,2833,2629,2596,370,2829,23,455,1533,63,25,64,26,2820,2834] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [2810,662,2795,2629,2827,2812,2814,924,2828,370,2829,23,1494,455,2596,24,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]],.M 0x7cee20c41,.M 0x7cee20c41,.M 0x7cee20c41,.M 0x7cee20c41,.M 0x7cae20c41,.A 3 [1,149,1075,2629,2594,1533,2075,2835,2831,2811,370,2342,23,455,2596,25,64,65,26,2793] [.A 15 [2597,2836,2795,467,2083,2594,2617,149,1041,2837,2838,2620,2794,2839] [],.M 0x7d8f4b883,.A 15 [2597,2795,662,2352,1875,2840,232,2075,2794] [],.M 0x7d8f4b883,.M 0x7d8f4b883,.A 15 [2597,2795,2594,662,2352,2794,2841] [],.A 15 [2597,2795,2836,187,2842,2594,2838,2843,2837,2736,2794,2844] [.M 0x7cc778c80],.M 0x7d8f3b883,.A 15 [2597,2795,575,2836,2594,2845,2732,2794,2352,2846] [],.M 0x7d8f3b883,.A 15 [2597,2795,2352,2794,2594,2847,2837] [],.M 0x7d8f3b883,.M 0x7d8f3b883,.A 15 [2597,2795,2352,662,2848,2794] [],.M 0x7d8f3b883,.A 3 [2849,2850,2847,149,2593,2830,2601,23,455,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ca41bc20,.M 0x7caf191c1,.M 0x7d8f191c1,.A 3 [2849,2850,2851,149,2593,2830,2601,23,455,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7caf191c1,.M 0x7d8f191c1,.A 3 [2849,2850,2629,1494,2811,2852,1041,23,455,24,2594,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f191c1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cae20c41,.A 3 [575,1,2812,2853,467,2594,1533,2629,2814,2854,654,126,149,2855,23,2596,24,2075,25,64,65,26,2793] [.M 0x7d0978c80,.M 0x7d8f43883,.M 0x7d6f43883,.M 0x7d8f43883,.A 15 [2597,2795,2594,662,2856,2794,2857] [],.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d8f3b883,.M 0x7d6f3b883,.M 0x7d8f3b883,.A 15 [2597,2795,2856,662,2858,2794] [],.M 0x7d6f3b883,.M 0x7d8f3b883,.A 3 [2850,2847,662,2859,2074,1494,924,2830,1700,23,24,2597,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ca41bc20,.M 0x7caf191c1,.M 0x7d8f191c1,.A 3 [2850,2851,662,2074,1494,2814,924,2830,2622,1700,23,2596,24,2597,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7caf191c1,.M 0x7d8f191c1,.A 3 [2850,662,2812,2795,2855,466,2629,2860,370,2861,2814,23,654,2596,375,24,63,25,64,26,2862] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf191c1,.M 0x7d8f191c1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st43 : Vr0 11 (extend rw4 13 8072) 14 sc43 = true := by decide +kernel
private def sc44 : Cert := .A 13 [2597,575,1875,2863,2864,232,2865,467,2866,2867,1494,2702,2602,2868,2869] [.M 0x7dc418820,.M 0x7d0968c80,.M 0x7ccb71062,.M 0x7d0968c80]
private theorem st44 : Vr0 11 (extend rw4 13 1608) 14 sc44 = true := by decide +kernel
private def sc45 : Cert := .A 13 [2597,149,2594,2870,1494,2871,1875] [.A 13 [2597,149,2872,2873,2874,2875] [],.M 0x4a418820,.M 0x7cae20c41]
private theorem st45 : Vr0 11 (extend rw4 13 3656) 14 sc45 = true := by decide +kernel
private def sc46 : Cert := .A 13 [2597,149,2594,2874] [.A 4 [1,2654,1435,2876,2687,2691,2877,2878,2879,2642,2880,2695,2716,2881,2882,2883,2884,23,25,64,65,26,2885,2637,2638,2639,2640,2641,2644,2645,2646,2719,2720,2721,2886] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc418820,.M 0x7d0968c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d0968c80,.A 4 [2887,2888,662,2889,2635,2890,2778,2891,2892,2597,2716,2687,23,2637,2638,2639,2640,2641,2643,2719,2720] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x4a418820,.M 0x7cae20c41]
private theorem st46 : Vr0 11 (extend rw4 13 7752) 14 sc46 = true := by decide +kernel
private def sc47 : Cert := .A 13 [2597,1494,2594,2893,2894,575] [.M 0x7cae20c41]
private theorem st47 : Vr0 11 (extend rw4 13 3912) 14 sc47 = true := by decide +kernel
private def sc48 : Cert := .A 4 [1,1435,2597,1533,2691,200,2595,499,23,25,64,65,26,2895,2896] [.M 0x7c2d4b883,.M 0x7c2d4b883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d4b883,.M 0x7c2d4b883,.M 0x7c2d4b883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.A 14 [2594,2597,2768,2897,662,2898] [],.A 4 [1,1435,2597,1533,2691,200,2595,499,23,25,64,65,26,2895,2896] [.M 0x7c2d4bc83,.M 0x7c2d4bc83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d4bc83,.M 0x7c2d4bc83,.M 0x7c2d4bc83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2597,2594,2768,2897,662,2899] [],.A 4 [2900,2901,43,2810,2691,23,2075,2597,25] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2594,2597,2803,2897,662,2902] [],.A 4 [2900,2901,2810,662,370,2597,23,455,25] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 14 [2594,2897,2816,2903,662] [],.A 4 [1,1435,1075,2691,2597,1533,2075,2819,2620,2595,1041,2601,23,455,25,64,65,26,2895,2896,2820] [.M 0x7c2d4bc83,.M 0x7c2d4bc83,.M 0x7c2d4bc83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d4bc83,.M 0x7c2d4bc83,.M 0x7c2d4bc83,.M 0x7c2d4bc83,.M 0x7c2d4bc83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2594,2597,2897,2768,2904,662] [],.A 15 [2594,2597,2821,2768,2897,662,2899] [],.A 4 [2900,2901,2810,662,370,2597,23,455,25] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2594,2897,2905,2822,662] [],.A 15 [2594,2821,2897,662,2902,2824] [],.A 4 [2900,2901,2810,662,370,2597,23,455,24,25] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [2900,2901,2810,662,370,2597,23,455,25] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st48 : Vr0 11 (extend rw4 13 8008) 14 sc48 = true := by decide +kernel
private def sc49 : Cert := .A 13 [2597,149,2594,2874,2906,2602] [.M 0x7c476b880]
private theorem st49 : Vr0 11 (extend rw4 13 3784) 14 sc49 = true := by decide +kernel
private def sc50 : Cert := .A 4 [1,1435,2597,1533,2691,200,2595,499,23,25,64,65,26,2907,2908] [.M 0x7ce971062,.M 0x7ce971062,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cae20c41,.M 0x7d0768c80,.M 0x7d0768c80,.A 14 [2594,2597,2768,2909,662,2797] [.M 0x4a418820],.A 4 [1,1435,2597,1533,2691,200,2595,499,23,25,64,65,26,2907,2908] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7d0768c80,.M 0x7d0768c80,.A 15 [2597,2594,2768,2910,2911,2909,2799] [],.A 4 [2912,2913,2801,662,1041,23,2597,64] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0768c80,.M 0x7d0768c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st50 : Vr0 11 (extend rw4 13 7880) 14 sc50 = true := by decide +kernel
private def sc51 : Cert := .A 13 [2597,1494,2914,2915] [.M 0x7c476b880]
private theorem st51 : Vr0 11 (extend rw4 13 1992) 14 sc51 = true := by decide +kernel
private def sc52 : Cert := .A 4 [1,1435,1075,2691,2597,1533,2075,2916,2620,1494,1041,23,455,2595,25,64,65,26,2917,2918] [.M 0x7ce971062,.M 0x7ce971062,.M 0x7ce971062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7c2d3b883,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.A 14 [2594,2597,2768,2919,662,2920] [],.M 0x7d8d3b883,.A 4 [1,1435,1075,2691,2597,1533,2075,2916,2620,1494,1041,23,455,2595,25,64,65,26,2917,2918] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2597,2594,2768,2919,662,2921] [],.M 0x7d8d3bc83,.A 4 [2900,2810,2922,1435,370,1041,23,455,25,64,2918] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2594,2597,2822,2919,662,2923] [],.M 0x7d8d3bc83,.A 4 [2900,2810,924,1,2924,1769,23,117,455,24,2597,25,64,2918] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8d3bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 14 [2594,2919,2925,2926,662] [],.M 0x7d8d3b883,.A 4 [1,59,2691,200,1494,2597,2620,1533,2927,2732,467,1041,1435,2916,1075,232,23,2928,654,2083,2702,455,2595,24,25,64,65,26,2917,2918,2929] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7c2d3bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2594,2597,2919,2768,2930,662] [],.A 15 [2594,2597,2931,2768,2919,662,2921] [],.M 0x7d8d3bc83,.A 4 [2900,2810,924,1,2924,1769,23,117,455,24,2597,25,64,2918] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2594,2919,2932,2933,662] [],.A 15 [2594,2931,2919,662,2923,2934] [],.M 0x7d8d3bc83,.A 4 [2900,2810,2074,575,2924,1769,466,23,455,24,200,63,2597,25,64,2918] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8d3bc83,.A 4 [2900,2810,924,1,2924,1769,23,117,455,24,2597,25,64,2918] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8d3bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8d3b883,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st52 : Vr0 11 (extend rw4 13 4040) 14 sc52 = true := by decide +kernel
private def sc53 : Cert := .A 13 [2597,2594,2935,662,2936,2937] [.M 0x4a418820]
private theorem st53 : Vr0 11 (extend rw4 13 3850) 14 sc53 = true := by decide +kernel
private def rw5 : Rows := extend rw4 13 7946
private def sc55 : Cert := .A 14 [2597,662,2594,1700,2601,232,2938,1016,1875,2939,2940,2867,2941] [.M 0x7d0970c80]
private theorem st55 : Vr0 10 (extend rw5 14 3592) 15 sc55 = true := by decide +kernel
private def sc56 : Cert := .A 14 [2597,2594,662,1875,2938,232,2075,2942] []
private theorem st56 : Vr0 10 (extend rw5 14 7688) 15 sc56 = true := by decide +kernel
private def sc57 : Cert := .A 14 [2594,575,2943,2606,2597,2944,1016,2608,2945,2940,2946] [.A 14 [2947,2948,2606,2597,2949,2944,59,2617,2950,2951] [],.M 0x7cc970c80]
private theorem st57 : Vr0 10 (extend rw5 14 1800) 15 sc57 = true := by decide +kernel
private def sc58 : Cert := .A 14 [2594,1494,2597,2620,2943,2598,2867,187,2952] [.M 0x7caf20c41]
private theorem st58 : Vr0 10 (extend rw5 14 3848) 15 sc58 = true := by decide +kernel
private def sc59 : Cert := .A 14 [2597,2594,662,2943,59,2940] [.M 0x7caf20c41]
private theorem st59 : Vr0 10 (extend rw5 14 7944) 15 sc59 = true := by decide +kernel
private def sc60 : Cert := .A 14 [2597,575,2594,2617,2953,232,2954,2702,2074,2955,2956,1494,2957] [.M 0x7d0770c80,.M 0x7cc770c80]
private theorem st60 : Vr0 10 (extend rw5 14 1672) 15 sc60 = true := by decide +kernel
private def sc61 : Cert := .A 14 [2597,2594,1494,2958,2706,575,2959,2960] [.M 0x4a418820,.M 0x7c4773c80]
private theorem st61 : Vr0 10 (extend rw5 14 3720) 15 sc61 = true := by decide +kernel
private def sc62 : Cert := .A 14 [2597,2594,59,232,2961,2962] [.M 0x4a418820,.M 0x7c4773c80]
private theorem st62 : Vr0 10 (extend rw5 14 7816) 15 sc62 = true := by decide +kernel
private def sc63 : Cert := .A 14 [2597,2963,575,2964,187,2736,2965,2962,2602,2966] [.M 0x7c4773c80,.M 0x7cc770c80]
private theorem st63 : Vr0 10 (extend rw5 14 904) 15 sc63 = true := by decide +kernel
private def sc64 : Cert := .A 14 [2597,1494,2594,2967,2968,575,2962,2969] [.M 0x4a418820,.M 0x7c4773c80]
private theorem st64 : Vr0 10 (extend rw5 14 1928) 15 sc64 = true := by decide +kernel
private def sc65 : Cert := .A 14 [2597,2594,662,2748,2602,2970,2962] [.M 0x4a418820,.M 0x7c4773c80]
private theorem st65 : Vr0 10 (extend rw5 14 3976) 15 sc65 = true := by decide +kernel
private def sc66 : Cert := .A 4 [1,1435,2597,2962,1533,2691,200,2595,499,23,25,64,65,26,2971,2972] [.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2594,2597,2962,149,2973,2799] [],.A 4 [2974,2975,43,2779,2597,2620,2962,187,2971] [.M 0x7cb020c41],.A 15 [2594,2962,2597,2976,2973] [],.A 3 [2977,2978,2962,2779,43,1533,2975,2811] [.M 0x7ca41c020],.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7caf20c41,.A 3 [2979,2980,2962,149,2593,2830,2601,23,455,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20c41,.A 3 [2980,2962,662,2074,1494,2814,924,2830,2622,1700,23,2596,24,2597,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
private theorem st66 : Vr0 10 (extend rw5 14 8072) 15 sc66 = true := by decide +kernel
private def sc67 : Cert := .A 14 [2597,575,2594,149,2981,2982,2702,2983,467,2984,1875,2985,2986,2987] [.M 0x7d0970c80,.M 0x7d0973c80,.M 0x7d0970c80]
private theorem st67 : Vr0 10 (extend rw5 14 1608) 15 sc67 = true := by decide +kernel
private def sc68 : Cert := .A 14 [2597,149,2594,2988,1494,2989,1875,2990] [.M 0x4a418820,.M 0x7d0973c80]
private theorem st68 : Vr0 10 (extend rw5 14 3656) 15 sc68 = true := by decide +kernel
private def sc69 : Cert := .A 14 [2597,149,2594,2874,2990] [.M 0x4a418820,.M 0x7d0973c80]
private theorem st69 : Vr0 10 (extend rw5 14 7752) 15 sc69 = true := by decide +kernel
private def sc70 : Cert := .A 14 [2597,1494,2594,2991,2992,575] [.M 0x7caf20c41]
private theorem st70 : Vr0 10 (extend rw5 14 3912) 15 sc70 = true := by decide +kernel
private def sc71 : Cert := .A 4 [1,1435,2597,2990,1533,2691,200,2595,499,23,25,64,65,26,2993,2994] [.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2594,2597,2990,149,2995,2799] [],.A 4 [2996,43,2980,2691,2597,2831,23,2075,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2594,2990,2597,2997,2995] [],.A 4 [2996,2980,662,2691,2597,2620,23,455,2075,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st71 : Vr0 10 (extend rw5 14 8008) 15 sc71 = true := by decide +kernel
private def sc72 : Cert := .A 14 [2597,149,2594,2874,2998,2602] [.M 0x7c4773c80]
private theorem st72 : Vr0 10 (extend rw5 14 3784) 15 sc72 = true := by decide +kernel
private def sc73 : Cert := .A 4 [1,1435,2597,1533,2691,200,2595,499,23,25,64,65,26,1509,1555] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7d0770c80,.M 0x7d0770c80,.M 0x7d0770c80,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7d0770c80,.M 0x7d0770c80,.M 0x7d0770c80,.M 0x7d0770c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7d0770c80,.M 0x7d0770c80,.A 15 [2594,2597,2771,2768,575,2999,2799] [],.A 4 [2771,2980,662,2597,3000,1041,23,2595,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0770c80,.M 0x7d0770c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st73 : Vr0 10 (extend rw5 14 7880) 15 sc73 = true := by decide +kernel
private def sc74 : Cert := .A 14 [2597,3001,1494,3002] [.M 0x7c4773c80]
private theorem st74 : Vr0 10 (extend rw5 14 1992) 15 sc74 = true := by decide +kernel
private def sc75 : Cert := .A 4 [1,1435,2597,1075,2691,1533,2075,2916,2620,1494,1041,23,455,2595,25,64,65,26,3003,3004] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7c2e3bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2594,2597,2768,3005,662,3006] [],.M 0x7d8e3bc83,.A 4 [2980,662,2597,2691,2916,1769,499,1533,23,455,2595,200,25,64,26,3004] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2594,3005,2822,3007,662] [],.M 0x7d8e3bc83,.A 4 [2980,662,2691,2597,1769,2606,2732,924,3008,2916,117,499,23,2928,455,2595,24,25,64,26,3004,3009] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8e3bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st75 : Vr0 10 (extend rw5 14 4040) 15 sc75 = true := by decide +kernel
private def sc76 : Cert := .A 14 [2597,2594,2935,662,3010,3011] [.M 0x4a418820]
private theorem st76 : Vr0 10 (extend rw5 14 3850) 15 sc76 = true := by decide +kernel
private def sc77 : Cert := .A 3 [3012,2626,149,1678,2940,126,1041,23,2596,25,64,65,26] [.M 0x7d0778c80,.M 0x7d0778c80,.A 15 [2597,2655,1494,2656,2940] [],.A 3 [3013,3014,3015,3016,3017] [],.A 15 [2597,2594,3012,3018,2678] [],.A 1 [3019,2678,3020,3021,2626,3022,232,3012,2940] [],.M 0x7ca41bc20,.A 4 [2688,2940,662,2597,2691,2620,2867,23,455,2075,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7ca41bc20,.A 4 [3015,662,2597,2606,924,2675,2928,2691,117,23,2595,24,2075,25,64,26,3023] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
private theorem st77 : Vr0 10 (extend rw5 14 7946) 15 sc77 = true := by decide +kernel
private def sc78 : Cert := .A 14 [2597,2594,3024,662,3025,3026] [.M 0x4a418820]
private theorem st78 : Vr0 10 (extend rw5 14 1930) 15 sc78 = true := by decide +kernel
private def sc79 : Cert := .A 4 [1,662,1075,2691,2597,1533,1041,3027,2935,2916,2075,2601,23,455,2595,25,64,65,26,3028] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.A 3 [3029,3030,2779,43,3031,149,2075,3022,2975,187,3032,1075,3033] [],.M 0x7d8e3bc83,.A 15 [2594,2974,2597,662,3034,3035,2975,3029] [],.M 0x7d8e3bc83,.A 15 [2594,2597,2974,2768,3035,2975] [.M 0x7ca41c020],.A 3 [2977,3036,2779,1,3037,3022,3038,2594] [],.M 0x7d8e3bc83,.A 15 [2594,2977,2597,3022,187,3035,1318] [],.M 0x7d8e3bc83,.A 15 [2594,2597,662,3035,2779,2977,59] [],.M 0x7d8e3bc83,.A 3 [2977,2779,3030,1,2975,126] [.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020],.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.A 15 [2594,3039,1494,3040,2602,2979] [],.M 0x7d8e3bc83,.A 3 [3041,2979,2980,662,1041,2594,23,455,64] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2594,3042,575,3043] [.M 0x7ca41c020],.M 0x7d8e3bc83,.A 3 [3041,2980,924,1,2593,1769,23,467,455,24,25,2594,64,3044] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8e3bc83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2594,2597,2974,2768,3035,1494,2770] [],.M 0x7caf20dc1,.A 4 [2974,2975,43,2779,2597,1494,2620,1533] [.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7cb020c41,.M 0x7cb020c41],.A 15 [2594,2597,2822,3035,662,2779,2823] [],.M 0x7caf20dc1,.A 3 [2977,3029,2779,1,2975,126,3045,2867,2594] [.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7ca41c020],.M 0x7caf20dc1,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 3 [2979,2980,2629,575,2811,2852,1041,23,455,24,2594,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20dc1,.M 0x7caf20c41,.M 0x7caf20c41,.A 3 [2980,662,2832,2594,2833,1769,2629,3046,370,3028,2831,1533,1700,23,455,2596,63,25,64,26,2834] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20dc1]
set_option maxHeartbeats 16000000 in
private theorem st79 : Vr0 10 (extend rw5 14 3978) 15 sc79 = true := by decide +kernel
private def sc80 : Cert := .A 14 [2597,2594,149,3047,3048] [.M 0x4a418820]
private theorem st80 : Vr0 10 (extend rw5 14 3658) 15 sc80 = true := by decide +kernel
private def sc81 : Cert := .A 4 [1,1435,2597,2982,200,2691,2595,1533,499,3049,23,25,64,65,26] [.M 0x7d041b820,.M 0x7d041b820,.M 0x7d041b820,.A 15 [2594,2982,3050,3051,2597,3052,2432] [],.A 15 [2594,2982,2597,662,3034,3050,2432] [],.A 15 [2594,2597,2982,2768,3050,2432] [],.M 0x7d041b820,.M 0x7d041b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d041b820,.M 0x7d041b820,.A 15 [2594,2597,2982,2768,3050,2432] [],.A 4 [2771,2996,43,2982,2691,2597,3053,23,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d041b820,.M 0x7d041b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st81 : Vr0 10 (extend rw5 14 7754) 15 sc81 = true := by decide +kernel
private def sc82 : Cert := .A 4 [1,1435,2597,1075,2691,1533,2075,3054,2916,2620,1041,3055,23,455,2595,25,64,65,26] [.A 9 [2980,3056,3041,3057,3058,3059,3060,3061,3062,23,455,3063,2831,25,26,3064,3065] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce979062,.M 0x7ce979062],.M 0x7d8e4bc83,.A 15 [2594,3066,2597,232,1875,2075,3067,3068] [],.A 9 [2980,3056,3041,3069,3058,3070,3071,3072,23,455,3073,3074,26,3075,3076] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d041c020,.M 0x7ce879062,.M 0x7ce879062],.M 0x7d8e43c83,.A 15 [2594,3066,59,2597,2608,467,3077,2610,3068] [],.M 0x7d8e43c83,.A 15 [2594,2597,3078,59,1016,3068,3077] [],.M 0x7d8e4bc83,.M 0x7d8e4bc83,.A 15 [2594,2597,662,3068,3079,59] [.M 0x7ca41c020],.M 0x7d8e43c83,.M 0x7d8e43c83,.A 15 [2594,3068,662,3080,2748,2602] [.M 0x7ca41c020],.M 0x7d8e43c83,.A 4 [2996,2980,662,2691,2597,2620,2867,23,455,2075,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20dc1,.M 0x7d8f20dc1,.A 4 [2996,2980,662,2691,2597,2620,2867,23,455,2075,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20dc1,.M 0x7d8f20dc1,.A 4 [2996,2980,662,2691,2597,2620,2606,2867,23,455,24,2075,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st82 : Vr0 10 (extend rw5 14 3914) 15 sc82 = true := by decide +kernel
private def sc83 : Cert := .A 14 [2597,2594,3081,149,3082] []
private theorem st83 : Vr0 10 (extend rw5 14 1738) 15 sc83 = true := by decide +kernel
private def sc84 : Cert := .A 4 [1,1435,3083,2597,924,2620,1533,2691,2075,1494,2595,3084,1075,23,455,25,64,65,26] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7d041b820,.M 0x7d041b820,.M 0x7d041b820,.A 15 [2594,2771,2597,3085,575,2980,2843,2513,3086,3087] [],.M 0x7d8e3bc83,.A 15 [2594,2771,2597,662,3034,2980,2513] [.M 0x7ca41c020],.M 0x7d8e3bc83,.A 15 [2594,2597,2771,2768,2513,3041] [.M 0x7ca41c020],.M 0x7d041b820,.M 0x7d041b820,.M 0x7d041b820,.M 0x7d041b820,.M 0x7d041b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7d041b820,.M 0x7d041b820,.M 0x7d041b820,.A 15 [2594,2597,2771,2768,1494,2513,2770] [],.M 0x7caf20dc1,.A 4 [2771,2980,2597,499,3088,3084,23,1494,455,2595,200,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d041b820,.M 0x7d041b820,.M 0x7d041b820,.M 0x7d041b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st84 : Vr0 10 (extend rw5 14 3786) 15 sc84 = true := by decide +kernel
private def sc85 : Cert := .A 4 [575,1,2606,3089,2597,117,1533,2691,2928,3081,59,654,200,1875,23,2595,24,2075,25,64,65,26] [.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7d8e3bc83,.M 0x7d6e3bc83,.M 0x7d8e3bc83,.A 15 [2594,2597,662,3090,3091,59] [.M 0x7ca41c020],.M 0x7d8e3bc83,.M 0x7d6e3bc83,.M 0x7d8e3bc83,.A 15 [2594,3090,662,3092,2748,2602] [.M 0x7ca41c020],.M 0x7d6e3bc83,.M 0x7d8e3bc83,.A 4 [2980,662,3093,2606,924,3024,2928,2691,1041,23,2595,24,25,64,26,3094] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20dc1,.M 0x7d8f20dc1,.A 4 [2980,662,2597,2606,924,3024,2928,2691,117,23,2595,24,2075,25,64,26,3094] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20dc1,.M 0x7d8f20dc1,.A 4 [2980,662,2606,2597,3024,466,2691,2843,1041,3095,2928,654,23,2595,375,24,63,25,64,26,3094] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20dc1,.M 0x7d8f20dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st85 : Vr0 10 (extend rw5 14 1994) 15 sc85 = true := by decide +kernel
private def sc54 : Cert := .A 3 [1,149,1533,1678,126,2593,2594,23,2595,2596,25,64,65,26] [sc55,sc56,sc57,sc58,sc59,sc60,sc61,sc62,sc63,sc64,sc65,sc66,sc67,sc68,sc69,sc70,sc71,sc72,sc73,sc74,sc75,.M 0x7ca41b820,.M 0x7ca41b820,sc76,sc77,.M 0x7ca41b820,.M 0x7ca41b820,sc78,sc79,sc80,sc81,.M 0x7ca41b820,sc82,sc83,sc84,.M 0x7ca41b820,sc85]
set_option maxHeartbeats 16000000 in
private theorem st54 : Vr0 11 rw5 14 sc54 = true := by
  refine verify_ask_split (surv := [3592,7688,1800,3848,7944,1672,3720,7816,904,1928,3976,8072,1608,3656,7752,3912,8008,3784,7880,1992,4040,10,7690,3850,7946,3722,7818,1930,3978,3658,7754,1866,3914,1738,3786,970,1994]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st55,st56,st57,st58,st59,st60,st61,st62,st63,st64,st65,st66,st67,st68,st69,st70,st71,st72,st73,st74,st75,(by decide +kernel : Vr0 10 (extend rw5 14 10) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7690) 15 (.M 0x7ca41b820) = true),st76,st77,(by decide +kernel : Vr0 10 (extend rw5 14 3722) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7818) 15 (.M 0x7ca41b820) = true),st78,st79,st80,st81,(by decide +kernel : Vr0 10 (extend rw5 14 1866) 15 (.M 0x7ca41b820) = true),st82,st83,st84,(by decide +kernel : Vr0 10 (extend rw5 14 970) 15 (.M 0x7ca41b820) = true),st85⟩
private def sc86 : Cert := .A 13 [2597,3096,2594,662,3097,3098] [.M 0x4a418820]
private theorem st86 : Vr0 11 (extend rw4 13 1930) 14 sc86 = true := by decide +kernel
private def rw6 : Rows := extend rw4 13 3978
private def sc88 : Cert := .A 14 [2597,43,2594,3085,3101,3102,2736,1494,187,3103,2602,3104,3105] [.M 0x7de418820,.A 14 [3106,3107,2594,3085,3108,3109,3110,187,2736,3111] [],.M 0x7d0a7b880]
private theorem st88 : Vr0 10 (extend rw6 14 4752) 15 sc88 = true := by decide +kernel
private def sc89 : Cert := .A 14 [2597,2594,662,2702,3112,59,3113,117,3114,3115] [.M 0x4a418820,.M 0x7ca41bc20]
private theorem st89 : Vr0 10 (extend rw6 14 5776) 15 sc89 = true := by decide +kernel
private def sc90 : Cert := .A 14 [2594,2597,662,3112,59,2961] [.A 4 [3116,3117,3118,1435,3119,3120,3121,3122,3123,3124,3125,3126,3127,3128,3129,3130,3131,3132,3133,3134,3135,3136,3137,3138,3139,3140,3141] [.A 4 [3142,3143,3144,3145,2597] []],.M 0x4a418820,.M 0x7ca41bc20]
private theorem st90 : Vr0 10 (extend rw6 14 7824) 15 sc90 = true := by decide +kernel
private def sc91 : Cert := .A 14 [2594,3146,43,3147,1533,1489,3148,2602,3149,3150] [.M 0x7de418820,.M 0x7d0978c80,.M 0x7d0978c80]
private theorem st91 : Vr0 10 (extend rw6 14 4496) 15 sc91 = true := by decide +kernel
private def sc92 : Cert := .A 14 [2594,575,2597,3151,3152,187,3112,3153,3154,3155] [.A 14 [2594,3156,3157,575,3158,3159] [],.M 0x4a418820,.M 0x7ca41bc20]
private theorem st92 : Vr0 10 (extend rw6 14 5008) 15 sc92 = true := by decide +kernel
private def sc93 : Cert := .A 14 [2594,2597,662,3112,2748,2602,3160] [.A 3 [3159,3022,3161,3162,3163,1,3164,3165,3166,662,3167,3168,3119,3169,3125,3170,2597,3129,3171,3130,3131,3172,3134,3135,3136,3173,3174,3175,3176,3140,3177,3178] [.M 0x7de418820,.M 0x7de418820],.M 0x4a418820,.M 0x7ca41bc20]
private theorem st93 : Vr0 10 (extend rw6 14 6032) 15 sc93 = true := by decide +kernel
private def sc94 : Cert := .A 3 [1,149,1075,2629,2594,1533,2075,3179,2811,2596,370,2867,23,455,25,64,65,26,3100,2971,3180] [.M 0x7d0978c80,.M 0x7d0978c80,.M 0x7d0978c80,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7d0978c80,.M 0x7d0978c80,.M 0x7d0978c80,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7ca41bc20,.A 15 [2597,2594,3112,2935,2973,662,3181,3182] [],.A 15 [2597,2594,3112,2935,2973,662,3181,3183] [],.A 3 [3184,3119,3185,1,3186,126] [.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 15 [2597,2594,3112,3187,2973,662,3181,3188] [],.A 15 [2597,3112,2594,662,2973,3189,3181,2676] [],.A 3 [3184,3119,1,1494,654,1075,2594,59,2811,2610,1533,2971] [.M 0x7d0980c80,.M 0x7d0980c80,.M 0x7d0980c80,.M 0x7d0980c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020],.A 3 [3184,3119,3190,1,3191,1075] [.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020],.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 4 [2850,662,2973,2691,3192,2606,2928,924,3193,1041,3194,23,2610,455,2595,24,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [2850,662,2973,2691,3192,499,2916,924,2867,23,455,2595,25,64,26,3100] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 4 [2850,662,2973,3195,3192,3187,2691,2595,1041,3194,23,455,1533,63,25,64,26,3100,3196] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [2850,662,2973,2691,3192,2606,2928,924,3193,1041,3194,23,1494,455,2595,24,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st94 : Vr0 10 (extend rw6 14 8080) 15 sc94 = true := by decide +kernel
private def sc95 : Cert := .A 14 [2597,2594,1494,3197,3198,2702] [.M 0x7ca41bc20]
private theorem st95 : Vr0 10 (extend rw6 14 5840) 15 sc95 = true := by decide +kernel
private def sc96 : Cert := .A 3 [1,149,1075,2629,2594,1533,2075,3179,2811,2596,370,2867,23,455,25,64,65,26,3100,1509,1510] [.M 0x7c2f4b883,.M 0x7c2f4b883,.M 0x7c2f4b883,.M 0x7c2f4b883,.M 0x7c2f4b883,.M 0x7c2f4b883,.M 0x7c2f4b883,.M 0x7c2f4b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ca41bc20,.A 15 [2597,2594,2999,2935,3199,662] [],.A 15 [2597,2594,3112,2935,2999,662,3200] [],.A 3 [3201,2849,2850,662,1041,2594,23,455,64] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 15 [2597,2999,3202,3187,662] [],.A 15 [2597,3112,2999,662,3203,3189] [],.A 3 [3201,2849,2850,662,1041,2594,23,455,24,64] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [3201,2849,2850,662,1041,2594,23,455,64] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st96 : Vr0 10 (extend rw6 14 7888) 15 sc96 = true := by decide +kernel
private def sc97 : Cert := .A 14 [2594,3204,575,3205] [.M 0x7ca41bc20]
private theorem st97 : Vr0 10 (extend rw6 14 5072) 15 sc97 = true := by decide +kernel
private def sc98 : Cert := .A 3 [1,59,2629,126,1494,2594,2811,1533,2622,117,575,370,3206,2831,1075,2852,232,23,2814,654,455,2596,24,1875,25,64,65,26,3100,3003,3207] [.M 0x7d0978c80,.M 0x7d0978c80,.M 0x7d0978c80,.M 0x7d0978c80,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ca41bc20,.A 15 [2597,2594,3208,2935,3209,662] [],.M 0x7d6f43883,.A 15 [2597,2594,3112,2935,3208,662,3210] [],.A 3 [3201,2850,924,1,2593,1769,23,467,455,24,25,2594,64,3207] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 15 [2597,3208,3211,3212,662] [],.M 0x7d6f3b883,.A 15 [2597,3112,3208,662,3213,3214] [],.A 3 [3201,2850,1769,1494,2593,2074,466,23,455,24,126,63,25,2594,64,3207] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d6f3b883,.M 0x7d6f3b883,.A 3 [3201,2850,924,1,2593,1769,23,467,455,24,25,2594,64,3207] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st98 : Vr0 10 (extend rw6 14 6096) 15 sc98 = true := by decide +kernel
private def sc99 : Cert := .A 14 [2594,2597,2768,3112,662,3215,3216] [.M 0x4a418820]
private theorem st99 : Vr0 10 (extend rw6 14 5778) 15 sc99 = true := by decide +kernel
private def sc100 : Cert := .A 4 [1,662,1075,2691,1533,2597,1041,3099,2935,2916,2075,2601,23,455,2595,25,64,65,26,3100] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.A 4 [2800,2801,2802,1494,3217] [],.M 0x7d8d3bc83,.A 15 [2597,2594,2800,662,3034,3218,3219] [.M 0x7ca41c020],.M 0x7d8d3bc83,.A 15 [2597,2594,662,3218,2801,59] [.M 0x7ca41c020],.A 4 [2806,3220,3221,2802,43,1533,3222,3223,3224] [],.M 0x7d8d3bc83,.A 15 [2597,2594,2808,2802,187,3112,2736,3225] [],.M 0x7d8d3bc83,.A 15 [2597,2594,662,3112,2802,2808,59] [],.M 0x7d8d3bc83,.A 4 [2806,3220,3221,2802,43,1533,2808,2620] [.M 0x7cb020c41],.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.A 15 [2597,2594,1494,3039,3226,2702,2809] [],.M 0x7d8d3bc83,.A 3 [2809,2810,662,2629,2594,2811,23,455,2075,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [2597,2594,575,3042,3043] [.M 0x7ca41c020],.M 0x7d8d3bc83,.A 3 [2810,662,2629,2594,1769,2812,2622,924,3206,2831,467,2830,23,2814,455,2596,24,25,64,26,3100,3044] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8d3bc83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 15 [2597,2594,2768,2800,3112,1494,2770] [],.M 0x7caf20da1,.A 4 [2800,2801,2802,1494,3227] [],.A 15 [2597,2594,2822,3112,662,2802,2823] [],.M 0x7caf20da1,.A 4 [2806,3220,2802,1,2808,200,3228,2702,2597] [.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7cb020c41],.M 0x7caf20da1,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7cef20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 3 [2809,2810,662,2629,2594,2811,3229,23,455,24,2075,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20da1,.M 0x7caf20c41,.M 0x7caf20c41,.A 3 [2810,662,2832,2594,2833,1769,2629,3046,370,3100,2831,1533,1700,23,455,2596,63,25,64,26,2834] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20da1]
set_option maxHeartbeats 16000000 in
private theorem st100 : Vr0 10 (extend rw6 14 7826) 15 sc100 = true := by decide +kernel
private def sc101 : Cert := .A 14 [2594,2597,2925,3112,662,3230,3231] [.M 0x4a418820]
private theorem st101 : Vr0 10 (extend rw6 14 5010) 15 sc101 = true := by decide +kernel
private def sc102 : Cert := .A 3 [1,662,59,2629,126,3232,1075,2811,2594,3233,2831,1494,117,1533,1016,575,3100,23,455,2596,24,2075,1875,25,64,65,26] [.M 0x7d0978c80,.M 0x7d0978c80,.M 0x7d0978c80,.M 0x7d0978c80,.A 3 [3184,3161,3119,1,3186,126,3234,2811,3235,3236] [.M 0x7d0780c80,.M 0x7d0780c80],.M 0x7d6f43883,.A 3 [3184,3161,3119,1494,3191,662,1476,1075,2594,3237,3238,3186] [.M 0x7d0780c80,.M 0x7d0780c80],.A 15 [2597,2594,662,3112,3239,2931,3119,3186,1476,134] [],.M 0x7d6f43883,.M 0x7d6f43883,.A 15 [2597,2594,662,3112,2867,2931,59,3119,3186,1016] [],.A 15 [2597,2594,3112,662,2931,3119,3186,59] [],.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d6f3b883,.A 3 [3184,3161,3119,1,3191,1075,3240,2867,3241,3242] [.M 0x7d0780c80,.M 0x7d0780c80],.A 15 [2597,2594,43,3112,3119,3184,2931,1533,1489,3243] [.M 0x7c477c080],.M 0x7d6f3b883,.M 0x7d6f3b883,.A 15 [2597,3112,662,2594,3214,2931,3119,3191,59,1476] [],.A 15 [2597,2594,3112,662,2931,3119,2602,3184] [.M 0x7c477c080],.M 0x7d6f3b883,.M 0x7d6f3b883,.A 15 [2597,3112,2594,662,2931,3119,3191,59] [],.A 3 [3184,3161,3119,1,1494,3093,1075,3045,1533] [.M 0x7d0980c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7ca41c020],.M 0x7d0978c80,.M 0x7d0978c80,.A 15 [2597,3244,1494,3245,2602] [.M 0x7dac7c080],.M 0x7d6f43883,.A 15 [2597,3246,575,3247,2602] [.M 0x7cb020c41],.A 4 [2850,662,2597,2691,3192,2606,2928,924,3193,117,499,2929,2732,23,455,2595,24,25,64,26,3248] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.A 15 [2597,3249,43,3250] [.M 0x7c477c080],.M 0x7d6f3b883,.A 15 [2597,3251,575,3252,2602] [.M 0x7c477c080],.A 4 [2850,662,2597,2924,3253,3254,924,2691,2843,1041,499,2929,2916,187,23,2860,2928,455,2595,24,63,25,64,26,3255] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d6f3b883,.M 0x7d6f3b883,.A 4 [2850,662,2597,2691,3192,2606,2928,924,3193,117,499,2929,2732,23,455,2595,24,25,64,26,3256] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41bc20,.M 0x7ca41bc20,.A 15 [2597,2594,3112,2935,2931,662,3119,3257] [],.M 0x7caf191c1,.A 15 [2597,2594,3112,2935,2931,662,3119,3183] [],.A 3 [3184,3161,3119,1,3186,126,3045,2867,2594] [.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7ca41c020],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 15 [2597,2594,3112,3212,2931,662,3119,3258] [],.M 0x7caf191c1,.A 15 [2597,3112,2594,662,2931,3214,3119,3259] [],.A 3 [3184,3161,3119,1494,43,1075,134,3045,2594,3260] [.M 0x7d0980c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7ca41c020,.M 0x7ca41c020],.M 0x7caf191c1,.M 0x7caf191c1,.A 3 [3184,3161,3119,1,3191,1075,3045,2867,2594] [.M 0x7d0980c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7ca41c020],.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 4 [2850,662,2597,2924,3253,3254,924,2691,2843,1041,499,2929,2916,187,429,23,2928,455,2595,24,63,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41bc20,.M 0x7d6f191c1,.A 4 [2850,662,2597,2691,3192,2606,2928,924,3193,1494,1041,3194,2929,23,455,2595,24,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7d041bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 4 [2850,662,2597,2691,3192,3212,2606,2928,1041,3194,654,2927,23,455,24,25,64,26,3261] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41bc20,.M 0x7d6f191c1,.A 4 [2850,662,2597,2924,3253,3254,924,2691,2843,1041,499,2929,2916,1494,23,2860,187,2928,455,2595,24,63,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d6f191c1]
set_option maxHeartbeats 16000000 in
private theorem st102 : Vr0 10 (extend rw6 14 6034) 15 sc102 = true := by decide +kernel
private def sc103 : Cert := .A 3 [1,149,59,2629,126,3262,2594,1075,2811,3206,3263,2622,2074,1533,2075,2831,3264,1016,2867,23,2814,455,2596,24,25,64,65,26,3100] [.A 15 [2597,2836,2594,134,3265,499,149,3112,2850,3266,2736,3267] [.M 0x7d0978c80],.M 0x7d6f4b883,.A 15 [2597,2836,2594,662,2599,1016,3112,2867,1041,149,3267,3268,3269] [.M 0x7d0978c80],.A 15 [2597,2594,149,3267,499,3270,1875,59,2836] [],.M 0x7d6f4b883,.M 0x7d6f4b883,.M 0x7d6f4b883,.A 15 [2597,2594,3267,662,3271,59] [.M 0x7dac7c080],.A 15 [2597,2836,3267,1533,2879,3272,2850,2595,1,3273] [.M 0x7d0778c80,.M 0x7cc778c80],.M 0x7d6f3b883,.A 15 [2597,2836,3112,1476,3274,149,2594,3194,2850,3275,2736,3267] [.M 0x7d0778c80],.A 15 [2597,3267,2836,43,2842,2594,3276,3112,3277] [],.M 0x7d6f3b883,.M 0x7d6f3b883,.A 15 [2597,3112,1494,2836,2594,2706,2732,575,3267,3278] [],.A 15 [2597,3267,2594,59,2836,232,3112,2850] [],.M 0x7d6f3b883,.M 0x7d6f3b883,.M 0x7d6f3b883,.A 15 [2597,3267,3279,662,2748,2602] [.M 0x7c477c080],.M 0x7d6f3b883,.M 0x7d6f3b883,.A 15 [2597,3112,3267,662,3280,59] [.M 0x7c477c080],.A 3 [2849,2850,2629,575,2811,2852,1041,23,455,24,2594,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7caf191c1,.M 0x7d6f191c1,.M 0x7caf191c1,.A 3 [2849,2850,2629,575,2811,2852,1041,23,455,24,2594,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7caf191c1,.M 0x7d6f191c1,.M 0x7caf191c1,.A 3 [2849,2850,2811,575,2812,2832,3000,1041,23,455,24,63,2594,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d6f191c1,.M 0x7d6f191c1,.A 3 [2849,2850,2629,575,2811,2852,1041,23,455,24,2594,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st103 : Vr0 10 (extend rw6 14 5842) 15 sc103 = true := by decide +kernel
private def sc104 : Cert := .A 3 [43,149,3281,1075,2832,1016,2594,2811,3100,3282,3046,1533,1,2075,3283,1476,2831,924,3284,2867,23,455,2596,134,1678,63,25,64,65,26] [.M 0x7d0978c80,.M 0x7d6f43883,.M 0x7d4f43883,.M 0x7d6f43883,.M 0x7d6f43883,.A 15 [2597,2594,3285,662,3286,59] [.M 0x7dac7c080],.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d4f3b883,.M 0x7d6f3b883,.M 0x7d6f3b883,.A 15 [2597,3285,3287,662,2748,2602] [.M 0x7c477c080],.M 0x7d4f3b883,.M 0x7d4f3b883,.M 0x7d6f3b883,.M 0x7d6f3b883,.A 15 [2597,3112,3285,662,3288,59] [.M 0x7c477c080],.A 3 [2850,662,2832,3093,3289,1769,2629,3046,370,3100,2831,1700,23,455,2596,1533,63,25,64,26,3290] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7caf191c1,.M 0x7d6f191c1,.M 0x7caf191c1,.A 3 [2850,662,2832,2594,3289,1769,2629,3046,370,3100,2831,1533,1700,23,455,2596,63,25,64,26,3290] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7d6f191c1,.M 0x7caf191c1,.A 3 [2850,662,2832,2594,3289,1769,2629,3046,370,3100,3291,1533,2831,1700,23,455,63,25,64,26,3290] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf191c1,.M 0x7d6f191c1,.M 0x7d6f191c1,.A 3 [2850,662,2832,2594,3289,1769,2629,3046,370,3100,2831,1533,1700,23,455,2596,63,25,64,26,3290] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st104 : Vr0 10 (extend rw6 14 5074) 15 sc104 = true := by decide +kernel
private def sc87 : Cert := .A 4 [1,662,1075,2691,1533,2597,1041,3099,2935,2916,2075,2601,23,455,2595,25,64,65,26,3100] [.M 0x7ce971062,.M 0x7ce971062,.M 0x7ce971062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,sc88,.M 0x7d8d3b883,sc89,.M 0x7d8d3b883,sc90,sc91,.M 0x7d8d3b883,sc92,.M 0x7d8d3b883,sc93,.M 0x7d8d3b883,sc94,.M 0x7ce971062,.M 0x7ce971062,.M 0x7ce971062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,sc95,.M 0x7d8d3b883,sc96,sc97,.M 0x7d8d3b883,sc98,.M 0x7d8d3b883,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,sc99,.M 0x7cae20da1,sc100,sc101,.M 0x7cae20da1,sc102,.M 0x7cae20da1,.M 0x7cee20c41,.M 0x7cee20c41,.M 0x7cee20c41,.M 0x7cee20c41,.M 0x7cee20c41,.M 0x7cee20c41,.M 0x7cee20c41,.M 0x7cae20c41,.M 0x7cae20c41,sc103,.M 0x7d8e20da1,.M 0x7cae20c41,.M 0x7cae20c41,sc104,.M 0x7d8e20da1]
set_option maxHeartbeats 16000000 in
private theorem st87 : Vr0 11 rw6 14 sc87 = true := by
  refine verify_ask_split (surv := [5648,3600,7696,4880,1808,5904,3856,7952,4752,1680,5776,3728,7824,4496,912,5008,1936,6032,3984,8080,1616,3664,7760,5968,3920,8016,5840,3792,7888,5072,2000,6096,4048,18,7698,5906,3858,7954,5778,3730,7826,5010,1938,6034,3986,5714,3666,7762,4946,1874,5970,3922,4818,1746,5842,3794,4562,978,5074,2002]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : Vr0 10 (extend rw6 14 5648) 15 (.M 0x7ce971062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 3600) 15 (.M 0x7ce971062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 7696) 15 (.M 0x7ce971062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 4880) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 1808) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 5904) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 3856) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 7952) 15 (.M 0x7ce871062) = true),st88,(by decide +kernel : Vr0 10 (extend rw6 14 1680) 15 (.M 0x7d8d3b883) = true),st89,(by decide +kernel : Vr0 10 (extend rw6 14 3728) 15 (.M 0x7d8d3b883) = true),st90,st91,(by decide +kernel : Vr0 10 (extend rw6 14 912) 15 (.M 0x7d8d3b883) = true),st92,(by decide +kernel : Vr0 10 (extend rw6 14 1936) 15 (.M 0x7d8d3b883) = true),st93,(by decide +kernel : Vr0 10 (extend rw6 14 3984) 15 (.M 0x7d8d3b883) = true),st94,(by decide +kernel : Vr0 10 (extend rw6 14 1616) 15 (.M 0x7ce971062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 3664) 15 (.M 0x7ce971062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 7760) 15 (.M 0x7ce971062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 5968) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 3920) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw6 14 8016) 15 (.M 0x7ce871062) = true),st95,(by decide +kernel : Vr0 10 (extend rw6 14 3792) 15 (.M 0x7d8d3b883) = true),st96,st97,(by decide +kernel : Vr0 10 (extend rw6 14 2000) 15 (.M 0x7d8d3b883) = true),st98,(by decide +kernel : Vr0 10 (extend rw6 14 4048) 15 (.M 0x7d8d3b883) = true),(by decide +kernel : Vr0 10 (extend rw6 14 18) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 7698) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 5906) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 3858) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 7954) 15 (.M 0x7cae20c41) = true),st99,(by decide +kernel : Vr0 10 (extend rw6 14 3730) 15 (.M 0x7cae20da1) = true),st100,st101,(by decide +kernel : Vr0 10 (extend rw6 14 1938) 15 (.M 0x7cae20da1) = true),st102,(by decide +kernel : Vr0 10 (extend rw6 14 3986) 15 (.M 0x7cae20da1) = true),(by decide +kernel : Vr0 10 (extend rw6 14 5714) 15 (.M 0x7cee20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 3666) 15 (.M 0x7cee20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 7762) 15 (.M 0x7cee20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 4946) 15 (.M 0x7cee20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 1874) 15 (.M 0x7cee20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 5970) 15 (.M 0x7cee20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 3922) 15 (.M 0x7cee20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 4818) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 1746) 15 (.M 0x7cae20c41) = true),st103,(by decide +kernel : Vr0 10 (extend rw6 14 3794) 15 (.M 0x7d8e20da1) = true),(by decide +kernel : Vr0 10 (extend rw6 14 4562) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw6 14 978) 15 (.M 0x7cae20c41) = true),st104,(by decide +kernel : Vr0 10 (extend rw6 14 2002) 15 (.M 0x7d8e20da1) = true)⟩
private def sc105 : Cert := .A 13 [2597,149,2594,3292,3293] [.M 0x4a418820]
private theorem st105 : Vr0 11 (extend rw4 13 3658) 14 sc105 = true := by decide +kernel
private def sc106 : Cert := .A 4 [1,1435,2597,1533,2691,200,2595,499,3294,23,25,64,65,26] [.A 14 [2594,3295,149,2599,2598,1016,3296,2597,3297,232,3298,2601,3299] [],.A 14 [2594,3295,149,2597,3300,2874,3301,3302] [],.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.A 14 [2597,575,2594,3303,2954,2953,2617,59,1494,2702,2602,3304,3305] [.M 0x7de418820,.M 0x7d0d4b883,.M 0x7cc971062],.A 14 [2597,2594,662,2601,3295,59,2958,232,3306] [.M 0x4a418820,.M 0x7ca41bc20],.A 14 [2594,2597,662,3295,59] [.A 3 [3307,2913,3308,149,3309,2593,1,3310,3311,3312,3121,3313,23,64,3129,3131,3132,3139,3141] [],.M 0x4a418820,.M 0x7ca41bc20],.M 0x7d041b420,.M 0x7d041b420,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7d041b420,.M 0x7d041b420,.A 14 [2594,2597,2768,3295,662,2797] [.M 0x4a418820],.A 4 [1,1435,2597,1533,2691,200,2595,499,3294,23,25,64,65,26] [.A 15 [2594,2913,2597,3051,1435,3314,3315,3316,2732,3295] [],.A 15 [2594,2597,2913,2768,1041,3315,1700,3295] [],.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.A 9 [2810,3317,2901,3219,3318,3319,3320,3321,23,26,3322,3323,64,3324,3325] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7c304bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d904bc83,.M 0x7d903bc83,.M 0x7d703bc83],.A 15 [2597,2594,2913,662,3034,3326,3295] [],.A 15 [2597,2594,662,2913,3327,2801] [],.M 0x7d041b420,.M 0x7d041b420,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7d041b420,.M 0x7d041b420,.A 15 [2597,2594,2768,2913,3327,2799] [],.A 4 [2913,2901,2801,149,2691,23,2075,2597,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d041b420,.M 0x7d041b420,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d041b420,.M 0x7d041b420,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st106 : Vr0 11 (extend rw4 13 7754) 14 sc106 = true := by decide +kernel
private def sc107 : Cert := .A 4 [1,1435,1075,2691,2597,1533,2075,3328,2916,2620,1041,3329,23,455,2595,25,64,65,26] [.A 14 [2594,2597,575,3303,3330,149,2702,3316,3331,3332,3333,2617,2075,2602,3334] [.M 0x7c477b880],.M 0x7d8d4b883,.A 14 [2594,2597,149,1875,1435,3331,3333,2075] [.M 0x7ca41bc20],.A 14 [2594,43,2597,3335,3336,3337,467,3239,466,3338,1494,2602,3104] [.M 0x7de418820,.M 0x7d0778c80,.M 0x7d0a78c80],.M 0x7d8d43883,.A 14 [2594,2597,575,3339,3330,3331,1494,3340] [.M 0x4a418820,.M 0x7ca41bc20],.M 0x7d8d43883,.A 14 [2594,2597,59,3331,1016] [.A 3 [3013,3307,1,3124,3341,3342,3343,3344,3345,3346,3347,3348,3349,3350,3351,23,455,25,3352,3129,3130,3131,3172,3132,3353,3134,3135,3136,3137,3138,3354,3140,3355,3356,3177] [],.M 0x4a418820,.M 0x7ca41bc20],.M 0x7d8d4b883,.M 0x7d8d4b883,.A 14 [2594,2597,662,3331,3357,59] [.M 0x7ca41bc20],.M 0x7d8d43883,.M 0x7d8d43883,.A 14 [2594,3331,662,3358,2748,2602] [.M 0x7ca41bc20],.M 0x7d8d43883,.A 4 [1,1435,1075,2691,2597,1533,2075,3328,2916,2620,1041,3329,23,455,2595,25,64,65,26,2971] [.A 15 [2594,3359,2973,117,2083,2597,3360,1435,3361,3362,3041,2617,3180] [],.M 0x7d8d4bc83,.A 15 [2594,2973,662,3331,1875,3363,232,2075,3180] [],.A 15 [2594,2973,3359,187,3364,2597,3041,2860,3362,2736,3180,3365] [.M 0x7d0a80c80],.M 0x7d8d43c83,.A 15 [2594,2973,575,3359,2597,3330,2622,3331,3180,3059] [],.M 0x7d8d43c83,.A 15 [2594,2973,3331,3180,2597,3362,3366] [],.M 0x7d8d4bc83,.M 0x7d8d4bc83,.A 15 [2594,2973,2597,662,3331,3180,3367] [],.M 0x7d8d43c83,.M 0x7d8d43c83,.A 15 [2594,2973,3331,662,3368,3180] [],.M 0x7d8d43c83,.A 4 [2901,2810,3369,1435,2924,499,2867,23,455,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2901,2810,3370,1435,2924,499,2867,23,455,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2901,2810,2691,1494,2620,2083,370,23,455,24,2597,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20da1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20da1,.M 0x7d8e20da1,.A 4 [1,1435,1075,2691,2597,1533,2075,3328,2916,2620,1041,3329,23,455,2595,25,64,65,26] [.A 15 [2597,2594,3359,662,2083,117,2702,3218,370,1875,3371,3372] [.M 0x7c4783c80],.M 0x7d8d4bc83,.A 15 [2597,2594,662,3359,1875,232,2075,3331,3371] [],.A 15 [2594,3359,2597,187,3364,3373,2860,43,3331,3365] [.M 0x7d0780c80,.M 0x7d0a80c80],.M 0x7d8d43c83,.A 15 [2594,2597,3359,575,3330,3374,3331,3059] [],.M 0x7d8d43c83,.A 15 [2594,2597,3359,59,1016,3331,3221] [],.M 0x7d8d4bc83,.M 0x7d8d4bc83,.A 15 [2597,2594,662,3331,3367,59] [.M 0x7ca41c020],.M 0x7d8d43c83,.M 0x7d8d43c83,.A 15 [2594,2597,662,3331,2748,3368,2602] [.M 0x7ca41c020],.M 0x7d8d43c83,.A 4 [2901,2810,3221,1435,2924,499,2867,23,455,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2901,2810,3375,1435,2924,499,2867,23,455,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2901,2810,2691,1494,2620,2083,370,23,455,24,2597,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20da1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cae20da1,.M 0x7d8e20da1,.A 4 [1,1435,59,2691,200,3329,2597,1769,2606,1533,3292,2927,2732,1494,2916,654,117,23,2928,2702,455,2595,24,2075,25,64,65,26,2929] [.A 15 [2594,3359,2597,647,375,3360,1435,3331,2810,3376,2736,2931] [.M 0x7c4783c80],.A 15 [2594,3359,2597,662,2083,117,2931,2702,370,1435,3331,3371,3372] [.M 0x7c4783c80],.M 0x7d8d4bc83,.A 15 [2594,2597,149,3359,3331,3300,3377,1700,1494] [],.A 15 [2594,3359,3331,1533,3345,3378,2810,2596,1,3379] [.M 0x7d0780c80,.M 0x7d0980c80],.A 15 [2594,3359,2931,187,2860,2597,1435,3380,2810,3381,2736,3331] [.M 0x7d0780c80],.M 0x7d8d43c83,.A 15 [2594,3331,3359,43,3364,2597,3382,2931,3069] [],.M 0x7d8d43c83,.A 15 [2594,2931,575,3359,2597,3330,2622,1494,3331,3059] [],.M 0x7d8d43c83,.A 15 [2594,3331,2597,59,3359,1016,2931,2810] [],.M 0x7d8d4bc83,.M 0x7d8d4bc83,.M 0x7d8d4bc83,.A 15 [2594,2597,3331,662,3367,59] [.M 0x7ca41c020],.M 0x7d8d43c83,.M 0x7d8d43c83,.M 0x7d8d43c83,.A 15 [2594,3331,3383,662,2748,2602] [.M 0x7ca41c020],.M 0x7d8d43c83,.A 15 [2594,2931,3331,662,3368,59] [.M 0x7ca41c020],.M 0x7d8d43c83,.A 4 [2901,2810,2691,1494,2620,2083,370,23,455,24,2597,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2901,2810,2691,1494,2620,2083,370,23,455,24,2597,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20da1,.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2901,2810,2620,1494,2606,3195,1678,370,23,455,24,63,2597,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20da1,.A 4 [2901,2810,2691,1494,2620,2083,370,23,455,24,2597,25,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20da1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8e20da1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st107 : Vr0 11 (extend rw4 13 3914) 14 sc107 = true := by decide +kernel
private def sc108 : Cert := .A 13 [2597,3384,2594,149,3385] []
private theorem st108 : Vr0 11 (extend rw4 13 1738) 14 sc108 = true := by decide +kernel
private def sc109 : Cert := .A 4 [1,1494,2691,200,2597,3386,1533,1016,499,1769,2595,1875,23,455,25,64,65,26,3387] [.M 0x7ce971062,.M 0x7ce971062,.M 0x7ce971062,.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.A 14 [2597,43,2594,3085,3101,3102,2736,1494,187,3103,2602,3104,3105] [.M 0x7de418820,.M 0x7dac73d02,.M 0x7cc971062],.M 0x7d8d3b883,.A 14 [2597,2594,662,2702,3388,59,3113,117,3114] [.M 0x4a418820,.M 0x7ca41bc20],.M 0x7d8d3b883,.A 14 [2594,2597,662,3388,59] [.A 3 [3307,2913,2850,662,3309,3310,3347,3389,2594,3390,3391,3392,3313,3393,23,455,64,3129,3343,3131,3132,3350,3134,3136,3138,3355,3141,3394] [],.M 0x4a418820,.M 0x7ca41bc20],.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.A 14 [2594,2597,2768,3388,662,3215] [.M 0x4a418820],.M 0x7cae20da1,.A 4 [1,1494,2691,200,2597,3386,1533,1016,499,1769,2595,1875,23,455,25,64,65,26,3387] [.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.A 9 [2810,3317,3395,3396,2922,3397,3398,3399,23,455,26,3388,3400,3401,3323,3402] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7c304bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d704bc83,.M 0x7d503bc83,.M 0x7d703bc83],.M 0x7d8d3bc83,.A 15 [2597,2594,2913,662,3034,3218,3219] [.M 0x7ca41c020],.M 0x7d8d3bc83,.A 15 [2597,2594,662,2913,3388,2801] [.M 0x7ca41c020],.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.A 15 [2597,2594,2768,2913,1494,3388,2770] [],.M 0x7caf20da1,.A 4 [2913,2801,2597,499,3088,3403,23,455,2595,200,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.M 0x7d041b420,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st109 : Vr0 11 (extend rw4 13 3786) 14 sc109 = true := by decide +kernel
private def sc110 : Cert := .A 4 [575,1,2606,3404,117,2597,1533,2691,2928,3384,59,654,200,1875,23,2595,24,2075,25,64,65,26] [.M 0x7ce971062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7d8d3b883,.M 0x7d6d3b883,.M 0x7d8d3b883,.A 14 [2594,2597,662,3405,3406,59] [.M 0x7ca41bc20],.M 0x7d8d3b883,.M 0x7d6d3b883,.M 0x7d8d3b883,.A 14 [2594,3405,662,3407,2748,2602] [.M 0x7ca41bc20],.M 0x7d6d3b883,.M 0x7d8d3b883,.A 4 [575,1,2606,3404,117,2597,1533,2691,2928,3384,59,654,200,1875,23,2595,24,2075,25,64,65,26,2971] [.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7d8d3bc83,.M 0x7d6d3bc83,.M 0x7d8d3bc83,.A 15 [2594,2973,2597,662,3405,3180,3408] [],.M 0x7d8d3bc83,.M 0x7d6d3bc83,.M 0x7d8d3bc83,.A 15 [2594,2973,3405,662,3409,3180] [],.M 0x7d6d3bc83,.M 0x7d8d3bc83,.A 4 [2810,3369,662,3410,2074,1494,924,499,1700,23,24,2597,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2810,3370,662,2074,1494,2928,924,499,2732,1700,23,2595,24,2597,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2810,662,2606,2973,3096,466,2691,2843,1041,3095,2928,23,654,2595,375,24,63,25,64,26,3411] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20da1,.M 0x7d8f20da1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20da1,.M 0x7d8e20da1,.A 4 [575,1,2606,3404,117,2597,1533,2691,2928,3384,59,654,200,1875,23,2595,24,2075,25,64,65,26] [.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7d8d3bc83,.M 0x7d6d3bc83,.M 0x7d8d3bc83,.A 15 [2597,2594,662,3405,3408,59] [.M 0x7ca41c020],.M 0x7d8d3bc83,.M 0x7d6d3bc83,.M 0x7d8d3bc83,.A 15 [2594,2597,662,3405,2748,3409,2602] [.M 0x7ca41c020],.M 0x7d6d3bc83,.M 0x7d8d3bc83,.A 4 [2810,3221,662,2074,1494,2928,924,499,2732,1700,23,2595,24,2597,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2810,3375,662,2922,2924,2928,1494,1041,499,2732,23,2595,24,2597,25,64,26] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2810,662,2606,2597,3096,466,2691,2843,1041,3095,2928,654,23,2595,375,24,63,25,64,26,3411] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20da1,.M 0x7d8f20da1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cae20da1,.M 0x7d8e20da1,.A 4 [575,1435,3412,2606,1533,117,2597,134,2691,3413,3414,2843,1,1041,3404,2928,654,3384,23,187,2595,375,3103,24,200,63,25,64,65,26] [.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7d8d3bc83,.M 0x7d8d3bc83,.M 0x7d6d3bc83,.M 0x7d8d3bc83,.A 15 [2594,2597,3405,662,3408,59] [.M 0x7ca41c020],.M 0x7d8d3bc83,.M 0x7d6d3bc83,.M 0x7d8d3bc83,.A 15 [2594,3405,3415,662,2748,2602] [.M 0x7ca41c020],.M 0x7d6d3bc83,.M 0x7d8d3bc83,.A 15 [2594,3416,3405,662,3409,59] [.M 0x7ca41c020],.M 0x7d6d3bc83,.M 0x7d8d3bc83,.A 4 [2810,662,2606,3093,3096,466,2691,2843,1041,3414,2928,23,654,2595,375,24,63,25,64,26,3411] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2810,662,2606,2597,3096,466,2691,2843,1041,3414,2928,654,23,2595,375,24,63,25,64,26,3411] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2810,662,2606,2597,3096,466,2691,2843,1041,3414,3417,654,23,2595,375,24,63,25,64,26,3411] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20da1,.A 4 [2810,662,2606,2597,3096,466,2691,2843,1041,3414,2928,654,23,2595,375,24,63,25,64,26,3411] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7caf20da1,.M 0x7d8f20da1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cae20da1,.M 0x7d8e20da1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st110 : Vr0 11 (extend rw4 13 1994) 14 sc110 = true := by decide +kernel
private def r0c2 : Cert := .A 3 [1,149,1533,1678,126,2593,2594,23,2595,2596,25,64,65,26] [sc32,sc33,sc34,sc35,sc36,sc37,sc38,sc39,sc40,sc41,sc42,sc43,sc44,sc45,sc46,sc47,sc48,sc49,sc50,sc51,sc52,.M 0x7ca41b420,.M 0x7ca41b420,sc53,sc54,.M 0x7ca41b420,.M 0x7ca41b420,sc86,sc87,sc105,sc106,.M 0x7ca41b420,sc107,sc108,sc109,.M 0x7ca41b420,sc110]
set_option maxHeartbeats 16000000 in
private theorem r0t2 : Vr0 12 rw4 13 r0c2 = true := by
  refine verify_ask_split (surv := [3592,7688,1800,3848,7944,1672,3720,7816,904,1928,3976,8072,1608,3656,7752,3912,8008,3784,7880,1992,4040,10,7690,3850,7946,3722,7818,1930,3978,3658,7754,1866,3914,1738,3786,970,1994]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st32,st33,st34,st35,st36,st37,st38,st39,st40,st41,st42,st43,st44,st45,st46,st47,st48,st49,st50,st51,st52,(by decide +kernel : Vr0 11 (extend rw4 13 10) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw4 13 7690) 14 (.M 0x7ca41b420) = true),st53,st54,(by decide +kernel : Vr0 11 (extend rw4 13 3722) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw4 13 7818) 14 (.M 0x7ca41b420) = true),st86,st87,st105,st106,(by decide +kernel : Vr0 11 (extend rw4 13 1866) 14 (.M 0x7ca41b420) = true),st107,st108,st109,(by decide +kernel : Vr0 11 (extend rw4 13 970) 14 (.M 0x7ca41b420) = true),st110⟩
private def roundCerts0 : List (List ℕ × Cert) := [
  ([0,1,1,4,4,5,5], r0c0),
  ([0,1,1,4,5,5,5], r0c1),
  ([0,1,4,5,5,5,5], r0c2)
]
private theorem round0_ok : checkRound fTab liveSeeds 0 roundCerts0 = true := by
  unfold checkRound; rw [Bool.and_eq_true]; refine ⟨by decide +kernel, ?_⟩
  simp only [roundCerts0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨r0t0, r0t1, r0t2⟩


private theorem solve_target : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro V _ _ G _ hdeg ht htf hsc
  have hcan : ∀ s ∈ liveSeeds 0, s.length = 7 ∧ canon6 s = s ∧ ∀ m ∈ s, m < 32 := by decide +kernel
  have r0 : RoundInv G (liveSeeds 0) := roundInv_of_seedClause htf hcan hsc
  have r1 := round_step hdeg htf ht round0_ok r0
  exact seedClause_of_roundInv htf r1

end

end OMA

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  exact OMA.solve_target
